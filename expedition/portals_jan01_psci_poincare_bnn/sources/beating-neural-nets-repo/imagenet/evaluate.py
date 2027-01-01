"""Run one photo or the official ImageNet validation set, one RGB image at a time."""

import argparse
import csv
import gzip
import hashlib
import importlib.util
import sys
import time
from pathlib import Path
from statistics import quantiles

ROOT = Path(__file__).resolve().parent


def select_device(torch, model, requested):
    if requested in ("auto", "cuda") and torch.cuda.is_available():
        return torch.device("cuda")
    if model != "6.3":
        raise ValueError(f"{model} requires CUDA. Use 6.3 for CPU or Apple MPS.")
    if requested in ("auto", "mps") and torch.backends.mps.is_available():
        return torch.device("mps")
    if requested in ("auto", "cpu"):
        return torch.device("cpu")
    raise ValueError(f"Requested device {requested} is unavailable. Try --device auto.")


def synchronize(torch, device):
    if device.type == "cuda":
        torch.cuda.synchronize()
    elif device.type == "mps":
        torch.mps.synchronize()


def load_portable(args, device):
    """Load 6.3 on CPU or MPS without changing the CUDA submission interface."""
    release = ROOT / "6.3"
    folder = (args.weights or release / "model").resolve()
    source = folder / "model.py"
    if args.weights:
        # refit.sh copies the frozen CUDA-only choice/model.py into submission/.
        frozen = release / "training/choice/model.py"
        if frozen.is_file() and source.read_bytes() == frozen.read_bytes():
            source = release / "model/model.py"
    else:
        with (folder / "data.pt").open("rb") as f:
            if f.read(40).startswith(b"version https://git-lfs.github.com/"):
                raise ValueError("Run git lfs pull -I imagenet/6.3/model/data.pt first.")
    spec = importlib.util.spec_from_file_location("model", source)
    model = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    return model.load(str(folder), device=device)


def load(args, torch, np, Image):
    if args.model in ("6.2", "6.3"):
        folder = args.weights or (ROOT / args.model / "model")
        sys.path.insert(0, str(folder.resolve()))
        import model

        return model.load(str(folder.resolve()))
    from torchvision import models

    weights, build = {
        "alexnet": (models.AlexNet_Weights.IMAGENET1K_V1, models.alexnet),
        "resnet18": (models.ResNet18_Weights.IMAGENET1K_V1, models.resnet18),
    }[args.model]
    net = build(weights=weights).eval().cuda().to(memory_format=torch.channels_last)
    transform = weights.transforms()

    def classify(rgb):
        x = transform(Image.fromarray(rgb)).unsqueeze(0).cuda()
        return (
            net(x.contiguous(memory_format=torch.channels_last))[0]
            .topk(5)
            .indices.cpu()
            .tolist()
        )

    return classify


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model", choices=("6.2", "6.3", "alexnet", "resnet18"))
    p.add_argument(
        "images", type=Path, help="One photo, or a directory of validation JPEGs"
    )
    p.add_argument(
        "--weights", type=Path, help="Trusted HL submission directory (executes its model.py)"
    )
    p.add_argument("--save", type=Path, help="Write new per-image results to this CSV")
    p.add_argument(
        "--device",
        choices=("auto", "cuda", "mps", "cpu"),
        default="auto",
        help="For 6.3, auto tries CUDA, Apple MPS, then CPU. Other models require CUDA.",
    )
    args = p.parse_args()
    if not args.images.exists() or (args.weights and args.model not in ("6.2", "6.3")):
        p.error("Supply an existing image or directory. --weights applies to HL only.")
    import numpy as np
    import torch
    from PIL import Image, ImageFile

    ImageFile.LOAD_TRUNCATED_IMAGES = True
    torch.set_num_threads(1)
    torch.set_grad_enabled(False)
    try:
        device = select_device(torch, args.model, args.device)
        print(f"Inference device: {device.type}", file=sys.stderr)
        if device.type == "cuda":
            predict = load(args, torch, np, Image)
        else:
            predict = load_portable(args, device)
    except (ValueError, FileNotFoundError) as exc:
        p.error(str(exc))
    meta = ROOT / (args.model if args.model in ("6.2", "6.3") else "6.3") / "evaluation"
    with (meta / "classes.csv").open() as f:
        wnids = {int(r["class_id"]): r["wnid"] for r in csv.DictReader(f)}

    def decode(path):
        with Image.open(path) as image:
            return np.array(image.convert("RGB"))

    if args.images.is_file():
        for idx in predict(decode(args.images)):
            print(idx, wnids[idx])
        return
    files = {f.name: f for f in args.images.rglob("ILSVRC2012_val_*.JPEG")}
    with gzip.open(meta / "valid.csv.gz", "rt") as f:
        records = list(csv.DictReader(f))
    if len(files) != 50000 or files.keys() != {r["filename"] for r in records}:
        p.error("Expected the 50,000 original validation filenames")
    # Warmup is excluded. The input to each measured call is decoded CPU RGB.
    order = np.random.default_rng(1701).permutation(len(records))
    for i in order[:80]:
        predict(decode(files[records[i]["filename"]]))
    top1 = top5 = 0
    times = []
    output = []
    for i in order:
        row = records[i]
        path = files[row["filename"]]
        if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"Unexpected JPEG bytes for {path.name}")
        rgb = decode(path)
        synchronize(torch, device)
        start = time.perf_counter_ns()
        ids = np.asarray(list(predict(rgb)))
        synchronize(torch, device)
        ns = time.perf_counter_ns() - start
        assert (
            ids.shape == (5,)
            and len(set(ids)) == 5
            and all(idx in wnids for idx in ids)
        )
        y = int(row["true_class"])
        top1 += int(y == ids[0])
        top5 += int(y in ids)
        output.append([path.name, y, *ids, ns])
        times.append(ns / 1e6)
    if args.save:
        with args.save.open("x", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(
                [
                    "filename",
                    "true_class",
                    "pred1",
                    "pred2",
                    "pred3",
                    "pred4",
                    "pred5",
                    "latency_ns",
                ]
            )
            writer.writerows(output)
    print(
        f"Top-1 {top1 / 500:.3f}%   Top-5 {top5 / 500:.3f}%   P95 {quantiles(times, n=100, method='inclusive')[94]:.2f} ms"
    )


if __name__ == "__main__":
    main()
