"""Offline guarded measurement. Run with run.sh."""

import os
import sys
import time
import gzip
import csv
import subprocess
from pathlib import Path
from contextlib import ExitStack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import torch
import torch.nn.functional as F
from models import Source, read
from textdata import measure, tokens
from data import save, check
from telemetry import Sample, Sampler
from meter import session_metrics
from lens import extract, predict
from reference import trace_teacher, branch, projection, estimate, install
import gc


def release():
    gc.collect()
    torch.cuda.synchronize()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    n = torch.cuda.memory_allocated()
    print("post_cleanup_allocated_bytes", n)
    check(n == 0, "live CUDA allocations")
    return n


SPLITS = ("eval_in", "eval_ood", "arc")


def inputs(src, report):
    prior = read(HERE / "reference.json")
    data = {
        k: tokens(src.base.root, report, part, offset, 8, 256)
        for k, part, offset in (
            ("cal_split", "train", 32768),
            ("eval_in", "test", 180224),
            ("eval_ood", "math", 0),
        )
    }
    check(
        report["sources"] == prior["sources"] and src.revision == prior["revision"],
        "split drift",
    )
    check(
        len({row.numpy().tobytes() for y in data.values() for row in y}) == 24,
        "repeated window",
    )
    data["arc"] = tokens(src.base.root, report, "arc", 0, 8, 256)
    check(
        len({row.numpy().tobytes() for y in data.values() for row in y}) == 32,
        "ARC overlap",
    )
    return data


def ids(y):
    return F.pad(y[:, :-1], (1, 0), value=1).cuda()


def diagonal(x, t):
    # Match Strike 12 lens.mse on the CPU, without its unrelated low-rank fits.
    x = x.double()
    e = t.double() - x
    mx, me = x.mean(0), e.mean(0)
    xc, ec = x - mx, e - me
    delta = (xc * ec).sum(0) / xc.square().sum(0).clamp_min(1.0e-12)
    return tuple(z.cuda().float() for z in (me - mx * delta, delta + 1))


def evaluate(model, data, refs, report, key, target=None):
    test = {k: data[k] for k in SPLITS}
    hidden, _ = extract(model, data if target is not None else test, False)
    head = model.lm_head
    q, s, d, lut = head.parts
    w = torch.cat(
        [
            head.expand(i, j, d, lut, torch.bfloat16)
            for i, j in zip(q.split(8192), s.split(8192), strict=True)
        ]
    )
    arms = {key: ()}
    if target is not None:
        arms["diag_affine"] = diagonal(hidden["cal_split"], target)
    for name, params in arms.items():
        for split in SPLITS:
            pred = predict(hidden[split], params, w)
            m = measure(pred, refs[split], data[split], 1.0)
            del pred
            entry = dict(
                ppl=m["ppl"],
                kl=m["kl"],
                top1_pct=m["top1"],
                nll=m["nll"],
                windows=[[r[0], r[2], r[3]] for r in m["windows"]],
            )
            report.setdefault("quality", {}).setdefault(split, {})[name] = entry
            print(name, split, m["ppl"], m["kl"], m["top1"])


def verify_baseline(report):
    for split, arms in read(HERE / "reference.json")["quality"].items():
        for name, ref in arms.items():
            check(
                report["quality"][split][name] == ref, f"baseline drift {split} {name}"
            )


def baseline(src, data, report):
    teacher, _ = src.load("bf16")
    _, outputs = trace_teacher(teacher.model, ids(data["cal_split"]))
    tcal, _ = extract(teacher, {"cal": data["cal_split"]}, False)
    _, refs = extract(teacher, {k: data[k] for k in SPLITS}, True)
    del teacher
    release()
    model, report["layout"] = src.load("v4", True)
    evaluate(model, data, refs, report, "raw", tcal["cal"])
    visited = set()
    it = iter(outputs)

    def fit(layer, args, kw):
        i, target = next(it)
        check(i == layer.layer_idx, "order")
        if i in visited:
            return
        visited.add(i)
        x = args[0]
        gain = estimate(branch(layer, x, kw), target.cuda().float() - x.float())[1]
        install(layer, projection(layer).parts[1].clone(), gain)

    with ExitStack() as stack:
        for layer in model.model.layers:
            stack.enter_context(layer.register_forward_pre_hook(fit, with_kwargs=True))
        model.model(input_ids=ids(data["cal_split"]), num_loops=4)
    check(len(visited) == 52 and next(it, None) is None, "visits")
    evaluate(model, data, refs, report, "cascade")
    verify_baseline(report)
    report["exact_reference_match"] = True


@torch.no_grad()
def main(out, stage):
    check(
        os.environ["HF_HUB_OFFLINE"] == "1"
        and os.environ["CUDA_VISIBLE_DEVICES"] == "0",
        "env",
    )
    uuid = subprocess.check_output(
        ["nvidia-smi", "--id=0", "--query-gpu=uuid", "--format=csv,noheader"], text=True
    ).strip()
    torch.cuda.set_device(0)
    props = torch.cuda.get_device_properties(0)
    check((props.major, props.minor) == (8, 6) and "3080" in props.name, props.name)
    torch.cuda.set_per_process_memory_fraction(6800 * 2**20 / props.total_memory)
    torch.set_float32_matmul_precision("highest")
    torch.manual_seed(20261226)
    src = Source("hybrid")
    report = dict(
        revision=src.revision,
        board=props.name,
        torch=str(torch.__version__),
        cuda=torch.version.cuda,
    )
    data = inputs(src, report)
    print(report)
    with Sampler(uuid) as sampler:
        a = time.monotonic()
        if stage == "baseline":
            baseline(src, data, report)
        else:
            from cascade import run

            run(src, data, report, out, sampler)
        report["cleanup_bytes"] = release()
        b = time.monotonic()
        sampler.through(b)
    report.update(
        session=session_metrics(sampler.samples, a, b),
        seconds=b - a,
        peak_mib=torch.cuda.max_memory_allocated() / 2**20,
    )
    with gzip.open(out / (stage + ".csv.gz"), "wt") as f:
        writer = csv.writer(f)
        writer.writerow(Sample._fields)
        writer.writerows(sampler.samples)
    save(out / (stage + ".json"), report)
    print(stage, "complete", b - a)


if __name__ == "__main__":
    sys.modules["experiment"] = sys.modules[__name__]
    main(Path(sys.argv[1]), sys.argv[2])
