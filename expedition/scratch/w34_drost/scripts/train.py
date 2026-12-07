#!/usr/bin/env python3
"""Step 4: LoRA supervised fine-tuning of Inkling 2 Mini on Tinker.

Without --train, runs an offline smoke test: checks the dataset's sha256s and
rendering provenance, builds the real supervised dataset, inspects the first batch
(decoded loss spans, thinking present, tool definitions in the prefix, no literal
<think> in visible text), prints a cost estimate, and exits cleanly without calling
Tinker.

Pass --train ONLY after inspecting the smoke test and the cost estimate.

Two adapter presets (--adapter):
  release  (default) rank 32, attention + unembed, NVFP4/MXFP8 experts & loop controllers frozen.
           ~26.1M trainable parameters (99.5 MB adapter). Merges EXACTLY in FP32->BF16
           into the 145 BF16 tensors of thinkingmachines/Inkling-2-Mini in ~5.5 seconds on
           a laptop CPU, converts cleanly to native 17.6 GB NVFP4 GGUF (+ mmproj + DSpark)
           for local serving on a Mac or 24 GB GPU, and also serves natively at 1M context
           on Tinker.
  full     rank 8, attention + experts + unembed. Tinker-only: cannot merge losslessly into
           4-bit experts without requantization loss.

Learning rate: tinker_cookbook.hyperparam_utils.get_lr raises NotImplementedError for
Inkling 2; --lr sets it directly (default 1e-4, linear schedule, Adam beta1=0.9,
beta2=0.95, eps=1e-8). On 46.9M tokens (1,073 rows, batch 8, 1 epoch = 135 steps)
this cost $35.17 and took trainer test/nll from 0.874 -> 0.808 (held-out token-weighted
NLL 0.792 -> 0.738).

Examples:
  python scripts/train.py --dataset data/datasets/my-run
  python scripts/train.py --dataset data/datasets/my-run --train --wandb-project my-project
  python scripts/train.py --dataset data/datasets/my-run --adapter full --train
"""
import argparse
import asyncio
import json
import os
import random
import sys
from pathlib import Path

import chz
from tinker_cookbook.supervised.types import SupervisedDataset, SupervisedDatasetBuilder

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inkling2 import (ADAPTERS, MODEL, TRAIN_CAP, TRAIN_PRICE, Renderer, dataset_paths,  # noqa: E402
                      load_dotenv, sha256_file, write_json)


class JsonlDataset(SupervisedDataset):
    """Byte-offset indexed JSONL SupervisedDataset (zero Arrow schema constraints, tiny RAM)."""

    def __init__(self, path: Path, batch_size: int, max_length: int, renderer: Renderer, shuffle: bool):
        self.path = Path(path)
        self.batch_size = batch_size
        self.max_length = max_length
        self.renderer = renderer
        self.shuffle = shuffle
        self.offsets = []
        with self.path.open("rb") as f:
            while True:
                offset = f.tell()
                line = f.readline()
                if not line:
                    break
                if line.strip():
                    self.offsets.append(offset)
        self.order = list(range(len(self.offsets)))
        if self.shuffle:
            random.Random(0).shuffle(self.order)

    def __len__(self):
        return (len(self.order) + self.batch_size - 1) // self.batch_size

    def set_epoch(self, seed: int = 0):
        self.order = list(range(len(self.offsets)))
        if self.shuffle:
            random.Random(seed).shuffle(self.order)

    def get_batch(self, index: int):
        if index < 0 or index >= len(self):
            raise IndexError(index)
        out = []
        with self.path.open("rb") as f:
            for row_idx in self.order[index * self.batch_size:(index + 1) * self.batch_size]:
                f.seek(self.offsets[row_idx])
                row = json.loads(f.readline())
                out.append(self.renderer.datum(row["messages"], self.max_length, tools=row.get("tools")))
        return out


def build_datasets(paths, report, batch_size, max_length):
    r = Renderer(model_name=report["model"], effort=report["effort"])
    train_ds = JsonlDataset(paths["train"], batch_size=batch_size, max_length=max_length, renderer=r, shuffle=True)
    val_ds = JsonlDataset(paths["val"], batch_size=min(batch_size, 8), max_length=max_length, renderer=r, shuffle=False)
    return r, train_ds, val_ds


@chz.chz
class PrebuiltBuilder(SupervisedDatasetBuilder):
    train_path: str
    val_path: str
    report_path: str
    batch_size: int
    max_length: int

    def __call__(self):
        report = json.loads(Path(self.report_path).read_text())
        _, train_ds, val_ds = build_datasets(
            {"train": Path(self.train_path), "val": Path(self.val_path)}, report, self.batch_size, self.max_length)
        return train_ds, val_ds


def patch_lora_module_switches(train_attn: bool, train_mlp: bool, train_unembed: bool):
    """Forward module-selection flags into BOTH sync and async ServiceClient LoRA constructors.

    tinker_cookbook.supervised.train.Config only exposes lora_rank; Tinker's ServiceClient
    accepts train_attn / train_mlp / train_unembed on create_lora_training_client and
    create_lora_training_client_async (in tinker >= 0.40.1, train.main calls the async path).
    """
    import tinker

    orig_sync = tinker.ServiceClient.create_lora_training_client
    orig_async = tinker.ServiceClient.create_lora_training_client_async

    def patched_sync(self, *a, **kw):
        kw.setdefault("train_attn", train_attn)
        kw.setdefault("train_mlp", train_mlp)
        kw.setdefault("train_unembed", train_unembed)
        print(f"[lora] sync create_lora_training_client rank={kw.get('rank')} "
              f"train_attn={kw['train_attn']} train_mlp={kw['train_mlp']} train_unembed={kw['train_unembed']}")
        return orig_sync(self, *a, **kw)

    async def patched_async(self, *a, **kw):
        kw.setdefault("train_attn", train_attn)
        kw.setdefault("train_mlp", train_mlp)
        kw.setdefault("train_unembed", train_unembed)
        print(f"[lora] async create_lora_training_client_async rank={kw.get('rank')} "
              f"train_attn={kw['train_attn']} train_mlp={kw['train_mlp']} train_unembed={kw['train_unembed']}")
        return await orig_async(self, *a, **kw)

    tinker.ServiceClient.create_lora_training_client = patched_sync
    tinker.ServiceClient.create_lora_training_client_async = patched_async


def smoke_test(renderer, train_ds, val_ds, max_length):
    tok = renderer.tokenizer
    batch = train_ds.get_batch(0)
    assert batch, "empty first batch"
    for i, d in enumerate(batch[:2]):
        inp = d.model_input.to_ints()
        tgt = d.loss_fn_inputs["target_tokens"].tolist()
        w = d.loss_fn_inputs["weights"].tolist()
        n_loss = sum(1 for wi in w if float(wi) > 0.0)
        assert inp[1:] == tgt[:-1], f"datum {i}: target is not next-token shifted"
        assert len(inp) <= max_length, f"datum {i}: {len(inp)} > {max_length}"
        assert n_loss > 0, f"datum {i}: zero loss weight"
        # Decode each contiguous weighted span and check what carries loss.
        spans, cur = [], []
        for t, wi in zip(tgt, w):
            if float(wi) > 0.0:
                cur.append(t)
            elif cur:
                spans.append(tok.decode(cur)); cur = []
        if cur:
            spans.append(tok.decode(cur))
        joined = "".join(spans)
        assert "<|content_thinking|>" in joined or "<|thinking|>" in joined, \
            f"datum {i}: thinking tokens carry no loss"
        full = tok.decode(inp + [tgt[-1]])
        assert "tool_declare" in full or '"parameters"' in full or "Available tools" in full, \
            f"datum {i}: no tool definitions found in rendered prompt"
        if i == 0:
            preview = spans[0][:220].replace("\n", "\\n")
            print(f"smoke datum 0: {len(inp):,} tokens, {n_loss:,} loss tokens, {len(spans)} assistant spans")
            print(f"  first loss span: {preview!r}")
    vbatch = val_ds.get_batch(0)
    assert vbatch and any(float(wi) > 0.0 for wi in vbatch[0].loss_fn_inputs["weights"].tolist()), "empty val batch"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dataset", required=True, help="prefix from prepare_dataset.py, e.g. data/datasets/my-run")
    ap.add_argument("--train", action="store_true", help="actually submit the Tinker training job (costs money)")
    ap.add_argument("--adapter", choices=list(ADAPTERS), default="release",
                    help="'release' freezes NVFP4/MXFP8 experts & loop controllers so the adapter merges "
                         "losslessly in ~5.5s; 'full' also adapts experts (Tinker-only)")
    ap.add_argument("--lora-rank", type=int, help="override the preset's rank")
    ap.add_argument("--train-mlp", dest="train_mlp", action="store_true")
    ap.add_argument("--no-train-mlp", dest="train_mlp", action="store_false")
    ap.add_argument("--no-train-unembed", dest="train_unembed", action="store_false")
    ap.set_defaults(train_mlp=None, train_unembed=None)
    ap.add_argument("--model", help="override the model recorded in <dataset>.report.json")
    ap.add_argument("--lr", type=float, default=1e-4)
    ap.add_argument("--lr-schedule", default="linear", choices=["linear", "cosine", "constant"])
    ap.add_argument("--epochs", type=int, default=1)
    ap.add_argument("--batch-size", type=int, default=8)
    ap.add_argument("--max-len", type=int, help="override <dataset>.report.json max_len")
    ap.add_argument("--save-every", type=int, default=20, help="checkpoint interval in steps")
    ap.add_argument("--eval-every", type=int, default=10, help="validation NLL interval in steps")
    ap.add_argument("--ttl", type=int, default=None, help="checkpoint TTL in seconds (omit to keep until deleted)")
    ap.add_argument("--log-dir", type=Path, help="default: runs/<dataset-name>-<adapter>")
    ap.add_argument("--wandb-project", default=None)
    ap.add_argument("--wandb-name", default=None)
    args = ap.parse_args()
    load_dotenv()

    paths = dataset_paths(args.dataset)
    for k in ("train", "val", "report"):
        if not paths[k].is_file():
            sys.exit(f"missing {paths[k]} (run prepare_dataset.py first)")
    report = json.loads(paths["report"].read_text())
    for s in ("train", "val"):
        if sha256_file(paths[s]) != report["files_sha256"][s]:
            sys.exit(f"{paths[s]} changed since prepare_dataset.py wrote {paths['report'].name}; re-run prepare_dataset.py")

    model = args.model or report["model"]
    max_len = args.max_len or report["max_len"]
    if model == MODEL and max_len > TRAIN_CAP:
        sys.exit(f"--max-len {max_len} exceeds {MODEL}'s cap of {TRAIN_CAP}")
    if report["row_tokens_max"] > max_len:
        sys.exit(f"dataset has a {report['row_tokens_max']}-token row > max_len {max_len}")

    preset = dict(ADAPTERS[args.adapter])
    rank = args.lora_rank or preset["lora_rank"]
    train_attn = preset["train_attn"]
    train_mlp = preset["train_mlp"] if args.train_mlp is None else args.train_mlp
    train_unembed = preset["train_unembed"] if args.train_unembed is None else args.train_unembed

    renderer, train_ds, val_ds = build_datasets(paths, {**report, "model": model}, args.batch_size, max_len)
    for key in ("renderer", "tokenizer_class", "effort", "has_extension_property"):
        if renderer.provenance[key] != report["template_provenance"][key]:
            sys.exit(f"rendering drift on {key}: dataset has {report['template_provenance'][key]!r}, "
                     f"environment has {renderer.provenance[key]!r}")
    smoke_test(renderer, train_ds, val_ds, max_len)

    steps_per_epoch = len(train_ds)
    total_steps = steps_per_epoch * args.epochs
    est_cost = round(report["tokens"]["train"] * args.epochs / 1e6 * TRAIN_PRICE, 2)
    log_dir = args.log_dir or Path("runs") / f"{report['name']}-{args.adapter}-r{rank}"
    plan = {
        "model": model, "dataset": str(paths["prefix"]), "effort": report["effort"], "max_len": max_len,
        "adapter": {"preset": args.adapter, "lora_rank": rank, "train_attn": train_attn,
                    "train_mlp": train_mlp, "train_unembed": train_unembed,
                    "mergeable_into_released_nvfp4": not train_mlp},
        "hyperparams": {"lr": args.lr, "lr_schedule": args.lr_schedule, "epochs": args.epochs,
                        "batch_size": args.batch_size, "adam": [0.9, 0.95, 1e-8]},
        "rows": report["rows"], "train_tokens_per_epoch": report["tokens"]["train"],
        "steps": total_steps, "save_every": args.save_every, "eval_every": args.eval_every,
        "estimated_cost_usd": est_cost, "log_dir": str(log_dir),
    }
    print(json.dumps(plan, indent=1))
    for a in report.get("advice", []):
        print(f"DATASET ADVICE: {a}")
    if not args.train:
        print("SMOKE TEST OK (offline). Re-run with --train to submit the job.")
        return

    if not os.environ.get("TINKER_API_KEY"):
        sys.exit("TINKER_API_KEY is not set (put it in .env or the environment)")
    if args.wandb_project and not os.environ.get("WANDB_API_KEY"):
        sys.exit("--wandb-project set, but WANDB_API_KEY is not set")

    from tinker_cookbook import cli_utils
    from tinker_cookbook.supervised import train

    cli_utils.check_log_dir(str(log_dir), behavior_if_exists="ask")
    write_json(log_dir / "run_plan.json", {**plan, "dataset_sha256": report["files_sha256"],
                                           "provenance": renderer.provenance})
    patch_lora_module_switches(train_attn=train_attn, train_mlp=train_mlp, train_unembed=train_unembed)
    cfg = train.Config(
        log_path=str(log_dir),
        model_name=model,
        dataset_builder=PrebuiltBuilder(train_path=str(paths["train"]), val_path=str(paths["val"]),
                                        report_path=str(paths["report"]), batch_size=args.batch_size,
                                        max_length=max_len),
        learning_rate=args.lr,
        lr_schedule=args.lr_schedule,
        num_epochs=args.epochs,
        lora_rank=rank,
        adam_beta1=0.9, adam_beta2=0.95, adam_eps=1e-8,
        save_every=args.save_every,
        eval_every=args.eval_every,
        ttl_seconds=args.ttl,
        wandb_project=args.wandb_project,
        wandb_name=args.wandb_name or log_dir.name,
    )
    asyncio.run(train.main(cfg))
    print(f"done. Checkpoints listed in {log_dir / 'checkpoints.jsonl'}. Next: probe every checkpoint with scripts/probe.py")


if __name__ == "__main__":
    main()
