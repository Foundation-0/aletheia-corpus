"""Sealed, equal-data training. No checkpoint, resume or user-tunable arms."""

import argparse
import gc
import hashlib
import math
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch

from cdqi_1m_eval_hardware import ane, quantized
from cdqi_1m_models import Model, leak_oracle, sqrt_token_ce
from cdqi_1m_protocol import (
    ALL,
    ARMS,
    BATCH,
    IGNORE,
    LENGTHS,
    PTQ,
    SAMPLES,
    SEEDS,
    STEPS,
    TASKS,
    canonical,
    digest,
    lr,
    require,
    rows,
)
from cdqi_1m_sparse import benchmark
from cdqi_1m_telemetry import NVML, Monitor, integrate
from pre_audit_cdqi_1m import seal, signed_pass


def tensors(batch, device):
    return torch.tensor(batch, device=device, dtype=torch.long).unbind(1)


def optimizer(model):
    groups = [
        {
            "params": [p for p in model.parameters() if (p.ndim >= 2) == decay],
            "weight_decay": 0.1 if decay else 0.0,
        }
        for decay in (True, False)
    ]
    return torch.optim.AdamW(groups, lr=lr(0), betas=(0.9, 0.95), fused=True)


def train(model, seed, monitor):
    opt = optimizer(model)
    schedule = []
    h = hashlib.sha256()
    torch.cuda.synchronize()
    start = monitor.mark()
    for i in range(STEPS):
        batch = rows(seed, 128, "train", i)
        h.update(canonical(batch).encode())
        x, y = tensors(batch, "cuda")
        for group in opt.param_groups:
            group["lr"] = lr(i)
        schedule.append(opt.param_groups[0]["lr"])
        opt.zero_grad(set_to_none=True)
        with torch.autocast("cuda", dtype=torch.bfloat16):
            loss = sqrt_token_ce(model(x), y)
        require(bool(torch.isfinite(loss)), "nonfinite CE")
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
        opt.step()
        monitor.check()
    torch.cuda.synchronize()
    end = monitor.mark()
    require(
        all(
            int(opt.state[p]["step"].item()) == STEPS and bool(torch.isfinite(p).all())
            for p in model.parameters()
        ),
        "optimizer coverage",
    )
    opt.zero_grad(set_to_none=True)
    return {
        "steps": STEPS,
        "examples": BATCH * STEPS,
        "data_sha256": h.hexdigest(),
        "lr_sha256": digest(canonical(schedule).encode()),
        "last_loss": loss.item(),
        "energy": integrate(monitor.points[start : end + 1], STEPS * BATCH * 128),
    }


def scores(pred, labels):
    def rate(y):
        return (pred == y).sum().item() / y.numel()

    return {"pred": pred.tolist(), "accuracy": rate(labels), "shuffled": rate(labels.roll(1, 0))}


@torch.no_grad()
def evaluate(model, seed, lengths=LENGTHS, reference=None):
    """FP32, same examples and supervised positions for dense and all PTQ modes."""
    result, logits = {}, {}
    device = next(model.parameters()).device
    for n in lengths:
        tasks = {}
        signal = noise = 0.0
        for task in TASKS:
            x, y = tensors(rows(seed, n, task), device)
            blocks = []
            batch = min(16, 8192 // n)
            for a, b in zip(x.split(batch), y.split(batch)):
                value = model(a)
                require(bool(torch.isfinite(value).all()), "nonfinite inference")
                blocks.append(value[b != IGNORE].reshape(len(a), -1, value.size(-1)).cpu())
            z = torch.cat(blocks)
            labels = y[y != IGNORE].view(SAMPLES, -1).cpu()
            tasks[task] = scores(z.argmax(-1), labels)
            if reference is not None:
                ref = reference[n, task].double()
                signal += ref.square().sum().item()
                noise += (z.double() - ref).square().sum().item()
            else:
                logits[n, task] = z
        rec = {"tasks": tasks, "macro": sum(t["accuracy"] for t in tasks.values()) / len(TASKS)}
        if reference is not None:
            require(signal > 0 and noise > 0, "vacuous PTQ")
            rec.update(signal=signal, noise=noise, sqnr_db=10 * math.log10(signal / noise))
        result[str(n)] = rec
    return result, logits


def one_arm(arm, seed, monitor):
    torch.cuda.reset_peak_memory_stats()
    model = Model(arm, seed).to("cuda")
    start = monitor.mark()
    record = {"arm": arm, "seed": seed, "parameters": model.count, "training": train(model, seed, monitor)}
    model.eval()
    record["leaks"] = [
        leak_oracle(model, torch.float64, seed),
        leak_oracle(model, torch.bfloat16, seed, "cuda"),
        leak_oracle(model, torch.bfloat16, seed, "cuda", amp=True),
    ]
    dense, ref = evaluate(model, seed)
    record["dense"] = dense
    if arm in ARMS:
        record["ane"] = ane(model)
        record["ptq"] = {}
        for mode in PTQ:
            report, _ = evaluate(quantized(model, mode), seed, reference=ref)
            for key, item in report.items():
                item["drop_pp"] = 100 * (dense[key]["macro"] - item["macro"])
            record["ptq"][mode] = report
            monitor.check()
        record["wd"] = benchmark(model, seed)
    del model
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    end = monitor.mark()
    record["memory"] = {
        "peak_mib": max(p[2] for p in monitor.points[start : end + 1]),
        "allocated_mib": torch.cuda.max_memory_allocated() / 2**20,
        "reserved_mib": torch.cuda.max_memory_reserved() / 2**20,
        "residual_bytes": torch.cuda.memory_allocated(),
        "residual_reserved_mib": torch.cuda.memory_reserved() / 2**20,
    }
    require(record["memory"]["residual_bytes"] == 0, "CUDA allocation leak")
    return record


def run(args):
    env = {
        "ALETHEIA_RESOURCE_GUARD_ACTIVE": "1",
        "ALETHEIA_POOL_NAME": "heavy",
        "TRITON_DEFAULT_FP_FUSION": "1",
        "FLA_TILELANG": "0",
        "WEIGHTS": "0",
        "CUDA_VISIBLE_DEVICES": "0",
        "PYTHONDONTWRITEBYTECODE": "1",
        "CUBLAS_WORKSPACE_CONFIG": ":4096:8",
    }
    require(
        all(os.getenv(k) == v for k, v in env.items()) and sys.flags.isolated and sys.dont_write_bytecode,
        "guarded launch only",
    )
    require(not args.out.exists() and not args.out.is_symlink(), "existing output")
    manifest = seal()
    sig = signed_pass(args.report, manifest)
    require(manifest == os.environ.get("CDQI_PREFLIGHT_SHA"), "preflight changed")
    torch.use_deterministic_algorithms(True)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    records = []
    sampler = NVML()
    with Monitor(sampler) as monitor:
        props = torch.cuda.get_device_properties(0)
        require(
            props.name == "NVIDIA GeForce RTX 3080 Laptop GPU"
            and (props.major, props.minor) == (8, 6)
            and torch.cuda.is_bf16_supported()
            and str(props.uuid).removeprefix("GPU-").lower() == sampler.uuid[4:].lower(),
            "RTX 3080 / NVML identity",
        )
        torch.cuda.set_per_process_memory_fraction(4608 * 2**20 / props.total_memory, 0)
        for seed, order in zip(SEEDS, (ALL, ALL[::-1]), strict=True):
            for arm in order:
                print(f"seed={seed} arm={arm}", flush=True)
                torch.manual_seed(seed)
                records.append(one_arm(arm, seed, monitor))
                monitor.check()
    sampler.call("nvmlShutdown")
    doc = {
        "schema": "cdqi-1m-v1",
        "run_id": args.run_id,
        "gpu": props.name,
        "uuid": sampler.uuid,
        "seal": manifest,
        "signature": sig,
        "records": records,
        "status": "PENDING",
        "finalized": False,
        "run_energy": integrate(monitor.points, len(records) * STEPS * BATCH * 128),
    }
    with args.out.open("x") as f:
        f.write(canonical(doc) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args())
