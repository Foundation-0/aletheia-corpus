"""Graph-vs-graph benchmark, one fixed-length decode, with raw NVML traces."""

from pathlib import Path
import json
import sys

import torch
import torch.nn.functional as F
import triton

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meter import measure, DISCLAIMER
from safe_run import run
from triton_wd_csd_attn import Plan
from verify_wd_csd import oracle, fixture, require

TEMP = Path("../replays")


def experiment(name, t, order):
    if name.startswith("Qwen"):
        inputs = torch.load(TEMP / f"{name}-{t}.pt", map_location="cuda", weights_only=True)
    else:
        inputs = [fixture(t, name)[:3]]
    q, k, v = inputs[0]
    backend = torch.nn.attention.SDPBackend(torch._fused_sdp_choice(q, k, v, enable_gqa=True)).name
    plans = [Plan(k, v, q.size(1), grouped=True) for q, k, v in inputs]

    def execute(kind):
        if kind == "sdpa":
            return [F.scaled_dot_product_attention(q, k, v, enable_gqa=True) for q, k, v in inputs]
        if kind == "cold":
            for p in plans:
                p.rebuild(t)
        return [
            p.decode(q, bos=kind != "off", dense=kind == "dense") for (q, k, v), p in zip(inputs, plans)
        ]

    refs = execute("sdpa")
    row = dict(
        case=name,
        t=t,
        backend=backend,
        layers=len(inputs),
        batch=q.size(0),
        hq=q.size(1),
        hkv=k.size(1),
        d=k.size(-1),
        bk=plans[0].bk,
        splits=plans[0].s,
        tau=plans[0].tau,
        window=plans[0].window,
        grouped=True,
    )
    tests = {}
    for mode in ["on", "off"] if name.startswith("Qwen") else ["on"]:
        actual = execute(mode)
        results = [oracle(p, q, mode == "on") for (q, k, v), p in zip(inputs, plans)]
        total = sum(x["blocks"] for x in results)
        kept = sum(x["kept"] for x in results)
        eligible = sum(x["ideal_drops"] for x in results)
        tests[mode] = dict(
            audit=results,
            kept=kept,
            blocks=total,
            pruned_pct=100 * (total - kept) / total,
            ideal_drop_pct=100 * eligible / total,
            rel_l2=float(
                (torch.cat(actual) - torch.cat(refs).float()).norm() / torch.cat(refs).float().norm()
            ),
        )
    dense = execute("dense")
    diff = float((torch.cat(dense) - torch.cat(refs).float()).norm() / torch.cat(refs).float().norm())
    require(diff < 0.01, "dense discrepancy")
    row.update(checks=tests, dense_triton_relative_l2=diff)
    methods = ["sdpa", "dense", *tests, "cold"]
    methods = methods[order % len(methods) :] + methods[: order % len(methods)]
    readings = {}
    for kind in methods:
        repeats = 1 if len(inputs) > 1 else 16
        r = measure(lambda kind=kind: [execute(kind) for _ in range(repeats)], len(inputs) * repeats)
        r["steps_per_graph"] = len(inputs) * repeats
        print(
            name,
            t,
            kind,
            round(r["energy_ms_per_step"], 6),
            round(r["nvml_avg_power_w"], 2),
            round(r["sample_hz"], 2),
            flush=True,
        )
        readings[kind] = r
    row["measurements"] = readings
    for mode, data in tests.items():
        for ref in ("sdpa", "dense"):
            for x, y in [("energy_ms_per_step", "speedup"), ("energy_j_per_step", "energy_ratio")]:
                data[f"{y}_vs_{ref}"] = readings[ref][x] / readings[mode][x]
            data[f"cold_ms_speedup_vs_{ref}"] = (
                readings[ref]["energy_ms_per_step"] / (readings["cold"]["energy_ms_per_step"])
            )
    return row


def main():
    TEMP.mkdir(exist_ok=True)
    metadata = dict(
        device=torch.cuda.get_device_name(),
        torch=torch.__version__,
        cuda=torch.version.cuda,
        triton=triton.__version__,
        disclaimer=DISCLAIMER,
    )
    (TEMP / "host.json").write_text(json.dumps(metadata))
    tasks = [("cluster", t) for t in (1024, 2048, 4096, 8192, 16384, 32768)]
    tasks += [(f"Qwen2.5-{size}B", t) for t in (4096, 8192, 16384) for size in ("0.5", "1.5")]
    tasks += [("gaussian", 32768), ("opposite", 32768)]
    for i, (name, t) in enumerate(tasks):
        key = f"{name}-{t}"
        if len(sys.argv) > 1 and key not in sys.argv[1:]:
            continue
        row = experiment(name, t, i)
        (TEMP / f"timing-{key}.json").write_text(json.dumps(row, allow_nan=False))
    print("peak bytes", torch.cuda.max_memory_allocated())


if __name__ == "__main__":
    run(main)
