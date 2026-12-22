#!/usr/bin/env python3
"""W34: Tidepool v2.6d Multi-Seed Matched-Step Certification (3 seeds x 3 arms x 2,000 steps).

Separates per-step representation gain (v26d_orth vs v26d_rand_null vs v25_clean) from
wall-clock step-rate differences observed in W32. Runs sequentially pinned to cores 4-7
under host_resource_guard.py with CUDA_VISIBLE_DEVICES="" and zero weights in repos.
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path

BIN = Path("/tmp/tidepool_v26d_stage/tidepool_v26d")
DATA_MANIFEST = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json")
OUT_ROOT = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_multiseed_2000")
SUMMARY_MD = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/W34_MULTISEED_2000_SUMMARY.md")
SUMMARY_JSON = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/W34_MULTISEED_2000_SUMMARY.json")

SEEDS = [23901, 23902, 23903]
MAX_STEPS = 2000
R_B = 16
THREADS = 4


def _mean_std(vals: list[float]) -> tuple[float, float]:
    n = len(vals)
    if n == 0:
        return (float("nan"), float("nan"))
    mu = sum(vals) / n
    if n == 1:
        return (mu, 0.0)
    var = sum((x - mu) ** 2 for x in vals) / (n - 1)
    return (mu, math.sqrt(var))


def extract_arm_metrics(rec: dict) -> dict[str, dict]:
    arms: dict[str, dict] = {}
    # Support dict or list representation under arms / results
    raw_arms = rec.get("arms") or rec.get("v26d_clean", {}).get("arms") or rec.get("results") or []
    if isinstance(raw_arms, dict):
        items = list(raw_arms.items())
    elif isinstance(raw_arms, list):
        items = [(a.get("arm") or a.get("name") or f"arm_{i}", a) for i, a in enumerate(raw_arms) if isinstance(a, dict)]
    else:
        items = []
    for name, a in items:
        arms[str(name)] = a
    return arms


def main() -> int:
    if not BIN.exists():
        print(f"ERROR: missing binary {BIN}", file=sys.stderr)
        return 2
    OUT_ROOT.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["OMP_NUM_THREADS"] = str(THREADS)

    per_seed = []
    t_all = time.monotonic()
    for seed in SEEDS:
        sdir = OUT_ROOT / f"seed_{seed}"
        sdir.mkdir(parents=True, exist_ok=True)
        rec_path = sdir / "receipt.json"
        cmd = [
            "taskset", "-c", "4-7",
            str(BIN),
            "--v26d-clean",
            "--arm", "all",
            "--threads", str(THREADS),
            "--seed", str(seed),
            "--data", str(DATA_MANIFEST),
            "--r-b", str(R_B),
            "--max-steps", str(MAX_STEPS),
            "--out", str(sdir),
            "--receipt", str(rec_path),
        ]
        t0 = time.monotonic()
        p = subprocess.run(cmd, env=env, capture_output=True, text=True)
        dt = round(time.monotonic() - t0, 2)
        (sdir / "stdout.log").write_text(p.stdout or "", encoding="utf-8")
        (sdir / "stderr.log").write_text(p.stderr or "", encoding="utf-8")
        if p.returncode != 0 or not rec_path.exists():
            print(f"SEED {seed} FAILED rc={p.returncode} dt={dt}s tail={(p.stderr or p.stdout)[-300:]}", file=sys.stderr)
            return p.returncode or 1
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        arms = extract_arm_metrics(rec)
        per_seed.append({
            "seed": seed,
            "elapsed_s": dt,
            "status": rec.get("status"),
            "errors": rec.get("errors", []),
            "arms": arms,
            "raw_keys": sorted(rec.keys()),
            "receipt": str(rec_path),
        })
        print(f"[W34] seed={seed} DONE in {dt}s status={rec.get('status')} arms={sorted(arms.keys())}", flush=True)

    # Aggregate across seeds
    arm_names = sorted({k for row in per_seed for k in row["arms"].keys()})
    agg = {}
    for an in arm_names:
        bpbs, rets, steps_l, walls, orths = [], [], [], [], []
        for row in per_seed:
            a = row["arms"].get(an, {})
            for k_bpb in ("suffix_bpb", "val_suffix_bpb", "bpb"):
                if k_bpb in a and isinstance(a[k_bpb], (int, float)):
                    bpbs.append(float(a[k_bpb]))
                    break
            for k_ret in ("R_ret_raw", "r_ret_raw", "r_ret"):
                if k_ret in a and isinstance(a[k_ret], (int, float)):
                    rets.append(float(a[k_ret]))
                    break
            if "steps" in a and isinstance(a["steps"], (int, float)):
                steps_l.append(float(a["steps"]))
            if "wall_ns" in a and isinstance(a["wall_ns"], (int, float)):
                walls.append(float(a["wall_ns"]) / 1e9)
            for k_o in ("max_wt_b_frob", "max_orth_err", "wt_b_frob"):
                if k_o in a and isinstance(a[k_o], (int, float)):
                    orths.append(float(a[k_o]))
                    break
        agg[an] = {
            "n": len(bpbs),
            "suffix_bpb_mean": _mean_std(bpbs)[0],
            "suffix_bpb_std": _mean_std(bpbs)[1],
            "suffix_bpb_vals": bpbs,
            "r_ret_mean": _mean_std(rets)[0] if rets else None,
            "steps_vals": steps_l,
            "wall_s_mean": _mean_std(walls)[0] if walls else None,
            "max_orth_err": max(orths) if orths else None,
        }

    # Paired deltas per seed
    paired = {}
    for a1, a2 in (("v26d_orth", "v25_clean"), ("v26d_rand_null", "v25_clean"), ("v26d_orth", "v26d_rand_null")):
        if a1 in agg and a2 in agg and len(agg[a1]["suffix_bpb_vals"]) == len(agg[a2]["suffix_bpb_vals"]) == len(SEEDS):
            diffs = [x - y for x, y in zip(agg[a1]["suffix_bpb_vals"], agg[a2]["suffix_bpb_vals"])]
            mu, sd = _mean_std(diffs)
            paired[f"{a1} - {a2}"] = {
                "diffs": [round(x, 6) for x in diffs],
                "mean": round(mu, 6),
                "std": round(sd, 6),
                "wins_all_seeds": all(x < 0 for x in diffs),
            }

    payload = {
        "ts_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_elapsed_s": round(time.monotonic() - t_all, 2),
        "seeds": SEEDS,
        "max_steps": MAX_STEPS,
        "r_b": R_B,
        "threads": THREADS,
        "aggregate": agg,
        "paired_bpb_deltas": paired,
        "per_seed": per_seed,
    }
    SUMMARY_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    lines = [
        "# W34: Tidepool v2.6d Multi-Seed Matched-Step Certification (3 Seeds x 2,000 Steps)",
        f"- Generated: `{payload['ts_utc']}` | Total wall: `{payload['total_elapsed_s']}s` | Seeds: `{SEEDS}` | `max_steps={MAX_STEPS}`, `r_B={R_B}`, `threads={THREADS}`",
        "",
        "| Arm | Seeds | suffix_bpb (mean +/- std) | Per-Seed suffix_bpb | R_ret_raw mean | Wall(s) mean | Max ||W^T B||_F |",
        "|---|---:|---|---|---:|---:|---:|",
    ]
    for an in arm_names:
        g = agg[an]
        vals_s = ", ".join(f"{v:.5f}" for v in g["suffix_bpb_vals"])
        ret_s = f"{g['r_ret_mean']:.5f}" if g["r_ret_mean"] is not None else "-"
        wall_s = f"{g['wall_s_mean']:.2f}" if g["wall_s_mean"] is not None else "-"
        orth_s = f"{g['max_orth_err']:.2e}" if g["max_orth_err"] is not None else "-"
        lines.append(
            f"| {an} | {g['n']} | {g['suffix_bpb_mean']:.5f} +/- {g['suffix_bpb_std']:.5f} | `{vals_s}` | {ret_s} | {wall_s} | {orth_s} |"
        )
    if paired:
        lines.append("")
        lines.append("## Paired Per-Seed suffix_bpb Deltas (negative = first arm better)")
        for k, v in paired.items():
            lines.append(f"- `{k}`: mean=`{v['mean']:+.6f}` std=`{v['std']:.6f}` per-seed=`{v['diffs']}` all_seeds_win=`{v['wins_all_seeds']}`")
    SUMMARY_MD.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"WROTE {SUMMARY_MD} ({len(lines)} lines) and {SUMMARY_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
