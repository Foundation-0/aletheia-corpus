#!/usr/bin/env python3
"""Parse all completed W34 Tidepool v2.6d multi-seed matched-step receipts."""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_multiseed_2000")
OUT_MD = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/W34_MULTISEED_2000_PARSED.md")
OUT_JSON = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/W34_MULTISEED_2000_PARSED.json")
SEEDS = [23901, 23902, 23903]


def mean_std(xs: list[float]) -> tuple[float, float]:
    n = len(xs)
    if n == 0:
        return (float("nan"), float("nan"))
    mu = sum(xs) / n
    if n == 1:
        return (mu, 0.0)
    return (mu, math.sqrt(sum((x - mu) ** 2 for x in xs) / (n - 1)))


def main() -> int:
    rows: dict[str, dict[int, dict]] = {}
    metric_keys: set[str] = set()
    seeds_found = []
    for s in SEEDS:
        rp = ROOT / f"seed_{s}" / "receipt.json"
        if not rp.exists():
            continue
        seeds_found.append(s)
        d = json.loads(rp.read_text(encoding="utf-8"))
        for r in d.get("runs", []):
            arm = str(r["arm"])
            m = dict(r.get("metrics", {}))
            m["_params"] = r.get("params")
            m["_sites"] = r.get("sites")
            m["_wall_s"] = float(r.get("ns", 0)) / 1e9
            rows.setdefault(arm, {})[s] = m
            metric_keys.update(m.keys())

    arms = sorted(rows.keys())
    agg: dict[str, dict] = {}
    for arm in arms:
        per = rows[arm]
        agg[arm] = {}
        for k in sorted(metric_keys):
            vals = [float(per[s][k]) for s in seeds_found if s in per and isinstance(per[s].get(k), (int, float))]
            if vals:
                mu, sd = mean_std(vals)
                agg[arm][k] = {"mean": mu, "std": sd, "vals": vals}

    # Find bpb-like metric keys
    bpb_keys = sorted(k for k in metric_keys if "bpb" in k.lower())
    paired = {}
    for bk in bpb_keys:
        for a1, a2 in (("v26d_orth", "v25_clean"), ("v26d_rand_null", "v25_clean"), ("v26d_orth", "v26d_rand_null")):
            if a1 in rows and a2 in rows:
                diffs = [
                    float(rows[a1][s][bk]) - float(rows[a2][s][bk])
                    for s in seeds_found
                    if s in rows[a1] and s in rows[a2] and bk in rows[a1][s] and bk in rows[a2][s]
                ]
                if diffs:
                    mu, sd = mean_std(diffs)
                    paired[f"{bk}: {a1} - {a2}"] = {
                        "mean": round(mu, 6),
                        "std": round(sd, 6),
                        "diffs": [round(x, 6) for x in diffs],
                        "all_neg": all(x < 0 for x in diffs),
                    }

    payload = {
        "ts_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "seeds": seeds_found,
        "arms": arms,
        "bpb_keys": bpb_keys,
        "aggregate": agg,
        "paired": paired,
        "per_seed": rows,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    lines = [
        f"# W34 Tidepool v2.6d Multi-Seed Matched-Step (`max_steps=2000`, `r_B=16`, seeds={seeds_found})",
        f"- Generated: `{payload['ts_utc']}` | Metric keys: `{sorted(k for k in metric_keys if not k.startswith('_'))}`",
        "",
        "| Arm | Params | Wall(s) mean | suffix_bpb (mean +/- std) | Per-Seed suffix_bpb | R_ret_raw mean | max_wt_b_frob |",
        "|---|---:|---:|---|---|---:|---:|",
    ]
    for arm in arms:
        g = agg[arm]
        par = int(g["_params"]["mean"]) if "_params" in g else 0
        ws = f"{g['_wall_s']['mean']:.2f}" if "_wall_s" in g else "-"
        sb_key = "suffix_bpb" if "suffix_bpb" in g else (bpb_keys[0] if bpb_keys else "")
        if sb_key and sb_key in g:
            sb = f"{g[sb_key]['mean']:.5f} +/- {g[sb_key]['std']:.5f}"
            sbv = ", ".join(f"{x:.5f}" for x in g[sb_key]["vals"])
        else:
            sb, sbv = "-", "-"
        rr_key = next((k for k in ("R_ret_raw", "r_ret_raw", "R_ret") if k in g), "")
        rr = f"{g[rr_key]['mean']:.5f}" if rr_key else "-"
        ok_key = next((k for k in g if "wt_b" in k.lower() or "orth" in k.lower()), "")
        ok = f"{max(g[ok_key]['vals']):.2e}" if ok_key else "-"
        lines.append(f"| {arm} | {par} | {ws} | {sb} | `{sbv}` | {rr} | {ok} |")

    if paired:
        lines.append("")
        lines.append("## Paired Per-Seed BPB Deltas (negative = first arm better)")
        for k, v in paired.items():
            lines.append(f"- `{k}`: mean=`{v['mean']:+.6f}` std=`{v['std']:.6f}` diffs=`{v['diffs']}` all_seeds_win=`{v['all_neg']}`")

    OUT_MD.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"WROTE {OUT_MD} ({len(lines)} lines) seeds={seeds_found}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
