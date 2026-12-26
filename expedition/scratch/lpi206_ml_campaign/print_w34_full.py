#!/usr/bin/env python3
"""Print full per-seed metrics from W34_MULTISEED_2000_PARSED.json (<=30L)."""
import json
from pathlib import Path

d = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/W34_MULTISEED_2000_PARSED.json").read_text())
seeds = d["seeds"]
ps = d["per_seed"]
for arm in d["arms"]:
    print(f"=== {arm} ===")
    for s in seeds:
        m = ps[arm][str(s)]
        keys = ["suffix_bpb", "R_ret_raw", "R_ret_excess", "R_ret_excess_same_gradient", "R_ret_null_same_gradient", "_wall_s", "_sites", "_params"]
        parts = [f"{k}={m[k]}" for k in keys if k in m]
        orth = [f"{k}={m[k]}" for k in sorted(m) if "orth" in k.lower() or "wt_b" in k.lower() or "frob" in k.lower()]
        print(f"  seed={s}: " + " ".join(parts + orth))
print("=== PAIRED ===")
for k, v in d["paired"].items():
    print(f"  {k}: mean={v['mean']:+.6f} std={v['std']:.6f} diffs={v['diffs']} all_neg={v['all_neg']}")
