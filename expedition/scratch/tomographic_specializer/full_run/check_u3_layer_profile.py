#!/usr/bin/env python3
import json
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep = json.loads((OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json").read_text())
conc = rep["scan1_expert_census"]["concentration"]
ra = rep["scan1_expert_census"]["router_alignment"]
print("L  FMT   GINI     TOP10/BOT10  RHO_DISC  RHO_VAL")
for i in range(24):
    fmt = "NVFP4" if i < 20 else "MXFP8"
    c = conc[f"layer_{i}"]
    r = ra[f"layer_{i}"]
    print(f"{i:2d} {fmt} {c['gini']:.5f}  {c['top10_bot10_ratio']:.4f}       {r['spearman_rho_discovery']:+.4f}   {r['spearman_rho_validation']:+.4f}")
