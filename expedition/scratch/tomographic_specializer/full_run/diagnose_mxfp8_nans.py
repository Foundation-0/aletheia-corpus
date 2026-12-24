#!/usr/bin/env python3
import json
import math
from collections import Counter
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep = json.loads((OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json").read_text())

# 1. Bucket all non-finite paths
buckets = Counter()
samples = {}
def walk(obj, path="root"):
    if isinstance(obj, float):
        if math.isnan(obj) or math.isinf(obj):
            parts = path.split(".")
            key = ".".join(parts[:4])
            buckets[key] += 1
            if key not in samples:
                samples[key] = (path, obj)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            walk(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            walk(v, f"{path}[{i}]")

walk(rep)
print("=== NON-FINITE BUCKETS (total=" + str(sum(buckets.values())) + ") ===")
for k, c in buckets.most_common(12):
    print(f"  {c:5d}x  {k}  (e.g. {samples[k][0]}={samples[k][1]})")

# 2. Key empirical findings across all 5 scans
print("=== SCAN 1: ROUTER ALIGNMENT (L0..23) & CONCENTRATION ===")
ra = rep["scan1_expert_census"]["router_alignment"]
nv_rhos = [ra[f"layer_{i}"]["spearman_rho"] for i in range(20) if f"layer_{i}" in ra]
nv_ps = [ra[f"layer_{i}"]["perm_p_value"] for i in range(20) if f"layer_{i}" in ra]
conc = rep["scan1_expert_census"]["concentration"]
nv_ginis = [conc[f"layer_{i}"]["gini"] for i in range(20) if f"layer_{i}" in conc]
nv_ratios = [conc[f"layer_{i}"]["top10_bot10_ratio"] for i in range(20) if f"layer_{i}" in conc]
print(f"  NVFP4 L0-19 (n={len(nv_rhos)}): router_rho mean={sum(nv_rhos)/len(nv_rhos):.4f} min={min(nv_rhos):.4f} max={max(nv_rhos):.4f} max_p={max(nv_ps):.4g}")
print(f"  NVFP4 L0-19 concentration: gini mean={sum(nv_ginis)/len(nv_ginis):.4f} (min={min(nv_ginis):.4f} max={max(nv_ginis):.4f}) top10/bot10 mean={sum(nv_ratios)/len(nv_ratios):.3f}")

print("=== SCAN 2: VOCABULARY X-RAY (201,024 tokens) ===")
s2 = rep["scan2_vocabulary_xray"]
print(f"  embed_vs_lm_head_corr: {json.dumps(s2.get('embed_vs_lm_head_correlation'), default=str)[:140]}")
for side in ["embed_tokens", "lm_head"]:
    d = s2.get(side, {})
    top5 = [(x.get("token_id"), repr(x.get("token", ""))[:18], round(x.get("rel_frob", 0), 4)) for x in d.get("top50", [])[:8]]
    bot3 = [(x.get("token_id"), repr(x.get("token", ""))[:18], round(x.get("rel_frob", 0), 4)) for x in d.get("bottom50", [])[:3]]
    print(f"  {side}: mean_rf={d.get('mean_rel_frob')} med={d.get('median_rel_frob')} top8={top5}")
    print(f"    bot3={bot3} kw={json.dumps(d.get('bucket_tests', d.get('kruskal_wallis')), default=str)[:120]}")

print("=== SCAN 3: VISION (23L) + PROJECTOR ===")
s3 = rep["scan3_vision_audit"]
print(f"  group_summary: {json.dumps(s3.get('group_summary'), default=str)[:220]}")
print(f"  projector: {json.dumps(s3.get('projector'), default=str)[:220]}")

print("=== SCAN 4: LLM CORE LAWS ===")
s4 = rep["scan4_llm_core"]
for k, v in s4.get("laws", {}).items():
    print(f"  law.{k}: {json.dumps(v, default=str)[:145]}")

print("=== SCAN 5: HADAMARD TAIL (FWHT B=256) ===")
s5 = rep["scan5_hadamard_tail"]
for k, v in s5.items():
    if isinstance(v, dict):
        sub = {sk: sv for sk, sv in v.items() if not isinstance(sv, list)}
        print(f"  S5.{k}: {json.dumps(sub, default=str)[:145]}")
