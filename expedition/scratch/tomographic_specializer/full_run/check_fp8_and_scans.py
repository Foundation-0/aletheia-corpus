#!/usr/bin/env python3
import json
import struct
import numpy as np
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep = json.loads((OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json").read_text())

print("=== 1. SCAN 1 ROUTER ALIGNMENT & CONCENTRATION ===")
ra = rep["scan1_expert_census"]["router_alignment"]
sample_k = sorted(ra.keys())[0]
print(f"  ra_keys({sample_k}): {ra[sample_k]}")
nv_rhos = [ra[f"layer_{i}"]["rho"] for i in range(20) if f"layer_{i}" in ra and "rho" in ra[f"layer_{i}"]]
nv_ps = [ra[f"layer_{i}"]["p_value"] for i in range(20) if f"layer_{i}" in ra and "p_value" in ra[f"layer_{i}"]]
if nv_rhos:
    print(f"  NVFP4 L0-19 (n={len(nv_rhos)}): rho mean={np.mean(nv_rhos):.4f} min={np.min(nv_rhos):.4f} max={np.max(nv_rhos):.4f} max_p={np.max(nv_ps):.4g}")
conc = rep["scan1_expert_census"]["concentration"]
nv_g = [conc[f"layer_{i}"]["gini"] for i in range(20) if f"layer_{i}" in conc]
nv_r = [conc[f"layer_{i}"]["top10_bot10_ratio"] for i in range(20) if f"layer_{i}" in conc]
print(f"  NVFP4 L0-19 conc: gini mean={np.mean(nv_g):.4f} [{np.min(nv_g):.4f},{np.max(nv_g):.4f}] top10/bot10={np.mean(nv_r):.3f}")

print("=== 2. SCAN 2 VOCABULARY X-RAY ===")
s2 = rep["scan2_vocabulary_xray"]
print(f"  corr: {json.dumps(s2.get('embed_vs_lm_head_correlation'), default=str)[:140]}")
for side in ["embed_tokens", "lm_head"]:
    d = s2[side]
    print(f"  {side} keys={sorted(d.keys())}")
    top_list = d.get("top50", d.get("top_50", []))[:6]
    print(f"    top6={[(x.get('token_id'), x.get('token_str', x.get('token',''))[:16], round(x.get('rel_frob',0),4)) for x in top_list]}")
    for bk in ["buckets", "class_summary", "bucket_stats", "kruskal_wallis", "stats"]:
        if bk in d:
            print(f"    {bk}: {json.dumps(d[bk], default=str)[:140]}")

print("=== 3. SCAN 3 VISION + PROJECTOR ===")
s3 = rep["scan3_vision_audit"]
print(f"  group_summary: {json.dumps(s3.get('group_summary'), default=str)[:150]}")
print(f"  projector: {json.dumps(s3.get('projector'), default=str)[:150]}")

print("=== 4. SCAN 4 LLM CORE LAWS ===")
for lk, lv in rep["scan4_llm_core"].get("laws", {}).items():
    print(f"  {lk}: {json.dumps(lv, default=str)[:145]}")

print("=== 5. SCAN 5 HADAMARD TAIL ===")
s5 = rep["scan5_hadamard_tail"]
for k, v in s5.items():
    print(f"  S5.{k}: {json.dumps(v, default=str)[:145]}")

print("=== 6. RAW FP8 BYTE CHECK (L0 scale & L20 MXFP8 weight) ===")
BASE_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors"
POST_ST = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors"
with open(BASE_ST, "rb") as fb, open(POST_ST, "rb") as fp:
    hlen = struct.unpack("<Q", fb.read(8))[0]
    hdr = json.loads(fb.read(hlen))
    data_off = 8 + hlen
    for tname in [k for k in hdr if ("layers.0." in k and "scale" in k and hdr[k]["dtype"] == "F8_E4M3") or ("layers.20." in k and hdr[k]["dtype"] in ("F8_E4M3", "U8") and "experts" in k)][:4]:
        s0, s1 = hdr[tname]["data_offsets"]
        nread = min(s1 - s0, 2_000_000)
        fb.seek(data_off + s0); bb = np.frombuffer(fb.read(nread), dtype=np.uint8)
        fp.seek(data_off + s0); bp = np.frombuffer(fp.read(nread), dtype=np.uint8)
        print(f"  {tname} ({hdr[tname]['dtype']} {hdr[tname]['shape']}): base 0x7f={int((bb==0x7f).sum())} 0xff={int((bb==0xff).sum())} | post 0x7f={int((bp==0x7f).sum())} 0xff={int((bp==0xff).sum())}")
