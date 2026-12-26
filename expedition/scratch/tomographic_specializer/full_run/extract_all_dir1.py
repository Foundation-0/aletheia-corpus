#!/usr/bin/env python3
import json
import math
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep = json.loads((OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json").read_text())
aud = json.loads((OUT / "AUDIT_RESULT.json").read_text())

# 1. Exact G3 failure & G4 laws
g3 = aud["gates"]["G3_RECEIPT_INTEGRITY"]
g4 = aud["gates"]["G4_REPLICATION_GATE"]
g5 = aud["gates"]["G5_UNFLOORED_HONESTY"]

md = []
md.append("# Full 1,244-Tensor Direction-1 Tomographic Specializer Report\n")
md.append("## 0. Audit Gate Diagnosis\n")
md.append(f"- `G3_RECEIPT_INTEGRITY`: passed={g3.get('passed')}\n```json\n{json.dumps(g3, indent=2, default=str)[:3000]}\n```\n")
md.append(f"- `G4_REPLICATION_GATE`: passed={g4.get('passed')}\n```json\n{json.dumps(g4, indent=2, default=str)[:3000]}\n```\n")
md.append(f"- `G5_UNFLOORED_HONESTY`: passed={g5.get('passed')}\n```json\n{json.dumps(g5, indent=2, default=str)[:1500]}\n```\n")

# Scan 1
s1 = rep.get("scan1_expert_census", {})
md.append("## 1. Scan 1 — 3,072 MoE Experts Census + Router Alignment\n")
md.append(f"Keys: `{sorted(s1.keys())}`\n")
for k, v in s1.items():
    if k in ("per_layer", "layers", "experts"):
        md.append(f"- `{k}`: len={len(v)}\n")
    else:
        md.append(f"- `{k}`: `{json.dumps(v, default=str)[:800]}`\n")

# Scan 2
s2 = rep.get("scan2_vocabulary_xray", {})
md.append("\n## 2. Scan 2 — 201,024-Token Vocabulary X-Ray\n")
md.append(f"Keys: `{sorted(s2.keys())}`\n")
for k, v in s2.items():
    s = json.dumps(v, default=str)
    md.append(f"- `{k}`: `{s[:1200]}`\n")

# Scan 3
s3 = rep.get("scan3_vision_audit", {})
md.append("\n## 3. Scan 3 — Vision Encoder (23L) + Multimodal Projector vs LLM Core\n")
md.append(f"Keys: `{sorted(s3.keys())}`\n")
for k, v in s3.items():
    if k in ("tensors", "per_tensor", "details"):
        md.append(f"- `{k}`: len={len(v)}\n")
    else:
        md.append(f"- `{k}`: `{json.dumps(v, default=str)[:1000]}`\n")

# Scan 4
s4 = rep.get("scan4_llm_core", {})
md.append("\n## 4. Scan 4 — 24-Layer LLM Core + 144 Loop Controllers + PC-WSC & P537\n")
md.append(f"Keys: `{sorted(s4.keys())}`\n")
for k, v in s4.items():
    if k in ("tensors", "per_tensor", "per_layer_details"):
        md.append(f"- `{k}`: len={len(v)}\n")
    else:
        md.append(f"- `{k}`: `{json.dumps(v, default=str)[:1200]}`\n")

# Scan 5
s5 = rep.get("scan5_hadamard_tail", {})
md.append("\n## 5. Scan 5 — Hadamard Gaussian Tail Audit (FWHT B=256)\n")
md.append(f"Keys: `{sorted(s5.keys())}`\n")
for k, v in s5.items():
    if k in ("per_tensor", "tensors", "samples"):
        md.append(f"- `{k}`: len={len(v)}\n")
    else:
        md.append(f"- `{k}`: `{json.dumps(v, default=str)[:1000]}`\n")

(OUT / "REPORT_DIR1_FULL1244.md").write_text("\n".join(md))

# Concise stdout <= 36 lines
print("=== G3 FAILURE DETAILS ===")
for k, v in g3.get("checks", {}).items():
    if v is False or (isinstance(v, list) and len(v) > 0) or (isinstance(v, int) and k.endswith("count") and v > 0 and "tensor" not in k and "full" not in k):
        print(f"  G3.{k}: {json.dumps(v, default=str)[:140]}")
if "violations" in g3:
    print(f"  G3.violations({len(g3['violations'])}): {json.dumps(g3['violations'][:5], default=str)[:140]}")
if "non_finite_paths" in g3:
    print(f"  G3.non_finite_paths({len(g3['non_finite_paths'])}): {g3['non_finite_paths'][:5]}")
print("=== G4 LAWS ===")
for lk, lv in g4.get("laws", {}).items():
    print(f"  LAW {lk}: status={lv.get('status')} disc={lv.get('discovery_holds')} val={lv.get('validation_holds')}")
print("=== TOP SCAN SUMMARIES ===")
for name, d in [("S1", s1), ("S2", s2), ("S3", s3), ("S4", s4), ("S5", s5)]:
    print(f"  {name} keys={sorted(d.keys())}")
