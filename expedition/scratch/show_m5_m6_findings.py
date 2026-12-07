#!/usr/bin/env python3
import json, os
from pathlib import Path

EXP = Path(os.path.expanduser("~")) / "Projects" / "expedition"
for label, p in [
    ("M5_R2", EXP / "verification/reports/M5_R2_AUDIT_SUMMARY.md"),
    ("M6_R1", EXP / "verification/reports/M6_BLIND_AUDIT_SUMMARY.md"),
]:
    txt = p.read_text(encoding="utf-8")
    body = txt.split("## Full Extracted Auditor Report", 1)[-1].strip()
    print(f"=== {label} ===")
    for ln in [l.strip() for l in body.splitlines() if l.strip()][:12]:
        print(ln[:145])

v = json.loads((EXP / "track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json").read_text())
print("=== M6_VERDICT ===")
print(f"splits={v.get('n_train')}/{v.get('n_val')}/{v.get('n_test')} winner={v.get('promoted_model') or v.get('winner')} int8_mib={v.get('int8_mib')} lat={v.get('latency_ms')} fp32_int8={v.get('int8_fp32')}")
print(f"kg={json.dumps(v.get('kg'))[:180]}")
for m, d in (v.get("models") or {}).items():
    if isinstance(d, dict):
        t = d.get("test") or d
        print(f"  {m}: {json.dumps(t)[:130]}")
