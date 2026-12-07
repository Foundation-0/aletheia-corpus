#!/usr/bin/env python3
import json, os
from pathlib import Path

EXP = Path(os.path.expanduser("~")) / "Projects" / "expedition"
v = json.loads((EXP / "track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json").read_text())
print(f"M6_V2 winner={v.get('winner') or v.get('promoted_model')} splits={v.get('n_train')}/{v.get('n_val')}/{v.get('n_test')}")
print(f"int8_mib={v.get('int8_mib')} lat={v.get('latency_ms')} fp32_int8={v.get('int8_fp32')}")
print(f"kg={json.dumps(v.get('kg'))[:220]}")
for m, d in (v.get("models") or {}).items():
    if isinstance(d, dict):
        t = d.get("test") or d
        lane = (t.get("task_lane") or {}).get("macro_f1") if isinstance(t.get("task_lane"), dict) else t.get("task_lane_macro_f1")
        h4 = (t.get("h4_ml_restricted") or {}).get("f1") if isinstance(t.get("h4_ml_restricted"), dict) else t.get("h4_f1")
        dh4 = (t.get("disguised_h4") or {}).get("recall") if isinstance(t.get("disguised_h4"), dict) else t.get("disguised_h4_recall")
        bud = (t.get("needs_batch_or_long_budget") or {}).get("f1") if isinstance(t.get("needs_batch_or_long_budget"), dict) else t.get("budget_f1")
        print(f"  {m}: lane={lane} h4={h4} disguised_h4={dh4} budget={bud}")
for name, d in [
    ("arm_a", EXP / "track-s256-resistance-solg-lean/arm_a_lean"),
    ("arm_bd", EXP / "track-s256-resistance-solg-lean/arm_bd_solg_physarum"),
    ("s255", EXP / "track-s255-silicon-impedance"),
]:
    fs = sorted(f"{p.name}({p.stat().st_size}B)" for p in d.iterdir() if not p.name.startswith(".")) if d.exists() else []
    print(f"{name}: {', '.join(fs)[:180]}")
