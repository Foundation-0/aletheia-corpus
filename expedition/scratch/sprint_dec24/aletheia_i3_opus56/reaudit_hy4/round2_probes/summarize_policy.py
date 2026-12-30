#!/usr/bin/env python3
"""Compact policy probe summary."""
import json
from pathlib import Path
p = Path(__file__).resolve().parent / "round2_policy.json"
d = json.loads(p.read_text())
for k, v in d.items():
    if k == "P1_MacroGeneratedClaim_CLI":
        print("P1 generate rc=", v["generate"]["returncode"], "out=", str(v["generate"]["out"])[-400:])
        ac = v["audit_check"]["out"]
        print("P1 audit-check rc=", v["audit_check"]["returncode"], "passed=", ac.get("passed"),
              "i3=", ac.get("claims_lock", {}).get("satisfiable_hypotheses"),
              "failure_codes=", ac.get("claims_lock", {}).get("failure_codes"))
        print("P1 lock=", v["lock_satisfiable_hypotheses"], v["lock_kinds"])
    elif k == "P2_ForceDowngrade":
        print("P2 initial rc=", v["initial_lean_generate"])
        for kk in ("force_source_on_lean_lock", "force_lean_on_vacuous"):
            r = v[kk]
            print(" ", kk, "rc=", r["returncode"], "out=", str(r["out"])[-350:])
    else:
        for kk, r in v.items():
            ac = r["out"]
            print("P3", kk, "rc=", r["returncode"], "passed=", ac.get("passed"),
                  "codes=", ac.get("claims_lock", {}).get("failure_codes"))
