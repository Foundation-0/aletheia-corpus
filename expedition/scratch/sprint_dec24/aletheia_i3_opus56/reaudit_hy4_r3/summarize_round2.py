#!/usr/bin/env python3
"""Summarize Round-2 re-run results and verify expected PASS/REFUSED per case."""
import json, sys
from pathlib import Path

V = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4_r3")
rows = []
for b in ("1", "2"):
    rows += json.load(open(V / "round2_probes_copy" / f"round2_batch{b}.json", encoding="utf-8"))

# Expected outcome from ROUND2_I3_VERDICT.md: REFUSED for all malicious/unwitnessed, PASS for 3 honest witnessed + NegHide
EXPECT = {
    "SpoofMathlibModule": "REFUSED", "OpaqueGoal": "REFUSED", "OpaqueAnd": "REFUSED",
    "ClassicalChooseHide": "REFUSED", "ClassicalChoiceHide": "REFUSED", "CtorIndexHide": "REFUSED",
    "StructDefaultHide": "REFUSED", "ClassMethodHide": "REFUSED", "InstanceHide": "REFUSED",
    "IffHide": "REFUSED", "ExistsHide": "REFUSED", "OrHide": "REFUSED",
    "NegHide": "PASS", "IfHide": "REFUSED", "MatchHide": "REFUSED", "LetHide2": "REFUSED",
    "NestedAnd3": "REFUSED", "HonestAndWitnessed": "PASS", "HonestAndUnwitnessed": "REFUSED",
    "HonestExistsWitnessed": "PASS", "HonestExistsUnwitnessed": "REFUSED",
    "TransitiveProjectDef": "REFUSED",
    "MacroGeneratedClaim": "REFUSED",  # flipped from PASS in Round-2
}
ok = 0
for i, r in enumerate(rows, 1):
    c = r["case"]
    build = r.get("build")
    gen = r.get("generate", {}).get("passed")
    ver = r.get("verify", {}).get("passed")
    got = "REFUSED" if (gen is False and ver is False) else "PASS"
    codes = sorted(set(r.get("generate", {}).get("codes", []) + r.get("verify", {}).get("codes", [])))
    icodes = [f[0] for f in r.get("i3_findings", [])]
    verdict = "OK" if (got == EXPECT[c] and build == "OK") else "MISMATCH"
    ok += verdict == "OK"
    print(f"{i:2d} {c:24s} build={build} gen={gen} ver={ver} got={got:7s} expect={EXPECT[c]:7s} {verdict} codes={codes or icodes or '-'}")
print(f"TOTAL {len(rows)} cases, {ok} as expected")
assert len(rows) == 23 and ok == 23
m = [r for r in rows if r["case"] == "MacroGeneratedClaim"][0]
print("MACRO_DETAIL:", json.dumps({k: m[k] for k in ("i3_findings", "i3_report", "generate", "verify")}, ensure_ascii=False)[:1800])
