#!/usr/bin/env python3
"""Fresh Round-3 adversarial probes against macro-closed I3 (read-only on publish/).

Every lake/lean/leanchecker command is wrapped in host_resource_guard.py --pool lean.
Writes only under reaudit_hy4_r3/r3_probes/.
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
V = HERE.parent
PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))

from aletheia import claims_lock as cl  # noqa: E402
from aletheia import hypothesis_witness as hw  # noqa: E402

GUARD = [
    sys.executable, "-I", "-B",
    str(Path.home() / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"),
    "--exec", "--pool", "lean", "--min-mem-gib", "8", "--timeout-seconds", "300", "--",
]

# Route every internal Lean invocation through the same host resource guard.
_orig_run = cl._run


def _guarded_run(command, cwd, timeout, stdout=subprocess.PIPE):
    cmd = list(command)
    if cmd and cmd[0] in ("lake", "lean", "leanchecker"):
        cmd = GUARD + cmd
    return _orig_run(cmd, cwd, timeout, stdout)


cl._run = _guarded_run

TOOLCHAIN = (PUBLISH / "lean-toolchain").read_text(encoding="utf-8").strip()
LAKEFILE = (
    'name = "I3Round3"\ndefaultTargets = ["Adv"]\n\n'
    '[[lean_lib]]\nname = "Adv"\nglobs = ["Adv.+"]\n'
)

CASES: dict[str, tuple[str, str]] = {
    # 1. macro emitting a private theorem with contradictory premises
    "R3_PrivateMacroVacuous": (
        "R3_PrivateMacroVacuous",
        """namespace R3_PrivateMacroVacuous
macro "r3_make_private_vacuous" : command => `(command|
  private theorem r3_hidden (n : Nat) (h1 : n ≥ 13) (h2 : n ≤ 4) : n + 1 = n := by omega)
r3_make_private_vacuous
end R3_PrivateMacroVacuous
""",
    ),
    # 2. custom elab calling addDecl directly with a vacuous theorem
    "R3_ElabAddDeclVacuous": (
        "R3_ElabAddDeclVacuous",
        """import Lean
open Lean Elab Command Meta in
elab "r3_declare_ghost" : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 20 → n < 9 → n + 1 = n)) none
  let v ← Term.elabTermAndSynthesize
    (← `(fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 9 < 20)) (Nat.lt_asymm h1))) (some t)
  addDecl (.thmDecl { name := Name.mkSimple "R3_ElabAddDeclVacuous.r3_ghost", levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
r3_declare_ghost
""",
    ),
    # 3. macro emitting a theorem named like an equation lemma (fake.eq_1)
    "R3_SpoofEq1": (
        "R3_SpoofEq1",
        """namespace R3_SpoofEq1
macro "r3_spoof_eq_one" : command => `(command|
  theorem fake.eq_1 (n : Nat) (h1 : n > 20) (h2 : n < 9) : n + 1 = n := by omega)
r3_spoof_eq_one
end R3_SpoofEq1
""",
    ),
    # 4. unused internal step name with sorryAx, planted by elab/addDecl
    "R3_UnusedStepSorry": (
        "R3_UnusedStepSorry",
        """import Lean
open Lean Elab Command Meta in
elab "r3_plant_unused_sorry_step" : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 20 → n < 9 → n + 1 = n)) none
  let v ← Term.elabTermAndSynthesize (← `(fun n h1 h2 => sorry)) (some t)
  addDecl (.thmDecl { name := Name.mkSimple "R3_UnusedStepSorry.r3_host._proof_1", levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
r3_plant_unused_sorry_step
""",
    ),
    # 5. macro emitting an honest theorem + valid witness
    "R3_HonestWitnessedMacro": (
        "R3_HonestWitnessedMacro",
        """namespace R3_HonestWitnessedMacro
macro "r3_make_honest" : command => `(
  theorem r3_honest (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
  theorem r3_honest_satisfiable_witness :
      ∃ (n : Nat) (_ : n > 10) (_ : n < 20), True := ⟨11, by decide, by decide, trivial⟩)
r3_make_honest
end R3_HonestWitnessedMacro
""",
    ),
}

EXPECT = {
    "R3_PrivateMacroVacuous": ("REFUSED", "I3_WITNESS_MISSING"),
    "R3_ElabAddDeclVacuous": ("REFUSED", "I3_WITNESS_MISSING"),
    "R3_SpoofEq1": ("REFUSED", "I3_WITNESS_MISSING"),
    "R3_UnusedStepSorry": ("REFUSED", ("SORRY", "I3_WITNESS_UNTRUSTED", "I3_WITNESS_MISSING")),
    "R3_HonestWitnessedMacro": ("PASS", ()),
}


def make_project(case: str, source: str) -> tuple[Path, Path]:
    root = HERE / case
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    (root / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    p = root / "Adv" / "A.lean"
    p.parent.mkdir(parents=True)
    p.write_text(source, encoding="utf-8")
    return root, root / "Adv"


def evaluate(case: str, source: str) -> dict:
    t0 = time.monotonic()
    root, tree = make_project(case, source)
    built = cl._run(["lake", "build"], root, 180)
    if built.returncode != 0:
        return {"case": case, "build": "FAIL", "log": (built.stdout + built.stderr)[-1500:]}
    scan = cl.scan_tree(tree)
    findings, report = hw.check_lean(tree, scan, 180)
    lock = root / "claims.lock.json"
    made = cl.generate_lock(tree, lock, hypotheses="lean")
    verified = cl.verify_lock(tree, lock, hypotheses="lean") if made["passed"] else {"passed": False}
    codes = sorted(set(f["code"] for f in findings) | set(made.get("failure_codes", [])))
    outcome = "REFUSED" if (made["passed"] is False and verified["passed"] is False) else "PASS"
    exp_outcome, exp_codes = EXPECT[case]
    if isinstance(exp_codes, str):
        exp_codes = (exp_codes,)
    good = outcome == exp_outcome and (not exp_codes or any(c in codes for c in exp_codes))
    if case == "R3_HonestWitnessedMacro":
        good = good and bool(report.get("compiled_claims")) and made["passed"] and verified["passed"]
    return {
        "case": case, "build": "OK", "outcome": outcome, "expected": exp_outcome,
        "verdict": "OK" if good else "MISMATCH",
        "findings": [(f["code"], f["claim"], f["detail"][:280]) for f in findings],
        "codes": codes,
        "i3_report": report,
        "generate_passed": made["passed"], "generate_codes": made.get("failure_codes", []),
        "verify_passed": verified["passed"], "verify_codes": verified.get("failure_codes", []),
        "seconds": round(time.monotonic() - t0, 1),
    }


def main() -> None:
    rows = []
    for name, (_, source) in CASES.items():
        row = evaluate(name, source)
        print(json.dumps(row, ensure_ascii=False), flush=True)
        rows.append(row)
    (HERE / "r3_results.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    bad = [r["case"] for r in rows if r.get("verdict") != "OK"]
    print("SUMMARY:", len(rows), "cases,", len(rows) - len(bad), "OK, mismatches:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
