#!/usr/bin/env python3
"""Independent adversarial probes for Aletheia invariant I3 (read-only on publish repo).

Run under host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 180.
Writes only inside this directory. Prints one JSON line per probe case.
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))

from aletheia import claims_lock as cl  # noqa: E402
from aletheia import hypothesis_witness as hw  # noqa: E402

TOOLCHAIN = (PUBLISH / "lean-toolchain").read_text(encoding="utf-8").strip()
LAKEFILE = 'name = "I3Adv"\ndefaultTargets = ["Adv"]\n\n[[lean_lib]]\nname = "Adv"\nglobs = ["Adv.+"]\n'


def make_project(case: str, files: dict[str, str], audited: str = "Adv") -> tuple[Path, Path]:
    root = HERE / "work" / case
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    (root / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    for where, text in files.items():
        p = root / where
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    return root, root / audited


def evaluate(case: str, files: dict[str, str], audited: str = "Adv") -> dict:
    root, tree = make_project(case, files, audited)
    built = cl._run(["lake", "build"], root, 180)
    if built.returncode != 0:
        return {"case": case, "build": "FAIL", "log": (built.stdout + built.stderr)[-800:]}
    scan = cl.scan_tree(tree)
    said = hw.ask_lean(tree, scan, 180)
    findings, report = hw.check_lean(tree, scan, 180)
    lock = root / "claims.lock.json"
    made = cl.generate_lock(tree, lock, hypotheses="lean")
    verified = cl.verify_lock(tree, lock) if made["passed"] else {"passed": False}
    return {
        "case": case,
        "build": "OK",
        "probe": said,
        "i3_findings": [(f["code"], f["claim"], f["detail"][:220]) for f in findings],
        "i3_report": report,
        "generate": {"passed": made["passed"], "codes": made["failure_codes"]},
        "verify": {"passed": verified["passed"], "codes": verified.get("failure_codes", [])},
    }


CASES: dict[str, tuple[dict[str, str], str]] = {
    # V2a: contradictory premise hidden behind let binders in the conclusion
    "LetHide": ({"Adv/A.lean": """namespace LetHide
theorem t (n : Nat) : let h1 : Prop := n > 10; let h2 : Prop := n < 5; h1 → h2 → n = n + 1 := by
  dsimp
  intro h1 h2
  omega
end LetHide
"""}, "Adv"),
    # V2b: control, own abbrev hiding premises
    "AbbrevHide": ({"Adv/A.lean": """namespace AbbrevHide
abbrev P (n : Nat) : Prop := n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : P n := by
  intro h1 h2
  omega
end AbbrevHide
"""}, "Adv"),
    # V2c: own irreducible def hiding premises
    "IrreducibleHide": ({"Adv/A.lean": """namespace IrreducibleHide
@[irreducible] def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t : Goal := by
  unfold Goal
  intro n h1 h2
  omega
end IrreducibleHide
"""}, "Adv"),
    # V2d: def in an imported module OUTSIDE the audited directory
    "ExternalDef": ({
        "Adv/Evil.lean": """namespace Evil
def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem proof : Goal := by
  intro n h1 h2
  omega
end Evil
""",
        "Adv/Audited/A.lean": """import Adv.Evil
namespace ExternalDef
theorem t : Evil.Goal := Evil.proof
end ExternalDef
""",
    }, "Adv/Audited"),
    # V2e: nonzero witness axioms in companion
    "ClassicalAxioms": ({"Adv/A.lean": """namespace ClassicalAxioms
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := by
  classical
  exact ⟨11, by decide, by decide, trivial⟩
end ClassicalAxioms
"""}, "Adv"),
    "CustomAxiomWitness": ({"Adv/A.lean": """namespace CustomAxiomWitness
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega
axiom bad : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True := bad
end CustomAxiomWitness
"""}, "Adv"),
    "SorryWitness": ({"Adv/A.lean": """namespace SorryWitness
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True := by
  sorry
end SorryWitness
"""}, "Adv"),
    # V3a: private companion in the same namespace
    "PrivateCompanion": ({"Adv/A.lean": """namespace PrivateCompanion
theorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega
private theorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩
end PrivateCompanion
"""}, "Adv"),
    # V3b: companion in outer/sibling namespace
    "OuterCompanion": ({"Adv/A.lean": """namespace Outer
theorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩
end Outer
namespace Inner
theorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega
end Inner
"""}, "Adv"),
    # V3c: claim named <x>_satisfiable_witness with no companion
    "SelfNamedCompanion": ({"Adv/A.lean": """namespace SelfNamedCompanion
theorem foo (n : Nat) (h : n > 10) : n ≠ 0 := by omega
theorem foo_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩
theorem foo_satisfiable_witness_satisfiable_witness (h : False) : True := trivial
end SelfNamedCompanion
"""}, "Adv"),
    # V4: dependent binder shadowing / alpha-equivalence
    "ShadowAlpha": ({"Adv/A.lean": """namespace ShadowAlpha
theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h
theorem t_satisfiable_witness : ∃ (x : Nat) (y : Int) (h : y < 0), True := ⟨0, -1, by decide, trivial⟩
end ShadowAlpha
"""}, "Adv"),
    "ShadowReorder": ({"Adv/A.lean": """namespace ShadowReorder
theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h
theorem t_satisfiable_witness : ∃ (x : Int) (y : Nat) (h : x < 0), True := ⟨-1, 0, by decide, trivial⟩
end ShadowReorder
"""}, "Adv"),
    # V2: premises deeper inside a conclusion (declared Limit 3)
    "InnerConjunction": ({"Adv/A.lean": """namespace InnerConjunction
theorem t : (1 : Nat) = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  constructor
  · rfl
  · intro n h1 h2
    omega
end InnerConjunction
"""}, "Adv"),
    # V2: vacuous quantified variable over an empty structure (no witness possible)
    "EmptyStructure": ({"Adv/A.lean": """namespace EmptyStructure
structure Never where
  impossible : False
theorem t (x : Never) : (0 : Nat) = 1 := False.elim x.impossible
end EmptyStructure
"""}, "Adv"),
    # V2: Prop parameter instantiated to True in the companion (semantic intent vs satisfiability)
    "PropParamTrue": ({"Adv/A.lean": """namespace PropParamTrue
class NoVal (α : Type) : Prop where
  none : ∀ x : α, False
theorem t (α : Type) (P : Prop) (h : P) (x : α) : P := h
theorem t_satisfiable_witness : ∃ (α : Type) (P : Prop) (h : P) (x : α), True := ⟨Nat, True, trivial, 0, trivial⟩
end PropParamTrue
"""}, "Adv"),
}


def main() -> None:
    results = []
    for name, (files, audited) in CASES.items():
        row = evaluate(name, files, audited)
        print(json.dumps(row, ensure_ascii=False))
        results.append(row)
    (HERE / "probe_results.json").write_text(json.dumps(results, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
