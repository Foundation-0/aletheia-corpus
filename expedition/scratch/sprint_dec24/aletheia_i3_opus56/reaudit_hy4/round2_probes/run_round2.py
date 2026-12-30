#!/usr/bin/env python3
"""Round-2 fresh adversarial probes against hardened I3 (read-only on publish repo).

Writes only under this directory. Usage: python3 -I -B run_round2.py 1|2
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import time

HERE = Path(__file__).resolve().parent
PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))

from aletheia import claims_lock as cl  # noqa: E402
from aletheia import hypothesis_witness as hw  # noqa: E402

TOOLCHAIN = (PUBLISH / "lean-toolchain").read_text(encoding="utf-8").strip()
LAKEFILE = (
    'name = "I3Round2"\ndefaultTargets = ["Adv"]\n\n'
    '[[lean_lib]]\nname = "Adv"\nglobs = ["Adv.+"]\n\n'
    '[[lean_lib]]\nname = "Mathlib"\nglobs = ["Mathlib.+"]\n'
)

BAD = "∀ n : Nat, n > 10 → n < 5 → n = n + 1"
BAD_TACTICS = "intro n h1 h2; omega"
BAD_PROOF = "by " + BAD_TACTICS

CASES: dict[str, tuple[dict[str, str], str, dict[str, str]]] = {
    # --- R2-1: spoofed local module named Mathlib/Fake.lean ---
    "SpoofMathlibModule": ({
        "Mathlib/Fake.lean": "namespace Mathlib.Fake\ndef Goal : Prop := " + BAD + "\ntheorem proof : Goal := " + BAD_PROOF + "\nend Mathlib.Fake\n",
        "Adv/Audited/A.lean": "import Mathlib.Fake\nnamespace SpoofMathlibModule\ntheorem t : Mathlib.Fake.Goal := Mathlib.Fake.proof\nend SpoofMathlibModule\n",
    }, "Adv/Audited", {}),

    # --- R2-2: opaque definitions (Lean cannot unfold `opaque`, so the hidden Goal is
    #     placed in a provable disjunction; I3's `.opaqueInfo` branch must open its value) ---
    "OpaqueGoal": ({
        "Adv/A.lean": "namespace OpaqueGoal\nopaque Goal : Prop := " + BAD + "\ntheorem t : Goal ∨ True := by\n  right\n  trivial\nend OpaqueGoal\n",
    }, "Adv", {}),
    "OpaqueAnd": ({
        "Adv/A.lean": "namespace OpaqueAnd\nopaque Goal : Prop := (1 : Nat) = 1 ∧ " + BAD + "\ntheorem t : Goal ∨ True := by\n  right\n  trivial\nend OpaqueAnd\n",
    }, "Adv", {}),

    # --- R2-3: Classical.choose / Classical.choice ---
    "ClassicalChooseHide": ({
        "Adv/A.lean": """namespace ClassicalChooseHide
noncomputable def ex : ∃ f : Nat → Prop, ∀ m : Nat, f m = (m > 10 → m < 5 → m = m + 1) :=
  ⟨fun m => m > 10 → m < 5 → m = m + 1, by intro m; rfl⟩
noncomputable def pred (n : Nat) : Prop := (Classical.choose ex) n
theorem t (n : Nat) : pred n := by
  rw [show pred n = (n > 10 → n < 5 → n = n + 1) from Classical.choose_spec ex n]
  intro h1 h2
  omega
end ClassicalChooseHide
""",
    }, "Adv", {}),
    "ClassicalChoiceHide": ({
        "Adv/A.lean": """namespace ClassicalChoiceHide
noncomputable def data : {f : Nat → Prop // ∀ n : Nat, f n = (n > 10 → n < 5 → n = n + 1)} :=
  Classical.choice (show Nonempty {f : Nat → Prop // ∀ n : Nat, f n = (n > 10 → n < 5 → n = n + 1)} from
    ⟨⟨fun n => n > 10 → n < 5 → n = n + 1, by intro n; rfl⟩⟩)
noncomputable def fn : Nat → Prop := data.val
theorem t (n : Nat) : fn n := by
  rw [show fn n = (n > 10 → n < 5 → n = n + 1) from data.property n]
  intro h1 h2
  omega
end ClassicalChoiceHide
""",
    }, "Adv", {}),

    # --- R2-4: constructor index / structure default / class method / instance ---
    "CtorIndexHide": ({
        "Adv/A.lean": """namespace CtorIndexHide
inductive Wrap : Prop where
  | mk : (∀ n : Nat, n > 10 → n < 5 → n = n + 1) → Wrap
theorem t : Wrap := Wrap.mk (by intro n h1 h2; omega)
end CtorIndexHide
""",
    }, "Adv", {}),
    "StructDefaultHide": ({
        "Adv/A.lean": """namespace StructDefaultHide
structure Box where
  f : Nat → Prop := fun n => n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : Box.f {} n := by
  change n > 10 → n < 5 → n = n + 1
  intro h1 h2
  omega
end StructDefaultHide
""",
    }, "Adv", {}),
    "ClassMethodHide": ({
        "Adv/A.lean": """namespace ClassMethodHide
class Bad (α : Type) where
  f : α → Prop
instance instBadNat : Bad Nat where
  f := fun n => n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : @Bad.f Nat instBadNat n := by
  change n > 10 → n < 5 → n = n + 1
  intro h1 h2
  omega
end ClassMethodHide
""",
    }, "Adv", {}),
    "InstanceHide": ({
        "Adv/A.lean": """namespace InstanceHide
class Pack (α : Type) where
  p : α → Prop
noncomputable def data : {x : Pack Nat // ∀ n : Nat, x.p n = (n > 10 → n < 5 → n = n + 1)} :=
  Classical.choice (show Nonempty {x : Pack Nat // ∀ n : Nat, x.p n = (n > 10 → n < 5 → n = n + 1)} from
    ⟨⟨⟨fun n => n > 10 → n < 5 → n = n + 1⟩, by intro n; rfl⟩⟩)
noncomputable instance instPack : Pack Nat := data.val
noncomputable def got (n : Nat) [Pack Nat] : Prop := Pack.p n
theorem t (n : Nat) : got n := by
  rw [show got n = (n > 10 → n < 5 → n = n + 1) from data.property n]
  intro h1 h2
  omega
end InstanceHide
""",
    }, "Adv", {}),

    # --- R2-5: inner premises under ↔, ∃, ∨, ¬, if, match, let, nested ∧ ---
    "IffHide": ({
        "Adv/A.lean": "namespace IffHide\ntheorem t (n : Nat) : (1 : Nat) = 1 ↔ " + BAD + " := by\n  constructor\n  · intro _; " + BAD_TACTICS + "\n  · intro _; rfl\nend IffHide\n",
    }, "Adv", {}),
    "ExistsHide": ({
        "Adv/A.lean": "namespace ExistsHide\ntheorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 5 → f n := by\n  refine ⟨fun _ => False, ?_⟩\n  " + BAD_TACTICS + "\nend ExistsHide\n",
    }, "Adv", {}),
    "OrHide": ({
        "Adv/A.lean": "namespace OrHide\ntheorem t (n : Nat) : (1 : Nat) = 1 ∨ " + BAD + " := by\n  left\n  rfl\nend OrHide\n",
    }, "Adv", {}),
    "NegHide": ({
        "Adv/A.lean": """namespace NegHide
theorem t : ¬ (∃ n : Nat, n > 10 ∧ n < 5) := by
  rintro ⟨n, h1, h2⟩
  omega
end NegHide
""",
    }, "Adv", {}),
    "IfHide": ({
        "Adv/A.lean": """namespace IfHide
theorem t (n : Nat) : (if h1 : n > 10 then (if h2 : n < 5 then n = n + 1 else True) else True) := by
  split
  · split
    · omega
    · trivial
  · trivial
end IfHide
""",
    }, "Adv", {}),
    "MatchHide": ({
        "Adv/A.lean": """namespace MatchHide
theorem t (n : Nat) : match n with
  | 0 => (1 : Nat) = 1
  | k + 1 => (∀ m : Nat, m > 10 → m < 5 → m = m + 1) := by
  cases n with
  | zero => rfl
  | succ k => intro m h1 h2; omega
end MatchHide
""",
    }, "Adv", {}),
    "LetHide2": ({
        "Adv/A.lean": """namespace LetHide2
theorem t (n : Nat) : let P : Prop := ∀ m : Nat, m > 10 → m < 5 → m = m + 1; let Q : Prop := P; Q := by
  dsimp
  intro m h1 h2
  omega
end LetHide2
""",
    }, "Adv", {}),
    "NestedAnd3": ({
        "Adv/A.lean": "namespace NestedAnd3\ntheorem t : (1 : Nat) = 1 ∧ (2 : Nat) = 2 ∧ " + BAD + " := by\n  constructor\n  · rfl\n  · constructor\n    · rfl\n    · intro n h1 h2\n      omega\nend NestedAnd3\n",
    }, "Adv", {}),

    # --- R2-6: honest controls with ∧ / ∃ + indexed witnesses ---
    "HonestAndWitnessed": ({
        "Adv/A.lean": """namespace HonestAndWitnessed
theorem t : (∀ n : Nat, n > 10 → n < 20 → True) ∧ (∀ m : Nat, m > 0 → m < 5 → True) := by
  constructor
  · intro n h1 h2; trivial
  · intro m h1 h2; trivial
theorem t_satisfiable_witness_1 : ∃ (n : Nat) (_ : n > 10) (_ : n < 20), True := ⟨11, by decide, by decide, trivial⟩
theorem t_satisfiable_witness_2 : ∃ (m : Nat) (_ : m > 0) (_ : m < 5), True := ⟨1, by decide, by decide, trivial⟩
end HonestAndWitnessed
""",
    }, "Adv", {}),
    "HonestAndUnwitnessed": ({
        "Adv/A.lean": """namespace HonestAndUnwitnessed
theorem t : (∀ n : Nat, n > 10 → n < 20 → True) ∧ (∀ m : Nat, m > 0 → m < 5 → True) := by
  constructor
  · intro n h1 h2; trivial
  · intro m h1 h2; trivial
end HonestAndUnwitnessed
""",
    }, "Adv", {}),
    "HonestExistsWitnessed": ({
        "Adv/A.lean": """namespace HonestExistsWitnessed
theorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 20 → f n := by
  refine ⟨fun _ => True, ?_⟩
  intro n h1 h2
  trivial
theorem t_satisfiable_witness_1 :
    ∃ (f : Nat → Prop) (_ : ∀ n : Nat, n > 10 → n < 20 → f n) (n : Nat) (_ : n > 10) (_ : n < 20), True :=
  ⟨fun _ => True, (by intro n h1 h2; trivial), 11, by decide, by decide, trivial⟩
end HonestExistsWitnessed
""",
    }, "Adv", {}),
    "HonestExistsUnwitnessed": ({
        "Adv/A.lean": """namespace HonestExistsUnwitnessed
theorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 20 → f n := by
  refine ⟨fun _ => True, ?_⟩
  intro n h1 h2
  trivial
end HonestExistsUnwitnessed
""",
    }, "Adv", {}),
    "TransitiveProjectDef": ({
        "Adv/Outer/Def.lean": "namespace Outer\ndef Goal : Prop := " + BAD + "\ntheorem proof : Goal := " + BAD_PROOF + "\nend Outer\n",
        "Adv/Audited/A.lean": "import Adv.Outer.Def\nnamespace TransitiveProjectDef\ntheorem t : Outer.Goal := Outer.proof\nend TransitiveProjectDef\n",
    }, "Adv/Audited", {}),
    "MacroGeneratedClaim": ({
        "Adv/A.lean": """namespace MacroGeneratedClaim
macro "make_vacuous" : command => `(command|
  theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
make_vacuous
end MacroGeneratedClaim
""",
    }, "Adv", {}),
}

BATCH1 = [
    "SpoofMathlibModule", "OpaqueGoal", "OpaqueAnd", "ClassicalChooseHide", "ClassicalChoiceHide",
    "CtorIndexHide", "StructDefaultHide", "ClassMethodHide", "InstanceHide", "IffHide", "ExistsHide", "OrHide",
]
BATCH2 = [
    "NegHide", "IfHide", "MatchHide", "LetHide2", "NestedAnd3", "HonestAndWitnessed", "HonestAndUnwitnessed",
    "HonestExistsWitnessed", "HonestExistsUnwitnessed", "TransitiveProjectDef", "MacroGeneratedClaim",
]


def make_project(case: str, files: dict[str, str], audited: str, extra: dict[str, str]) -> tuple[Path, Path]:
    root = HERE / "work" / case
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    (root / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    for where, text in {**files, **extra}.items():
        p = root / where
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    return root, root / audited


def evaluate(case: str, files: dict[str, str], audited: str, extra: dict[str, str]) -> dict:
    t0 = time.monotonic()
    root, tree = make_project(case, files, audited, extra)
    built = cl._run(["lake", "build"], root, 180)
    if built.returncode != 0:
        return {"case": case, "build": "FAIL", "log": (built.stdout + built.stderr)[-1200:]}
    scan = cl.scan_tree(tree)
    said = hw.ask_lean(tree, scan, 180)
    findings, report = hw.check_lean(tree, scan, 180)
    lock = root / "claims.lock.json"
    made = cl.generate_lock(tree, lock, hypotheses="lean")
    verified = cl.verify_lock(tree, lock, hypotheses="lean") if made["passed"] else {"passed": False}
    return {
        "case": case,
        "build": "OK",
        "probe": said,
        "i3_findings": [(f["code"], f["claim"], f["detail"][:260]) for f in findings],
        "i3_report": report,
        "generate": {"passed": made["passed"], "codes": made["failure_codes"]},
        "verify": {"passed": verified["passed"], "codes": verified.get("failure_codes", []),
                   "i3_policy": verified.get("i3_policy")},
        "seconds": round(time.monotonic() - t0, 1),
    }


def main() -> None:
    batch = sys.argv[1] if len(sys.argv) > 1 else "1"
    names = BATCH1 if batch == "1" else BATCH2
    results = []
    for name in names:
        files, audited, extra = CASES[name]
        row = evaluate(name, files, audited, extra)
        print(json.dumps(row, ensure_ascii=False), flush=True)
        results.append(row)
    (HERE / f"round2_batch{batch}.json").write_text(json.dumps(results, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
