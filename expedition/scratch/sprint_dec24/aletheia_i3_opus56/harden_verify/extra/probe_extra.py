"""Extra vectors beyond the audit: contradictory premises behind `opaque`, choice, and constructor indices.
Usage: probe_extra.py PUBLISH_REPO WORK_DIR"""
import json, shutil, sys
from pathlib import Path
repo, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
sys.path.insert(0, str(repo))
from aletheia import claims_lock as cl, hypothesis_witness as hw
V = "∀ n : Nat, n > 10 → n < 5 → n = n + 1"
P = "by intro n h1 h2; omega"
BOX = f"structure Box where\n  P : Prop\n  h : P = ({V})\ntheorem ne : Nonempty Box := ⟨⟨_, rfl⟩⟩\n"
CASES = {
 "Opaque": (f"opaque W : {{P : Prop // P = ({V})}} := ⟨_, rfl⟩\ndef Goal : Prop := W.1\ntheorem t : Goal := by\n  unfold Goal; rw [W.2]; intro n h1 h2; omega\n", True),
 "Choose": (f"theorem ex : ∃ P : Prop, P = ({V}) := ⟨_, rfl⟩\nnoncomputable def Goal : Prop := Classical.choose ex\ntheorem t : Goal := by\n  unfold Goal; rw [Classical.choose_spec ex]; intro n h1 h2; omega\n", True),
 "Choice": (BOX + f"theorem t : (Classical.choice ne).P := (Classical.choice ne).h.symm ▸ ({P})\n", True),
 "CtorIndex": (f"inductive Is : Prop → Prop\n  | mk : Is ({V})\ntheorem t : ∃ P, Is P ∧ P := ⟨_, .mk, {P}⟩\n", True),
 "CleanOpaque": ("opaque k : Nat\ntheorem t : k = k := rfl\n", False),
 "CleanPartial": ("partial def f (n : Nat) : Nat := f (n + 1)\ntheorem t : f 1 = f 1 := rfl\n", False),
 "CleanChoose": ("theorem ex : ∃ n : Nat, n > 10 := ⟨11, by decide⟩\ntheorem t : Classical.choose ex > 10 := Classical.choose_spec ex\n", False),
 "CleanSubtype": ("theorem t : (⟨3, by decide⟩ : Fin 5).val = 3 := rfl\n", False),
 "CleanGet": ("theorem t : [1,2,3][1]'(by decide) = 2 := rfl\n", False),
}
if work.exists(): shutil.rmtree(work)
(work / "Adv").mkdir(parents=True)
(work / "lakefile.toml").write_text('name = "X"\ndefaultTargets = ["Adv"]\n\n[[lean_lib]]\nname = "Adv"\nglobs = ["Adv.+"]\n')
shutil.copy(repo / "lean-toolchain", work / "lean-toolchain")
for n, (t, _) in CASES.items(): (work / "Adv" / f"{n}.lean").write_text(f"namespace {n}\n{t}end {n}\n")
b = cl._run(["lake", "build"], work, 280)
if b.returncode: sys.exit(b.stdout + b.stderr)
tree = work / "Adv"
found, _ = hw.check_lean(tree, cl.scan_tree(tree), 280)
bad = 0
for n, (_, refuse) in CASES.items():
    codes = [f["code"] for f in found if f["claim"] == f"{n}.t"]
    ok = bool(codes) == refuse; bad += not ok
    print(json.dumps({"case": n, "vacuous": refuse, "lean_mode": codes or "PASS", "verdict": "ok" if ok else "BYPASS" if refuse else "FALSE_POSITIVE"}))
sys.exit(bad > 0)
