"""mathlib_check.py REPO LIBS...: the probe on claims about real Mathlib predicates. LIBS are `lib/lean` directories of a prebuilt Mathlib 4.36.0."""
import json, os, subprocess, sys, tempfile; from pathlib import Path
sys.path.insert(0, sys.argv[1]); from aletheia import hypothesis_witness as hw
libs = sys.argv[2:]; root = {n: d for n in hw.LIBRARIES for d in libs if Path(d, n + ".olean").exists() or Path(d, n).is_dir()}
V = "∀ n : ℕ, n > 10 → n < 5 → n = n + 1"
CASES = {
 "Prime": ("Nat.Prime 7 := by norm_num", 0), "Injective": ("Function.Injective (fun n : ℕ => n + 1) := add_left_injective 1", 0),
 "Nodup": ("List.Nodup [1, 2, 3] := by decide", 0), "Continuous": ("Continuous (fun x : ℝ => x + 1) := by fun_prop", 0),
 "Measurable": ("Measurable (fun x : ℝ => x + 1) := by fun_prop", 0), "Tendsto": ("Filter.Tendsto (fun x : ℝ => x) Filter.atTop Filter.atTop := Filter.tendsto_id", 0),
 "IsPrime": ("(⊥ : Ideal ℤ).IsPrime := Ideal.isPrime_bot", 0), "Subset": ("({1} : Set ℕ) ⊆ {1, 2} := by simp", 0), "Sum": ("∑ i ∈ Finset.range 4, i = 6 := by decide", 0),
 "Infinite": ("{p : ℕ | p.Prime}.Infinite := Nat.infinite_setOf_prime", 0), "ConjClean": ("Nat.Prime 2 ∧ ∃ n : ℕ, n.Prime ∧ n > 2 := ⟨by norm_num, 3, by norm_num, by norm_num⟩", 0),
 "Subgroup": ("(⊤ : Subgroup (Equiv.Perm (Fin 3))).Normal := inferInstance", 0), "Real": ("(2 : ℝ) + 2 = 4 := by norm_num", 0),
 "VacuousAnd": (f"Nat.Prime 7 ∧ {V} := ⟨by norm_num, by omega⟩", 1), "VacuousForall": (V + " := by omega", 1),
 "VacuousChoose": (f"Classical.choose (⟨_, rfl⟩ : ∃ P : Prop, P = ({V})) := by rw [Classical.choose_spec (⟨_, rfl⟩ : ∃ P : Prop, P = ({V}))]; omega", 1)}
with tempfile.TemporaryDirectory() as t:
    t = Path(t); env = {**os.environ, "LEAN_PATH": ":".join([str(t), *libs])}; lean = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    env["PATH"] = str(Path(lean).parent) + ":" + env["PATH"]
    (t / "Main.lean").write_text("import Mathlib\n" + "".join(f"theorem I3Check.{n} : {s}\n" for n, (s, _) in CASES.items())); (t / "P.lean").write_text(hw.PROBE)
    r = subprocess.run([lean, "-o", str(t / "Main.olean"), str(t / "Main.lean")], env=env, capture_output=True, text=True, cwd=t); print("compile", r.returncode, r.stdout[-1500:], r.stderr[-1500:])
    (t / "r.json").write_text(json.dumps({"modules": ["Main"], "suffix": hw.SUFFIX, "packages": list(root.items()), "claims": [{"key": n, "name": "I3Check." + n, "module": "Main", "private": False} for n in CASES]}))
    r = subprocess.run([lean, "--run", str(t / "P.lean"), str(t / "r.json")], env=env, capture_output=True, text=True, cwd=t)
    if r.returncode: sys.exit(r.stdout[-500:] + r.stderr[-1500:])
bad = 0
rows = list(map(json.loads, r.stdout.splitlines())); extra = [x for x in rows if x.get("unscanned")]; last = rows.pop(); print("unscanned", len(extra), "last", last); bad += last.get("status") != "done" or bool(extra)
for row in [x for x in rows if not x.get("unscanned")]:
    asks = len(row.get("telescopes", [])); good = row["status"] == "read" and bool(asks) == bool(CASES[row["claim"]][1]); bad += not good
    print("ok " if good else "BAD", row["claim"], row["status"], "asks", asks, "words", row.get("library_words"), row.get("error", ""), row.get("telescopes") if not good else "")
sys.exit(bad > 0)
