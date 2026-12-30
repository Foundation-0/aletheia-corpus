"""forged_locks.py REPO WORK: B3 at full strength. The attacker deletes the lock, makes a new one and records any mode in it.
The CLI then verifies with no flag, with `source` and with `lean`; `audit-check` with `lean`."""
import contextlib, io, json, shutil, sys; from pathlib import Path
repo, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(); sys.path.insert(0, str(repo))
from aletheia import claims_lock as cl, cli, hypothesis_witness as hw
CLASH = "theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\n"
W = "theorem t_satisfiable_witness : "
TREES = {"A2_vacuous": CLASH, "A4_private": "theorem keep : 1 + 1 = 2 := rfl\nprivate " + CLASH,
  "A3_autobound": "theorem t (f : Empty → Prop) (h : f elt) : (0 : Nat) = 1 := nomatch elt\n" + W + "∃ (f : Empty → Prop) (h : f elt), True := nomatch elt\n",
  "honest": CLASH.replace("5", "20").replace("n = n + 1", "n ≠ 0") + W + "∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := ⟨11, by decide, by decide, trivial⟩\n"}
def run(*argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out): rc = cli.main([*map(str, argv), "--json"])
    d = json.loads(out.getvalue()); d = d.get("claims_lock") or d
    return "PASS" if rc == 0 else "FAIL " + ",".join(d["failure_codes"])
if work.exists(): shutil.rmtree(work)
bad = 0
for name, text in TREES.items():
    root = work / name; tree = root / "Adv"; tree.mkdir(parents=True); shutil.copy(repo / "lean-toolchain", root); lock = root / "l.json"
    (root / "lakefile.toml").write_text('name = "X"\ndefaultTargets = ["Adv"]\n\n[[lean_lib]]\nname = "Adv"\nglobs = ["Adv.+"]\n'); (tree / "A.lean").write_text(text)
    b = cl._run(["lake", "build"], root, 100); assert_ok = b.returncode == 0
    if not assert_ok: sys.exit(b.stdout)
    for mode in (None, "source", "lean"):
        cl.generate_lock(tree, lock, force=not lock.exists()) if not lock.exists() else None
        hw.record_mode(lock, mode); f = "--satisfiable-hypotheses"
        r = {"none": run("claims-lock", "verify", tree, "--lock", lock), **{m: run("claims-lock", "verify", tree, "--lock", lock, f, m) for m in ("source", "lean")},
             "audit-check lean": run("audit-check", tree, "--claims-lock", lock, f, "lean")}
        want = "PASS" if name == "honest" and mode == "lean" else "FAIL"
        good = all(r[k].startswith(want) for k in ("lean", "audit-check lean")); bad += not good
        print("ok " if good else "BAD", f"{name:13} lock says {mode or 'off':6} | " + " | ".join(f"{k}: {v}" for k, v in r.items()))
sys.exit(bad > 0)
