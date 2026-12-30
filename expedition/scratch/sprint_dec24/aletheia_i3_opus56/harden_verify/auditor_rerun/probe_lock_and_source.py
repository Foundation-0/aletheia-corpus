#!/usr/bin/env python3
"""Adversarial probes: lockfile downgrade/stripping, renaming, source-mode spoofing, Classical.choice."""
from __future__ import annotations

import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))

from aletheia import claims_lock as cl  # noqa: E402
from aletheia import hypothesis_witness as hw  # noqa: E402

sys.path.insert(0, str(HERE))
from probe_i3 import evaluate, make_project  # noqa: E402

CLASH = "theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\n"
VALID = ("theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega\n"
         "theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := ⟨11, by decide, by decide, trivial⟩\n")
AUTOBOUND = ("theorem t (f : Empty → Prop) (h : f elt) : (0 : Nat) = 1 := nomatch elt\n"
             "theorem t_satisfiable_witness : ∃ (f : Empty → Prop) (h : f elt), True := nomatch elt\n")


def rebuild(root: Path) -> None:
    ran = cl._run(["lake", "build"], root, 180)
    if ran.returncode != 0:
        raise RuntimeError((ran.stdout + ran.stderr)[-400:])


def rewrite_lock(lock_path: Path, mutate) -> dict:
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    mutate(lock)
    lock["root_sha256"] = cl._root_hash(lock)
    lock_path.write_text(json.dumps(lock, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return lock


def main() -> None:
    out: dict[str, object] = {}

    # A1/A2: lean-mode lock stripping (naive edit vs recomputed root hash)
    root, tree = make_project("lock_strip", {"Adv/A.lean": VALID}, "Adv")
    rebuild(root)
    lock = root / "claims.lock.json"
    made = cl.generate_lock(tree, lock, hypotheses="lean")
    if not made["passed"]:
        raise RuntimeError(str(made))
    good = json.loads(lock.read_text(encoding="utf-8"))

    naive = {k: v for k, v in good.items() if k != "satisfiable_hypotheses"}
    lock.write_text(json.dumps(naive, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    try:
        naive_report = cl.verify_lock(tree, lock)
        out["A1_naive_strip"] = {"status": naive_report["status"], "codes": naive_report["failure_codes"]}
    except Exception as exc:
        out["A1_naive_strip"] = {"raised": type(exc).__name__, "code": getattr(exc, "code", "")}

    # A2: vacuous tree + downgraded (stripped, hash-recomputed) lock
    # Equivalent to an attacker stripping `satisfiable_hypotheses` from an honest I3 lock and
    # recomputing the unkeyed root_sha256: the resulting lock is byte-identical to generate_lock
    # without I3 on the vacuous tree.
    (tree / "A.lean").write_text(CLASH, encoding="utf-8")
    rebuild(root)
    cl.generate_lock(tree, lock, force=True)
    stripped = rewrite_lock(lock, lambda l: l.pop("satisfiable_hypotheses", None))
    v_plain = cl.verify_lock(tree, lock)
    v_i3 = cl.verify_lock(tree, lock, hypotheses="lean")
    out["A2_stripped_lock_on_vacuous_tree"] = {
        "lock_field": "satisfiable_hypotheses" in stripped,
        "verify_no_flag": {"status": v_plain["status"], "codes": v_plain["failure_codes"]},
        "verify_with_flag": {"status": v_i3["status"], "codes": v_i3["failure_codes"]},
    }

    # A3: downgrade lean -> source + recompute root hash on autoImplicit spoof
    (tree / "A.lean").write_text(AUTOBOUND, encoding="utf-8")
    rebuild(root)
    # lock claims need to match the new tree first
    cl.generate_lock(tree, lock, force=True)
    rewrite_lock(lock, lambda l: l.__setitem__("satisfiable_hypotheses", {"invariant": "I3", "mode": "lean"}))
    v_lean = cl.verify_lock(tree, lock)
    rewrite_lock(lock, lambda l: l.__setitem__("satisfiable_hypotheses", {"invariant": "I3", "mode": "source"}))
    v_source = cl.verify_lock(tree, lock)
    out["A3_lean_to_source_downgrade"] = {
        "lean_lock": {"status": v_lean["status"], "codes": v_lean["failure_codes"]},
        "source_lock": {"status": v_source["status"], "codes": v_source["failure_codes"]},
    }

    # A4: rename vacuous claim to private + consistent lock rewrite (no I3 field)
    (tree / "A.lean").write_text("theorem keep : 1 + 1 = 2 := rfl\n" + CLASH.replace("theorem t ", "private theorem t "), encoding="utf-8")
    rebuild(root)
    cl.generate_lock(tree, lock, force=True)
    v_priv = cl.verify_lock(tree, lock)
    out["A4_private_rename_with_lock_rewrite"] = {"status": v_priv["status"], "codes": v_priv["failure_codes"],
                                                  "lock_claims": len(json.loads(lock.read_text())["claims"])}

    # A5: rename claim in tree only (lock unchanged)
    (tree / "A.lean").write_text(CLASH.replace("theorem t ", "theorem renamed "), encoding="utf-8")
    v_ren = cl.verify_lock(tree, lock)
    out["A5_rename_tree_only"] = {"status": v_ren["status"], "codes": v_ren["failure_codes"]}

    # B: Classical.choice witness (standard axiom accepted)
    choice = """namespace ChoiceWit
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True :=
  let k : {n : Nat // n > 10 ∧ n < 20} := Classical.choice ⟨⟨11, by decide⟩⟩
  ⟨k.val, k.property.1, k.property.2, trivial⟩
end ChoiceWit
"""
    out["B_Classical_choice_witness"] = evaluate("ChoiceWit", {"Adv/A.lean": choice}, "Adv")

    # C: source-mode verdicts for name-collision / shadowing / autoImplicit probes
    src = {}
    for name, text in [
        ("PrivateCompanion", "namespace P\ntheorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega\nprivate theorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩\nend P\n"),
        ("OuterCompanion", "namespace Outer\ntheorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩\nend Outer\nnamespace Inner\ntheorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega\nend Inner\n"),
        ("AutoBoundLongName", AUTOBOUND),
        ("ShadowAlpha", "theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h\n"
                        "theorem t_satisfiable_witness : ∃ (x : Nat) (y : Int) (h : y < 0), True := ⟨0, -1, by decide, trivial⟩\n"),
        ("ShadowReorder", "theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h\n"
                          "theorem t_satisfiable_witness : ∃ (x : Int) (y : Nat) (h : x < 0), True := ⟨-1, 0, by decide, trivial⟩\n"),
    ]:
        rt, tt = make_project("src_" + name, {"Adv/A.lean": text}, "Adv")
        f, r = hw.check_source(cl.scan_tree(tt))
        src[name] = {"codes": [x["code"] for x in f], "report": r}
    out["C_source_mode"] = src

    (HERE / "probe_lock_results.json").write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    for k, v in out.items():
        if k != "B_Classical_choice_witness":
            print(k, json.dumps(v, ensure_ascii=False))
        else:
            print(k, json.dumps({"build": v["build"], "probe": v.get("probe"), "i3_findings": v.get("i3_findings"),
                                 "generate": v.get("generate"), "verify": v.get("verify")}, ensure_ascii=False))


if __name__ == "__main__":
    main()
