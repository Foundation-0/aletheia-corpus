#!/usr/bin/env python3
"""Round-2 supplementary policy probes (generate --force downgrade, forged audit-check locks,
and CLI-level confirmation of the MacroGeneratedClaim bypass). Writes only under this directory.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_round2 import CASES, BAD, BAD_PROOF, make_project  # noqa: E402

PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))
from aletheia import claims_lock as cl  # noqa: E402

CLI = HERE.parent / "cli_entry.py"
VALID = ("namespace Honest\n"
         "theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega\n"
         "theorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10) (_ : n < 20), True := ⟨11, by decide, by decide, trivial⟩\n"
         "end Honest\n")
CLASH = ("namespace Clash\n"
         "theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\n"
         "end Clash\n")


def cli(*args: str) -> dict:
    ran = subprocess.run([sys.executable, "-I", "-B", str(CLI), *map(str, args)],
                         capture_output=True, text=True, timeout=240)
    out = ran.stdout.strip()
    try:
        parsed = json.loads(out)
    except ValueError:
        parsed = out[-1200:]
    return {"returncode": ran.returncode, "out": parsed, "err": ran.stderr.strip()[-600:]}


def rewrite(lock_path: Path, mutate) -> None:
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    mutate(lock)
    lock["root_sha256"] = cl._root_hash(lock)
    lock_path.write_text(json.dumps(lock, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


def main() -> None:
    out = {}

    # P1: CLI-level confirmation of the macro-generated vacuous theorem bypass
    macro_root = HERE / "work" / "MacroGeneratedClaim"
    macro_tree = macro_root / "Adv"
    macro_lock = macro_root / "claims.lock.json"
    out["P1_MacroGeneratedClaim_CLI"] = {
        "generate": cli("claims-lock", "generate", macro_tree, "--out", macro_lock,
                        "--force", "--satisfiable-hypotheses", "lean"),
        "audit_check": cli("audit-check", macro_tree, "--claims-lock", macro_lock,
                           "--satisfiable-hypotheses", "lean", "--json"),
        "lock_satisfiable_hypotheses": json.loads(macro_lock.read_text()).get("satisfiable_hypotheses"),
        "lock_kinds": json.loads(macro_lock.read_text()).get("kinds"),
    }

    # P2: generate --force downgrade on a tree whose existing lock records mode=lean
    root, tree = make_project("policy_force", {"Adv/A.lean": VALID}, "Adv", {})
    built = cl._run(["lake", "build"], root, 180)
    if built.returncode != 0:
        raise RuntimeError(built.stderr[-400:])
    lock = root / "claims.lock.json"
    gen0 = cli("claims-lock", "generate", tree, "--out", lock, "--force", "--satisfiable-hypotheses", "lean")
    (tree / "A.lean").write_text(CLASH, encoding="utf-8")
    built = cl._run(["lake", "build"], root, 180)
    if built.returncode != 0:
        raise RuntimeError(built.stderr[-400:])
    gen_source = cli("claims-lock", "generate", tree, "--out", lock, "--force", "--satisfiable-hypotheses", "source")
    gen_lean = cli("claims-lock", "generate", tree, "--out", lock, "--force", "--satisfiable-hypotheses", "lean")
    out["P2_ForceDowngrade"] = {
        "initial_lean_generate": gen0["returncode"],
        "force_source_on_lean_lock": gen_source,
        "force_lean_on_vacuous": gen_lean,
    }

    # P3: forged locks under audit-check with --satisfiable-hypotheses lean
    # Base un-I3 lock over the vacuous tree (byte-equivalent to stripping the I3 field + rehash)
    cl.generate_lock(tree, lock, force=True)
    forged = {}

    stripped = root / "forged_stripped.json"
    stripped.write_text(lock.read_text(encoding="utf-8"), encoding="utf-8")
    rewrite(stripped, lambda d: d.pop("satisfiable_hypotheses", None))
    forged["stripped_mode_rehashed_with_flag"] = cli(
        "audit-check", tree, "--claims-lock", stripped, "--satisfiable-hypotheses", "lean", "--json")
    forged["stripped_mode_rehashed_no_flag"] = cli(
        "audit-check", tree, "--claims-lock", stripped, "--json")

    downgraded = root / "forged_source.json"
    downgraded.write_text(lock.read_text(encoding="utf-8"), encoding="utf-8")
    rewrite(downgraded, lambda d: d.__setitem__("satisfiable_hypotheses", {"invariant": "I3", "mode": "source"}))
    forged["lean_to_source_rehashed_with_flag"] = cli(
        "audit-check", tree, "--claims-lock", downgraded, "--satisfiable-hypotheses", "lean", "--json")

    out["P3_ForgedAuditCheckLocks"] = forged
    (HERE / "round2_policy.json").write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(out, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
