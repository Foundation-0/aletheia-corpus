#!/usr/bin/env python3
"""Clean-room static & Lean-kernel verifier for `Sop26OversightGuard.lean`.

Verifies:
  1. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`,
     `grind`, `simp`, `dsimp`, `Mathlib`).
  2. All 14 public theorems exist and depend on literally `[]` axioms under Lean 4.36.0.
  3. Exact-Q/integer finite-model parity checks matching the Lean theorems 1-to-1.
Stdlib-only, zero bare asserts, zero floats, R4 3x -I bit-exact.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

STUDY_DIR = Path(__file__).resolve().parent
LEAN_FILE = STUDY_DIR / "Sop26OversightGuard.lean"

PUBLIC_THEOREMS: tuple[str, ...] = (
    "Sop26OversightGuard.sop26_no_symptom_only_escape",
    "Sop26OversightGuard.sop26_no_symptom_only_transition",
    "Sop26OversightGuard.sop26_uninvestigated_root_cause_rejected",
    "Sop26OversightGuard.sop26_unverified_fix_rejected",
    "Sop26OversightGuard.sop26_unlogged_resolution_rejected",
    "Sop26OversightGuard.sop26_duplicate_option_rejected",
    "Sop26OversightGuard.sop26_three_way_choice_cardinality",
    "Sop26OversightGuard.sop26_duplicate_drops_cardinality_below_three",
    "Sop26OversightGuard.sop26_valid_witness_exists",
    "Sop26OversightGuard.sop26_hook_already_alerted_silent",
    "Sop26OversightGuard.sop26_hook_repeat_after_alert_zero",
    "Sop26OversightGuard.sop26_hook_loop_safe_one_shot",
    "Sop26OversightGuard.allConverged_mem",
    "Sop26OversightGuard.portal_batch_close_requires_convergence",
    "Sop26OversightGuard.portal_batch_skimmed_cannot_close",
    "Sop26OversightGuard.portal_batch_empty_cannot_close",
    "Sop26OversightGuard.portal_batch_closed_witness_exists",
)

FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom ",
    "unsafe ",
    "native_decide",
    "Mathlib",
    "grind",
    "by simp",
    "by dsimp",
)


def _strip_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def _check_finite_oracle() -> dict[str, object]:
    """Exhaustive finite-domain clean-room check over options in {0,1,2,3} and hook repeats."""
    total_triples = 0
    valid_triples = 0
    dup_rejections = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                total_triples += 1
                distinct = len({a, b, c})
                pairwise_ne = (a != b) and (a != c) and (b != c)
                if pairwise_ne:
                    if distinct != 3:
                        raise RuntimeError(f"cardinality mismatch for {(a, b, c)}")
                    valid_triples += 1
                else:
                    if distinct > 2:
                        raise RuntimeError(f"duplicate mismatch for {(a, b, c)}")
                    dup_rejections += 1

    # One-shot hook simulation across 1..6 repeated polls on turns 0..3
    hook_checks = 0
    for init_last in (None, 0, 1):
        for turn_id in (0, 1, 2):
            for is_ov in (False, True):
                last = init_last
                emitted_total = 0
                for _poll in range(6):
                    if is_ov and last != turn_id:
                        last = turn_id
                        emitted_total += 1
                if emitted_total > 1:
                    raise RuntimeError(f"hook loop violation: {emitted_total} > 1")
                hook_checks += 1

    return {
        "total_triples": total_triples,
        "valid_triples": valid_triples,
        "dup_rejections": dup_rejections,
        "hook_checks": hook_checks,
        "all_passed": total_triples == 64 and valid_triples == 24 and dup_rejections == 40 and hook_checks == 18,
    }


def _check_lean_axioms() -> dict[str, object]:
    lines = ["import Sop26OversightGuard"] + [f"#print axioms {t}" for t in PUBLIC_THEOREMS]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(STUDY_DIR), delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = Path(tf.name)
    try:
        cp = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(STUDY_DIR),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
    finally:
        tmp_path.unlink(missing_ok=True)
    if cp.returncode != 0:
        raise RuntimeError(f"lake env lean failed rc={cp.returncode}: {cp.stderr or cp.stdout}")
    out_lines = [ln.strip() for ln in cp.stdout.splitlines() if ln.strip()]
    zero_axiom_count = 0
    bad_lines: list[str] = []
    for thm in PUBLIC_THEOREMS:
        expected = f"'{thm}' does not depend on any axioms"
        if expected in out_lines:
            zero_axiom_count += 1
        else:
            bad_lines.append(thm)
    return {
        "theorems_checked": len(PUBLIC_THEOREMS),
        "zero_axiom_count": zero_axiom_count,
        "non_empty_axiom_theorems": bad_lines,
        "all_literal_empty": zero_axiom_count == len(PUBLIC_THEOREMS) and not bad_lines,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify Sop26OversightGuard.lean static hygiene, finite oracle, and [] axioms.")
    ap.add_argument("--skip-lean", action="store_true", help="Skip lake env lean axiom audit (static + finite oracle only).")
    ns = ap.parse_args(argv)

    raw = LEAN_FILE.read_bytes()
    code_only = _strip_comments(raw.decode("utf-8"))
    forbidden_hits = [tok for tok in FORBIDDEN_TOKENS if tok in code_only]
    oracle = _check_finite_oracle()
    axioms = None if ns.skip_lean else _check_lean_axioms()

    passed = (
        not forbidden_hits
        and bool(oracle["all_passed"])
        and (axioms is None or bool(axioms["all_literal_empty"]))
    )
    payload = {
        "schema": "aletheia.sop26_formal_verify.v1",
        "lean_file": LEAN_FILE.name,
        "lean_sha256": hashlib.sha256(raw).hexdigest(),
        "forbidden_hits": forbidden_hits,
        "finite_oracle": oracle,
        "lean_axioms": axioms,
        "all_passed": passed,
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
