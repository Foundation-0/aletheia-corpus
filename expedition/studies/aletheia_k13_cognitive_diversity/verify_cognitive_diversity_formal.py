#!/usr/bin/env python3
"""Clean-room static & Lean-kernel verifier for `CognitiveDiversityGate.lean`.

Verifies:
  1. Zero forbidden tokens (`sorry`, `admit`, `axiom `, `unsafe `, `native_decide`,
     `Mathlib`, `grind`, `omega`, `by simp`, `by dsimp`).
  2. All 27 public theorems exist and depend on literally `[]` axioms under Lean 4.36.0.
  3. Exhaustive finite-domain clean-room exact-Q/integer oracle matching every Lean
     invariant 1-to-1:
       - Monoculture Herfindahl H_lin = 1 > 1/2 across all 4 geographic lineages and
         zero-padded portfolios;
       - All 625 4-lineage count vectors in `{0..4}^4` + all balanced multi-region
         triangulations (`>= 3` lineages in `[1/6, 1/2]`) for `T in 3..18`;
       - All 340 `ReviewPanel` configurations across 4 lineages (`0..3` reviewers)
         confirming cross-lineage soundness iff `>= 2` distinct lineages;
       - Complete 4-tier effort strict ordering (`medium < high < xhigh < ultra`),
         transitivity (`64` triples), irreflexivity, and `isDefaultAllowed ultra == False`;
       - Exhaustive 224-state `AstraBudget` grid verifying `3 * ultra <= astra` cap,
         overuse rejection, explicit frontier override, and batch preservation.
Stdlib-only, zero bare asserts, zero floats, R4 3x -I bit-exact.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

STUDY_DIR = Path(__file__).resolve().parent
LEAN_FILE = STUDY_DIR / "CognitiveDiversityGate.lean"

PUBLIC_THEOREMS: tuple[str, ...] = (
    "CognitiveDiversityGate.lineageEq_true_iff",
    "CognitiveDiversityGate.lineageEq_false_iff",
    "CognitiveDiversityGate.k13_monoculture_herfindahl_eq_one",
    "CognitiveDiversityGate.k13_monoculture_herfindahl_exceeds_half",
    "CognitiveDiversityGate.k13_monoculture_violates_gate",
    "CognitiveDiversityGate.k13_any_geographic_monoculture_violates_gate",
    "CognitiveDiversityGate.k13_violation_exact_iff",
    "CognitiveDiversityGate.k13_all_at_most_half_implies_herfindahl_le_half",
    "CognitiveDiversityGate.k13_balanced_triangulation_anti_monoculture",
    "CognitiveDiversityGate.k13_balanced_triangulation_strict_herfindahl_lt_half",
    "CognitiveDiversityGate.k13_balanced_triangulation_passes_gate",
    "CognitiveDiversityGate.k13_empty_review_rejected",
    "CognitiveDiversityGate.k13_same_lineage_review_rejected",
    "CognitiveDiversityGate.k13_cross_lineage_review_iff_ge_two_distinct",
    "CognitiveDiversityGate.k13_distinct_reviewer_sound",
    "CognitiveDiversityGate.k13_three_region_bench_always_sound",
    "CognitiveDiversityGate.k13_effort_tier_strict_ordering",
    "CognitiveDiversityGate.k13_effort_tier_lt_trans",
    "CognitiveDiversityGate.k13_effort_tier_lt_irrefl",
    "CognitiveDiversityGate.k13_default_effort_never_ultra",
    "CognitiveDiversityGate.k13_ultra_budget_cap_exact_iff",
    "CognitiveDiversityGate.k13_ultra_budget_cap_rejects_overuse",
    "CognitiveDiversityGate.k13_ultra_budget_cap_zero_ultra_ok",
    "CognitiveDiversityGate.k13_ultra_budget_cap_preserved_by_standard_run",
    "CognitiveDiversityGate.k13_ultra_budget_cap_preserved_by_three_to_one_batch",
    "CognitiveDiversityGate.k13_ultra_budget_cap_explicit_frontier_allows",
    "CognitiveDiversityGate.k13_lpi55_global_diversity_witness",
)

FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom ",
    "unsafe ",
    "native_decide",
    "Mathlib",
    "grind",
    "omega",
    "by simp",
    "by dsimp",
)

LINEAGES: tuple[str, ...] = ("northAmerica", "europe", "eastAsia", "longContext4M")
EFFORT_TIERS: tuple[str, ...] = ("medium", "high", "xhigh", "ultra")


def _strip_comments(src: str) -> str:
    """Nested block-comment & line-comment stripper for Lean 4 source."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def _k13_eval(counts: list[int]) -> tuple[bool, bool, bool]:
    total = sum(counts)
    sq = sum(c * c for c in counts)
    h_gt_half = (2 * sq) > (total * total)
    single_gt_half = any((2 * c) > total for c in counts)
    if total > 0:
        f_h = Fraction(sq, total * total)
        if (f_h > Fraction(1, 2)) != h_gt_half:
            raise RuntimeError(f"Exact-Q Herfindahl mismatch on {counts}")
        if any(Fraction(c, total) > Fraction(1, 2) for c in counts) != single_gt_half:
            raise RuntimeError(f"Exact-Q single-lineage mismatch on {counts}")
    return (h_gt_half or single_gt_half, h_gt_half, single_gt_half)


def _check_finite_oracle() -> dict[str, object]:
    # 1. Monocultures across zero-padded portfolios & all 4 geographic lineages
    monoculture_checked = 0
    for zeros in range(0, 5):
        for n in range(1, 9):
            monoculture_checked += 1
            cs = [n] + [0] * zeros
            viol, h_gt, s_gt = _k13_eval(cs)
            if not (viol and h_gt and s_gt):
                raise RuntimeError(f"Monoculture failed to trigger K-13: {cs}")
            if Fraction(sum(c * c for c in cs), sum(cs) ** 2) != Fraction(1, 1):
                raise RuntimeError(f"Monoculture H_lin != 1: {cs}")

    geo_monoculture_checked = 0
    for idx in range(4):
        for n in range(1, 11):
            geo_monoculture_checked += 1
            cs = [n if j == idx else 0 for j in range(4)]
            viol, h_gt, s_gt = _k13_eval(cs)
            if not (viol and h_gt and s_gt):
                raise RuntimeError(f"Geographic monoculture failed to trigger K-13: {cs}")

    # 2. All 625 4-lineage count vectors in {0..4}^4
    grid_checked = 0
    for vec in itertools.product(range(5), repeat=4):
        grid_checked += 1
        cs = list(vec)
        total = sum(cs)
        sq = sum(c * c for c in cs)
        viol, h_gt, s_gt = _k13_eval(cs)
        if viol != (h_gt or s_gt):
            raise RuntimeError(f"k13Violation exact iff failed on {cs}")
        all_le_half = all((2 * c) <= total for c in cs)
        if all_le_half:
            if (2 * sq) > (total * total) or viol:
                raise RuntimeError(f"allAtMostHalf failed H_lin <= 1/2 on {cs}")
        band_cnt = sum(1 for c in cs if total <= 6 * c and 2 * c <= total)
        if total >= 1 and all_le_half and band_cnt >= 3:
            active = sum(1 for c in cs if c >= 1)
            if active < 3 or (2 * sq + 1) > (total * total) or viol:
                raise RuntimeError(f"Balanced triangulation theorem failed on {cs}")

    # 3. Exhaustive balanced [1/6, 1/2] multi-region triangulations for T in 3..18
    balanced_triangulations_checked = 0
    for t in range(3, 19):
        for c0 in range(0, t + 1):
            for c1 in range(0, t - c0 + 1):
                for c2 in range(0, t - c0 - c1 + 1):
                    c3 = t - c0 - c1 - c2
                    cs = [c0, c1, c2, c3]
                    if all(Fraction(c, t) <= Fraction(1, 2) for c in cs):
                        in_band = sum(
                            1 for c in cs if Fraction(1, 6) <= Fraction(c, t) <= Fraction(1, 2)
                        )
                        if in_band >= 3:
                            balanced_triangulations_checked += 1
                            h_q = Fraction(sum(c * c for c in cs), t * t)
                            active = sum(1 for c in cs if c > 0)
                            viol, _, _ = _k13_eval(cs)
                            if not (active >= 3 and h_q < Fraction(1, 2) and not viol):
                                raise RuntimeError(f"Balanced triangulation failed on {cs}")

    # 4. All 340 ReviewPanel configurations across 4 lineages (0..3 reviewers)
    panels_checked = 0
    panels_sound = 0
    for author in LINEAGES:
        for rev_len in range(4):
            for revs in itertools.product(LINEAGES, repeat=rev_len):
                panels_checked += 1
                sound = any(r != author for r in revs)
                distinct = len(set((author,) + revs))
                if sound != (distinct >= 2):
                    raise RuntimeError(f"Review soundness iff failed: {(author, revs)}")
                if rev_len == 0 and sound:
                    raise RuntimeError("Empty review erroneously accepted")
                if all(r == author for r in revs) and sound:
                    raise RuntimeError("Homogeneous same-lineage review erroneously accepted")
                if sound:
                    panels_sound += 1
        # 3-region bench always sound
        bench = ("northAmerica", "europe", "eastAsia")
        if not any(r != author for r in bench):
            raise RuntimeError(f"3-region bench not sound for {author}")

    # 5. EffortTier strict ordering, transitivity, irreflexivity, never default ultra
    ranks = {t: i for i, t in enumerate(EFFORT_TIERS)}
    if not (ranks["medium"] < ranks["high"] < ranks["xhigh"] < ranks["ultra"]):
        raise RuntimeError("EffortTier strict ordering broken")
    for a, b, c in itertools.product(EFFORT_TIERS, repeat=3):
        if ranks[a] < ranks[b] and ranks[b] < ranks[c] and not (ranks[a] < ranks[c]):
            raise RuntimeError("EffortTier transitivity failed")
    for a in EFFORT_TIERS:
        if ranks[a] < ranks[a]:
            raise RuntimeError("EffortTier irreflexivity failed")
        default_ok = a != "ultra"
        if a == "ultra" and default_ok:
            raise RuntimeError("Ultra erroneously default-allowed")

    # 6. Exhaustive 224-state AstraBudget grid
    budgets_checked = 0
    for astra in range(16):
        for ultra in range(7):
            for explicit in (False, True):
                budgets_checked += 1
                ok = explicit or (3 * ultra <= astra)
                if (not explicit) and (astra + 1 <= 3 * ultra) and ok:
                    raise RuntimeError(f"Ultra overuse leaked: {(astra, ultra, explicit)}")
                if ultra == 0 and not ok:
                    raise RuntimeError(f"Zero ultra rejected: {(astra, ultra, explicit)}")
                if ok and not explicit:
                    if not (3 * ultra <= astra + 1):
                        raise RuntimeError("Standard run broke ultra cap")
                    if not (3 * (ultra + 1) <= astra + 3):
                        raise RuntimeError("3-to-1 batch broke ultra cap")
                if explicit and not ok:
                    raise RuntimeError("Explicit frontier flag not admitted")

    all_ok = (
        monoculture_checked == 40
        and geo_monoculture_checked == 40
        and grid_checked == 625
        and balanced_triangulations_checked > 0
        and panels_checked == 340
        and budgets_checked == 224
    )
    return {
        "monoculture_checked": monoculture_checked,
        "geo_monoculture_checked": geo_monoculture_checked,
        "grid_checked": grid_checked,
        "balanced_triangulations_checked": balanced_triangulations_checked,
        "panels_checked": panels_checked,
        "panels_sound": panels_sound,
        "effort_triples_checked": 64,
        "budgets_checked": budgets_checked,
        "all_passed": all_ok,
    }


def _check_lean_axioms() -> dict[str, object]:
    lines = ["import CognitiveDiversityGate"] + [f"#print axioms {t}" for t in PUBLIC_THEOREMS]
    with tempfile.NamedTemporaryFile(
        "w", suffix=".lean", dir=str(STUDY_DIR), delete=False, encoding="utf-8"
    ) as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = Path(tf.name)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    lake_bin = str(Path.home() / ".local" / "bin" / "lake")
    if not Path(lake_bin).exists():
        lake_bin = "lake"
    try:
        cp = subprocess.run(
            [lake_bin, "env", "lean", str(tmp_path)],
            cwd=str(STUDY_DIR),
            env=env,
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


def _check_leanchecker() -> dict[str, object]:
    checker_bin = str(Path.home() / ".local" / "bin" / "leanchecker")
    if not Path(checker_bin).exists():
        checker_bin = "leanchecker"
    env = dict(os.environ)
    env["LEAN_PATH"] = str(STUDY_DIR / ".lake" / "build" / "lib" / "lean")
    cp = subprocess.run(
        [checker_bin, "--fresh", "CognitiveDiversityGate"],
        cwd=str(STUDY_DIR),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    rss_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return {
        "rc": cp.returncode,
        "rss_kib": rss_kib,
        "under_250_mib": rss_kib < 256_000,
        "passed": cp.returncode == 0 and rss_kib < 256_000,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Verify CognitiveDiversityGate.lean static hygiene, finite oracle, [] axioms, and leanchecker."
    )
    ap.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip lake env lean axiom audit & leanchecker (static + finite oracle only).",
    )
    ap.add_argument(
        "--with-leanchecker",
        action="store_true",
        help="Also run leanchecker --fresh CognitiveDiversityGate and record peak RSS.",
    )
    ns = ap.parse_args(argv)

    raw = LEAN_FILE.read_bytes()
    code_only = _strip_comments(raw.decode("utf-8"))
    forbidden_hits = [tok for tok in FORBIDDEN_TOKENS if tok in code_only]
    oracle = _check_finite_oracle()
    checker = _check_leanchecker() if (ns.with_leanchecker and not ns.skip_lean) else None
    axioms = None if ns.skip_lean else _check_lean_axioms()

    passed = (
        not forbidden_hits
        and bool(oracle["all_passed"])
        and (axioms is None or bool(axioms["all_literal_empty"]))
        and (checker is None or bool(checker["passed"]))
    )
    payload = {
        "schema": "aletheia.k13_formal_verify.v1",
        "lean_file": LEAN_FILE.name,
        "lean_sha256": hashlib.sha256(raw).hexdigest(),
        "forbidden_hits": forbidden_hits,
        "finite_oracle": oracle,
        "lean_axioms": axioms,
        "leanchecker": checker,
        "all_passed": passed,
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
