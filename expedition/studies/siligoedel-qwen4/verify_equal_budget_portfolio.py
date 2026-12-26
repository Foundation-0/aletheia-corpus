#!/usr/bin/env python3
"""Exact-Q Hypergeometric Equal-Budget Multi-LoRA Portfolio Verifier (`CONV-C7-01`).

Pure Python 3 stdlib (`fractions.Fraction`, `math.comb`, `random.Random`), zero floats
on trust/statistic paths, zero bare `assert`s, `3x -I` bit-identical (`-I -B`,
`-I -O -B`, `-I -B -W error`).

Reads the sealed n=200 held-out `test_pure_init` Pass@8 per-theorem solve counts
k_i in {0..8} across all 9 `EXP-SGQ4` arms (`A0, A2, A3B, A4, B1, B2, B3, B4, A5`)
and computes exact unbiased hypergeometric expected Pass@8 at IDENTICAL 8-rollout
inference compute budget:
  - 2-arm equal-budget splits: Pass@(r1, r2) for r1 + r2 = 8 (incl. 4+4, 1+7, 2+6, 3+5)
  - 4-arm equal-budget split:  Pass@(2, 2, 2, 2) across all C(9,4)=126 4-tuples
  - 8-arm equal-budget split:  Pass@(1^8) across 8-tuples
  - Exact paired two-sided sign-flip permutation tests (B=4,000, pure integer arithmetic)
    on pre-specified focal portfolios AND Holm-Bonferroni corrected all-36-pair max.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import random
import sys
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"PORTFOLIO_VERIFY_ERROR: {msg}")


EXPECTED_ARM_TOTALS: dict[str, tuple[int, int]] = {
    # arm -> (expected_pass8_solved, expected_total_accepted_attempts)
    "A0": (116, 574),
    "A2": (110, 655),
    "A3B": (106, 649),
    "A4": (119, 543),
    "B1": (115, 649),
    "B2": (114, 654),
    "B3": (118, 653),
    "B4": (122, 663),
    "A5": (117, 624),
}

PRECOMMITTED_PAIRS: tuple[tuple[str, str], ...] = (
    ("B4", "A5"),
    ("B3", "A5"),
    ("A2", "A5"),
    ("B1", "A5"),
    ("B4", "A2"),
    ("A2", "A3B"),  # negative control: two over-concentrated SFT arms
)

PRECOMMITTED_QUADS: tuple[tuple[str, str, str, str], ...] = (
    ("B1", "B2", "B3", "B4"),
    ("B1", "B3", "B4", "A5"),
    ("A2", "A4", "B4", "A5"),
    ("A0", "A2", "B4", "A5"),
)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _extract_counts(records: list[dict[str, Any]], arm: str) -> dict[str, int]:
    _require(len(records) == 200, f"{arm}: expected 200 records, got {len(records)}")
    out: dict[str, int] = {}
    for rec in records:
        rid = str(rec["record_id"])
        _require(rid not in out, f"{arm}: duplicate record_id {rid}")
        k = rec["solved_count"]
        _require(type(k) is int and 0 <= k <= 8, f"{arm}/{rid}: invalid solved_count {k!r}")
        attempts = rec.get("attempts", 8)
        _require(type(attempts) is int and attempts == 8, f"{arm}/{rid}: expected 8 attempts, got {attempts!r}")
        out[rid] = k
    p8 = sum(1 for k in out.values() if k >= 1)
    acc = sum(out.values())
    exp_p8, exp_acc = EXPECTED_ARM_TOTALS[arm]
    _require(p8 == exp_p8 and acc == exp_acc, f"{arm}: count mismatch got ({p8}, {acc}) != expected ({exp_p8}, {exp_acc})")
    return out


def load_all_arms(artifacts_dir: Path) -> tuple[list[str], dict[str, list[int]], dict[str, str]]:
    sources = {
        "stage0_live_h200_result.json": [("A0", ("stage_result", "test_pass8_eval", "records"))],
        "stage1_live_h200_result.json": [("A2", ("stage_result", "stage1_pass8_eval", "records"))],
        "stage1b_live_h200_result.json": [("A3B", ("stage_result", "stage1_pass8_eval", "records"))],
        "v2_live_h200_result.json": [("A4", ("stage_result", "a4_pass8_eval", "records"))],
        "v2b1_live_h200_result.json": [
            (arm, ("stage_result", "arm_results", arm, "pass8_eval", "records"))
            for arm in ("B1", "B2", "B3", "B4")
        ],
        "v2b2_live_h200_result.json": [("A5", ("stage_result", "a5_pass8_eval", "records"))],
    }
    source_shas: dict[str, str] = {}
    arm_maps: dict[str, dict[str, int]] = {}
    for fname, specs in sources.items():
        fpath = artifacts_dir / fname
        _require(fpath.is_file(), f"missing artifact {fpath}")
        source_shas[fname] = _sha256_file(fpath)
        data = json.loads(fpath.read_text(encoding="utf-8"))
        for arm, key_path in specs:
            cur: Any = data
            for key in key_path:
                cur = cur[key]
            arm_maps[arm] = _extract_counts(cur, arm)

    ref_ids = sorted(arm_maps["A0"].keys())
    for arm, mapping in arm_maps.items():
        _require(sorted(mapping.keys()) == ref_ids, f"{arm}: record_id set mismatch vs A0")
    arm_vecs = {arm: [arm_maps[arm][rid] for rid in ref_ids] for arm in EXPECTED_ARM_TOTALS}
    return ref_ids, arm_vecs, source_shas


def _fail_prob_hypergeom(k: int, r: int, n: int = 8) -> Fraction:
    """Exact probability that r draws without replacement from n (with k successes) yield 0 successes."""
    if r == 0:
        return Fraction(1)
    if n - k < r:
        return Fraction(0)
    return Fraction(math.comb(n - k, r), math.comb(n, r))


def portfolio_per_problem_probs(
    arm_vecs: dict[str, list[int]], allocation: tuple[tuple[str, int], ...]
) -> list[Fraction]:
    total_r = sum(r for _, r in allocation)
    _require(total_r == 8, f"expected total rollout budget 8, got {total_r}")
    n_prob = len(next(iter(arm_vecs.values())))
    # Precompute fail_prob[r][k] for speed
    fail_table = {r: [_fail_prob_hypergeom(k, r, 8) for k in range(9)] for _, r in allocation}
    probs: list[Fraction] = []
    for i in range(n_prob):
        p_fail = Fraction(1)
        for arm, r in allocation:
            p_fail *= fail_table[r][arm_vecs[arm][i]]
        probs.append(Fraction(1) - p_fail)
    return probs


def _frac_to_pct_str(f: Fraction, decimals: int = 4) -> str:
    """Exact decimal percentage string using pure integer rounding (zero floats)."""
    scale = 10 ** (decimals + 2)
    # Round half-to-even via exact integer arithmetic
    num = f.numerator * scale
    den = f.denominator
    neg = num < 0
    num = abs(num)
    q, rem = divmod(num, den)
    twice_rem = 2 * rem
    if twice_rem > den or (twice_rem == den and (q & 1)):
        q += 1
    int_part, frac_part = divmod(q, 10 ** decimals)
    sign = "-" if neg and q != 0 else ""
    return f"{sign}{int_part}.{frac_part:0{decimals}d}%"


def _frac_to_pp_str(f: Fraction, decimals: int = 4) -> str:
    s = _frac_to_pct_str(f, decimals=decimals)[:-1]
    return ("+" + s if f > 0 else s) + " pp"


def _frac_to_dec_str(f: Fraction, decimals: int = 6) -> str:
    """Exact decimal string using pure integer half-to-even rounding (zero floats)."""
    scale = 10 ** decimals
    num = f.numerator * scale
    den = f.denominator
    neg = num < 0
    num = abs(num)
    q, rem = divmod(num, den)
    if 2 * rem > den or (2 * rem == den and (q & 1)):
        q += 1
    int_part, frac_part = divmod(q, scale)
    sign = "-" if neg and q != 0 else ""
    return f"{sign}{int_part}.{frac_part:0{decimals}d}"


def paired_sign_flip_exact(
    p_port: list[Fraction], p_ref: list[Fraction], *, num_perms: int = 4000, seed: int = 20261207
) -> dict[str, Any]:
    """Exact paired two-sided sign-flip permutation test in pure integer arithmetic (zero floats)."""
    _require(len(p_port) == len(p_ref), "length mismatch")
    diffs = [a - b for a, b in zip(p_port, p_ref)]
    # Clear common denominator across all diffs so permutation loop uses pure Python ints
    lcm_den = 1
    for d in diffs:
        lcm_den = math.lcm(lcm_den, d.denominator)
    int_diffs = [d.numerator * (lcm_den // d.denominator) for d in diffs]
    nonzero = [x for x in int_diffs if x != 0]
    obs_sum = sum(int_diffs)
    abs_obs = abs(obs_sum)
    rng = random.Random(seed)
    exceed = 0
    for _ in range(num_perms):
        s = 0
        for x in nonzero:
            if rng.getrandbits(1):
                s += x
            else:
                s -= x
        if abs(s) >= abs_obs:
            exceed += 1
    p_val = Fraction(exceed + 1, num_perms + 1)
    mean_diff = sum(diffs, Fraction(0)) / len(diffs)
    pos_theorems = sum(1 for d in diffs if d > 0)
    neg_theorems = sum(1 for d in diffs if d < 0)
    return {
        "delta_q": str(mean_diff),
        "delta_pp": _frac_to_pp_str(mean_diff, 4),
        "wins_gt_ref": pos_theorems,
        "losses_lt_ref": neg_theorems,
        "ties": len(diffs) - pos_theorems - neg_theorems,
        "exceedances": exceed,
        "B": num_perms,
        "p_two_sided_q": str(p_val),
        "p_two_sided_dec": _frac_to_dec_str(p_val, 6),
    }


def run_analysis(artifacts_dir: Path, num_perms: int = 4000, seed: int = 20261207) -> dict[str, Any]:
    ref_ids, arm_vecs, source_shas = load_all_arms(artifacts_dir)
    n_prob = len(ref_ids)
    arms = list(EXPECTED_ARM_TOTALS.keys())

    # Single-arm exact baselines (at K=8 and K=1)
    single_probs: dict[str, list[Fraction]] = {}
    single_summary: dict[str, dict[str, Any]] = {}
    for arm in arms:
        p8_vec = portfolio_per_problem_probs(arm_vecs, ((arm, 8),))
        single_probs[arm] = p8_vec
        mean_p8 = sum(p8_vec, Fraction(0)) / n_prob
        mean_p1 = Fraction(sum(arm_vecs[arm]), 8 * n_prob)
        single_summary[arm] = {
            "pass8_q": str(mean_p8),
            "pass8_pct": _frac_to_pct_str(mean_p8, 4),
            "pass8_solved": sum(1 for k in arm_vecs[arm] if k >= 1),
            "attempt_rate_q": str(mean_p1),
            "attempt_rate_pct": _frac_to_pct_str(mean_p1, 4),
            "total_accepted": sum(arm_vecs[arm]),
        }

    # 1. All 36 equal-budget 2x4 pairs (4 + 4 = 8 rollouts)
    all_2x4: list[dict[str, Any]] = []
    pair_probs_44: dict[tuple[str, str], list[Fraction]] = {}
    for m1, m2 in combinations(arms, 2):
        p_vec = portfolio_per_problem_probs(arm_vecs, ((m1, 4), (m2, 4)))
        pair_probs_44[(m1, m2)] = p_vec
        mean_p = sum(p_vec, Fraction(0)) / n_prob
        union_k16 = sum(1 for i in range(n_prob) if arm_vecs[m1][i] >= 1 or arm_vecs[m2][i] >= 1)
        all_2x4.append(
            {
                "pair": [m1, m2],
                "allocation": f"{m1}:4+{m2}:4",
                "expected_pass8_q": str(mean_p),
                "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                "delta_vs_B4_q": str(mean_p - Fraction(122, 200)),
                "delta_vs_B4_pp": _frac_to_pp_str(mean_p - Fraction(122, 200), 4),
                "delta_vs_A0_q": str(mean_p - Fraction(116, 200)),
                "delta_vs_A0_pp": _frac_to_pp_str(mean_p - Fraction(116, 200), 4),
                "unconstrained_16roll_union_solved": union_k16,
                "unconstrained_16roll_union_pct": _frac_to_pct_str(Fraction(union_k16, n_prob), 2),
                "_mean_p": mean_p,
            }
        )
    all_2x4.sort(key=lambda x: (-x["_mean_p"], x["pair"]))

    # Paired exact tests on pre-committed focal pairs + top-1 pair (with Holm-36 disclosure!)
    focal_2x4_tests: list[dict[str, Any]] = []
    for idx, (m1, m2) in enumerate(PRECOMMITTED_PAIRS):
        key = (m1, m2) if (m1, m2) in pair_probs_44 else (m2, m1)
        p_vec = pair_probs_44[key]
        mean_p = sum(p_vec, Fraction(0)) / n_prob
        vs_b4 = paired_sign_flip_exact(p_vec, single_probs["B4"], num_perms=num_perms, seed=seed + 100 + idx)
        vs_a0 = paired_sign_flip_exact(p_vec, single_probs["A0"], num_perms=num_perms, seed=seed + 200 + idx)
        vs_b4["p_two_sided_dec"] = _frac_to_dec_str(Fraction(vs_b4["p_two_sided_q"]), 6)
        vs_a0["p_two_sided_dec"] = _frac_to_dec_str(Fraction(vs_a0["p_two_sided_q"]), 6)
        # Also sweep all (r1, r2) splits r1 in 1..7 for this focal pair
        split_sweep: dict[str, str] = {}
        best_split = (4, 4)
        best_split_val = mean_p
        for r1 in range(1, 8):
            r2 = 8 - r1
            sv = sum(portfolio_per_problem_probs(arm_vecs, ((m1, r1), (m2, r2))), Fraction(0)) / n_prob
            split_sweep[f"{r1}+{r2}"] = _frac_to_pct_str(sv, 4)
            if sv > best_split_val:
                best_split_val = sv
                best_split = (r1, r2)
        focal_2x4_tests.append(
            {
                "pair": [m1, m2],
                "expected_pass8_q": str(mean_p),
                "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                "vs_B4": vs_b4,
                "vs_A0": vs_a0,
                "best_split": f"{m1}:{best_split[0]}+{m2}:{best_split[1]}",
                "best_split_pct": _frac_to_pct_str(best_split_val, 4),
                "split_sweep": split_sweep,
            }
        )

    # Top-1 over all 36 pairs with honest Holm-36 multiplier check
    top_pair = tuple(all_2x4[0]["pair"])
    top_p_vec = pair_probs_44[top_pair]
    top_vs_b4 = paired_sign_flip_exact(top_p_vec, single_probs["B4"], num_perms=num_perms, seed=seed + 501)
    top_vs_a0 = paired_sign_flip_exact(top_p_vec, single_probs["A0"], num_perms=num_perms, seed=seed + 502)
    top_vs_b4["p_two_sided_dec"] = _frac_to_dec_str(Fraction(top_vs_b4["p_two_sided_q"]), 6)
    top_vs_a0["p_two_sided_dec"] = _frac_to_dec_str(Fraction(top_vs_a0["p_two_sided_q"]), 6)
    p_holm_b4 = min(Fraction(1), Fraction(top_vs_b4["p_two_sided_q"]) * 36)
    p_holm_a0 = min(Fraction(1), Fraction(top_vs_a0["p_two_sided_q"]) * 36)
    top_vs_b4["p_holm36_q"] = str(p_holm_b4)
    top_vs_b4["p_holm36_dec"] = _frac_to_dec_str(p_holm_b4, 6)
    top_vs_a0["p_holm36_q"] = str(p_holm_a0)
    top_vs_a0["p_holm36_dec"] = _frac_to_dec_str(p_holm_a0, 6)

    # 2. All C(9,4)=126 equal-budget 4x2 portfolios (2+2+2+2 = 8 rollouts)
    all_4x2: list[dict[str, Any]] = []
    quad_probs: dict[tuple[str, ...], list[Fraction]] = {}
    for quad in combinations(arms, 4):
        p_vec = portfolio_per_problem_probs(arm_vecs, tuple((m, 2) for m in quad))
        quad_probs[quad] = p_vec
        mean_p = sum(p_vec, Fraction(0)) / n_prob
        all_4x2.append(
            {
                "quad": list(quad),
                "expected_pass8_q": str(mean_p),
                "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                "delta_vs_B4_pp": _frac_to_pp_str(mean_p - Fraction(122, 200), 4),
                "delta_vs_A0_pp": _frac_to_pp_str(mean_p - Fraction(116, 200), 4),
                "_mean_p": mean_p,
            }
        )
    all_4x2.sort(key=lambda x: (-x["_mean_p"], x["quad"]))

    focal_4x2_tests: list[dict[str, Any]] = []
    for idx, quad in enumerate(PRECOMMITTED_QUADS):
        # Match tuple ordering in combinations(arms, 4)
        q_key = tuple(a for a in arms if a in quad)
        p_vec = quad_probs[q_key]
        mean_p = sum(p_vec, Fraction(0)) / n_prob
        vs_b4 = paired_sign_flip_exact(p_vec, single_probs["B4"], num_perms=num_perms, seed=seed + 600 + idx)
        vs_a0 = paired_sign_flip_exact(p_vec, single_probs["A0"], num_perms=num_perms, seed=seed + 700 + idx)
        vs_b4["p_two_sided_dec"] = _frac_to_dec_str(Fraction(vs_b4["p_two_sided_q"]), 6)
        vs_a0["p_two_sided_dec"] = _frac_to_dec_str(Fraction(vs_a0["p_two_sided_q"]), 6)
        focal_4x2_tests.append(
            {
                "quad": list(quad),
                "expected_pass8_q": str(mean_p),
                "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                "vs_B4": vs_b4,
                "vs_A0": vs_a0,
            }
        )

    # 3. 8-arm equal-budget 8x1 portfolio (all 8 post-trained + base except A3B, & best 8x1)
    all_8x1: list[dict[str, Any]] = []
    for octuple in combinations(arms, 8):
        p_vec = portfolio_per_problem_probs(arm_vecs, tuple((m, 1) for m in octuple))
        mean_p = sum(p_vec, Fraction(0)) / n_prob
        excluded = [a for a in arms if a not in octuple][0]
        all_8x1.append(
            {
                "excluded_arm": excluded,
                "expected_pass8_q": str(mean_p),
                "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                "delta_vs_B4_pp": _frac_to_pp_str(mean_p - Fraction(122, 200), 4),
                "delta_vs_A0_pp": _frac_to_pp_str(mean_p - Fraction(116, 200), 4),
                "_mean_p": mean_p,
            }
        )
    all_8x1.sort(key=lambda x: (-x["_mean_p"], x["excluded_arm"]))

    # 4. Exhaustive 2-arm asymmetric splits (r1+r2=8, r1 in 1..7; 36*7 = 252 splits)
    #    + 3-arm B4-anchored asymmetric hedges (B4:r0 + m1:r1 + m2:r2 = 8, r0 in 4..6)
    all_asym_2arm: list[dict[str, Any]] = []
    pairs_beating_own_max = 0
    for m1, m2 in combinations(arms, 2):
        own_max = max(Fraction(single_summary[m1]["pass8_q"]), Fraction(single_summary[m2]["pass8_q"]))
        pair_beats_own = False
        for r1 in range(1, 8):
            r2 = 8 - r1
            p_vec = portfolio_per_problem_probs(arm_vecs, ((m1, r1), (m2, r2)))
            mean_p = sum(p_vec, Fraction(0)) / n_prob
            if mean_p > own_max:
                pair_beats_own = True
            all_asym_2arm.append(
                {
                    "allocation": f"{m1}:{r1}+{m2}:{r2}",
                    "arms": [m1, m2],
                    "rolls": [r1, r2],
                    "expected_pass8_q": str(mean_p),
                    "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                    "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                    "delta_vs_B4_q": str(mean_p - Fraction(122, 200)),
                    "delta_vs_B4_pp": _frac_to_pp_str(mean_p - Fraction(122, 200), 4),
                    "delta_vs_A0_pp": _frac_to_pp_str(mean_p - Fraction(116, 200), 4),
                    "_mean_p": mean_p,
                }
            )
        if pair_beats_own:
            pairs_beating_own_max += 1
    all_asym_2arm.sort(key=lambda x: (-x["_mean_p"], x["allocation"]))
    asym_2arm_beating_b4 = [row for row in all_asym_2arm if row["_mean_p"] > Fraction(122, 200)]

    top_asym_2arm_alloc = tuple(zip(all_asym_2arm[0]["arms"], all_asym_2arm[0]["rolls"]))
    top_asym_2arm_vec = portfolio_per_problem_probs(arm_vecs, top_asym_2arm_alloc)
    top_asym_2arm_vs_b4 = paired_sign_flip_exact(
        top_asym_2arm_vec, single_probs["B4"], num_perms=num_perms, seed=seed + 801
    )
    top_asym_2arm_vs_a0 = paired_sign_flip_exact(
        top_asym_2arm_vec, single_probs["A0"], num_perms=num_perms, seed=seed + 802
    )

    other_arms = [a for a in arms if a != "B4"]
    all_asym_3arm_b4: list[dict[str, Any]] = []
    for m1, m2 in combinations(other_arms, 2):
        for r0 in (6, 5, 4):
            rem = 8 - r0
            for r1 in range(1, rem):
                r2 = rem - r1
                alloc = (("B4", r0), (m1, r1), (m2, r2))
                p_vec = portfolio_per_problem_probs(arm_vecs, alloc)
                mean_p = sum(p_vec, Fraction(0)) / n_prob
                all_asym_3arm_b4.append(
                    {
                        "allocation": f"B4:{r0}+{m1}:{r1}+{m2}:{r2}",
                        "arms": ["B4", m1, m2],
                        "rolls": [r0, r1, r2],
                        "expected_pass8_q": str(mean_p),
                        "expected_pass8_pct": _frac_to_pct_str(mean_p, 4),
                        "expected_solved_dec": _frac_to_dec_str(mean_p * n_prob, 4),
                        "delta_vs_B4_q": str(mean_p - Fraction(122, 200)),
                        "delta_vs_B4_pp": _frac_to_pp_str(mean_p - Fraction(122, 200), 4),
                        "delta_vs_A0_pp": _frac_to_pp_str(mean_p - Fraction(116, 200), 4),
                        "_mean_p": mean_p,
                    }
                )
    all_asym_3arm_b4.sort(key=lambda x: (-x["_mean_p"], x["allocation"]))
    top_asym_3arm_alloc = tuple(zip(all_asym_3arm_b4[0]["arms"], all_asym_3arm_b4[0]["rolls"]))
    top_asym_3arm_vec = portfolio_per_problem_probs(arm_vecs, top_asym_3arm_alloc)
    top_asym_3arm_vs_b4 = paired_sign_flip_exact(
        top_asym_3arm_vec, single_probs["B4"], num_perms=num_perms, seed=seed + 901
    )
    top_asym_3arm_vs_a0 = paired_sign_flip_exact(
        top_asym_3arm_vec, single_probs["A0"], num_perms=num_perms, seed=seed + 902
    )

    # Strip private _mean_p keys before JSON serialization
    for lst in (all_2x4, all_4x2, all_8x1, all_asym_2arm, all_asym_3arm_b4):
        for row in lst:
            row.pop("_mean_p", None)

    count_2x4_beat_b4 = sum(1 for row in all_2x4 if Fraction(row["expected_pass8_q"]) > Fraction(122, 200))
    count_4x2_beat_b4 = sum(1 for row in all_4x2 if Fraction(row["expected_pass8_q"]) > Fraction(122, 200))
    count_asym2_beat_b4 = len(asym_2arm_beating_b4)
    count_asym3_beat_b4 = sum(
        1 for row in all_asym_3arm_b4 if Fraction(row["expected_pass8_q"]) > Fraction(122, 200)
    )

    payload: dict[str, Any] = {
        "schema": "aletheia.sgq4.equal_budget_portfolio_exact_q.v1",
        "budget_rollouts_per_theorem": 8,
        "evaluated_theorems": n_prob,
        "permutation_replicates_B": num_perms,
        "permutation_seed": seed,
        "source_artifact_sha256": source_shas,
        "single_arm_baselines": single_summary,
        "summary_counts": {
            "total_2x4_pairs": len(all_2x4),
            "pairs_2x4_strictly_beating_B4": count_2x4_beat_b4,
            "total_4x2_quads": len(all_4x2),
            "quads_4x2_strictly_beating_B4": count_4x2_beat_b4,
            "total_asym_2arm_splits": len(all_asym_2arm),
            "asym_2arm_splits_strictly_beating_B4": count_asym2_beat_b4,
            "pairs_beating_own_single_arm_max": pairs_beating_own_max,
            "total_asym_3arm_b4_hedges": len(all_asym_3arm_b4),
            "asym_3arm_b4_hedges_strictly_beating_B4": count_asym3_beat_b4,
            "top_2x4_pair": all_2x4[0],
            "top_2x4_tests": {"vs_B4": top_vs_b4, "vs_A0": top_vs_a0},
            "top_4x2_quad": all_4x2[0],
            "top_8x1_octuple": all_8x1[0],
            "top_asym_2arm": all_asym_2arm[0],
            "top_asym_2arm_tests": {"vs_B4": top_asym_2arm_vs_b4, "vs_A0": top_asym_2arm_vs_a0},
            "top_asym_3arm_b4": all_asym_3arm_b4[0],
            "top_asym_3arm_b4_tests": {"vs_B4": top_asym_3arm_vs_b4, "vs_A0": top_asym_3arm_vs_a0},
        },
        "precommitted_focal_2x4": focal_2x4_tests,
        "precommitted_focal_4x2": focal_4x2_tests,
        "top_10_2x4_pairs": all_2x4[:10],
        "bottom_3_2x4_pairs": all_2x4[-3:],
        "top_10_4x2_quads": all_4x2[:10],
        "all_9_8x1_octuples": all_8x1,
        "asym_2arm_splits_beating_B4": asym_2arm_beating_b4,
        "top_5_asym_3arm_b4_hedges": all_asym_3arm_b4[:5],
    }
    raw = json.dumps(payload, indent=2, sort_keys=True)
    payload["payload_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Exact-Q hypergeometric equal-budget multi-LoRA portfolio verifier.")
    ap.add_argument(
        "--artifacts-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "artifacts",
        help="Path to studies/siligoedel-qwen4/artifacts/",
    )
    ap.add_argument("--out", type=Path, default=None, help="Optional output JSON receipt path.")
    ap.add_argument("--perms", type=int, default=4000, help="Paired sign-flip permutation replicates.")
    ap.add_argument("--seed", type=int, default=20261207, help="Deterministic RNG seed.")
    args = ap.parse_args(argv)
    payload = run_analysis(args.artifacts_dir, num_perms=args.perms, seed=args.seed)
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
