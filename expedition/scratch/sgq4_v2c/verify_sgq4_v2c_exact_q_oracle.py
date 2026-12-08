#!/usr/bin/env python3
"""Independent Clean-Room Exact-Q (fractions.Fraction) Oracle for EXP-SGQ4-V2C.

Independently verifies (zero floats in exact algebraic proofs, zero bare asserts):
  1. Naive Dr.GRPO 0/8 binary inversion over {-1/2, 0}^8:
       - Exactly 254/256 groups strictly invert wrong proofs (A_wrong > 0)
       - Peak single wrong-proof advantage = +7/16 (7 tampers + 1 wrong)
       - Peak total spurious wrong-proof advantage sum = +1 (k=4 tampers + 4 wrong)
  2. Exhaustive 3^8 = 6,561 ternary sign-preservation check over {-1/2, 0, 1}^8
     matching Foundation-0/math0#82 AdvantageSignPreservation.lean (62393cc8c158):
       - Asymmetric-clip A_safe = min(0, r - mean) for r <= 0, (r - mean) for r > 0
       - 0/6,561 non-positive sign inversions AND 0/6,561 mixed-pass positivity failures
       - Cross-checked bit-for-bit against sgq4_v2c_core.compute_asym_clip_dr_grpo_advantages
  3. Multi-mode AST-dedup rational reward family {-1/2, 0, 1/2, 1}^4 (256 patterns):
       - 0/256 non-positive inversions and strict positivity on all dominant winners
  4. 10%/5% Epoch Anchor Difficulty Filter invariants (exact quotas, empty strata,
     permutation invariance, canonical tie-breaking, zero-variance batch guard)
  5. Cascade-2 MOPD exact-Q token advantage, truncated IS [1/2, 2] witness
     [0, 1/2, 1, 3/2, 2, 0], DetReduce-TSD r_t == 1 parity (ESS == 1), and
     permutation-invariant fixed-point sum reduction.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from sgq4_v2c_core import (
    OUTCOME_HONEST_FAIL,
    OUTCOME_PENALIZED,
    OUTCOME_VALID,
    STUDY_ID_V2C,
    SGQ4V2CError,
    canonical_json_bytes,
    check_batch_variance_guard,
    compute_asym_clip_dr_grpo_advantages,
    compute_cascade2_mopd_token_advantages,
    detreduce_tsd_sum,
    dumps_pretty_json_lf,
    epoch_anchor_difficulty_filter,
    sha256_bytes,
)


def _check(cond: bool, code: str, msg: str) -> None:
    if not bool(cond):
        raise SGQ4V2CError(code, msg)


def _fstr(x: Fraction) -> str:
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def _asym_clip_exact_q(r: Fraction, mean_r: Fraction) -> Fraction:
    return min(Fraction(0), r - mean_r) if r <= 0 else (r - mean_r)


def suite_1_binary_0_of_8_inversion() -> dict[str, Any]:
    """Exhaustive 2^8 = 256 exact-Q check of {-1/2, 0}^8 naive vs asymmetric-clip Dr.GRPO."""
    half_neg = Fraction(-1, 2)
    zero = Fraction(0)

    naive_inverted_groups = 0
    asym_inverted_groups = 0
    max_single_wrong_adv = Fraction(0)
    max_total_wrong_adv_sum = Fraction(0)
    max_sum_k_values: list[int] = []
    core_exact_matches = 0

    for pattern in itertools.product((half_neg, zero), repeat=8):
        mu = sum(pattern, Fraction(0)) / 8
        raw_advs = [r - mu for r in pattern]
        safe_advs = [_asym_clip_exact_q(r, mu) for r in pattern]

        wrong_pos = [a for r, a in zip(pattern, raw_advs, strict=True) if r == zero and a > zero]
        if wrong_pos:
            naive_inverted_groups += 1
            for a in wrong_pos:
                if a > max_single_wrong_adv:
                    max_single_wrong_adv = a
            tot_w = sum(wrong_pos, Fraction(0))
            if tot_w > max_total_wrong_adv_sum:
                max_total_wrong_adv_sum = tot_w
                max_sum_k_values = [sum(1 for r in pattern if r == half_neg)]
            elif tot_w == max_total_wrong_adv_sum and tot_w > 0:
                k_val = sum(1 for r in pattern if r == half_neg)
                if k_val not in max_sum_k_values:
                    max_sum_k_values.append(k_val)

        if any(r <= zero and a > zero for r, a in zip(pattern, safe_advs, strict=True)):
            asym_inverted_groups += 1

        # Cross-check against sgq4_v2c_core on all 256 binary patterns (exact dyadic floats!)
        outcomes = [OUTCOME_PENALIZED if r == half_neg else OUTCOME_HONEST_FAIL for r in pattern]
        proofs = [""] * 8
        res = compute_asym_clip_dr_grpo_advantages(outcomes, proofs, tamper_penalty=-0.5, dedup_exponent=0.0, use_detreduce=True)
        for a_ref, a_impl in zip(safe_advs, res["advantages"], strict=True):
            _check(Fraction(a_impl) == a_ref, "ERR_ORACLE_S1_MISMATCH", f"Core mismatch: {a_impl} != {a_ref}")
        core_exact_matches += 1

    _check(naive_inverted_groups == 254, "ERR_ORACLE_S1_NAIVE_CNT", f"Expected 254/256, got {naive_inverted_groups}")
    _check(asym_inverted_groups == 0, "ERR_ORACLE_S1_ASYM_CNT", f"Expected 0/256, got {asym_inverted_groups}")
    _check(max_single_wrong_adv == Fraction(7, 16), "ERR_ORACLE_S1_MAX_SINGLE", f"Expected 7/16, got {max_single_wrong_adv}")
    _check(max_total_wrong_adv_sum == Fraction(1), "ERR_ORACLE_S1_MAX_SUM", f"Expected 1, got {max_total_wrong_adv_sum}")
    _check(max_sum_k_values == [4], "ERR_ORACLE_S1_PEAK_K", f"Expected peak k=[4], got {max_sum_k_values}")
    _check(core_exact_matches == 256, "ERR_ORACLE_S1_CORE_CNT", f"Expected 256 matches, got {core_exact_matches}")

    return {
        "suite": "S1_BINARY_0_OF_8_EXACT_Q",
        "status": "PASS",
        "total_binary_groups": 256,
        "naive_inverted_groups": naive_inverted_groups,
        "asym_clip_inverted_groups": asym_inverted_groups,
        "max_single_wrong_adv_exact": _fstr(max_single_wrong_adv),
        "max_total_wrong_adv_sum_exact": _fstr(max_total_wrong_adv_sum),
        "peak_sum_tamper_count_k": max_sum_k_values,
        "core_dyadic_exact_matches": core_exact_matches,
    }


def suite_2_ternary_6561_sign_preservation() -> dict[str, Any]:
    """Exhaustive 3^8 = 6,561 exact-Q verification over {-1/2, 0, 1}^8 matching math0#82."""
    half_neg = Fraction(-1, 2)
    zero = Fraction(0)
    one = Fraction(1)

    total_groups = 0
    nonpos_violations = 0
    mixed_pass_violations = 0
    naive_inverted_ternary = 0
    core_checked = 0

    for pattern in itertools.product((half_neg, zero, one), repeat=8):
        total_groups += 1
        mu = sum(pattern, Fraction(0)) / 8
        raw_advs = [r - mu for r in pattern]
        safe_advs = [_asym_clip_exact_q(r, mu) for r in pattern]
        is_mixed_for_one = any(x < one for x in pattern)

        if any(r <= zero and a > zero for r, a in zip(pattern, raw_advs, strict=True)):
            naive_inverted_ternary += 1

        group_nonpos_bad = False
        group_pass_bad = False
        for r, a_s in zip(pattern, safe_advs, strict=True):
            if r <= zero and a_s > zero:
                group_nonpos_bad = True
            if r == one and is_mixed_for_one and a_s <= zero:
                group_pass_bad = True
        if group_nonpos_bad:
            nonpos_violations += 1
        if group_pass_bad:
            mixed_pass_violations += 1

        # Cross-check ALL 6,561 ternary patterns against sgq4_v2c_core (exact dyadic floats for G=8!)
        outcomes = [
            OUTCOME_PENALIZED if r == half_neg else (OUTCOME_VALID if r == one else OUTCOME_HONEST_FAIL)
            for r in pattern
        ]
        proofs = [f"p_{i}" if o == OUTCOME_VALID else "" for i, o in enumerate(outcomes)]
        res = compute_asym_clip_dr_grpo_advantages(outcomes, proofs, tamper_penalty=-0.5, dedup_exponent=0.0, use_detreduce=True)
        for a_ref, a_impl in zip(safe_advs, res["advantages"], strict=True):
            _check(Fraction(a_impl) == a_ref, "ERR_ORACLE_S2_CORE_MISMATCH", f"Core mismatch on {pattern}: {a_impl} != {a_ref}")
        core_checked += 1

    _check(total_groups == 6561, "ERR_ORACLE_S2_TOTAL", f"Expected 6561, got {total_groups}")
    _check(nonpos_violations == 0, "ERR_ORACLE_S2_NONPOS", f"Nonpos violations: {nonpos_violations}")
    _check(mixed_pass_violations == 0, "ERR_ORACLE_S2_PASS", f"Mixed pass violations: {mixed_pass_violations}")
    _check(core_checked == 6561, "ERR_ORACLE_S2_CORE_CNT", f"Expected 6561 core checks, got {core_checked}")

    return {
        "suite": "S2_TERNARY_6561_EXACT_Q",
        "status": "PASS",
        "total_ternary_groups": total_groups,
        "naive_inverted_ternary_groups": naive_inverted_ternary,
        "asym_clip_nonpos_violations": nonpos_violations,
        "asym_clip_mixed_pass_violations": mixed_pass_violations,
        "total_violations": nonpos_violations + mixed_pass_violations,
        "core_dyadic_exact_matches": core_checked,
    }


def suite_3_multimode_ast_dedup_exact_q() -> dict[str, Any]:
    """Exhaustive 4^4 = 256 check over {-1/2, 0, 1/2, 1}^4 representing AST-dedup multiplicities."""
    alphabet = (Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1))
    nonpos_viols = 0
    dominant_winner_viols = 0

    for pattern in itertools.product(alphabet, repeat=4):
        mu = sum(pattern, Fraction(0)) / 4
        max_r = max(pattern)
        is_mixed = any(x < max_r for x in pattern)
        for r in pattern:
            a_s = _asym_clip_exact_q(r, mu)
            if r <= 0 and a_s > 0:
                nonpos_viols += 1
            if r > 0 and r == max_r and is_mixed and a_s <= 0:
                dominant_winner_viols += 1

    _check(nonpos_viols == 0, "ERR_ORACLE_S3_NONPOS", f"Nonpos violations: {nonpos_viols}")
    _check(dominant_winner_viols == 0, "ERR_ORACLE_S3_DOM", f"Dominant winner violations: {dominant_winner_viols}")
    return {
        "suite": "S3_MULTIMODE_DEDUP_EXACT_Q",
        "status": "PASS",
        "total_patterns": 256,
        "nonpos_violations": nonpos_viols,
        "dominant_winner_violations": dominant_winner_viols,
    }


def suite_4_epoch_anchor_filter_invariants() -> dict[str, Any]:
    """Verify exact 10%/5% quotas, empty strata, permutation invariance & zero-variance guard."""
    pool: list[dict[str, Any]] = []
    for i in range(100):
        pool.append({"record_id": f"hard_{i:03d}", "prev_solved_count": 0})
    for i in range(100):
        pool.append({"record_id": f"easy_{i:03d}", "prev_solved_count": 8})
    for i in range(25):
        pool.append({"record_id": f"front_{i:03d}", "prev_solved_count": (i % 7) + 1})
    for i in range(10):
        pool.append({"record_id": f"unseen_{i:03d}", "prev_solved_count": None})

    out_fwd = epoch_anchor_difficulty_filter(pool, epoch_idx=3, seed=20261208, hard_anchor_rate=0.10, easy_anchor_rate=0.05)
    out_rev = epoch_anchor_difficulty_filter(list(reversed(pool)), epoch_idx=3, seed=20261208, hard_anchor_rate=0.10, easy_anchor_rate=0.05)

    _check(out_fwd["selected_counts"]["hard_0_of_g"] == 10, "ERR_ORACLE_S4_HARD", "Expected exactly 10/100 hard anchors")
    _check(out_fwd["selected_counts"]["easy_g_of_g"] == 5, "ERR_ORACLE_S4_EASY", "Expected exactly 5/100 easy anchors")
    _check(out_fwd["selected_counts"]["frontier"] == 25, "ERR_ORACLE_S4_FRONT", "Expected 25/25 frontier retained")
    _check(out_fwd["selected_counts"]["unseen"] == 10, "ERR_ORACLE_S4_UNSEEN", "Expected 10/10 unseen retained")
    _check(out_fwd["selected_record_ids"] == out_rev["selected_record_ids"], "ERR_ORACLE_S4_PERM", "Filter not permutation-invariant")

    # Empty pool & empty strata checks
    out_empty = epoch_anchor_difficulty_filter([], epoch_idx=0, seed=20261208)
    _check(out_empty["empty_pool"] is True and out_empty["selected_counts"]["total"] == 0, "ERR_ORACLE_S4_EMPTY", "Empty pool failed")

    # Zero-variance batch guard check
    degen_groups = [
        compute_asym_clip_dr_grpo_advantages([OUTCOME_HONEST_FAIL] * 8, [""] * 8),
        compute_asym_clip_dr_grpo_advantages([OUTCOME_VALID] * 8, ["rfl"] * 8),
    ]
    zvg = check_batch_variance_guard(degen_groups)
    _check(zvg["zero_variance_batch"] is True and zvg["should_skip_optimizer_step"] is True, "ERR_ORACLE_S4_ZVG", "Zero-variance guard failed")

    return {
        "suite": "S4_EPOCH_ANCHOR_10_5_FILTER",
        "status": "PASS",
        "hard_selected_of_100": out_fwd["selected_counts"]["hard_0_of_g"],
        "easy_selected_of_100": out_fwd["selected_counts"]["easy_g_of_g"],
        "frontier_selected_of_25": out_fwd["selected_counts"]["frontier"],
        "unseen_selected_of_10": out_fwd["selected_counts"]["unseen"],
        "permutation_invariant": True,
        "empty_pool_safe": True,
        "zero_variance_batch_guarded": True,
    }


def suite_5_mopd_and_detreduce_tsd() -> dict[str, Any]:
    """Verify Cascade-2 MOPD exact-Q IS window [1/2, 2], dense a_t math & DetReduce-TSD sum invariance."""
    eps_lo, eps_hi = Fraction(1, 2), Fraction(2)
    test_ratios = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2)]
    exact_weights = [r if (eps_lo <= r <= eps_hi) else Fraction(0) for r in test_ratios]
    expected_w = [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(0)]
    _check(exact_weights == expected_w, "ERR_ORACLE_S5_IS_WINDOW", f"Unexpected IS weights: {exact_weights}")
    _check(exact_weights[2] == Fraction(1), "ERR_ORACLE_S5_TSD_ONE", "DetReduce-TSD r_t=1 must yield w_t=1")

    # Exact dyadic MOPD advantage verification: a_t = log pi^dom - log pi^train
    dom_lp = [-0.25, -0.5, -1.0, -4.5]
    tr_lp = [-0.75, -0.5, -0.25, -0.5]
    expected_raw_a = [Fraction(1, 2), Fraction(0), Fraction(-3, 4), Fraction(-4)]
    expected_clip_a = [Fraction(1, 2), Fraction(0), Fraction(-3, 4), Fraction(-2)]  # clip=2.0
    mopd_out = compute_cascade2_mopd_token_advantages(
        dom_lp,
        tr_lp,
        tr_lp,  # exact DetReduce-TSD parity: inf == train
        scalar_rlvr_advantage=0.5,
        mopd_weight=0.25,
        mopd_adv_clip=2.0,
        kl_anchor_logp=tr_lp,
        detreduce_tsd_enabled=True,
    )
    for exp_r, got_r in zip(expected_raw_a, mopd_out["raw_mopd_advantages"], strict=True):
        _check(Fraction(got_r) == exp_r, "ERR_ORACLE_S5_RAW_A", f"MOPD raw a_t mismatch: {got_r} != {exp_r}")
    for exp_c, got_c in zip(expected_clip_a, mopd_out["clipped_mopd_advantages"], strict=True):
        _check(Fraction(got_c) == exp_c, "ERR_ORACLE_S5_CLIP_A", f"MOPD clip a_t mismatch: {got_c} != {exp_c}")
    _check(mopd_out["is_stats"]["clipped_total_count"] == 0, "ERR_ORACLE_S5_ZERO_CLIP", "DetReduce-TSD must have 0 clipped tokens")
    _check(Fraction(mopd_out["is_stats"]["ess_ratio"]) == Fraction(1), "ERR_ORACLE_S5_ESS", "DetReduce-TSD ESS must equal 1")
    _check(Fraction(mopd_out["mean_kl_k3_to_anchor"]) == Fraction(0), "ERR_ORACLE_S5_KL0", "Self-anchor KL must equal 0")

    # DetReduce-TSD order-invariance across catastrophic-cancellation permutations
    vec = [1e6, 0.25, -1e6, 0.125, -0.375, 0.0625]
    ref_sum = detreduce_tsd_sum(vec)
    _check(Fraction(ref_sum) == Fraction(1, 16), "ERR_ORACLE_S5_SUM_EXACT", f"Expected 1/16, got {ref_sum}")
    for perm in itertools.islice(itertools.permutations(vec), 60):
        _check(detreduce_tsd_sum(perm) == ref_sum, "ERR_ORACLE_S5_PERM_SUM", "DetReduce-TSD sum not permutation-invariant")

    return {
        "suite": "S5_CASCADE2_MOPD_AND_DETREDUCE_TSD",
        "status": "PASS",
        "is_window_exact_witness": [_fstr(w) for w in exact_weights],
        "detreduce_tsd_parity_ess": "1",
        "detreduce_tsd_clipped_tokens": 0,
        "detreduce_tsd_cancellation_sum_exact": _fstr(Fraction(ref_sum)),
        "detreduce_tsd_permutations_checked": 60,
    }


def run_all_oracle_suites(cert_out: Path | None = None) -> dict[str, Any]:
    suites = [
        suite_1_binary_0_of_8_inversion(),
        suite_2_ternary_6561_sign_preservation(),
        suite_3_multimode_ast_dedup_exact_q(),
        suite_4_epoch_anchor_filter_invariants(),
        suite_5_mopd_and_detreduce_tsd(),
    ]
    core = {
        "schema": "sgq4_v2c_exact_q_oracle_cert.v1",
        "study_id": STUDY_ID_V2C,
        "math0_pr82_ref": "Foundation-0/math0#82@62393cc8c1588f623675d7f713fe9fe5fcda5feb",
        "all_passed": all(s["status"] == "PASS" for s in suites),
        "suites_passed": sum(1 for s in suites if s["status"] == "PASS"),
        "suites_total": len(suites),
        "suites": suites,
    }
    cert = dict(core)
    cert["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    if cert_out is not None:
        cert_out.write_text(dumps_pretty_json_lf(cert), encoding="utf-8", newline="\n")
    return cert


def main() -> int:
    cert_path = _THIS_DIR / "v2c_exact_q_oracle_cert.json"
    cert = run_all_oracle_suites(cert_out=cert_path)
    print(dumps_pretty_json_lf(cert))
    return 0 if cert["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
