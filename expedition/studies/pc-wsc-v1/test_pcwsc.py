#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 Amendment): Comprehensive Unit + R1-R5 Adversarial Verification & Planted-Fault Suite.

Zero bare asserts (uses explicit require_ok / fail-closed assertions).
Includes 24 domain-valid R5 planted-fault mutants proving every kill gate KG-1..KG-6 and
every P0-1 / P1-1..P1-12 / P2-8 regression rejects real violations with specific semantic codes.
"""

from __future__ import annotations

import copy
import inspect
import pathlib
import sys
import tempfile
import unittest
from fractions import Fraction
from typing import Any

import numpy as np

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_compiler import (
    HAD163_F64,
    build_apriori_cal_cert,
    build_causal_sparse_mask,
    build_layer_cert_dict,
    build_nullspace_projector_from_gram,
    build_spectral_whitener,
    compute_actgram_block16_gains,
    compute_bit_budget,
    compute_dual_gram,
    compute_identity_actgram_gains,
    compute_participation_ratio,
    compute_rho_star_decision,
    evaluate_cert_against_eval,
    exact_paired_permutation_p,
    exact_wilcoxon_signed_rank_p,
    quantize_matrix_feistel_viterbi,
    random_block16_orthogonal_from_seed,
    rot_block16_gram,
    rot_block16_right,
    unrot_block16_right,
)
from pcwsc_oracle import (
    PCWSCOracleError,
    canonical_json_bytes,
    exact_effective_bpw,
    exact_rho_star,
    require_ok,
    run_tier0_exact_oracle,
    sha256_hex,
    strict_json_loads_exact,
    verify_layer_cert_exact,
)
from pcwsc_verify import (
    _strict_json_eq,
    audit_lean_source_static,
    audit_python_hygiene_and_oracle_ast,
    evaluate_verdict_from_artifacts,
    strict_load_json_file,
    verify_emitted_cert_matches_manifest,
)

EXPECTED_R5_MUTANTS = 24


def _valid_base_cert(b_bits: int = 2, layer_id: int = 7) -> dict[str, Any]:
    k_cols = 960
    return {
        "layer_id": layer_id,
        "m_rows": 960,
        "k_cols": k_cols,
        "b_bits": b_bits,
        "scale_bits": 16,
        "extra_bits": 0,
        "nominal_row_bits": k_cols * b_bits + 16,
        "max_biased_weight": 109,
        "emp_drift_num": 100,
        "emp_drift_den": 1000,
        "cert_bound_num": 180,
        "cert_bound_den": 1000,
        "slack_cap_num": 3,
        "slack_cap_den": 1,
        "band_certs": [
            {
                "lam_bar_num": 10,
                "edit_energy_num": 0,
                "quant_energy_num": 6,
                "young_p": 1,
                "young_q": 1,
                "band_bound_num": 60,
            },
            {
                "lam_bar_num": 3,
                "edit_energy_num": 5,
                "quant_energy_num": 15,
                "young_p": 1,
                "young_q": 2,
                "band_bound_num": 120,
            },
        ],
    }


def _expect_oracle_error(fn: Any, expected_code: str) -> str:
    try:
        fn()
    except PCWSCOracleError as exc:
        require_ok(
            exc.code == expected_code,
            "R5_WRONG_CODE",
            f"Expected error code {expected_code}, got {exc.code}: {exc.detail}",
        )
        return exc.code
    raise PCWSCOracleError("R5_MUTANT_SURVIVED", f"Mutant survived without raising {expected_code}")


def _valid_verdict_fixture() -> dict[str, Any]:
    """Build a minimal 100%-valid synthetic study fixture that passes ALL KG-1..KG-6 and H1..H4 gates."""
    c2 = _valid_base_cert(b_bits=2, layer_id=32)
    c3 = _valid_base_cert(b_bits=3, layer_id=33)

    prereg = {
        "study_id": "EXP-PC-WSC-V1",
        "schema": "pc_wsc.prereg.v1",
        "law4_novelty_default": "N0",
        "execution_constraints": {"min_lean_theorems": 120, "min_r5_mutants": 12},
        "tiers": {"tier_2a": {"min_layers": 1}},
        "kill_gates": {
            "KG-1": {"id": "KG-1"},
            "KG-2": {"id": "KG-2", "min_synthetic_ratio": 2.0, "min_real_ratio": 1.5},
            "KG-3": {"id": "KG-3", "min_synthetic_snr_db": 2.0, "min_real_ppl_recovery_pct": 5.0},
            "KG-4": {"id": "KG-4", "max_p_value": 0.01},
            "KG-5": {"id": "KG-5", "max_median_slack_ratio": 3.0},
            "KG-6": {"id": "KG-6", "min_r5_mutants": 12},
        },
    }
    amendment = {
        "schema": "pc_wsc.prereg_amendment.v1_1",
        "rss_limit_mib": 2560.0,
        "parent_v1_locks": {"difference_reason": "synthetic fixture"},
        "scope_disclosures": {"v1_prereg_formula_note": "synthetic fixture"},
    }

    def _t1_arm_budget(b_bits: int, extra_bits: int = 0) -> dict[str, Any]:
        m, k = 32, 64
        tot = m * (k * b_bits + 16) + extra_bits
        eff_q = Fraction(tot, m * k)
        return {
            "m_rows": m,
            "k_cols": k,
            "b_bits": b_bits,
            "extra_bits": extra_bits,
            "uncounted_bits": 0,
            "total_bits": tot,
            "effective_bpw_q": f"{eff_q.numerator}/{eff_q.denominator}",
            "benign_mse_mean": 0.2,
            "target_gain_mean": 0.65,
            "target_cosine_mean": 0.96,
            "target_sqnr_db_mean": 16.0,
            "quant_sqnr_db_mean": 12.0,
        }

    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    t1_by_b: dict[str, Any] = {}
    for bk, b_bits in (("2bit", 2), ("3bit", 3)):
        arms_sum: dict[str, Any] = {
            "A0": {"benign_mse_mean": 0.0, "target_gain_mean": 0.0},
            "A3": {"benign_mse_mean": 0.0, "target_gain_mean": 0.63},
        }
        for an in quant_arms:
            arms_sum[an] = _t1_arm_budget(b_bits, extra_bits=64 if an == "A5" else 0)
        arms_sum["A4"]["benign_mse_mean"] = 6.0
        arms_sum["A4"]["target_gain_mean"] = 0.60
        arms_sum["A4"]["target_cosine_mean"] = 0.84
        arms_sum["A4"]["target_sqnr_db_mean"] = 6.0
        arms_sum["A4_feistel"]["benign_mse_mean"] = 1.3
        arms_sum["A4_feistel"]["target_gain_mean"] = 0.54
        arms_sum["A6"]["benign_mse_mean"] = 0.07
        arms_sum["A6"]["target_gain_mean"] = 0.06
        arms_sum["A8"]["benign_mse_mean"] = 0.18
        arms_sum["A8"]["target_gain_mean"] = 0.62
        arms_sum["A8_dual"]["benign_mse_mean"] = 0.35
        arms_sum["A8_dual"]["target_gain_mean"] = 0.64

        p_pass = {"perm": {"p_one_sided": 0.000244}}
        t1_by_b[bk] = {
            "di1_whitening_penalty_rtn_benign_db_mean": 5.0,
            "di1_whitening_penalty_feistel_benign_db_mean": 1.5,
            "di1_rescue_a8_vs_a4_rtn_db_mean": 6.0,
            "di1_rescue_a8_vs_a4_feistel_db_mean": 3.0,
            "di1_rescue_a8dual_vs_a4_rtn_db_mean": 10.0,
            "di1_rescue_a8dual_vs_a4_feistel_db_mean": 5.0,
            "di2_a8_drift_cut_vs_a4_median": 30.0,
            "di2_a8_drift_cut_vs_a7_median": 6.0,
            "di2_a8dual_drift_cut_vs_a4_median": 15.0,
            "di2_a8dual_drift_cut_vs_a7_median": 3.0,
            "di2_a8dual_drift_cut_vs_a4_feistel_median": 3.5,
            "arms_summary": arms_sum,
            "tests": {
                "A8_vs_A4_benign_drift": copy.deepcopy(p_pass),
                "A8_vs_A4_target_gain": copy.deepcopy(p_pass),
                "A8_vs_A4_quant_snr": copy.deepcopy(p_pass),
                "A8_vs_A5_benign_drift": copy.deepcopy(p_pass),
                "A8_vs_A5_quant_snr": copy.deepcopy(p_pass),
                "A8_vs_A6_target_gain": copy.deepcopy(p_pass),
                "A8_vs_A7_benign_drift": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_benign_drift": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_target_gain": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_target_cosine": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_target_sqnr": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_quant_snr": copy.deepcopy(p_pass),
                "A8_dual_vs_A8_target_gain": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_feistel_target_gain": copy.deepcopy(p_pass),
                "A8_dual_vs_A4_feistel_quant_snr": copy.deepcopy(p_pass),
            },
        }

    t1 = {
        "n_seeds": 1,
        "dims": {"n_cal": 512, "n_cal_val": 128, "n_cal_over_k": 8.0, "wishart_8k_satisfied": True},
        "operator_scope": {
            "whitening_operator": "left-side",
            "a7_operator": "G=I Identity-EF",
            "cert_mode": "apriori_split_conformal_cal_only",
        },
        "rho_star_crossover_sweep": [{"tail_frac": 0.1}],
        "all_layer_certs_a8": [copy.deepcopy(c2), copy.deepcopy(c3)],
        "all_layer_certs_a8_dual": [copy.deepcopy(c2), copy.deepcopy(c3)],
        "cert_a8_median_slack_all": 1.8,
        "cert_a8dual_median_slack_all": 1.8,
        "by_bitwidth": t1_by_b,
    }

    def _t2_arm(b_bits: int, extra_bits: int = 0) -> dict[str, Any]:
        m, k = 960, 960
        tot = m * (k * b_bits + 16) + extra_bits
        return {
            "per_layer_budgets": [{
                "m_rows": m, "k_cols": k, "b_bits": b_bits,
                "extra_bits": extra_bits, "uncounted_bits": 0, "total_bits": tot,
            }],
            "total_bits": tot,
            "total_params": m * k,
            "extra_bits_total": extra_bits,
            "uncounted_bits_total": 0,
            "effective_bpw_mean": float(Fraction(tot, m * k)),
            "benign_ppl": 78.0,
            "benign_kl_vs_a0": 0.05,
            "mean_layer_benign_mse": 0.1,
            "per_layer_benign_mse": [0.1],
            "target_steering_gain_vs_a0": 0.08,
        }

    t2_by_b: dict[str, Any] = {}
    for bk, b_bits in (("2bit", 2), ("3bit", 3)):
        arms_t2: dict[str, Any] = {
            "A0": {
                "benign_ppl": 75.0, "rep_pr": 3.0, "rep_pr_whitened": 20.0,
                "rep_margin_at_10": 0.1, "rep_margin_at_10_whitened": 0.5,
            },
            "A3": {"benign_ppl": 75.2, "target_steering_gain_vs_a0": 0.065},
        }
        for an in quant_arms:
            arms_t2[an] = _t2_arm(b_bits, extra_bits=64 if an == "A5" else 0)
        arms_t2["A2_rtn"]["benign_ppl"] = 140.0
        arms_t2["A2_feistel"]["benign_ppl"] = 98.0
        arms_t2["A4"]["benign_ppl"] = 150.0
        arms_t2["A4"]["benign_kl_vs_a0"] = 0.5
        arms_t2["A4"]["mean_layer_benign_mse"] = 0.5
        arms_t2["A4"]["per_layer_benign_mse"] = [0.5]
        arms_t2["A4"]["target_steering_gain_vs_a0"] = 0.04
        arms_t2["A4_feistel"]["benign_ppl"] = 95.0
        arms_t2["A6"]["target_steering_gain_vs_a0"] = 0.01
        arms_t2["A7"]["benign_ppl"] = 85.0
        arms_t2["A7"]["benign_kl_vs_a0"] = 0.09
        arms_t2["A8"]["benign_ppl"] = 78.0
        arms_t2["A8"]["mean_layer_benign_mse"] = 0.1
        arms_t2["A8"]["per_layer_benign_mse"] = [0.1]
        arms_t2["A8"]["target_steering_gain_vs_a0"] = 0.09
        arms_t2["A8_dual"]["benign_ppl"] = 78.2
        arms_t2["A8_dual"]["mean_layer_benign_mse"] = 0.1
        arms_t2["A8_dual"]["per_layer_benign_mse"] = [0.1]
        arms_t2["A8_dual"]["target_steering_gain_vs_a0"] = 0.085

        t2_by_b[bk] = {
            "di1_a8_ppl_recovery_pct_vs_a4": 48.0,
            "di1_a8_ppl_recovery_pct_vs_a4_feistel": 18.0,
            "di1_a8dual_ppl_recovery_pct_vs_a4": 47.8,
            "di1_a8dual_ppl_recovery_pct_vs_a4_feistel": 17.7,
            "di2_a8_layer_drift_cut_vs_a4": 5.0,
            "di2_a8_layer_drift_cut_vs_a7": 2.0,
            "di2_a8_layer_median_cut_vs_a7": 2.0,
            "di2_a8dual_layer_drift_cut_vs_a4": 5.0,
            "di2_a8dual_layer_drift_cut_vs_a7": 2.0,
            "di2_a8dual_layer_median_cut_vs_a7": 2.0,
            "benign_kl_a8_cut_vs_a4": 10.0,
            "benign_kl_a8_cut_vs_a7": 1.8,
            "benign_kl_a8dual_cut_vs_a4": 10.0,
            "benign_kl_a8dual_cut_vs_a7": 1.8,
            "arms": arms_t2,
        }

    t2 = {
        "model_id": "HuggingFaceTB/SmolLM2-360M",
        "n_compiled_layers": 1,
        "compiled_layers": ["layers.3.self_attn.v_proj"],
        "disjoint_prompts": {"benign_cal_fit": 12, "benign_cal_val": 4, "benign_eval": 12, "overlap_count": 0},
        "operator_scope": {
            "whitening_operator": "final-hidden readout",
            "a5_q_rand_accounting": "64b/layer seed counted",
            "wishart_regime": "sub-Wishart",
            "cert_mode": "apriori_split_conformal_cal_only",
        },
        "wishart_layers": [{"layer": "layers.3.self_attn.v_proj", "n_cal_over_k": 0.4}],
        "rho_star_layers": [{"layer": "layers.3.self_attn.v_proj", "selected_branch": "full_quant_feistel"}],
        "cert_a8_median_slack_all": 1.8,
        "cert_a8dual_median_slack_all": 1.8,
        "by_bitwidth": t2_by_b,
    }
    man = {
        "certificates": [
            {
                "arm": "A8", "layer_index": 3, "projection": "self_attn.v_proj", "b_bits": 2,
                "eval_peeking": False, "ulp_padding_applied": False, "emp_drift_f": 0.1,
                "layer_cert": copy.deepcopy(c2),
            },
            {
                "arm": "A8", "layer_index": 3, "projection": "self_attn.v_proj", "b_bits": 3,
                "eval_peeking": False, "ulp_padding_applied": False, "emp_drift_f": 0.1,
                "layer_cert": copy.deepcopy(c3),
            },
            {
                "arm": "A8_dual", "layer_index": 3, "projection": "self_attn.v_proj", "b_bits": 2,
                "eval_peeking": False, "ulp_padding_applied": False, "emp_drift_f": 0.1,
                "layer_cert": copy.deepcopy(c2),
            },
            {
                "arm": "A8_dual", "layer_index": 3, "projection": "self_attn.v_proj", "b_bits": 3,
                "eval_peeking": False, "ulp_padding_applied": False, "emp_drift_f": 0.1,
                "layer_cert": copy.deepcopy(c3),
            },
        ],
    }

    return {
        "prereg": prereg,
        "amendment": amendment,
        "t1": t1,
        "t2": t2,
        "rt2": {"peak_rss_mib": 1800.0, "rss_within_2_5_gib_limit": True},
        "man": man,
        "lean_info": {
            "library_sha256": "0" * 64, "verify_axioms_sha256": "0" * 64, "theorem_count": 233,
            "all_literal_empty_axioms": True, "leanchecker_fresh_lib_rc": 0, "leanchecker_fresh_verify_rc": 0,
        },
        "emitted_info": {
            "emitted_lean_sha256": "0" * 64, "theorem_count": 42, "theorems_verified": 42,
            "all_literal_empty_axioms": True, "leanchecker_fresh_mod_rc": 0,
            "leanchecker_fresh_verify_rc": 0, "manifest_to_lean_exact_byte_parity": True,
        },
        "hygiene_info": {
            "bare_assert_count": 0, "oracle_zero_floats_ast_ok": True,
            "pycache_count": 0, "dot_lake_count": 0, "elf_count": 0,
        },
        "r5_info": {"r5_mutants_killed": EXPECTED_R5_MUTANTS, "r5_mutants_total": EXPECTED_R5_MUTANTS},
    }


def _eval_fixture(fx: dict[str, Any]) -> dict[str, Any]:
    t1_env = {"payload_sha256": sha256_hex(canonical_json_bytes(fx["t1"])), "results": fx["t1"]}
    t2_env = {
        "payload_sha256": sha256_hex(canonical_json_bytes(fx["t2"])),
        "runtime_telemetry": fx["rt2"],
        "results": fx["t2"],
    }
    m_env = {"payload_sha256": sha256_hex(canonical_json_bytes(fx["man"])), "manifest": fx["man"]}
    return evaluate_verdict_from_artifacts(
        prereg=fx["prereg"],
        prereg_sha="0" * 64,
        amendment=fx["amendment"],
        amendment_sha="0" * 64,
        tier0={},
        tier1_env=t1_env,
        tier1_sha="0" * 64,
        tier2a_env=t2_env,
        tier2a_sha="0" * 64,
        manifest_env=m_env,
        manifest_sha="0" * 64,
        lean_info=fx["lean_info"],
        emitted_info=fx["emitted_info"],
        hygiene_info=fx["hygiene_info"],
        r5_info=fx["r5_info"],
        run_live_lean=True,
    )


def run_r5_mutant_suite() -> dict[str, Any]:
    """Execute 24 domain-valid R5 planted-fault mutants covering KG-1..KG-6 and all P0/P1/P2-8 closures.

    Zero self-throws or vacuous triggers: every mutant mutates a verified-passing certificate,
    JSON payload, Lean source, Python AST, or study artifact to violate a real gate.
    """
    base = _valid_base_cert()
    require_ok(verify_layer_cert_exact(base)["valid"] is True, "R5_BASE_INVALID", "Base cert invalid")

    # Sanity: unmutated synthetic verdict fixture MUST pass ALL gates!
    fx_base = _valid_verdict_fixture()
    v_base = _eval_fixture(fx_base)
    require_ok(
        v_base["verdict"]["overall_verdict"] == "STAGE1_VERIFIED"
        and v_base["verdict"]["hypotheses_verdicts"]["H1"] == "VERIFIED",
        "R5_FIXTURE_INVALID",
        f"Base fixture must pass all gates, got {v_base['verdict']['overall_verdict']}",
    )

    killed: list[dict[str, str]] = []

    # M01 (KG-1): Uncounted extra metadata bit (extra_bits = 1)
    m1 = copy.deepcopy(base)
    m1["extra_bits"] = 1
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m1), "KG1_EXTRA_BITS")
    killed.append({"id": "R5-M01", "gate": "KG-1", "code": code})

    # M02 (KG-1): Scale/payload bits exceed nominal_row_bits by 1 bit
    m2 = copy.deepcopy(base)
    m2["scale_bits"] = 17
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m2), "KG1_BUDGET_EXCEEDED")
    killed.append({"id": "R5-M02", "gate": "KG-1", "code": code})

    # M03 (KG-5 / BF16): Biased weight overflows exact BF16 headroom (129 > 128)
    m3 = copy.deepcopy(base)
    m3["max_biased_weight"] = 129
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m3), "BF16_HEADROOM_VIOLATION")
    killed.append({"id": "R5-M03", "gate": "KG-5", "code": code})

    # M04 (KG-5): Empirical layer drift exceeds certified bound B_cert (181/1000 > 180/1000)
    m4 = copy.deepcopy(base)
    m4["emp_drift_num"] = 181
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m4), "KG5_BOUND_VIOLATED")
    killed.append({"id": "R5-M04", "gate": "KG-5", "code": code})

    # M05 (KG-5 / H4): Vacuous loose bound with slack = 3.01x > 3.0x cap
    m5 = copy.deepcopy(base)
    m5["cert_bound_num"] = 301
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m5), "KG5_VACUOUS_SLACK")
    killed.append({"id": "R5-M05", "gate": "KG-5", "code": code})

    # M06 (KG-5): Band bound violates weighted Young upper bound at sharp 1-unit boundary (112 < 113)
    m6 = copy.deepcopy(base)
    m6["band_certs"][1]["band_bound_num"] = 112
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m6), "CERT_BAND_BOUND_FAIL")
    killed.append({"id": "R5-M06", "gate": "KG-5", "code": code})

    # M07 (KG-5): Band sum exceeds layer cert_bound_num
    m7 = copy.deepcopy(base)
    m7["band_certs"][0]["band_bound_num"] = 61
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m7), "CERT_BAND_AGG_FAIL")
    killed.append({"id": "R5-M07", "gate": "KG-5", "code": code})

    # M08 (R3 / Type Safety): Bool masquerading as int (`True` for layer_id)
    m8 = copy.deepcopy(base)
    m8["layer_id"] = True
    code = _expect_oracle_error(lambda: verify_layer_cert_exact(m8), "CERT_INT_TYPE")
    killed.append({"id": "R5-M08", "gate": "KG-6", "code": code})

    # M09 (R3 / Strict JSON): Duplicate JSON key rejected
    code = _expect_oracle_error(lambda: strict_json_loads_exact(b'{"a":1,"a":2}\n'), "JSON_DUP_KEY")
    killed.append({"id": "R5-M09", "gate": "KG-6", "code": code})

    # M10 (R3 / Strict JSON): Non-finite NaN constant rejected
    code = _expect_oracle_error(lambda: strict_json_loads_exact(b'{"x":NaN}\n'), "JSON_NONFINITE")
    killed.append({"id": "R5-M10", "gate": "KG-6", "code": code})

    with tempfile.TemporaryDirectory(prefix="pcwsc_r5_") as tmp:
        tmp_dir = pathlib.Path(tmp)

        # M11 (R3 / Strict JSON): Negative zero -0.0 rejected (plus exact-Q overflow 1e999 & underflow 1e-999)
        p_neg0 = tmp_dir / "neg0.json"
        p_neg0.write_bytes(b'{"v":-0.0}\n')
        code = _expect_oracle_error(lambda: strict_load_json_file(p_neg0), "JSON_NEG_ZERO")
        _expect_oracle_error(lambda: strict_json_loads_exact(b'{"v":1e999}\n'), "JSON_NONFINITE")
        _expect_oracle_error(lambda: strict_json_loads_exact(b'{"v":1e-999}\n'), "JSON_NONFINITE")
        killed.append({"id": "R5-M11", "gate": "KG-6", "code": code})

        # M12 (KG-5 / Lean Audit): Planted `sorry` inside Lean theorem rejected
        p_sorry = tmp_dir / "BadSorry.lean"
        p_sorry.write_text("theorem bad : 1 = 1 := by sorry\n", encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_lean_source_static(p_sorry), "LEAN_FORBIDDEN_TOKEN")
        killed.append({"id": "R5-M12", "gate": "KG-5", "code": code})

        # M13 (KG-5 / Lean Audit): Planted non-Init `import Mathlib` rejected
        p_imp = tmp_dir / "BadImport.lean"
        p_imp.write_text("import Mathlib.Data.Real.Basic\ntheorem ok : 1 = 1 := rfl\n", encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_lean_source_static(p_imp), "LEAN_NON_INIT_IMPORT")
        killed.append({"id": "R5-M13", "gate": "KG-5", "code": code})

        # M14 (KG-6 / Hygiene): Planted bare `assert` in Python rejected by AST audit
        sub = tmp_dir / "bad_py"
        sub.mkdir()
        (sub / "mod.py").write_text("def f(x):\n    assert x > 0\n    return x\n", encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub), "BARE_ASSERT_FOUND")
        killed.append({"id": "R5-M14", "gate": "KG-6", "code": code})

        # M15 (KG-6 / Exact-Q AST): Planted float in pcwsc_oracle.py rejected by AST audit
        sub2 = tmp_dir / "bad_oracle"
        sub2.mkdir()
        (sub2 / "pcwsc_oracle.py").write_text("X = 1.5\n", encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub2), "ORACLE_FLOAT_CONST")
        killed.append({"id": "R5-M15", "gate": "KG-6", "code": code})

        # M16 (KG-2 / KG-3 / KG-4): Planted empirical regression flips KG-2, KG-3, KG-4, H2, H3 to FALSIFIED
        fx_deg = copy.deepcopy(fx_base)
        for bk in ("2bit", "3bit"):
            fx_deg["t1"]["by_bitwidth"][bk]["di1_rescue_a8_vs_a4_rtn_db_mean"] = 0.5
            fx_deg["t1"]["by_bitwidth"][bk]["di2_a8_drift_cut_vs_a4_median"] = 1.2
            fx_deg["t1"]["by_bitwidth"][bk]["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"] = 0.40
            fx_deg["t2"]["by_bitwidth"][bk]["di1_a8_ppl_recovery_pct_vs_a4"] = 1.0
            fx_deg["t2"]["by_bitwidth"][bk]["di2_a8_layer_drift_cut_vs_a4"] = 1.1
        v_deg = _eval_fixture(fx_deg)
        kg_deg = v_deg["verdict"]["kill_gates"]
        require_ok(
            kg_deg["KG-2"] is False and kg_deg["KG-3"] is False and kg_deg["KG-4"] is False
            and v_deg["verdict"]["hypotheses_verdicts"]["H2"] == "FALSIFIED"
            and v_deg["verdict"]["hypotheses_verdicts"]["H3"] == "FALSIFIED",
            "R5_GATE_BYPASS",
            f"Degraded empirical payload failed to trigger KG-2/3/4: {kg_deg}",
        )
        killed.append({"id": "R5-M16", "gate": "KG-2/KG-3/KG-4", "code": "EMPIRICAL_KILL_GATES_TRIGGERED"})

        # M17 (P0-1 / H1 Target-Cannibalization Enforcement): Only target_gain fails => MUST NOT pass H1!
        fx_p0 = copy.deepcopy(fx_base)
        fx_p0["t1"]["by_bitwidth"]["2bit"]["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"] = 0.99
        v_p0 = _eval_fixture(fx_p0)
        require_ok(
            v_p0["verdict"]["hypotheses_verdicts"]["H1"] == "H1_V1_FALSIFIED_ON_TARGET_GAIN"
            and v_p0["verdict"]["overall_verdict"] == "STAGE1_PARTIAL_FRAGILE",
            "R5_P0_H1_BYPASS",
            f"Target-gain failure bypassed H1 check: {v_p0['verdict']['hypotheses_verdicts']['H1']}",
        )
        killed.append({"id": "R5-M17", "gate": "P0-1/H1", "code": "H1_V1_FALSIFIED_ON_TARGET_GAIN"})

        # M18 (P1-5 / KG-1 Raw Budget Re-Check): A5 hiding its 64-bit q_rand seed rejected!
        fx_a5 = copy.deepcopy(fx_base)
        a5_t1 = fx_a5["t1"]["by_bitwidth"]["2bit"]["arms_summary"]["A5"]
        a5_t1["extra_bits"] = 0
        a5_t1["total_bits"] = a5_t1["m_rows"] * (a5_t1["k_cols"] * 2 + 16)
        code = _expect_oracle_error(lambda: _eval_fixture(fx_a5), "KG1_A5_SEED_UNCOUNTED")
        killed.append({"id": "R5-M18", "gate": "P1-5/KG-1", "code": code})

        # M19 (P1-7 / RSS Limit): Tier-2a CPU RSS >= 2560 MiB (2.5 GiB) rejected fail-closed!
        fx_rss = copy.deepcopy(fx_base)
        fx_rss["rt2"]["peak_rss_mib"] = 2600.0
        code = _expect_oracle_error(lambda: _eval_fixture(fx_rss), "RSS_LIMIT_EXCEEDED")
        killed.append({"id": "R5-M19", "gate": "P1-7/KG-6", "code": code})

        # M20 (P1-11 / Manifest Cross-Check): Manifest emp_drift_f != tier2a per_layer_benign_mse rejected!
        fx_mse = copy.deepcopy(fx_base)
        fx_mse["man"]["certificates"][0]["emp_drift_f"] = 0.123
        code = _expect_oracle_error(lambda: _eval_fixture(fx_mse), "MANIFEST_MSE_CROSSCHECK_FAIL")
        killed.append({"id": "R5-M20", "gate": "P1-11/KG-5", "code": code})

        # M21 (P1-12 / A-Priori Certs): Eval peeking or ULP padding in manifest rejected!
        fx_peek = copy.deepcopy(fx_base)
        fx_peek["man"]["certificates"][0]["eval_peeking"] = True
        code = _expect_oracle_error(lambda: _eval_fixture(fx_peek), "CERT_EVAL_PEEKING")
        fx_ulp = copy.deepcopy(fx_base)
        fx_ulp["man"]["certificates"][0]["ulp_padding_applied"] = True
        _expect_oracle_error(lambda: _eval_fixture(fx_ulp), "CERT_ULP_PAD")
        killed.append({"id": "R5-M21", "gate": "P1-12/KG-5", "code": code})

        # M22 (P1-11 / Emitted Lean Parity): Tampered emitted Lean cert fails manifest byte-parity!
        man_file = tmp_dir / "manifest.json"
        lean_file = tmp_dir / "tampered.lean"
        man_8 = {
            "model_id": "HuggingFaceTB/SmolLM2-360M",
            "certificates": [
                {
                    "arm": "A8", "layer_index": idx, "projection": "self_attn.v_proj", "b_bits": 2,
                    "eval_peeking": False, "ulp_padding_applied": False, "bound_holds": True,
                    "emp_drift_f": 0.1, "cert_bound_f": 0.18, "slack_ratio": 1.8,
                    "layer_cert": _valid_base_cert(b_bits=2, layer_id=idx * 10 + 2),
                }
                for idx in range(8)
            ],
        }
        m_env_tmp = {
            "schema": "pc_wsc.smollm2_360m_manifest.v1",
            "payload_sha256": sha256_hex(canonical_json_bytes(man_8)),
            "manifest": man_8,
        }
        man_file.write_bytes(canonical_json_bytes(m_env_tmp))
        lean_file.write_text("-- tampered cert\ntheorem fake : 1 = 1 := rfl\n", encoding="utf-8")
        code = _expect_oracle_error(
            lambda: verify_emitted_cert_matches_manifest(man_file, lean_file),
            "EMITTED_CERT_MANIFEST_PARITY_FAIL",
        )
        killed.append({"id": "R5-M22", "gate": "P1-11/KG-5", "code": code})

        # M23 (KG-6 / Hardened Pure-Q AST): Aliased ImportFrom & negative Pow rejected!
        sub_alias = tmp_dir / "bad_alias"
        sub_alias.mkdir()
        (sub_alias / "pcwsc_oracle.py").write_text("from json import loads as ld\n", encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_alias), "ORACLE_IMPORT_ALIAS")
        sub_pow = tmp_dir / "bad_pow"
        sub_pow.mkdir()
        (sub_pow / "pcwsc_oracle.py").write_text("Y = 2 ** -1\n", encoding="utf-8")
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_pow), "ORACLE_UNSAFE_POW")
        killed.append({"id": "R5-M23", "gate": "KG-6", "code": code})

        # M24 (P2-8 / Hardened Lean Lexer & Empty Bands): Interpolated s!"{sorry}" & partial & empty bands rejected!
        p_interp = tmp_dir / "BadInterp.lean"
        p_interp.write_text('def msg : String := s!"{sorry}"\n', encoding="utf-8")
        code = _expect_oracle_error(lambda: audit_lean_source_static(p_interp), "LEAN_FORBIDDEN_TOKEN")
        p_part = tmp_dir / "BadPartial.lean"
        p_part.write_text("partial def loop (n : Nat) : Nat := loop n\n", encoding="utf-8")
        _expect_oracle_error(lambda: audit_lean_source_static(p_part), "LEAN_FORBIDDEN_TOKEN")
        m_empty = copy.deepcopy(base)
        m_empty["band_certs"] = []
        _expect_oracle_error(lambda: verify_layer_cert_exact(m_empty), "CERT_EMPTY_BANDS")
        killed.append({"id": "R5-M24", "gate": "P2-8/KG-5", "code": code})

    ids = [row["id"] for row in killed]
    require_ok(
        len(killed) == EXPECTED_R5_MUTANTS and len(set(ids)) == EXPECTED_R5_MUTANTS,
        "R5_COUNT_MISMATCH",
        f"Expected {EXPECTED_R5_MUTANTS} unique mutants, got {len(killed)}",
    )
    return {
        "r5_mutants_total": EXPECTED_R5_MUTANTS,
        "r5_mutants_killed": len(killed),
        "r5_kill_rate": float(len(killed)) / float(EXPECTED_R5_MUTANTS),
        "r5_details": killed,
    }


class TestPCWSCV1(unittest.TestCase):
    def test_tier0_exact_oracle_and_dual_gram_witnesses(self) -> None:
        res = run_tier0_exact_oracle()
        self.assertTrue(res["had163_orthog_ok"])
        self.assertTrue(res["feistel_bijection_ok"])
        self.assertEqual(res["biased_weight_max"], 109)
        self.assertEqual(res["bf16_exact_up_to"], 128)
        self.assertEqual(res["bf16_first_break_129_to"], 130)
        self.assertEqual(res["nullspace_mask_before_drift_q"], "0/1")
        self.assertEqual(res["nullspace_white_before_drift_q"], "0/1")
        self.assertNotEqual(res["nullspace_mask_after_drift_q"], "0/1")
        self.assertEqual(res["rho_star_witness_1_24"], "1/24")
        self.assertEqual(res["rho_star_witness_1_4"], "1/4")
        # V1.1 exact-Q Target-Cannibalization Obstruction vs Dual-Gram Joint-Protection witnesses
        self.assertEqual(res["target_cannib_benign_loss_q"], "0/1")
        self.assertEqual(res["target_cannib_orig_energy_q"], "144/1")
        self.assertEqual(res["target_cannib_erased_energy_q"], "0/1")
        self.assertEqual(res["dual_gram_cannib_penalty_q"], "144/1")
        self.assertEqual(res["dual_gram_schur_loss_no_ef_q"], "224/1")
        self.assertEqual(res["dual_gram_schur_loss_ef_q"], "96/1")

    def test_had163_and_rotations_isometry(self) -> None:
        rng = np.random.Generator(np.random.PCG64(77))
        w = rng.standard_normal((16, 64))
        w_rot = rot_block16_right(w, HAD163_F64)
        w_back = unrot_block16_right(w_rot, HAD163_F64)
        self.assertLess(float(np.max(np.abs(w - w_back))), 1e-12)
        self.assertAlmostEqual(float(np.sum(w * w)), float(np.sum(w_rot * w_rot)), places=10)

    def test_actgram_ef_and_dual_gram_cures_target_cannibalization(self) -> None:
        rng = np.random.Generator(np.random.PCG64(99))
        q_full, _ = np.linalg.qr(rng.standard_normal((64, 64)))
        u_b = q_full[:, :16]
        u_t = q_full[:, 16:22]
        x_b = u_b @ rng.standard_normal((16, 256))
        x_t = u_t @ rng.standard_normal((6, 256))
        g_b = (x_b @ x_b.T) / 256.0
        g_t = (x_t @ x_t.T) / 256.0
        g_dual = compute_dual_gram(g_b, g_t, lambda_tgt=1.0)

        w = rng.standard_normal((16, 64)) * 0.5
        w_rot = rot_block16_right(w, HAD163_F64)

        # Unweighted vs G_benign ActGram-EF vs Dual-Gram ActGram-EF
        w_unw = unrot_block16_right(quantize_matrix_feistel_viterbi(w_rot, 2)[0], HAD163_F64)

        hb, gains_b = compute_actgram_block16_gains(rot_block16_gram(g_b, HAD163_F64), damp_frac=0.01)
        w_a8 = unrot_block16_right(quantize_matrix_feistel_viterbi(w_rot, 2, h_mat=hb, block_gains=gains_b)[0], HAD163_F64)

        hd, gains_d = compute_actgram_block16_gains(rot_block16_gram(g_dual, HAD163_F64), damp_frac=0.01)
        w_a8d = unrot_block16_right(quantize_matrix_feistel_viterbi(w_rot, 2, h_mat=hd, block_gains=gains_d)[0], HAD163_F64)

        err_b_unw = float(np.sum(((w_unw - w) @ x_b) ** 2))
        err_b_a8 = float(np.sum(((w_a8 - w) @ x_b) ** 2))
        err_b_a8d = float(np.sum(((w_a8d - w) @ x_b) ** 2))
        err_t_a8 = float(np.sum(((w_a8 - w) @ x_t) ** 2))
        err_t_a8d = float(np.sum(((w_a8d - w) @ x_t) ** 2))

        self.assertGreater(err_b_unw / max(err_b_a8, 1e-18), 2.0)
        self.assertGreater(err_b_unw / max(err_b_a8d, 1e-18), 2.0)
        # Dual-Gram dramatically lowers target-subspace quantization error vs G_benign-only A8!
        self.assertGreater(err_t_a8 / max(err_t_a8d, 1e-18), 2.0)

    def test_identity_actgram_gains_zero_off_diagonal(self) -> None:
        _, gains = compute_identity_actgram_gains(64, HAD163_F64, damp_frac=0.02)
        max_abs = max((float(np.max(np.abs(g))) for g in gains if g.size > 0), default=0.0)
        self.assertLess(max_abs, 1e-14)

    def test_nullspace_projector_zero_drift_and_whitener_pr_recovery(self) -> None:
        rng = np.random.Generator(np.random.PCG64(123))
        u, _ = np.linalg.qr(rng.standard_normal((64, 16)))
        x_b = u @ rng.standard_normal((16, 128))
        g = (x_b @ x_b.T) / 128.0
        p_null, _, _ = build_nullspace_projector_from_gram(g, 16)
        delta = rng.standard_normal((32, 64))
        mask = build_causal_sparse_mask(delta, 0.125)
        edit = (mask * delta) @ p_null
        drift = float(np.linalg.norm(edit @ x_b, "fro"))
        self.assertLess(drift, 1e-10)

        q, _ = np.linalg.qr(rng.standard_normal((32, 32)))
        s = np.array([5.0 * ((i + 1) ** -1.2) for i in range(32)])
        y_collapsed = (q * s[None, :]) @ rng.standard_normal((32, 256))
        pr_before = compute_participation_ratio(y_collapsed)
        w_w, _ = build_spectral_whitener(y_collapsed, target_kappa=12.0)
        pr_after = compute_participation_ratio(w_w @ y_collapsed)
        self.assertGreater(pr_after, 3.0 * pr_before)

    def test_exact_bit_budget_a5_seed_and_rho_star_decision(self) -> None:
        b = compute_bit_budget(960, 960, 2, scale_bits=16, extra_bits=0, uncounted_bits=0)
        self.assertTrue(b["within_nominal_budget"])
        self.assertTrue(b["zero_uncounted_bits"])
        self.assertEqual(b["effective_bpw_q"], "121/60")
        self.assertEqual(exact_effective_bpw(960, 960, 2, 16, 0), Fraction(121, 60))

        # A5 seeded Q_rand counts 64 extra bits explicitly with 0 uncounted bits
        b_a5 = compute_bit_budget(32, 64, 2, scale_bits=16, extra_bits=64, uncounted_bits=0, extra_bits_reason="A5 seed")
        self.assertFalse(b_a5["within_nominal_budget"])
        self.assertTrue(b_a5["zero_uncounted_bits"])
        self.assertEqual(b_a5["effective_bpw_q"], "73/32")
        q1 = random_block16_orthogonal_from_seed(12345)
        q2 = random_block16_orthogonal_from_seed(12345)
        self.assertLess(float(np.max(np.abs(q1 - q2))), 1e-15)
        self.assertLess(float(np.max(np.abs(q1.T @ q1 - np.eye(16)))), 1e-13)

        self.assertEqual(exact_rho_star(Fraction(1, 16), Fraction(1, 10)), Fraction(1, 24))
        rng = np.random.Generator(np.random.PCG64(55))
        w = rng.standard_normal((16, 64))
        x = rng.standard_normal((64, 64))
        d_prune = compute_rho_star_decision(w, w + 0.35 * rng.standard_normal(w.shape), w + 0.10 * rng.standard_normal(w.shape), x, tail_frac_energy=0.001)
        d_full = compute_rho_star_decision(w, w + 0.35 * rng.standard_normal(w.shape), w + 0.10 * rng.standard_normal(w.shape), x, tail_frac_energy=0.95)
        self.assertEqual(d_prune["selected_branch"], "prune_plus_hi")
        self.assertEqual(d_full["selected_branch"], "full_quant_feistel")

        p_all_pos = exact_paired_permutation_p([1.0] * 12)
        self.assertEqual(p_all_pos["p_one_sided_q"], "1/4096")
        w_all_pos = exact_wilcoxon_signed_rank_p([1.0 + 0.1 * i for i in range(12)])
        self.assertEqual(w_all_pos["p_one_sided_q"], "1/4096")

    def test_strict_json_eq_and_exact_q_decimal_parser(self) -> None:
        self.assertFalse(_strict_json_eq(True, 1))
        self.assertFalse(_strict_json_eq(False, 0))
        self.assertFalse(_strict_json_eq(0.0, -0.0))
        self.assertTrue(_strict_json_eq({"a": [1, True, 0.5]}, {"a": [1, True, 0.5]}))
        parsed = strict_json_loads_exact(b'{"q":0.1,"big":1.25e2}\n')
        self.assertEqual(parsed["q"], Fraction(1, 10))
        self.assertEqual(parsed["big"], Fraction(125, 1))

    def test_apriori_split_conformal_cert_soundness(self) -> None:
        # Structural zero-peeking guarantee: build_apriori_cal_cert has NO eval parameter!
        sig_params = list(inspect.signature(build_apriori_cal_cert).parameters.keys())
        self.assertNotIn("x_benign_eval", sig_params)
        self.assertNotIn("x_eval", sig_params)

        rng = np.random.Generator(np.random.PCG64(314))
        w_base = rng.standard_normal((16, 64)) * 0.5
        x_cal_fit = rng.standard_normal((64, 512))
        x_cal_val = rng.standard_normal((64, 128))
        x_eval = rng.standard_normal((64, 192))
        g_rot = rot_block16_gram((x_cal_fit @ x_cal_fit.T) / 512.0, HAD163_F64)
        h_mat, gains = compute_actgram_block16_gains(g_rot, damp_frac=0.05)
        w_rot = rot_block16_right(w_base, HAD163_F64)
        w_q, meta = quantize_matrix_feistel_viterbi(w_rot, 2, h_mat=h_mat, block_gains=gains)
        w_hat = unrot_block16_right(w_q, HAD163_F64)

        apriori = build_apriori_cal_cert(0, w_base, w_base, w_hat, x_cal_fit, x_cal_val, 2, meta["max_biased_weight"], n_bands=6)
        cb = evaluate_cert_against_eval(apriori, w_base, w_hat, x_eval)
        cb2 = build_layer_cert_dict(0, w_base, w_base, w_hat, x_cal_fit, x_cal_val, x_eval, 2, meta["max_biased_weight"], n_bands=6)
        self.assertEqual(cb["cert"], cb2["cert"])
        self.assertFalse(cb["eval_peeking"])
        self.assertFalse(cb["ulp_padding_applied"])
        self.assertTrue(cb["bound_holds"])
        self.assertTrue(cb["exact_q_valid"])
        self.assertLessEqual(cb["slack_ratio"], 3.0)

    def test_r5_all_24_mutants_killed(self) -> None:
        res = run_r5_mutant_suite()
        self.assertEqual(res["r5_mutants_total"], EXPECTED_R5_MUTANTS)
        self.assertEqual(res["r5_mutants_killed"], EXPECTED_R5_MUTANTS)
        self.assertEqual(res["r5_kill_rate"], 1.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
