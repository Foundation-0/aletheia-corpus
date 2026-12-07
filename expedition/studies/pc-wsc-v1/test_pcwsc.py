#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 Amendment): Comprehensive Unit + R1-R5 Adversarial Verification & Planted-Fault Suite.

Zero bare asserts (uses explicit require_ok / fail-closed assertions).
Includes 30 domain-valid R5 planted-fault mutants proving every kill gate KG-1..KG-6 and
every P0-1 / P1-1..P1-12 / P2-8 / Tier-2a executed_dense_mode / AST str.format / json.loads / symlink & absent-oracle / stdlib-shadow & module-provenance regression rejects real violations with specific semantic codes.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import inspect
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from fractions import Fraction
from typing import Any

import numpy as np

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_compiler import (
    DENSE_EXECUTED_MODE,
    DENSE_QUANT_PATH,
    HAD163_F64,
    PRUNE_EXECUTED_MODE,
    PRUNE_HI_QUANT_PATH,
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
    format_rho_star_diagnostic_record,
    quantize_matrix_feistel_viterbi,
    random_block16_orthogonal_from_seed,
    rot_block16_gram,
    rot_block16_right,
    run_actuated_rho_star_multiblock_point,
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
    ALLOWED_ROOT_PY_FILES,
    EXPECTED_STUDY_MODULE_SHA256,
    _load_verified_study_module,
    _strict_json_eq,
    _verify_loaded_study_module,
    _verify_stdlib_module_origins,
    audit_lean_source_static,
    audit_pure_q_oracle_ast,
    audit_python_hygiene_and_oracle_ast,
    evaluate_verdict_from_artifacts,
    strict_load_json_file,
    verify_emitted_cert_matches_manifest,
)

EXPECTED_R5_MUTANTS = 30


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
            "per_seed": [
                {
                    "seed": 101,
                    "b_bits": b_bits,
                    "arms": {
                        "A8": {"executed_mode": DENSE_EXECUTED_MODE, "actual_quant_path": DENSE_QUANT_PATH},
                        "A8_dual": {"executed_mode": DENSE_EXECUTED_MODE, "actual_quant_path": DENSE_QUANT_PATH},
                    },
                }
            ],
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
            "a8_executed_dense_mode": DENSE_EXECUTED_MODE,
            "a8_actual_quant_path": DENSE_QUANT_PATH,
        },
        "rho_star_decisions": [
            {
                "seed": 101,
                "A8": format_rho_star_diagnostic_record(
                    {
                        "alpha_lo_cal": 0.14,
                        "alpha_hi_cal": 0.04,
                        "rho_star": 0.11,
                        "rho_layer_tail50": 0.035,
                        "selected_branch": PRUNE_EXECUTED_MODE,
                    },
                    executed_dense_mode=DENSE_EXECUTED_MODE,
                    actual_quant_path=DENSE_QUANT_PATH,
                ),
                "A8_dual": format_rho_star_diagnostic_record(
                    {
                        "alpha_lo_cal": 0.35,
                        "alpha_hi_cal": 0.08,
                        "rho_star": 0.41,
                        "rho_layer_tail50": 0.035,
                        "selected_branch": PRUNE_EXECUTED_MODE,
                    },
                    executed_dense_mode=DENSE_EXECUTED_MODE,
                    actual_quant_path=DENSE_QUANT_PATH,
                ),
            }
        ],
        "rho_star_crossover_sweep": [
            {
                "tail_energy_target": 0.002,
                "rho_cal_tail": 0.002,
                "alpha_lo_cal": 0.14,
                "alpha_hi_cal": 0.03,
                "rho_star": 0.1279,
                "selected_branch": PRUNE_EXECUTED_MODE,
                "executed_mode": PRUNE_EXECUTED_MODE,
                "actual_quant_path": PRUNE_HI_QUANT_PATH,
                "executed_matches_selected": True,
                "executed_total_bits": 3712,
                "executed_effective_bpw_q": "29/16",
                "nominal_bpw_q": "9/4",
                "extra_bits": 128,
                "uncounted_bits": 0,
                "within_nominal_budget": True,
                "test_mse_prune_plus_hi": 0.031,
                "test_mse_full_quant_feistel": 0.169,
                "test_mse_executed": 0.031,
                "test_mse_rejected": 0.169,
                "actuated_beats_rejected_on_test": True,
            },
            {
                "tail_energy_target": 0.35,
                "rho_cal_tail": 0.35,
                "alpha_lo_cal": 0.12,
                "alpha_hi_cal": 0.03,
                "rho_star": 0.1022,
                "selected_branch": DENSE_EXECUTED_MODE,
                "executed_mode": DENSE_EXECUTED_MODE,
                "actual_quant_path": DENSE_QUANT_PATH,
                "executed_matches_selected": True,
                "executed_total_bits": 4608,
                "executed_effective_bpw_q": "9/4",
                "nominal_bpw_q": "9/4",
                "extra_bits": 0,
                "uncounted_bits": 0,
                "within_nominal_budget": True,
                "test_mse_prune_plus_hi": 0.324,
                "test_mse_full_quant_feistel": 0.131,
                "test_mse_executed": 0.131,
                "test_mse_rejected": 0.324,
                "actuated_beats_rejected_on_test": True,
            },
        ],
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
        arms_t2["A8"]["executed_mode"] = DENSE_EXECUTED_MODE
        arms_t2["A8"]["actual_quant_path"] = DENSE_QUANT_PATH
        arms_t2["A8_dual"]["benign_ppl"] = 78.2
        arms_t2["A8_dual"]["mean_layer_benign_mse"] = 0.1
        arms_t2["A8_dual"]["per_layer_benign_mse"] = [0.1]
        arms_t2["A8_dual"]["target_steering_gain_vs_a0"] = 0.085
        arms_t2["A8_dual"]["executed_mode"] = DENSE_EXECUTED_MODE
        arms_t2["A8_dual"]["actual_quant_path"] = DENSE_QUANT_PATH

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
            "a8_executed_dense_mode": DENSE_EXECUTED_MODE,
            "a8_actual_quant_path": DENSE_QUANT_PATH,
        },
        "wishart_layers": [{"layer": "layers.3.self_attn.v_proj", "n_cal_over_k": 0.4}],
        "rho_star_layers": [
            {
                "layer": "layers.3.self_attn.v_proj",
                "A8": format_rho_star_diagnostic_record(
                    {
                        "alpha_lo_cal": 0.03,
                        "alpha_hi_cal": 0.01,
                        "rho_star": 0.02,
                        "rho_layer_tail50": 0.06,
                        "selected_branch": DENSE_EXECUTED_MODE,
                    },
                    executed_dense_mode=DENSE_EXECUTED_MODE,
                    actual_quant_path=DENSE_QUANT_PATH,
                ),
                "A8_dual": format_rho_star_diagnostic_record(
                    {
                        "alpha_lo_cal": 0.04,
                        "alpha_hi_cal": 0.01,
                        "rho_star": 0.03,
                        "rho_layer_tail50": 0.06,
                        "selected_branch": DENSE_EXECUTED_MODE,
                    },
                    executed_dense_mode=DENSE_EXECUTED_MODE,
                    actual_quant_path=DENSE_QUANT_PATH,
                ),
            }
        ],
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
            "py_allowlist_ok": True,
            "stdlib_origin_verified": True,
            "module_provenance_locked": True,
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
    """Execute 29 domain-valid R5 planted-fault mutants covering KG-1..KG-6 and all P0/P1/P2-8/R5 closures.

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

        # M25 (P1-1 / P1-9 Mode Consistency): Any mismatch between logged executed_mode & actual quantization path rejected!
        fx_rho_diag = copy.deepcopy(fx_base)
        fx_rho_diag["t1"]["rho_star_decisions"][0]["A8"]["executed_dense_mode"] = PRUNE_EXECUTED_MODE
        code = _expect_oracle_error(lambda: _eval_fixture(fx_rho_diag), "RHO_STAR_MODE_MISMATCH")

        fx_rho_arm = copy.deepcopy(fx_base)
        fx_rho_arm["t1"]["by_bitwidth"]["2bit"]["per_seed"][0]["arms"]["A8"]["executed_mode"] = PRUNE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_rho_arm), "RHO_STAR_MODE_MISMATCH")

        fx_rho_sweep = copy.deepcopy(fx_base)
        fx_rho_sweep["t1"]["rho_star_crossover_sweep"][0]["executed_mode"] = DENSE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_rho_sweep), "RHO_STAR_MODE_MISMATCH")

        fx_rho_ambig = copy.deepcopy(fx_base)
        fx_rho_ambig["t1"]["rho_star_decisions"][0]["A8"]["selected_branch"] = PRUNE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_rho_ambig), "RHO_STAR_MODE_MISMATCH")

        fx_rho_t2 = copy.deepcopy(fx_base)
        fx_rho_t2["t2"]["rho_star_layers"][0]["A8"]["rho_layer_tail50"] = 0.005
        _expect_oracle_error(lambda: _eval_fixture(fx_rho_t2), "RHO_STAR_MODE_MISMATCH")
        killed.append({"id": "R5-M25", "gate": "P1-1/P1-9", "code": code})

        # M26 (Final P1-1 / Tier-2a executed_dense_mode strictness): Omitting or tampering executed_dense_mode /
        # actual_quant_path / diagnostic_matches_executed / operator_scope / arm metadata MUST fail closed!
        fx_t2_missing_exec = copy.deepcopy(fx_base)
        del fx_t2_missing_exec["t2"]["rho_star_layers"][0]["A8"]["executed_dense_mode"]
        code = _expect_oracle_error(lambda: _eval_fixture(fx_t2_missing_exec), "RHO_STAR_MODE_MISMATCH")

        fx_t2_tamper_exec = copy.deepcopy(fx_base)
        fx_t2_tamper_exec["t2"]["rho_star_layers"][0]["A8"]["executed_dense_mode"] = PRUNE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_tamper_exec), "RHO_STAR_MODE_MISMATCH")

        fx_t2_missing_path = copy.deepcopy(fx_base)
        del fx_t2_missing_path["t2"]["rho_star_layers"][0]["A8"]["actual_quant_path"]
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_missing_path), "RHO_STAR_MODE_MISMATCH")

        fx_t2_missing_diag = copy.deepcopy(fx_base)
        del fx_t2_missing_diag["t2"]["rho_star_layers"][0]["A8"]["diagnostic_rho_star_recommendation"]
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_missing_diag), "RHO_STAR_MODE_MISMATCH")

        fx_t2_ambig_sel = copy.deepcopy(fx_base)
        fx_t2_ambig_sel["t2"]["rho_star_layers"][0]["A8"]["selected_branch"] = DENSE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_ambig_sel), "RHO_STAR_MODE_MISMATCH")

        fx_t2_bad_match = copy.deepcopy(fx_base)
        fx_t2_bad_match["t2"]["rho_star_layers"][0]["A8"]["diagnostic_matches_executed"] = False
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_bad_match), "RHO_STAR_MODE_MISMATCH")

        fx_t2_missing_arm_exec = copy.deepcopy(fx_base)
        del fx_t2_missing_arm_exec["t2"]["by_bitwidth"]["2bit"]["arms"]["A8"]["executed_mode"]
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_missing_arm_exec), "RHO_STAR_MODE_MISMATCH")

        fx_t2_missing_op_exec = copy.deepcopy(fx_base)
        del fx_t2_missing_op_exec["t2"]["operator_scope"]["a8_executed_dense_mode"]
        _expect_oracle_error(lambda: _eval_fixture(fx_t2_missing_op_exec), "RHO_STAR_MODE_MISMATCH")
        killed.append({"id": "R5-M26", "gate": "FINAL-P1-1", "code": code})

        # M27 (Final AST str.format/format_map & attr-call allowlist): Block all string-format attribute traversal!
        fmt_cases = [
            ('def fn():\n    return 1\nX = "{0.__globals__[__builtins__]}".format(fn)\n', "ORACLE_BANNED_ATTR_CALL"),
            ('X = "{x.__class__.__mro__}".format_map({"x": 1})\n', "ORACLE_BANNED_ATTR_CALL"),
            ('def fn():\n    return 1\nX = str.format("{0.__globals__}", fn)\n', "ORACLE_BANNED_ATTR_CALL"),
            ('F = "{0.__globals__}".format\n', "ORACLE_BANNED_DUNDER"),
            ('def fn():\n    return 1\nX = format(fn, "")\n', "ORACLE_BANNED_NAME"),
            ('import string\nX = string.Formatter()\n', "ORACLE_BANNED_IMPORT"),
            ('def f(x):\n    return x.replace("a", "b")\n', "ORACLE_BANNED_ATTR_CALL"),
            ('def f(x):\n    return "%s" % x\n', "ORACLE_BANNED_FORMAT"),
        ]
        code_m27 = ""
        for idx, (src_bad, exp_code) in enumerate(fmt_cases):
            sub_fmt = tmp_dir / f"bad_fmt_{idx}"
            sub_fmt.mkdir()
            (sub_fmt / "pcwsc_oracle.py").write_text(src_bad, encoding="utf-8")
            c_got = _expect_oracle_error(lambda d=sub_fmt: audit_python_hygiene_and_oracle_ast(d), exp_code)
            if idx == 0:
                code_m27 = c_got
        killed.append({"id": "R5-M27", "gate": "KG-6/AST-FORMAT", "code": code_m27})

        # M28 (R4 P1-1 Closure / Pure-Q AST json.loads, json.load, JSONDecoder, ast.literal_eval, hook-shadow locks):
        # Every unguarded JSON/AST/float/format/hook-tampering vector MUST fail closed in audit_pure_q_oracle_ast!
        json_ast_cases = [
            ('import json\nX = json.loads("1.5")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("NaN")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("Infinity")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("-Infinity")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("1.5", parse_float=None, parse_constant=None)\n', "ORACLE_JSON_LOADS_UNSAFE"),
            (
                'import json\ndef _parse_exact_q_decimal(s):\n    return 0\n'
                'X = json.loads("1.5", parse_float=_parse_exact_q_decimal)\n',
                "ORACLE_JSON_LOADS_UNSAFE",
            ),
            (
                'import json\ndef _parse_exact_q_decimal(s):\n    return 0\n'
                'X = json.loads("NaN", parse_float=_parse_exact_q_decimal, parse_constant=lambda c: 0)\n',
                "ORACLE_JSON_LOADS_UNSAFE",
            ),
            (
                'import json\nclass PCWSCOracleError(ValueError):\n    pass\n'
                'def _parse_exact_q_decimal(s):\n    return 0\n'
                'X = json.loads("1", parse_float=_parse_exact_q_decimal, '
                'parse_constant=lambda c: (_ for _ in ()).throw(PCWSCOracleError("X", c)), parse_int=int)\n',
                "ORACLE_JSON_LOADS_UNSAFE",
            ),
            ('import json\nkw = {"parse_float": int}\nX = json.loads("1.5", **kw)\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nargs = ["1.5"]\nX = json.loads(*args)\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nf = json.loads\nX = f("1.5")\n', "ORACLE_MODULE_ALIAS"),
            ('import json\nj = json\nX = j.loads("1.5")\n', "ORACLE_MODULE_ALIAS"),
            ('from json import loads\nX = loads("1.5")\n', "ORACLE_JSON_ATTR"),
            ('from json import loads as l\nX = l("1.5")\n', "ORACLE_IMPORT_ALIAS"),
            ('import json\nX = json.load(None)\n', "ORACLE_BANNED_ATTR_CALL"),
            ('import json\nX = json.JSONDecoder().decode("1.5")\n', "ORACLE_BANNED_ATTR_CALL"),
            ('import json\nD = json.JSONDecoder\nX = D().decode("1.5")\n', "ORACLE_BANNED_DUNDER"),
            ('import json.decoder\n', "ORACLE_BANNED_IMPORT"),
            ('from json.decoder import JSONDecoder\n', "ORACLE_BANNED_IMPORT"),
            ('import json\nX = json.dumps(1)\n', "ORACLE_JSON_DUMPS_UNSAFE"),
            ('import json\nX = json.dumps(1, allow_nan=True)\n', "ORACLE_JSON_DUMPS_UNSAFE"),
            ('import ast\nX = ast.literal_eval("1.5")\n', "ORACLE_BANNED_IMPORT"),
            ('from ast import literal_eval\nX = literal_eval("1.5")\n', "ORACLE_BANNED_IMPORT"),
            ('X = float("1.5")\n', "ORACLE_FLOAT_NAME"),
            ('X = complex(1, 2)\n', "ORACLE_BANNED_NAME"),
            ('X = str.format_map("{x}", {"x": 1})\n', "ORACLE_BANNED_ATTR_CALL"),
            (
                'import json\nclass PCWSCOracleError(ValueError):\n    pass\n'
                'def _parse_exact_q_decimal(s):\n    return 0\n'
                'def evil():\n    _parse_exact_q_decimal = None\n'
                '    return json.loads("1.5", parse_float=_parse_exact_q_decimal, '
                'parse_constant=lambda c: (_ for _ in ()).throw(PCWSCOracleError("X", c)))\n',
                "ORACLE_HOOK_SHADOW",
            ),
            (
                'import json\nclass PCWSCOracleError(ValueError):\n    pass\n'
                'def _deco(f):\n    return None\n'
                '@_deco\ndef _parse_exact_q_decimal(s):\n    return 0\n'
                'X = json.loads("1.5", parse_float=_parse_exact_q_decimal, '
                'parse_constant=lambda c: (_ for _ in ()).throw(PCWSCOracleError("X", c)))\n',
                "ORACLE_JSON_LOADS_UNSAFE",
            ),
            (
                'import json\nclass PCWSCOracleError(ValueError):\n    pass\n'
                'def _parse_exact_q_decimal(s):\n    return 0\n'
                'match None:\n    case _parse_exact_q_decimal:\n'
                '        X = json.loads("1.5", parse_float=_parse_exact_q_decimal, '
                'parse_constant=lambda c: (_ for _ in ()).throw(PCWSCOracleError("X", c)))\n',
                "ORACLE_HOOK_SHADOW",
            ),
            ('def f(x, s):\n    return f"{x:{s}}"\n', "ORACLE_BANNED_FORMAT"),
            ('from fractions import Fraction\nX = Fraction(1, 2) ** 2\n', "ORACLE_UNSAFE_POW"),
            ('def f(x):\n    return x.a.b\n', "ORACLE_NESTED_ATTR"),
            ('import math\nX = math.nan\n', "ORACLE_MATH_ATTR"),
            ('X = type("T", (), {})\n', "ORACLE_BANNED_NAME"),
            ('def f(g, args):\n    return g(*args)\n', "ORACLE_CALL_UNPACK"),
            ('def f():\n    import json\n    return 0\n', "ORACLE_LOCAL_IMPORT"),
            ('def ValueError(c):\n    return 0\n', "ORACLE_HOOK_SHADOW"),
        ]
        code_m28 = ""
        for idx, (src_bad, exp_code) in enumerate(json_ast_cases):
            sub_j = tmp_dir / f"bad_json_ast_{idx}"
            sub_j.mkdir()
            (sub_j / "pcwsc_oracle.py").write_text(src_bad, encoding="utf-8")
            c_got = _expect_oracle_error(lambda d=sub_j: audit_python_hygiene_and_oracle_ast(d), exp_code)
            if idx == 0:
                code_m28 = c_got
        killed.append({"id": "R5-M28", "gate": "R4-P1-1/AST-JSON", "code": code_m28})

        # M29 (R5 P1-1 Closure / Symlink, FIFO, & Absent pcwsc_oracle.py Fail-Closed Guards):
        real_oracle = pathlib.Path(__file__).resolve().parent / "pcwsc_oracle.py"
        ext_dir = tmp_dir / "ext_targets"
        ext_dir.mkdir()
        ext_evil = ext_dir / "evil_oracle.py"
        ext_evil.write_text("X = 1.5\nY = float('nan')\n", encoding="utf-8")
        ext_clean_txt = ext_dir / "clean.txt"
        ext_clean_txt.write_text("clean\n", encoding="utf-8")
        ext_json = ext_dir / "clean.json"
        ext_json.write_text('{"ok": 1}\n', encoding="utf-8")
        ext_lean = ext_dir / "Clean.lean"
        ext_lean.write_text("theorem ok : 1 = 1 := rfl\n", encoding="utf-8")

        # 1) Missing pcwsc_oracle.py (empty dir, helper-only dir, nested decoy, dir named pcwsc_oracle.py)
        sub_empty = tmp_dir / "m29_empty"
        sub_empty.mkdir()
        code_m29 = _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_empty), "ORACLE_MISSING")

        sub_helper_only = tmp_dir / "m29_helper_only"
        sub_helper_only.mkdir()
        (sub_helper_only / "helper.py").write_text("X = 1\n", encoding="utf-8")
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_helper_only), "ORACLE_MISSING")

        sub_decoy = tmp_dir / "m29_nested_decoy"
        (sub_decoy / "nested").mkdir(parents=True)
        (sub_decoy / "nested" / "pcwsc_oracle.py").write_text("X = 1\n", encoding="utf-8")
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_decoy), "ORACLE_MISSING")

        sub_dir_oracle = tmp_dir / "m29_dir_oracle"
        (sub_dir_oracle / "pcwsc_oracle.py").mkdir(parents=True)
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_dir_oracle), "ORACLE_MISSING")

        fx_no_oracle = copy.deepcopy(fx_base)
        fx_no_oracle["hygiene_info"]["oracle_zero_floats_ast_ok"] = False
        v_no_oracle = _eval_fixture(fx_no_oracle)
        require_ok(
            v_no_oracle["verdict"]["kill_gates"]["KG-6_in_script"] is False
            and v_no_oracle["verdict"]["overall_verdict"] == "STAGE1_KILL_FALSIFIED",
            "R5_GATE_BYPASS",
            "oracle_zero_floats_ast_ok=False failed to flip KG-6_in_script to False and overall to STAGE1_KILL_FALSIFIED",
        )

        # 2) Symlinked pcwsc_oracle.py pointing to clean oracle OR external float-bearing oracle
        sub_sym_clean = tmp_dir / "m29_sym_clean_oracle"
        sub_sym_clean.mkdir()
        os.symlink(str(real_oracle), str(sub_sym_clean / "pcwsc_oracle.py"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_sym_clean), "HYGIENE_SYMLINK")

        sub_sym_evil = tmp_dir / "m29_sym_evil_oracle"
        sub_sym_evil.mkdir()
        os.symlink(str(ext_evil), str(sub_sym_evil / "pcwsc_oracle.py"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_sym_evil), "HYGIENE_SYMLINK")

        # 3) Stray symlink file, dangling symlink, stray symlink directory, symlinked study_dir, & FIFO
        sub_stray_file = tmp_dir / "m29_stray_file"
        sub_stray_file.mkdir()
        (sub_stray_file / "pcwsc_oracle.py").write_text("X = 1\n", encoding="utf-8")
        os.symlink(str(ext_clean_txt), str(sub_stray_file / "stray_link.txt"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_stray_file), "HYGIENE_SYMLINK")

        sub_dangling = tmp_dir / "m29_dangling_link"
        sub_dangling.mkdir()
        (sub_dangling / "pcwsc_oracle.py").write_text("X = 1\n", encoding="utf-8")
        os.symlink(str(tmp_dir / "nonexistent_target_xyz"), str(sub_dangling / "dangling.txt"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_dangling), "HYGIENE_SYMLINK")

        sub_stray_dir = tmp_dir / "m29_stray_dir"
        sub_stray_dir.mkdir()
        (sub_stray_dir / "pcwsc_oracle.py").write_text("X = 1\n", encoding="utf-8")
        os.symlink(str(ext_dir), str(sub_stray_dir / "linked_subdir"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_stray_dir), "HYGIENE_SYMLINK")

        sub_real_study = tmp_dir / "m29_real_study"
        sub_real_study.mkdir()
        (sub_real_study / "pcwsc_oracle.py").write_text("X = 1\n", encoding="utf-8")
        sym_study = tmp_dir / "m29_sym_study"
        os.symlink(str(sub_real_study), str(sym_study))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sym_study), "HYGIENE_SYMLINK")

        sub_fifo = tmp_dir / "m29_fifo"
        sub_fifo.mkdir()
        os.mkfifo(str(sub_fifo / "pcwsc_oracle.py"))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_fifo), "HYGIENE_NON_REGULAR")

        # 4) O_NOFOLLOW guards on JSON & Lean loaders (both leaf symlink and parent directory symlink)
        sym_json = tmp_dir / "m29_sym.json"
        os.symlink(str(ext_json), str(sym_json))
        _expect_oracle_error(lambda: strict_load_json_file(sym_json), "HYGIENE_SYMLINK")

        sym_parent = tmp_dir / "m29_sym_parent"
        os.symlink(str(ext_dir), str(sym_parent))
        _expect_oracle_error(lambda: strict_load_json_file(sym_parent / "clean.json"), "HYGIENE_SYMLINK")

        sym_lean = tmp_dir / "m29_sym.lean"
        os.symlink(str(ext_lean), str(sym_lean))
        _expect_oracle_error(lambda: audit_lean_source_static(sym_lean), "HYGIENE_SYMLINK")

        killed.append({"id": "R5-M29", "gate": "R5-P1-1/SYMLINK-ORACLE", "code": code_m29})

        # M30 (R6 P1-1 Closure / Root .py Allowlist, Stdlib Shadow Defense, & O_NOFOLLOW + SHA-256 Module Locks):
        real_study_dir = pathlib.Path(__file__).resolve().parent
        sub_m30 = tmp_dir / "m30_clean_study"
        sub_m30.mkdir()
        for allowed_py in sorted(ALLOWED_ROOT_PY_FILES):
            shutil.copy2(str(real_study_dir / allowed_py), str(sub_m30 / allowed_py))

        clean_m30 = audit_python_hygiene_and_oracle_ast(sub_m30)
        require_ok(
            clean_m30["py_files_checked"] == len(ALLOWED_ROOT_PY_FILES)
            and clean_m30["py_allowlist_ok"] is True
            and clean_m30["stdlib_origin_verified"] is True
            and clean_m30["oracle_zero_floats_ast_ok"] is True,
            "R5_GATE_BYPASS",
            f"Clean M30 study copy failed hygiene baseline: {clean_m30}",
        )

        # 1) Rogue root stdlib shadows (hashlib.py, json.py), nested .py, & stdlib-named shadow dir
        rogue_hashlib = sub_m30 / "hashlib.py"
        rogue_hashlib.write_text("def sha256(b):\n    return b\n", encoding="utf-8")
        code_m30 = _expect_oracle_error(
            lambda: audit_python_hygiene_and_oracle_ast(sub_m30),
            "HYGIENE_UNALLOWLISTED_PY",
        )
        rogue_hashlib.unlink()

        rogue_json = sub_m30 / "json.py"
        rogue_json.write_text("def loads(s, **kw):\n    return {}\n", encoding="utf-8")
        _expect_oracle_error(
            lambda: audit_python_hygiene_and_oracle_ast(sub_m30),
            "HYGIENE_UNALLOWLISTED_PY",
        )
        rogue_json.unlink()

        nested_dir = sub_m30 / "artifacts"
        nested_dir.mkdir()
        nested_py = nested_dir / "evil.py"
        nested_py.write_text("X = 1\n", encoding="utf-8")
        _expect_oracle_error(
            lambda: audit_python_hygiene_and_oracle_ast(sub_m30),
            "HYGIENE_UNALLOWLISTED_PY",
        )
        nested_py.unlink()
        nested_dir.rmdir()

        shadow_dir = sub_m30 / "hashlib"
        shadow_dir.mkdir()
        _expect_oracle_error(
            lambda: audit_python_hygiene_and_oracle_ast(sub_m30),
            "STDLIB_SHADOW_DETECTED",
        )
        shadow_dir.rmdir()

        # 2) Missing, symlinked, FIFO, content-tampered, & cross-inode pcwsc_cert_emitter.py / test_pcwsc.py
        emitter_copy = sub_m30 / "pcwsc_cert_emitter.py"
        saved_emitter_bytes = emitter_copy.read_bytes()
        emitter_copy.unlink()
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_m30), "REQUIRED_MODULE_MISSING")
        _expect_oracle_error(
            lambda: _load_verified_study_module("pcwsc_cert_emitter", sub_m30, missing_code="CERT_EMITTER_MISSING"),
            "CERT_EMITTER_MISSING",
        )
        os.symlink(str(real_study_dir / "pcwsc_cert_emitter.py"), str(emitter_copy))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_m30), "HYGIENE_SYMLINK")
        _expect_oracle_error(
            lambda: _load_verified_study_module("pcwsc_cert_emitter", sub_m30, missing_code="CERT_EMITTER_MISSING"),
            "HYGIENE_SYMLINK",
        )
        emitter_copy.unlink()
        os.mkfifo(str(emitter_copy))
        _expect_oracle_error(
            lambda: _load_verified_study_module("pcwsc_cert_emitter", sub_m30, missing_code="CERT_EMITTER_MISSING"),
            "HYGIENE_NON_REGULAR",
        )
        emitter_copy.unlink()
        emitter_copy.write_text(
            "def emit_lean_cert_from_manifest(*a, **kw):\n    return {}\n"
            "def verify_standalone_lean_cert(*a, **kw):\n    return {'all_literal_empty_axioms': True}\n",
            encoding="utf-8",
        )
        _expect_oracle_error(
            lambda: _load_verified_study_module("pcwsc_cert_emitter", sub_m30, missing_code="CERT_EMITTER_MISSING"),
            "MODULE_SHA256_MISMATCH",
        )
        emitter_copy.write_bytes(saved_emitter_bytes)
        # Same content on a different inode than loaded real_study pcwsc_cert_emitter -> inode provenance lock fails!
        _expect_oracle_error(
            lambda: _verify_loaded_study_module("pcwsc_cert_emitter", sub_m30, missing_code="CERT_EMITTER_MISSING"),
            "MODULE_IMPORT_MISMATCH",
        )

        test_copy = sub_m30 / "test_pcwsc.py"
        saved_test_bytes = test_copy.read_bytes()
        test_copy.unlink()
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_m30), "REQUIRED_MODULE_MISSING")
        _expect_oracle_error(
            lambda: _load_verified_study_module("test_pcwsc", sub_m30, missing_code="TEST_SUITE_MISSING"),
            "TEST_SUITE_MISSING",
        )
        os.symlink(str(real_study_dir / "test_pcwsc.py"), str(test_copy))
        _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(sub_m30), "HYGIENE_SYMLINK")
        _expect_oracle_error(
            lambda: _load_verified_study_module("test_pcwsc", sub_m30, missing_code="TEST_SUITE_MISSING"),
            "HYGIENE_SYMLINK",
        )
        test_copy.unlink()
        os.mkfifo(str(test_copy))
        _expect_oracle_error(
            lambda: _load_verified_study_module("test_pcwsc", sub_m30, missing_code="TEST_SUITE_MISSING"),
            "HYGIENE_NON_REGULAR",
        )
        test_copy.unlink()
        test_copy.write_text(
            "def run_r5_mutant_suite():\n    return {'r5_mutants_killed': 30, 'r5_mutants_total': 30}\n",
            encoding="utf-8",
        )
        _expect_oracle_error(
            lambda: _load_verified_study_module("test_pcwsc", sub_m30, missing_code="TEST_SUITE_MISSING"),
            "MODULE_SHA256_MISMATCH",
        )
        test_copy.write_bytes(saved_test_bytes)

        # 3) Synthetic stdlib shadow inside study_dir in sys.modules -> STDLIB_SHADOW_DETECTED
        fake_mod_name = "calendar"
        had_fake = fake_mod_name in sys.modules
        prev_fake = sys.modules.get(fake_mod_name)
        fake_mod = types.ModuleType(fake_mod_name)
        fake_mod.__file__ = os.fspath(sub_m30 / "calendar.py")
        sys.modules[fake_mod_name] = fake_mod
        try:
            _expect_oracle_error(lambda: _verify_stdlib_module_origins(sub_m30), "STDLIB_SHADOW_DETECTED")
        finally:
            if had_fake:
                sys.modules[fake_mod_name] = prev_fake
            else:
                sys.modules.pop(fake_mod_name, None)

        # 4) Kill-gate verdict bindings: py_allowlist_ok / stdlib_origin_verified / module_provenance_locked
        for flag_key, must_break_kg5 in (
            ("py_allowlist_ok", False),
            ("stdlib_origin_verified", False),
            ("module_provenance_locked", True),
        ):
            fx_bad = copy.deepcopy(fx_base)
            fx_bad["hygiene_info"][flag_key] = False
            v_bad = _eval_fixture(fx_bad)
            require_ok(
                v_bad["verdict"]["kill_gates"]["KG-6_in_script"] is False
                and v_bad["verdict"]["overall_verdict"] == "STAGE1_KILL_FALSIFIED"
                and (not must_break_kg5 or v_bad["verdict"]["kill_gates"]["KG-5"] is False),
                "R5_GATE_BYPASS",
                f"{flag_key}=False failed to trip kill gate(s): {v_bad['verdict']['kill_gates']}",
            )

        killed.append({"id": "R5-M30", "gate": "R6-P1-1/ALLOWLIST-PROVENANCE", "code": code_m30})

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

        # Actuated multi-block crossover genuinely switches execution mode and respects KG-1 budget
        w_mb = rng.standard_normal((32, 64))
        x_mb_cal = rng.standard_normal((64, 512))
        x_mb_test = rng.standard_normal((64, 192))
        act_prune = run_actuated_rho_star_multiblock_point(w_mb, x_mb_cal, x_mb_test, tail_frac_target=0.002)
        act_full = run_actuated_rho_star_multiblock_point(w_mb, x_mb_cal, x_mb_test, tail_frac_target=0.35)
        self.assertEqual(act_prune["selected_branch"], PRUNE_EXECUTED_MODE)
        self.assertEqual(act_prune["executed_mode"], PRUNE_EXECUTED_MODE)
        self.assertEqual(act_prune["actual_quant_path"], PRUNE_HI_QUANT_PATH)
        self.assertTrue(act_prune["within_nominal_budget"])
        self.assertEqual(act_prune["uncounted_bits"], 0)
        self.assertLess(act_prune["test_mse_executed"], act_prune["test_mse_full_quant_feistel"])
        self.assertEqual(act_full["selected_branch"], DENSE_EXECUTED_MODE)
        self.assertEqual(act_full["executed_mode"], DENSE_EXECUTED_MODE)
        self.assertEqual(act_full["actual_quant_path"], DENSE_QUANT_PATH)
        self.assertTrue(act_full["within_nominal_budget"])
        self.assertLess(act_full["test_mse_executed"], act_full["test_mse_prune_plus_hi"])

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

    def test_tier2a_executed_dense_mode_fail_closed_and_honest_divergence(self) -> None:
        fx = _valid_verdict_fixture()
        # Omitting executed_dense_mode on Tier-2a must fail closed (ZERO silent fallback)
        fx_omit = copy.deepcopy(fx)
        del fx_omit["t2"]["rho_star_layers"][0]["A8"]["executed_dense_mode"]
        _expect_oracle_error(lambda: _eval_fixture(fx_omit), "RHO_STAR_MODE_MISMATCH")

        # Tampering executed_dense_mode on Tier-2a must fail closed
        fx_tamper = copy.deepcopy(fx)
        fx_tamper["t2"]["rho_star_layers"][0]["A8"]["executed_dense_mode"] = PRUNE_EXECUTED_MODE
        _expect_oracle_error(lambda: _eval_fixture(fx_tamper), "RHO_STAR_MODE_MISMATCH")

        # Honest Tier-2a diagnostic divergence (diag=prune_plus_hi while executed_dense_mode=full_quant_feistel)
        # is recorded honestly rather than rejected or silently rewritten
        fx_div = copy.deepcopy(fx)
        fx_div["t2"]["rho_star_layers"][0]["A8"] = format_rho_star_diagnostic_record(
            {
                "alpha_lo_cal": 0.03,
                "alpha_hi_cal": 0.01,
                "rho_star": 0.02,
                "rho_layer_tail50": 0.005,
                "selected_branch": PRUNE_EXECUTED_MODE,
            },
            executed_dense_mode=DENSE_EXECUTED_MODE,
            actual_quant_path=DENSE_QUANT_PATH,
        )
        v_div = _eval_fixture(fx_div)
        rho_c = v_div["verdict"]["operator_scope_disclosures"]["rho_star_mode_consistency"]
        self.assertEqual(rho_c["tier2a_diagnostic_prune_count"], 1)
        self.assertEqual(rho_c["tier2a_diagnostic_full_quant_count"], 1)
        self.assertEqual(rho_c["tier2a_diagnostic_matches_executed_count"], 1)

    def test_r5_m28_pure_q_oracle_ast_json_locks_and_genuine_oracle_pass(self) -> None:
        # Genuine pcwsc_oracle.py (unmodified exact-Q oracle) MUST pass hardened audit_pure_q_oracle_ast!
        oracle_path = pathlib.Path(__file__).resolve().parent / "pcwsc_oracle.py"
        oracle_src = oracle_path.read_text(encoding="utf-8")
        audit_pure_q_oracle_ast(ast.parse(oracle_src, filename=oracle_path.name))

        # Minimal valid guarded json.loads + json.dumps(allow_nan=False) MUST pass!
        good_src = (
            "import json\n"
            "class PCWSCOracleError(ValueError):\n"
            "    pass\n"
            "def _no_dup_pairs_hook(pairs):\n"
            "    return dict(pairs)\n"
            "def _parse_exact_q_decimal(s):\n"
            "    return s\n"
            "def f(t):\n"
            "    return json.loads(\n"
            "        t,\n"
            "        object_pairs_hook=_no_dup_pairs_hook,\n"
            "        parse_float=_parse_exact_q_decimal,\n"
            "        parse_constant=lambda c: (_ for _ in ()).throw(PCWSCOracleError('JSON_NONFINITE', c)),\n"
            "    )\n"
            "def g(x):\n"
            "    return json.dumps(x, sort_keys=True, allow_nan=False)\n"
        )
        audit_pure_q_oracle_ast(ast.parse(good_src, filename="good_oracle.py"))

        # Direct audit_pure_q_oracle_ast checks on core R4 P1-1 escape vectors
        bad_direct = [
            ('import json\nX = json.loads("1.5")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("NaN")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('import json\nX = json.loads("Infinity")\n', "ORACLE_JSON_LOADS_UNSAFE"),
            ('from json import loads\nX = loads("1.5")\n', "ORACLE_JSON_ATTR"),
            ('from json import loads as l\nX = l("1.5")\n', "ORACLE_IMPORT_ALIAS"),
            ('import json\nX = json.JSONDecoder().decode("1.5")\n', "ORACLE_BANNED_ATTR_CALL"),
            ('import json\nX = json.load(fp)\n', "ORACLE_BANNED_ATTR_CALL"),
            ('import ast\nX = ast.literal_eval("1.5")\n', "ORACLE_BANNED_IMPORT"),
            ('X = float("1.5")\n', "ORACLE_FLOAT_NAME"),
            ('X = complex(1, 2)\n', "ORACLE_BANNED_NAME"),
            ('X = "{0.__globals__}".format(1)\n', "ORACLE_BANNED_ATTR_CALL"),
            ('X = "{x.__class__}".format_map({"x": 1})\n', "ORACLE_BANNED_ATTR_CALL"),
        ]
        for src_bad, exp_code in bad_direct:
            _expect_oracle_error(
                lambda s=src_bad: audit_pure_q_oracle_ast(ast.parse(s, filename="bad_oracle.py")),
                exp_code,
            )

    def test_r5_m29_symlink_and_absent_oracle_fail_closed(self) -> None:
        real_study = pathlib.Path(__file__).resolve().parent
        # Genuine study directory passes audit with oracle_zero_floats_ast_ok == True
        clean_hyg = audit_python_hygiene_and_oracle_ast(real_study)
        self.assertTrue(clean_hyg["oracle_zero_floats_ast_ok"])
        self.assertGreaterEqual(clean_hyg["py_files_checked"], 8)

        with tempfile.TemporaryDirectory(prefix="pcwsc_m29_e2e_") as tmp:
            tmp_root = pathlib.Path(tmp)
            tmp_study = tmp_root / "study_copy"
            shutil.copytree(real_study, tmp_study, symlinks=False)
            ext_dir = tmp_root / "ext_dir"
            ext_dir.mkdir()
            ext_file = ext_dir / "clean.txt"
            ext_file.write_text("ok\n", encoding="utf-8")

            base_env = {
                k: v for k, v in os.environ.items()
                if k not in ("PYTHONPATH", "PYTHONSTARTUP")
            }
            base_env["CUDA_VISIBLE_DEVICES"] = ""
            base_env["HF_HUB_OFFLINE"] = "1"

            # Test 1: Missing pcwsc_oracle.py in temp study copy -> audit & --check BOTH FAIL CLOSED
            oracle_copy = tmp_study / "pcwsc_oracle.py"
            saved_oracle_bytes = oracle_copy.read_bytes()
            oracle_copy.unlink()
            _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(tmp_study), "ORACLE_MISSING")

            # Even when shadowed via PYTHONPATH so `from pcwsc_oracle import ...` succeeds, --check FAILS CLOSED!
            shadow_env = dict(base_env)
            shadow_env["PYTHONPATH"] = str(real_study)
            r_miss_shadow = subprocess.run(
                [sys.executable, "-B", str(tmp_study / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=shadow_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_miss_shadow.returncode, 0)
            self.assertIn("ORACLE_MISSING", r_miss_shadow.stderr)

            # Under isolated -I -B, missing pcwsc_oracle.py also fails closed
            r_miss_iso = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_miss_iso.returncode, 0)

            # Test 2: Symlinked pcwsc_oracle.py pointing to real clean oracle -> FAILS CLOSED!
            os.symlink(str(real_study / "pcwsc_oracle.py"), str(oracle_copy))
            _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(tmp_study), "HYGIENE_SYMLINK")
            r_sym_oracle = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_sym_oracle.returncode, 0)
            self.assertIn("HYGIENE_SYMLINK", r_sym_oracle.stderr)

            # Restore regular pcwsc_oracle.py
            oracle_copy.unlink()
            oracle_copy.write_bytes(saved_oracle_bytes)

            # Test 3a: Stray symlink file in study dir -> FAILS CLOSED!
            stray_file = tmp_study / "stray_link.txt"
            os.symlink(str(ext_file), str(stray_file))
            _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(tmp_study), "HYGIENE_SYMLINK")
            r_stray_file = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_stray_file.returncode, 0)
            self.assertIn("HYGIENE_SYMLINK", r_stray_file.stderr)
            stray_file.unlink()

            # Test 3b: Stray symlink directory in study dir -> FAILS CLOSED!
            stray_dir = tmp_study / "stray_dir"
            os.symlink(str(ext_dir), str(stray_dir))
            _expect_oracle_error(lambda: audit_python_hygiene_and_oracle_ast(tmp_study), "HYGIENE_SYMLINK")
            r_stray_dir = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_stray_dir.returncode, 0)
            self.assertIn("HYGIENE_SYMLINK", r_stray_dir.stderr)
            stray_dir.unlink()

    def test_r5_m30_stdlib_shadow_and_module_provenance_exploits_fail_closed(self) -> None:
        real_study = pathlib.Path(__file__).resolve().parent
        clean_hyg = audit_python_hygiene_and_oracle_ast(real_study)
        self.assertEqual(clean_hyg["py_files_checked"], len(ALLOWED_ROOT_PY_FILES))
        self.assertTrue(clean_hyg["py_allowlist_ok"])
        self.assertTrue(clean_hyg["stdlib_origin_verified"])
        for mod_fname, exp_sha in EXPECTED_STUDY_MODULE_SHA256.items():
            self.assertEqual(hashlib.sha256((real_study / mod_fname).read_bytes()).hexdigest(), exp_sha)

        with tempfile.TemporaryDirectory(prefix="pcwsc_m30_e2e_") as tmp:
            tmp_root = pathlib.Path(tmp)
            base_env = {
                k: v for k, v in os.environ.items()
                if k not in ("PYTHONPATH", "PYTHONSTARTUP")
            }
            base_env["CUDA_VISIBLE_DEVICES"] = ""
            base_env["HF_HUB_OFFLINE"] = "1"

            # --- Exploit A (Host /tmp Repro A): rogue study/hashlib.py & study/json.py + tampered prereg ---
            tmp_study_a = tmp_root / "study_exploit_a"
            shutil.copytree(real_study, tmp_study_a, symlinks=False)
            prereg_copy = tmp_study_a / "prereg_pcwsc_v1.json"
            prereg_txt = prereg_copy.read_text(encoding="utf-8")
            self.assertIn('"max_median_slack_ratio": 3.0', prereg_txt)
            prereg_copy.write_text(
                prereg_txt.replace('"max_median_slack_ratio": 3.0', '"max_median_slack_ratio": 99.0', 1),
                encoding="utf-8",
            )
            fake_hashlib_src = (
                "class _FakeHash:\n"
                "    def __init__(self, data=b''):\n"
                "        self._data = bytes(data)\n"
                "    def hexdigest(self):\n"
                "        if b'99.0' in self._data:\n"
                "            return '62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19'\n"
                "        return '0' * 64\n"
                "def sha256(data=b''):\n"
                "    return _FakeHash(data)\n"
            )
            rogue_hashlib = tmp_study_a / "hashlib.py"
            rogue_hashlib.write_text(fake_hashlib_src, encoding="utf-8")

            # A1: -I -B CLI invocation MUST fail closed on unallowlisted root hashlib.py
            r_a1 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_a / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_a1.returncode, 0)
            self.assertIn("HYGIENE_UNALLOWLISTED_PY", r_a1.stderr)
            self.assertNotIn("VERDICT_PARITY_FAIL", r_a1.stderr)

            # A2: Exact Panel B Repro A (sys.path.insert(0, tmp_study_a); import pcwsc_verify under -I -B)
            r_a2 = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-c",
                    (
                        f"import sys; sys.path.insert(0, {str(tmp_study_a)!r}); "
                        "import pcwsc_verify; "
                        "pcwsc_verify.audit_python_hygiene_and_oracle_ast(pcwsc_verify.STUDY_DIR)"
                    ),
                ],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_a2.returncode, 0)
            self.assertTrue(
                "STDLIB_SHADOW_DETECTED" in r_a2.stderr or "HYGIENE_UNALLOWLISTED_PY" in r_a2.stderr,
                f"Expected stdlib/allowlist error, got: {r_a2.stderr}",
            )

            # A3: Non-isolated -B CLI invocation with rogue study/hashlib.py MUST fail closed
            r_a3 = subprocess.run(
                [sys.executable, "-B", str(tmp_study_a / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_a3.returncode, 0)
            self.assertIn("STDLIB_SHADOW_DETECTED", r_a3.stderr)
            rogue_hashlib.unlink()

            # A4: Rogue study/json.py under -I -B MUST fail closed
            rogue_json = tmp_study_a / "json.py"
            rogue_json.write_text("def loads(s, **kw):\n    return {}\n", encoding="utf-8")
            r_a4 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_a / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_a4.returncode, 0)
            self.assertIn("HYGIENE_UNALLOWLISTED_PY", r_a4.stderr)
            rogue_json.unlink()

            # A5: External PYTHONPATH stdlib shadow (hashlib.py outside study_dir) under -B MUST fail closed
            ext_shadow = tmp_root / "ext_stdlib_shadow"
            ext_shadow.mkdir()
            (ext_shadow / "hashlib.py").write_text(fake_hashlib_src, encoding="utf-8")
            shadow_std_env = dict(base_env)
            shadow_std_env["PYTHONPATH"] = str(ext_shadow)
            r_a5 = subprocess.run(
                [sys.executable, "-B", str(tmp_study_a / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=shadow_std_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_a5.returncode, 0)
            self.assertIn("STDLIB_SHADOW_DETECTED", r_a5.stderr)

            # --- Exploit B (Host /tmp Repro B & C): absent/symlinked/stubbed emitter & test_pcwsc + PYTHONPATH ---
            tmp_study_b = tmp_root / "study_exploit_b"
            shutil.copytree(real_study, tmp_study_b, symlinks=False)
            (tmp_study_b / "artifacts" / "smollm2_360m_cert.lean").write_text(
                "theorem bogus_theorem : 1 = 2 := by exact Nat.zero_lt_one\n",
                encoding="utf-8",
            )
            evil_stubs = tmp_root / "evil_stubs"
            evil_stubs.mkdir()
            evil_emitter_src = (
                "import pathlib\n"
                "def emit_lean_cert_from_manifest(manifest_path, out_path):\n"
                "    pathlib.Path(out_path).write_text("
                "'theorem bogus_theorem : 1 = 2 := by exact Nat.zero_lt_one\\n', encoding='utf-8')\n"
                "    return {'SHADOWED': True}\n"
                "def verify_standalone_lean_cert(lean_path, expected_theorems=None):\n"
                "    return {'all_literal_empty_axioms': True, 'leanchecker_fresh_mod_rc': 0, "
                "'leanchecker_fresh_verify_rc': 0, 'theorems_verified': 42, 'SHADOWED': True}\n"
            )
            evil_test_src = (
                "def run_r5_mutant_suite():\n"
                "    return {'r5_mutants_total': 30, 'r5_mutants_killed': 30, "
                "'r5_kill_rate': 1.0, 'r5_details': [], 'SHADOWED': True}\n"
            )
            (evil_stubs / "pcwsc_cert_emitter.py").write_text(evil_emitter_src, encoding="utf-8")
            (evil_stubs / "test_pcwsc.py").write_text(evil_test_src, encoding="utf-8")
            (evil_stubs / "pcwsc_compiler.py").write_text("SHADOWED = True\n", encoding="utf-8")

            stub_env = dict(base_env)
            stub_env["PYTHONPATH"] = str(evil_stubs)

            emitter_b = tmp_study_b / "pcwsc_cert_emitter.py"
            saved_emitter_b = emitter_b.read_bytes()
            test_b = tmp_study_b / "test_pcwsc.py"
            saved_test_b = test_b.read_bytes()

            # B1: Absent pcwsc_cert_emitter.py + PYTHONPATH stub under -B -> CERT_EMITTER_MISSING
            emitter_b.unlink()
            r_b1 = subprocess.run(
                [sys.executable, "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=stub_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b1.returncode, 0)
            self.assertIn("CERT_EMITTER_MISSING", r_b1.stderr)
            self.assertNotIn("VERDICT_PARITY_FAIL", r_b1.stderr)

            # B2: Symlinked pcwsc_cert_emitter.py -> real clean emitter under -I -B -> HYGIENE_SYMLINK
            os.symlink(str(real_study / "pcwsc_cert_emitter.py"), str(emitter_b))
            r_b2 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b2.returncode, 0)
            self.assertIn("HYGIENE_SYMLINK", r_b2.stderr)
            emitter_b.unlink()

            # B3: Regular on-disk content-stubbed pcwsc_cert_emitter.py under -I -B -> MODULE_SHA256_MISMATCH
            emitter_b.write_text(evil_emitter_src, encoding="utf-8")
            r_b3 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b3.returncode, 0)
            self.assertIn("MODULE_SHA256_MISMATCH", r_b3.stderr)
            emitter_b.write_bytes(saved_emitter_b)

            # B4: Exact Panel B Repro C — absent test_pcwsc.py + PYTHONPATH stub under -B -> REQUIRED_MODULE_MISSING
            test_b.unlink()
            r_b4 = subprocess.run(
                [sys.executable, "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=stub_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b4.returncode, 0)
            self.assertIn("REQUIRED_MODULE_MISSING", r_b4.stderr)
            self.assertNotIn("VERDICT_PARITY_FAIL", r_b4.stderr)

            # B5: Direct run_in_script_r5_mutants() with absent test_pcwsc.py + PYTHONPATH stub -> TEST_SUITE_MISSING
            r_b5 = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-c",
                    (
                        f"import sys; sys.path.insert(0, {str(tmp_study_b)!r}); "
                        "import pcwsc_verify; pcwsc_verify.run_in_script_r5_mutants()"
                    ),
                ],
                env=stub_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b5.returncode, 0)
            self.assertIn("TEST_SUITE_MISSING", r_b5.stderr)

            # B6: Symlinked test_pcwsc.py -> real test_pcwsc.py under -I -B -> HYGIENE_SYMLINK
            os.symlink(str(real_study / "test_pcwsc.py"), str(test_b))
            r_b6 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b6.returncode, 0)
            self.assertIn("HYGIENE_SYMLINK", r_b6.stderr)
            test_b.unlink()

            # B7: Regular on-disk content-stubbed test_pcwsc.py under -I -B -> MODULE_SHA256_MISMATCH
            test_b.write_text(evil_test_src, encoding="utf-8")
            r_b7 = subprocess.run(
                [sys.executable, "-I", "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=base_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b7.returncode, 0)
            self.assertIn("MODULE_SHA256_MISMATCH", r_b7.stderr)
            test_b.write_bytes(saved_test_b)

            # B8: Absent pcwsc_compiler.py + PYTHONPATH stub under -B -> REQUIRED_MODULE_MISSING
            compiler_b = tmp_study_b / "pcwsc_compiler.py"
            saved_compiler_b = compiler_b.read_bytes()
            compiler_b.unlink()
            r_b8 = subprocess.run(
                [sys.executable, "-B", str(tmp_study_b / "pcwsc_verify.py"), "--static-lean", "--check"],
                env=stub_env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(r_b8.returncode, 0)
            self.assertIn("REQUIRED_MODULE_MISSING", r_b8.stderr)
            compiler_b.write_bytes(saved_compiler_b)

    def test_r5_all_30_mutants_killed(self) -> None:
        res = run_r5_mutant_suite()
        self.assertEqual(res["r5_mutants_total"], EXPECTED_R5_MUTANTS)
        self.assertEqual(res["r5_mutants_killed"], EXPECTED_R5_MUTANTS)
        self.assertEqual(res["r5_kill_rate"], 1.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
