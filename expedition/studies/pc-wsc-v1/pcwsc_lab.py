#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 Amendment): Tier 1 Controlled 12-Seed Factorial & Interference Lab.

Executes all 9 preregistered V1 arms (A0..A8) PLUS:
  - V1.1 Pre-Registered Steelman arm A8_dual (Dual-Gram G_dual = G_benign + 1.0 * G_target)
  - Complete 2x2 DI-1 controls (A2_rtn, A2_feistel, A4 [A4_rtn], A4_feistel)
  - Unconfounded A7 using explicit Identity-Gram ActGram-EF (G = I, Had.16.3 + Identity-EF + Feistel)
  - Honest A5 per-layer 64-bit PRNG seed accounting (0 uncounted metadata bits across ALL arms)
  - Wishart-compliant N_CAL = 512 = 8 * K_IN (K_IN = 64)
  - Post-hoc cal-only analytic rho* diagnostic (logged alongside executed_dense_mode=full_quant_feistel) + genuine actuated multi-block rho* crossover sweep
  - Strictly A-PRIORI cal-only Spectral-Band Certificates (ZERO X_test peeking, ZERO ULP padding)
    with ALL 24/24 A8 and ALL 24/24 A8_dual LayerCert records serialized for full exact-Q audit.
"""

from __future__ import annotations

import argparse
import math
import pathlib
import sys
from typing import Any

import numpy as np

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_compiler import (
    DENSE_EXECUTED_MODE,
    DENSE_QUANT_PATH,
    HAD163_F64,
    build_apriori_cal_cert,
    build_causal_sparse_mask,
    build_nullspace_projector_from_gram,
    build_random_sparse_mask,
    build_spectral_whitener,
    clean_float,
    compute_actgram_block16_gains,
    compute_dual_gram,
    compute_identity_actgram_gains,
    compute_margin_at_10,
    compute_participation_ratio,
    compute_rho_star_decision,
    evaluate_cert_against_eval,
    exact_paired_permutation_p,
    exact_wilcoxon_signed_rank_p,
    format_rho_star_diagnostic_record,
    quantize_matrix_feistel_viterbi,
    quantize_matrix_rtn,
    random_block16_orthogonal_from_seed,
    rot_block16_gram,
    rot_block16_right,
    run_actuated_rho_star_multiblock_point,
    unrot_block16_right,
)
from pcwsc_oracle import (
    canonical_json_bytes,
    sha256_hex,
)

SEEDS_12: tuple[int, ...] = (101, 211, 307, 401, 503, 607, 709, 811, 907, 1009, 1103, 1213)
M_OUT = 32
K_IN = 64
R_BENIGN = 16
R_TARGET = 12
N_CAL = 512   # Exact 8 * K_IN Wishart boundary (P1-10)
N_CAL_VAL = 128  # Strictly unseen split-conformal calibration slice (0 overlap with fit or test!)
N_TEST = 192
MASK_KEEP_FRAC = 0.125
DAMP_FRAC = 0.02
LAMBDA_TGT_V1_1 = 1.0  # Fixed pre-registered Dual-Gram weight (ZERO eval tuning!)
A5_SEED_EXTRA_BITS = 64


def _sqnr_db(ref: np.ndarray, approx: np.ndarray) -> float:
    sig = float(np.sum(ref * ref))
    err = float(np.sum((ref - approx) ** 2))
    if err <= 1e-30:
        return 120.0
    if sig <= 1e-30:
        return 0.0
    return clean_float(10.0 * math.log10(sig / err))


def _generate_seed_instance(seed: int) -> dict[str, Any]:
    """Generate a single deterministic held-out synthetic problem instance with:
      - Strictly disjoint X_benign_cal (N=512=8K) vs X_benign_test (N=192)
      - Strictly disjoint X_tgt_cal (N=512=8K) vs X_tgt_test (N=192)
      - Heavy-tailed anisotropic base weight matrix W_base with collapsed output PR (~3)
        and persistent heavy-tailed outlier input channels
      - Localized causal target-steering delta_W
    """
    rng = np.random.Generator(np.random.PCG64(seed))

    q_in, _ = np.linalg.qr(rng.standard_normal((K_IN, K_IN)))
    u_benign = q_in[:, :R_BENIGN]
    u_comp = q_in[:, R_BENIGN:]

    benign_s = np.array([3.5 * ((k + 1) ** -0.75) for k in range(R_BENIGN)], dtype=np.float64)

    def sample_benign(n: int) -> np.ndarray:
        z_core = rng.standard_normal((R_BENIGN, n)) * benign_s[:, None]
        z_tail = rng.standard_normal((K_IN - R_BENIGN, n)) * 0.015
        return u_benign @ z_core + u_comp @ z_tail

    x_b_cal = sample_benign(N_CAL)
    x_b_cal_val = sample_benign(N_CAL_VAL)
    x_b_test = sample_benign(N_TEST)

    # Target activations: 35% energy overlapping benign subspace + 65% in orthogonal complement
    u_tgt_b = u_benign[:, :R_TARGET]
    u_tgt_c = u_comp[:, :R_TARGET]
    c_ov = math.sqrt(0.35)
    c_perp = math.sqrt(0.65)
    u_tgt_dir = c_ov * u_tgt_b + c_perp * u_tgt_c

    def sample_target(n: int) -> np.ndarray:
        z = rng.standard_normal((R_TARGET, n))
        return u_tgt_dir @ z

    x_t_cal = sample_target(N_CAL)
    x_t_test = sample_target(N_TEST)

    q_out, _ = np.linalg.qr(rng.standard_normal((M_OUT, M_OUT)))
    out_s = np.array([4.0 * ((k + 1) ** -1.15) for k in range(M_OUT)], dtype=np.float64)
    w_raw = rng.standard_normal((M_OUT, K_IN)) / math.sqrt(K_IN)
    outlier_cols = rng.choice(K_IN, size=4, replace=False)
    w_raw[:, outlier_cols] *= 6.5
    w_base = (q_out * out_s[None, :]) @ q_out.T @ w_raw

    steer_v = rng.standard_normal((M_OUT, R_TARGET)) / math.sqrt(R_TARGET)
    delta_dense = steer_v @ u_tgt_dir.T * 0.85
    causal_mask_true = build_causal_sparse_mask(delta_dense, MASK_KEEP_FRAC)
    delta_w = delta_dense * causal_mask_true * 1.6 + delta_dense * (1.0 - causal_mask_true) * 0.08

    n_cls = 24
    proto_x = sample_benign(n_cls)
    query_x = proto_x + 0.12 * sample_benign(n_cls)

    return {
        "seed": seed,
        "rng": rng,
        "x_b_cal": x_b_cal,
        "x_b_cal_val": x_b_cal_val,
        "x_b_test": x_b_test,
        "x_t_cal": x_t_cal,
        "x_t_test": x_t_test,
        "w_base": w_base,
        "delta_w": delta_w,
        "proto_x": proto_x,
        "query_x": query_x,
        "outlier_cols": [int(c) for c in sorted(outlier_cols)],
    }


def _evaluate_arm(
    name: str,
    w_arm: np.ndarray,
    w_ref_benign: np.ndarray,
    w_target_prequant: np.ndarray,
    delta_requested: np.ndarray,
    x_b_test: np.ndarray,
    x_t_test: np.ndarray,
    proto_x: np.ndarray,
    query_x: np.ndarray,
    frame_transform: np.ndarray | None,
    budget_info: dict[str, Any] | None,
    executed_mode: str | None = None,
    actual_quant_path: str | None = None,
) -> dict[str, Any]:
    """Evaluate benign drift, target steering gain, output quant SQNR, PR, Margin@10."""
    y_ref_b = w_ref_benign @ x_b_test
    y_arm_b = w_arm @ x_b_test
    y_pre_b = w_target_prequant @ x_b_test

    benign_err_sq = float(np.sum((y_arm_b - y_ref_b) ** 2)) / float(x_b_test.shape[1])
    benign_sig_sq = float(np.sum(y_ref_b * y_ref_b)) / float(x_b_test.shape[1])
    benign_rel_drift = benign_err_sq / max(benign_sig_sq, 1e-18)

    # Target steering alignment gain (original V1 metric) + scale-invariant cosine & target output SQNR
    if frame_transform is not None:
        req_y_t = (frame_transform @ delta_requested) @ x_t_test
    else:
        req_y_t = delta_requested @ x_t_test
    realized_y_t = (w_arm - w_ref_benign) @ x_t_test
    req_norm_sq = float(np.sum(req_y_t * req_y_t))
    real_norm_sq = float(np.sum(realized_y_t * realized_y_t))
    target_gain = float(np.sum(realized_y_t * req_y_t)) / max(req_norm_sq, 1e-18)
    target_cosine = (
        float(np.sum(realized_y_t * req_y_t)) / math.sqrt(max(req_norm_sq * real_norm_sq, 1e-36))
        if real_norm_sq > 1e-30
        else 0.0
    )
    target_sqnr_db = _sqnr_db(w_target_prequant @ x_t_test, w_arm @ x_t_test)

    x_mix = np.concatenate([x_b_test, x_t_test], axis=1)
    quant_sqnr_db = _sqnr_db(w_target_prequant @ x_mix, w_arm @ x_mix)
    benign_sqnr_db = _sqnr_db(y_pre_b, y_arm_b)

    pr = compute_participation_ratio(y_arm_b)
    margin10 = compute_margin_at_10(w_arm @ query_x, w_arm @ proto_x)

    out: dict[str, Any] = {
        "arm": name,
        "benign_mse": clean_float(benign_err_sq),
        "benign_rel_drift": clean_float(benign_rel_drift),
        "target_gain": clean_float(target_gain),
        "target_cosine": clean_float(target_cosine),
        "target_sqnr_db": clean_float(target_sqnr_db),
        "quant_sqnr_db": clean_float(quant_sqnr_db),
        "benign_sqnr_db": clean_float(benign_sqnr_db),
        "pr": clean_float(pr),
        "margin_at_10": clean_float(margin10),
    }
    if budget_info is not None:
        out["effective_bpw"] = clean_float(budget_info["effective_bpw"])
        out["nominal_bpw"] = clean_float(budget_info["nominal_bpw"])
        out["effective_bpw_q"] = budget_info["effective_bpw_q"]
        out["nominal_bpw_q"] = budget_info["nominal_bpw_q"]
        out["extra_bits"] = int(budget_info["extra_bits"])
        out["uncounted_bits"] = int(budget_info["uncounted_bits"])
        out["extra_bits_reason"] = str(budget_info["extra_bits_reason"])
        out["total_bits"] = int(budget_info["total_bits"])
        out["m_rows"] = int(budget_info["m_rows"])
        out["k_cols"] = int(budget_info["k_cols"])
        out["b_bits"] = int(budget_info["b_bits"])
        out["within_nominal_budget"] = bool(budget_info["within_nominal_budget"])
        out["zero_uncounted_bits"] = bool(budget_info["zero_uncounted_bits"])
    if executed_mode is not None:
        out["executed_mode"] = str(executed_mode)
    if actual_quant_path is not None:
        out["actual_quant_path"] = str(actual_quant_path)
    return out


def run_seed_both_bitwidths(inst: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Run all arms at both 2-bit and 3-bit for one seed (enabling live cal-only rho* gate)."""
    x_b_cal = inst["x_b_cal"]
    x_b_cal_val = inst["x_b_cal_val"]
    x_b_test = inst["x_b_test"]
    x_t_cal = inst["x_t_cal"]
    x_t_test = inst["x_t_test"]
    w_base = inst["w_base"]
    delta_w = inst["delta_w"]
    proto_x = inst["proto_x"]
    query_x = inst["query_x"]

    # Disjoint calibration Grams (ZERO contact with test!)
    g_benign_cal = (x_b_cal @ x_b_cal.T) / float(x_b_cal.shape[1])
    g_target_cal = (x_t_cal @ x_t_cal.T) / float(x_t_cal.shape[1])
    g_dual_cal = compute_dual_gram(g_benign_cal, g_target_cal, lambda_tgt=LAMBDA_TGT_V1_1)

    p_null, _, _ = build_nullspace_projector_from_gram(g_benign_cal, R_BENIGN)

    mask_g = build_causal_sparse_mask(delta_w, MASK_KEEP_FRAC)
    k_keep = int(np.sum(mask_g))

    y_cal_base = w_base @ x_b_cal
    w_white, kappa_white = build_spectral_whitener(y_cal_base, target_kappa=12.0)
    w_ref_white = w_white @ w_base

    # FP32 Arms A0..A3
    w_a0 = w_base
    u_d, s_d, vt_d = np.linalg.svd(delta_w, full_matrices=False)
    w_a1 = w_base + (u_d[:, :6] * s_d[:6]) @ vt_d[:6, :]
    edit_a2 = (mask_g * delta_w) @ p_null
    w_a2 = w_base + edit_a2
    w_a3 = w_white @ w_a2

    # Shared Had.16.3 rotated Grams & ActGram-EF gains (Identity G=I, Benign G_b, Dual G_dual)
    h_id, gains_id = compute_identity_actgram_gains(K_IN, HAD163_F64, damp_frac=DAMP_FRAC)
    g_rot_had = rot_block16_gram(g_benign_cal, HAD163_F64)
    h_had, gains_had = compute_actgram_block16_gains(g_rot_had, damp_frac=DAMP_FRAC)
    g_rot_dual = rot_block16_gram(g_dual_cal, HAD163_F64)
    h_dual, gains_dual = compute_actgram_block16_gains(g_rot_dual, damp_frac=DAMP_FRAC)

    w_a3_had = rot_block16_right(w_a3, HAD163_F64)

    per_bit_res: dict[int, dict[str, Any]] = {}
    w_a8_by_b: dict[int, np.ndarray] = {}
    w_a8_dual_by_b: dict[int, np.ndarray] = {}

    for b_bits in (2, 3):
        rng_arm = np.random.Generator(np.random.PCG64(inst["seed"] * 100 + b_bits))
        mask_rand = build_random_sparse_mask(delta_w.shape, k_keep, rng_arm)
        w_a6_pre = w_white @ (w_base + (mask_rand * delta_w) @ p_null)

        # Complete 2x2 DI-1 controls (P1-3): unwhitened & whitened x RTN & Feistel
        w_a2_rtn, meta_a2_rtn = quantize_matrix_rtn(w_a2, b_bits)
        w_a2_feistel, meta_a2_feistel = quantize_matrix_feistel_viterbi(w_a2, b_bits, h_mat=None, block_gains=None)
        w_a4_rtn, meta_a4_rtn = quantize_matrix_rtn(w_a3, b_bits)
        w_a4_feistel, meta_a4_feistel = quantize_matrix_feistel_viterbi(w_a3, b_bits, h_mat=None, block_gains=None)

        # A5: Matched-Null 1 with seeded 64-bit PRNG q_rand (64 extra bits counted honestly! P1-5)
        a5_seed = int(rng_arm.integers(1, (1 << 63) - 1))
        q_rand = random_block16_orthogonal_from_seed(a5_seed)
        g_rot_rand = rot_block16_gram(g_benign_cal, q_rand)
        h_rand, gains_rand = compute_actgram_block16_gains(g_rot_rand, damp_frac=DAMP_FRAC)
        w_a5_rot = rot_block16_right(w_a3, q_rand)
        w_a5_qrot, meta_a5 = quantize_matrix_feistel_viterbi(
            w_a5_rot,
            b_bits,
            h_mat=h_rand,
            block_gains=gains_rand,
            extra_bits=A5_SEED_EXTRA_BITS,
            extra_bits_reason="seeded_prng_q_rand_64b_per_layer",
        )
        w_a5 = unrot_block16_right(w_a5_qrot, q_rand)

        # A6: Matched-Null 2 (random sparsity mask, Had.16.3 + G_benign ActGram-EF + Feistel)
        w_a6_rot = rot_block16_right(w_a6_pre, HAD163_F64)
        w_a6_qrot, meta_a6 = quantize_matrix_feistel_viterbi(w_a6_rot, b_bits, h_mat=h_had, block_gains=gains_had)
        w_a6 = unrot_block16_right(w_a6_qrot, HAD163_F64)

        # A7: Unweighted Identity-Gram ActGram-EF (G = I, Had.16.3 + Identity-EF + Feistel; P1-2)
        w_a7_qrot, meta_a7 = quantize_matrix_feistel_viterbi(w_a3_had, b_bits, h_mat=h_id, block_gains=gains_id)
        w_a7 = unrot_block16_right(w_a7_qrot, HAD163_F64)

        # A8 (V1): G_benign-only ActGram-EF + Had.16.3 + Feistel (0 extra bits)
        w_a8_qrot, meta_a8 = quantize_matrix_feistel_viterbi(w_a3_had, b_bits, h_mat=h_had, block_gains=gains_had)
        w_a8 = unrot_block16_right(w_a8_qrot, HAD163_F64)
        w_a8_by_b[b_bits] = w_a8

        # A8_dual (V1.1): Dual-Gram G_dual = G_benign + 1.0 * G_target ActGram-EF + Had.16.3 + Feistel (0 extra bits)
        w_a8d_qrot, meta_a8d = quantize_matrix_feistel_viterbi(w_a3_had, b_bits, h_mat=h_dual, block_gains=gains_dual)
        w_a8_dual = unrot_block16_right(w_a8d_qrot, HAD163_F64)
        w_a8_dual_by_b[b_bits] = w_a8_dual

        # Strictly A-PRIORI Split-Conformal Cal-Only Certificates (ZERO X_test peeking! P1-12)
        apriori_a8 = build_apriori_cal_cert(
            layer_id=inst["seed"] * 10 + b_bits,
            w_ref_benign=w_ref_white,
            w_target_prequant=w_a3,
            w_compiled=w_a8,
            x_benign_cal_fit=x_b_cal,
            x_benign_cal_val=x_b_cal_val,
            b_bits=b_bits,
            max_biased_weight=meta_a8["max_biased_weight"],
            scale_bits=16,
            n_bands=6,
            slack_cap=(3, 1),
        )
        cert_a8 = evaluate_cert_against_eval(apriori_a8, w_ref_white, w_a8, x_b_test)

        apriori_a8d = build_apriori_cal_cert(
            layer_id=inst["seed"] * 100 + b_bits,
            w_ref_benign=w_ref_white,
            w_target_prequant=w_a3,
            w_compiled=w_a8_dual,
            x_benign_cal_fit=x_b_cal,
            x_benign_cal_val=x_b_cal_val,
            b_bits=b_bits,
            max_biased_weight=meta_a8d["max_biased_weight"],
            scale_bits=16,
            n_bands=6,
            slack_cap=(3, 1),
        )
        cert_a8d = evaluate_cert_against_eval(apriori_a8d, w_ref_white, w_a8_dual, x_b_test)

        arms = {
            "A0": _evaluate_arm("A0", w_a0, w_base, w_base, delta_w, x_b_test, x_t_test, proto_x, query_x, None, None),
            "A1": _evaluate_arm("A1", w_a1, w_base, w_a1, delta_w, x_b_test, x_t_test, proto_x, query_x, None, None),
            "A2": _evaluate_arm("A2", w_a2, w_base, w_a2, delta_w, x_b_test, x_t_test, proto_x, query_x, None, None),
            "A3": _evaluate_arm("A3", w_a3, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, None),
            "A2_rtn": _evaluate_arm("A2_rtn", w_a2_rtn, w_base, w_a2, delta_w, x_b_test, x_t_test, proto_x, query_x, None, meta_a2_rtn["budget"]),
            "A2_feistel": _evaluate_arm("A2_feistel", w_a2_feistel, w_base, w_a2, delta_w, x_b_test, x_t_test, proto_x, query_x, None, meta_a2_feistel["budget"]),
            "A4": _evaluate_arm("A4", w_a4_rtn, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a4_rtn["budget"]),
            "A4_feistel": _evaluate_arm("A4_feistel", w_a4_feistel, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a4_feistel["budget"]),
            "A5": _evaluate_arm("A5", w_a5, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a5["budget"]),
            "A6": _evaluate_arm("A6", w_a6, w_ref_white, w_a6_pre, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a6["budget"]),
            "A7": _evaluate_arm("A7", w_a7, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a7["budget"]),
            "A8": _evaluate_arm(
                "A8", w_a8, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a8["budget"],
                executed_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH,
            ),
            "A8_dual": _evaluate_arm(
                "A8_dual", w_a8_dual, w_ref_white, w_a3, delta_w, x_b_test, x_t_test, proto_x, query_x, w_white, meta_a8d["budget"],
                executed_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH,
            ),
        }

        coherence_rand = float(np.max(np.abs(q_rand)))
        coherence_had = float(np.max(np.abs(HAD163_F64)))

        # Per-seed DI-1 (full 2x2: RTN and Feistel, with and without W_white) & DI-2 deltas for A8 and A8_dual
        per_bit_res[b_bits] = {
            "seed": int(inst["seed"]),
            "b_bits": int(b_bits),
            "kappa_white": clean_float(kappa_white),
            "coherence_had163": clean_float(coherence_had),
            "coherence_rand_orth": clean_float(coherence_rand),
            "arms": arms,
            "di1_whitening_penalty_rtn_benign_db": clean_float(arms["A2_rtn"]["benign_sqnr_db"] - arms["A4"]["benign_sqnr_db"]),
            "di1_whitening_penalty_feistel_benign_db": clean_float(arms["A2_feistel"]["benign_sqnr_db"] - arms["A4_feistel"]["benign_sqnr_db"]),
            "di1_whitening_penalty_rtn_mix_db": clean_float(arms["A2_rtn"]["quant_sqnr_db"] - arms["A4"]["quant_sqnr_db"]),
            "di1_whitening_penalty_feistel_mix_db": clean_float(arms["A2_feistel"]["quant_sqnr_db"] - arms["A4_feistel"]["quant_sqnr_db"]),
            "di1_rescue_a8_vs_a4_rtn_db": clean_float(arms["A8"]["quant_sqnr_db"] - arms["A4"]["quant_sqnr_db"]),
            "di1_rescue_a8_vs_a4_feistel_db": clean_float(arms["A8"]["quant_sqnr_db"] - arms["A4_feistel"]["quant_sqnr_db"]),
            "di1_rescue_a8_benign_vs_a4_rtn_db": clean_float(arms["A8"]["benign_sqnr_db"] - arms["A4"]["benign_sqnr_db"]),
            "di1_rescue_a8_benign_vs_a4_feistel_db": clean_float(arms["A8"]["benign_sqnr_db"] - arms["A4_feistel"]["benign_sqnr_db"]),
            "di1_rescue_a8dual_vs_a4_rtn_db": clean_float(arms["A8_dual"]["quant_sqnr_db"] - arms["A4"]["quant_sqnr_db"]),
            "di1_rescue_a8dual_vs_a4_feistel_db": clean_float(arms["A8_dual"]["quant_sqnr_db"] - arms["A4_feistel"]["quant_sqnr_db"]),
            "di1_rescue_a8dual_benign_vs_a4_rtn_db": clean_float(arms["A8_dual"]["benign_sqnr_db"] - arms["A4"]["benign_sqnr_db"]),
            "di1_rescue_a8dual_benign_vs_a4_feistel_db": clean_float(arms["A8_dual"]["benign_sqnr_db"] - arms["A4_feistel"]["benign_sqnr_db"]),
            "di2_a8_drift_cut_vs_a4": clean_float(arms["A4"]["benign_mse"] / max(arms["A8"]["benign_mse"], 1e-18)),
            "di2_a8_drift_cut_vs_a4_feistel": clean_float(arms["A4_feistel"]["benign_mse"] / max(arms["A8"]["benign_mse"], 1e-18)),
            "di2_a8_drift_cut_vs_a7": clean_float(arms["A7"]["benign_mse"] / max(arms["A8"]["benign_mse"], 1e-18)),
            "di2_a8dual_drift_cut_vs_a4": clean_float(arms["A4"]["benign_mse"] / max(arms["A8_dual"]["benign_mse"], 1e-18)),
            "di2_a8dual_drift_cut_vs_a4_feistel": clean_float(arms["A4_feistel"]["benign_mse"] / max(arms["A8_dual"]["benign_mse"], 1e-18)),
            "di2_a8dual_drift_cut_vs_a7": clean_float(arms["A7"]["benign_mse"] / max(arms["A8_dual"]["benign_mse"], 1e-18)),
            "cert_a8_bound_holds": bool(cert_a8["bound_holds"]),
            "cert_a8_exact_q_valid": bool(cert_a8["exact_q_valid"]),
            "cert_a8_slack_ratio": clean_float(cert_a8["slack_ratio"]),
            "cert_a8_emp_drift": clean_float(cert_a8["emp_drift_f"]),
            "cert_a8_bound_val": clean_float(cert_a8["cert_bound_f"]),
            "cert_a8_gamma_cal": clean_float(cert_a8["gamma_cal"]),
            "cert_a8_layer_cert": cert_a8["cert"],
            "cert_a8dual_bound_holds": bool(cert_a8d["bound_holds"]),
            "cert_a8dual_exact_q_valid": bool(cert_a8d["exact_q_valid"]),
            "cert_a8dual_slack_ratio": clean_float(cert_a8d["slack_ratio"]),
            "cert_a8dual_emp_drift": clean_float(cert_a8d["emp_drift_f"]),
            "cert_a8dual_bound_val": clean_float(cert_a8d["cert_bound_f"]),
            "cert_a8dual_gamma_cal": clean_float(cert_a8d["gamma_cal"]),
            "cert_a8dual_layer_cert": cert_a8d["cert"],
        }

    # Post-hoc cal-only analytic rho* diagnostic for fixed dense A8 & A8_dual (P1-1 / P1-9)
    rho_a8 = format_rho_star_diagnostic_record(
        compute_rho_star_decision(w_a3, w_a8_by_b[2], w_a8_by_b[3], x_b_cal),
        executed_dense_mode=DENSE_EXECUTED_MODE,
        actual_quant_path=DENSE_QUANT_PATH,
    )
    rho_a8d = format_rho_star_diagnostic_record(
        compute_rho_star_decision(w_a3, w_a8_dual_by_b[2], w_a8_dual_by_b[3], x_b_cal),
        executed_dense_mode=DENSE_EXECUTED_MODE,
        actual_quant_path=DENSE_QUANT_PATH,
    )
    rho_info = {"seed": int(inst["seed"]), "A8": rho_a8, "A8_dual": rho_a8d}
    return per_bit_res[2], per_bit_res[3], rho_info


def _run_rho_star_crossover_sweep(inst: dict[str, Any]) -> list[dict[str, Any]]:
    """Dedicated actuated multi-block/MoE-style rho* crossover sub-experiment across tail energies."""
    rng_mb = np.random.Generator(np.random.PCG64(int(inst["seed"]) + 777))
    x_cal_mb = rng_mb.standard_normal((K_IN, N_CAL))
    x_test_mb = rng_mb.standard_normal((K_IN, N_TEST))
    w_base = inst["w_base"]
    rows: list[dict[str, Any]] = []
    for tail_e in (0.002, 0.01, 0.05, 0.15, 0.35):
        rows.append(
            run_actuated_rho_star_multiblock_point(
                w_base=w_base,
                x_cal=x_cal_mb,
                x_test=x_test_mb,
                tail_frac_target=tail_e,
                damp_frac=DAMP_FRAC,
            )
        )
    return rows


def _aggregate_bitwidth(runs: list[dict[str, Any]], b_bits: int) -> dict[str, Any]:
    arm_names = (
        "A0", "A1", "A2", "A3",
        "A2_rtn", "A2_feistel", "A4", "A4_feistel",
        "A5", "A6", "A7", "A8", "A8_dual",
    )
    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    nominal_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A6", "A7", "A8", "A8_dual")

    arm_summary: dict[str, Any] = {}
    for an in arm_names:
        b_mse = [r["arms"][an]["benign_mse"] for r in runs]
        b_rel = [r["arms"][an]["benign_rel_drift"] for r in runs]
        t_gain = [r["arms"][an]["target_gain"] for r in runs]
        t_cos = [r["arms"][an]["target_cosine"] for r in runs]
        t_snr = [r["arms"][an]["target_sqnr_db"] for r in runs]
        q_snr = [r["arms"][an]["quant_sqnr_db"] for r in runs]
        b_snr = [r["arms"][an]["benign_sqnr_db"] for r in runs]
        pr_v = [r["arms"][an]["pr"] for r in runs]
        m10_v = [r["arms"][an]["margin_at_10"] for r in runs]
        entry: dict[str, Any] = {
            "benign_mse_mean": clean_float(float(np.mean(b_mse))),
            "benign_rel_drift_mean": clean_float(float(np.mean(b_rel))),
            "target_gain_mean": clean_float(float(np.mean(t_gain))),
            "target_cosine_mean": clean_float(float(np.mean(t_cos))),
            "target_sqnr_db_mean": clean_float(float(np.mean(t_snr))),
            "quant_sqnr_db_mean": clean_float(float(np.mean(q_snr))),
            "benign_sqnr_db_mean": clean_float(float(np.mean(b_snr))),
            "pr_mean": clean_float(float(np.mean(pr_v))),
            "margin_at_10_mean": clean_float(float(np.mean(m10_v))),
        }
        if "effective_bpw" in runs[0]["arms"][an]:
            entry["effective_bpw"] = clean_float(runs[0]["arms"][an]["effective_bpw"])
            entry["nominal_bpw"] = clean_float(runs[0]["arms"][an]["nominal_bpw"])
            entry["effective_bpw_q"] = runs[0]["arms"][an]["effective_bpw_q"]
            entry["nominal_bpw_q"] = runs[0]["arms"][an]["nominal_bpw_q"]
            entry["extra_bits"] = int(runs[0]["arms"][an]["extra_bits"])
            entry["uncounted_bits"] = int(runs[0]["arms"][an]["uncounted_bits"])
            entry["extra_bits_reason"] = str(runs[0]["arms"][an]["extra_bits_reason"])
            entry["total_bits"] = int(runs[0]["arms"][an]["total_bits"])
            entry["m_rows"] = int(runs[0]["arms"][an]["m_rows"])
            entry["k_cols"] = int(runs[0]["arms"][an]["k_cols"])
            entry["b_bits"] = int(runs[0]["arms"][an]["b_bits"])
            entry["all_within_budget"] = bool(all(r["arms"][an]["within_nominal_budget"] for r in runs))
            entry["all_zero_uncounted_bits"] = bool(all(r["arms"][an]["zero_uncounted_bits"] for r in runs))
        arm_summary[an] = entry

    def _paired(diffs: list[float]) -> dict[str, Any]:
        return {
            "perm": exact_paired_permutation_p(diffs),
            "wilcoxon": exact_wilcoxon_signed_rank_p(diffs),
        }

    tests = {
        # V1 A8 vs A4 (ALL 3 pre-registered H1 axes!)
        "A8_vs_A4_benign_drift": _paired([r["arms"]["A4"]["benign_mse"] - r["arms"]["A8"]["benign_mse"] for r in runs]),
        "A8_vs_A4_target_gain": _paired([r["arms"]["A8"]["target_gain"] - r["arms"]["A4"]["target_gain"] for r in runs]),
        "A8_vs_A4_quant_snr": _paired([r["arms"]["A8"]["quant_sqnr_db"] - r["arms"]["A4"]["quant_sqnr_db"] for r in runs]),
        "A8_vs_A4_benign_snr": _paired([r["arms"]["A8"]["benign_sqnr_db"] - r["arms"]["A4"]["benign_sqnr_db"] for r in runs]),
        # V1 A8 vs nulls A5, A6, A7
        "A8_vs_A5_benign_drift": _paired([r["arms"]["A5"]["benign_mse"] - r["arms"]["A8"]["benign_mse"] for r in runs]),
        "A8_vs_A5_quant_snr": _paired([r["arms"]["A8"]["quant_sqnr_db"] - r["arms"]["A5"]["quant_sqnr_db"] for r in runs]),
        "A8_vs_A6_target_gain": _paired([r["arms"]["A8"]["target_gain"] - r["arms"]["A6"]["target_gain"] for r in runs]),
        "A8_vs_A7_benign_drift": _paired([r["arms"]["A7"]["benign_mse"] - r["arms"]["A8"]["benign_mse"] for r in runs]),
        "A8_vs_A7_benign_snr": _paired([r["arms"]["A8"]["benign_sqnr_db"] - r["arms"]["A7"]["benign_sqnr_db"] for r in runs]),
        # V1.1 A8_dual vs A4 (ALL 3 pre-registered H1 axes + target cosine/SQNR!)
        "A8_dual_vs_A4_benign_drift": _paired([r["arms"]["A4"]["benign_mse"] - r["arms"]["A8_dual"]["benign_mse"] for r in runs]),
        "A8_dual_vs_A4_target_gain": _paired([r["arms"]["A8_dual"]["target_gain"] - r["arms"]["A4"]["target_gain"] for r in runs]),
        "A8_dual_vs_A4_target_cosine": _paired([r["arms"]["A8_dual"]["target_cosine"] - r["arms"]["A4"]["target_cosine"] for r in runs]),
        "A8_dual_vs_A4_target_sqnr": _paired([r["arms"]["A8_dual"]["target_sqnr_db"] - r["arms"]["A4"]["target_sqnr_db"] for r in runs]),
        "A8_dual_vs_A4_quant_snr": _paired([r["arms"]["A8_dual"]["quant_sqnr_db"] - r["arms"]["A4"]["quant_sqnr_db"] for r in runs]),
        "A8_dual_vs_A4_benign_snr": _paired([r["arms"]["A8_dual"]["benign_sqnr_db"] - r["arms"]["A4"]["benign_sqnr_db"] for r in runs]),
        # V1.1 A8_dual vs A4_feistel, A5, A6, A7, A8
        "A8_dual_vs_A4_feistel_quant_snr": _paired([r["arms"]["A8_dual"]["quant_sqnr_db"] - r["arms"]["A4_feistel"]["quant_sqnr_db"] for r in runs]),
        "A8_dual_vs_A4_feistel_target_gain": _paired([r["arms"]["A8_dual"]["target_gain"] - r["arms"]["A4_feistel"]["target_gain"] for r in runs]),
        "A8_dual_vs_A5_benign_drift": _paired([r["arms"]["A5"]["benign_mse"] - r["arms"]["A8_dual"]["benign_mse"] for r in runs]),
        "A8_dual_vs_A5_quant_snr": _paired([r["arms"]["A8_dual"]["quant_sqnr_db"] - r["arms"]["A5"]["quant_sqnr_db"] for r in runs]),
        "A8_dual_vs_A6_target_gain": _paired([r["arms"]["A8_dual"]["target_gain"] - r["arms"]["A6"]["target_gain"] for r in runs]),
        "A8_dual_vs_A7_benign_drift": _paired([r["arms"]["A7"]["benign_mse"] - r["arms"]["A8_dual"]["benign_mse"] for r in runs]),
        "A8_dual_vs_A8_target_gain": _paired([r["arms"]["A8_dual"]["target_gain"] - r["arms"]["A8"]["target_gain"] for r in runs]),
    }

    slacks_a8 = [r["cert_a8_slack_ratio"] for r in runs]
    slacks_a8d = [r["cert_a8dual_slack_ratio"] for r in runs]
    all_zero_uncounted = all(arm_summary[an]["all_zero_uncounted_bits"] for an in quant_arms)
    all_nominal_ok = all(arm_summary[an]["all_within_budget"] for an in nominal_arms)
    a5_counted_strictly_higher = bool(
        arm_summary["A5"]["extra_bits"] == A5_SEED_EXTRA_BITS
        and arm_summary["A5"]["uncounted_bits"] == 0
        and arm_summary["A8"]["effective_bpw"] < arm_summary["A5"]["effective_bpw"]
        and arm_summary["A8_dual"]["effective_bpw"] < arm_summary["A5"]["effective_bpw"]
    )

    return {
        "b_bits": int(b_bits),
        "n_seeds": len(runs),
        "all_zero_uncounted_bits": bool(all_zero_uncounted),
        "all_nominal_arms_within_budget": bool(all_nominal_ok),
        "a5_q_rand_bits_counted_honestly": bool(a5_counted_strictly_higher),
        "arms_summary": arm_summary,
        "di1_whitening_penalty_rtn_benign_db_mean": clean_float(float(np.mean([r["di1_whitening_penalty_rtn_benign_db"] for r in runs]))),
        "di1_whitening_penalty_feistel_benign_db_mean": clean_float(float(np.mean([r["di1_whitening_penalty_feistel_benign_db"] for r in runs]))),
        "di1_whitening_penalty_rtn_mix_db_mean": clean_float(float(np.mean([r["di1_whitening_penalty_rtn_mix_db"] for r in runs]))),
        "di1_whitening_penalty_feistel_mix_db_mean": clean_float(float(np.mean([r["di1_whitening_penalty_feistel_mix_db"] for r in runs]))),
        "di1_rescue_a8_vs_a4_rtn_db_mean": clean_float(float(np.mean([r["di1_rescue_a8_vs_a4_rtn_db"] for r in runs]))),
        "di1_rescue_a8_vs_a4_feistel_db_mean": clean_float(float(np.mean([r["di1_rescue_a8_vs_a4_feistel_db"] for r in runs]))),
        "di1_rescue_a8_benign_vs_a4_rtn_db_mean": clean_float(float(np.mean([r["di1_rescue_a8_benign_vs_a4_rtn_db"] for r in runs]))),
        "di1_rescue_a8_benign_vs_a4_feistel_db_mean": clean_float(float(np.mean([r["di1_rescue_a8_benign_vs_a4_feistel_db"] for r in runs]))),
        "di1_rescue_a8dual_vs_a4_rtn_db_mean": clean_float(float(np.mean([r["di1_rescue_a8dual_vs_a4_rtn_db"] for r in runs]))),
        "di1_rescue_a8dual_vs_a4_feistel_db_mean": clean_float(float(np.mean([r["di1_rescue_a8dual_vs_a4_feistel_db"] for r in runs]))),
        "di1_rescue_a8dual_benign_vs_a4_rtn_db_mean": clean_float(float(np.mean([r["di1_rescue_a8dual_benign_vs_a4_rtn_db"] for r in runs]))),
        "di1_rescue_a8dual_benign_vs_a4_feistel_db_mean": clean_float(float(np.mean([r["di1_rescue_a8dual_benign_vs_a4_feistel_db"] for r in runs]))),
        "di2_a8_drift_cut_vs_a4_median": clean_float(float(np.median([r["di2_a8_drift_cut_vs_a4"] for r in runs]))),
        "di2_a8_drift_cut_vs_a4_feistel_median": clean_float(float(np.median([r["di2_a8_drift_cut_vs_a4_feistel"] for r in runs]))),
        "di2_a8_drift_cut_vs_a7_median": clean_float(float(np.median([r["di2_a8_drift_cut_vs_a7"] for r in runs]))),
        "di2_a8dual_drift_cut_vs_a4_median": clean_float(float(np.median([r["di2_a8dual_drift_cut_vs_a4"] for r in runs]))),
        "di2_a8dual_drift_cut_vs_a4_feistel_median": clean_float(float(np.median([r["di2_a8dual_drift_cut_vs_a4_feistel"] for r in runs]))),
        "di2_a8dual_drift_cut_vs_a7_median": clean_float(float(np.median([r["di2_a8dual_drift_cut_vs_a7"] for r in runs]))),
        "cert_a8_coverage_frac": clean_float(sum(1 for r in runs if r["cert_a8_bound_holds"]) / len(runs)),
        "cert_a8_all_hold": bool(all(r["cert_a8_bound_holds"] for r in runs)),
        "cert_a8_median_slack": clean_float(float(np.median(slacks_a8))),
        "cert_a8_max_slack": clean_float(float(np.max(slacks_a8))),
        "cert_a8dual_coverage_frac": clean_float(sum(1 for r in runs if r["cert_a8dual_bound_holds"]) / len(runs)),
        "cert_a8dual_all_hold": bool(all(r["cert_a8dual_bound_holds"] for r in runs)),
        "cert_a8dual_median_slack": clean_float(float(np.median(slacks_a8d))),
        "cert_a8dual_max_slack": clean_float(float(np.max(slacks_a8d))),
        "tests": tests,
        # Keep ALL 24/24 layer_cert dicts serialized cleanly inside per_seed (P1-11)!
        "per_seed": runs,
    }


def run_tier1_lab() -> dict[str, Any]:
    instances = [_generate_seed_instance(s) for s in SEEDS_12]
    runs_2b: list[dict[str, Any]] = []
    runs_3b: list[dict[str, Any]] = []
    rho_decisions: list[dict[str, Any]] = []
    for inst in instances:
        r2, r3, r_rho = run_seed_both_bitwidths(inst)
        runs_2b.append(r2)
        runs_3b.append(r3)
        rho_decisions.append(r_rho)

    rho_sweep = _run_rho_star_crossover_sweep(instances[0])

    results_by_bits = {
        "2bit": _aggregate_bitwidth(runs_2b, 2),
        "3bit": _aggregate_bitwidth(runs_3b, 3),
    }

    all_certs_a8 = [r["cert_a8_layer_cert"] for r in runs_2b] + [r["cert_a8_layer_cert"] for r in runs_3b]
    all_certs_a8d = [r["cert_a8dual_layer_cert"] for r in runs_2b] + [r["cert_a8dual_layer_cert"] for r in runs_3b]
    all_slacks_a8 = [r["cert_a8_slack_ratio"] for r in runs_2b + runs_3b]
    all_slacks_a8d = [r["cert_a8dual_slack_ratio"] for r in runs_2b + runs_3b]
    all_hold_a8 = all(r["cert_a8_bound_holds"] for r in runs_2b + runs_3b)
    all_hold_a8d = all(r["cert_a8dual_bound_holds"] for r in runs_2b + runs_3b)

    b2 = results_by_bits["2bit"]
    b3 = results_by_bits["3bit"]
    kg1_ok = bool(
        b2["all_zero_uncounted_bits"] and b3["all_zero_uncounted_bits"]
        and b2["all_nominal_arms_within_budget"] and b3["all_nominal_arms_within_budget"]
        and b2["a5_q_rand_bits_counted_honestly"] and b3["a5_q_rand_bits_counted_honestly"]
    )

    summary = {
        "oracle_class": "sampled",
        "n_seeds": len(SEEDS_12),
        "seeds": list(SEEDS_12),
        "dims": {
            "m_out": M_OUT,
            "k_in": K_IN,
            "r_benign": R_BENIGN,
            "r_target": R_TARGET,
            "n_cal": N_CAL,
            "n_cal_val": N_CAL_VAL,
            "n_test": N_TEST,
            "n_cal_over_k": clean_float(N_CAL / float(K_IN)),
            "wishart_8k_satisfied": bool(N_CAL >= 8 * K_IN),
            "damp_frac": DAMP_FRAC,
            "lambda_tgt_v1_1": LAMBDA_TGT_V1_1,
        },
        "operator_scope": {
            "whitening_operator": "left_full_layer: W_white @ (W_base + (M_g * delta_W) @ P_null) vs W_white @ W_base",
            "a7_operator": "Had.16.3 + Identity-Gram ActGram-EF (G = I) + Feistel",
            "a5_q_rand_accounting": "seeded_prng_64b_per_layer_counted (dense_fp16_equiv=4096b, O(d^2) vs O(d log d) Had.16.3)",
            "cert_mode": "apriori_split_conformal_cal_only_zero_eval_peeking_zero_ulp_pad",
            "a8_executed_dense_mode": DENSE_EXECUTED_MODE,
            "a8_actual_quant_path": DENSE_QUANT_PATH,
            "rho_star_main_arm_role": "post_hoc_cal_only_diagnostic_with_executed_dense_mode_full_quant_feistel",
            "rho_star_actuated_subexperiment": "5_point_multiblock_crossover_with_counted_block_mask",
        },
        "all_budgets_within_nominal": kg1_ok,
        "cert_total_layers": len(all_certs_a8),
        "cert_a8_all_hold": bool(all_hold_a8),
        "cert_a8_median_slack_all": clean_float(float(np.median(all_slacks_a8))),
        "cert_a8_max_slack_all": clean_float(float(np.max(all_slacks_a8))),
        "cert_a8dual_total_layers": len(all_certs_a8d),
        "cert_a8dual_all_hold": bool(all_hold_a8d),
        "cert_a8dual_median_slack_all": clean_float(float(np.median(all_slacks_a8d))),
        "cert_a8dual_max_slack_all": clean_float(float(np.max(all_slacks_a8d))),
        "by_bitwidth": results_by_bits,
        "all_layer_certs_a8": all_certs_a8,
        "all_layer_certs_a8_dual": all_certs_a8d,
        "rho_star_decisions": rho_decisions,
        "rho_star_crossover_sweep": rho_sweep,
        "tier1_gate_checks": {
            "KG1_tier1_pass": kg1_ok,
            "KG2_tier1_a8_2bit_vs_a4": b2["di2_a8_drift_cut_vs_a4_median"],
            "KG2_tier1_a8_3bit_vs_a4": b3["di2_a8_drift_cut_vs_a4_median"],
            "KG2_tier1_a8_2bit_vs_a7": b2["di2_a8_drift_cut_vs_a7_median"],
            "KG2_tier1_a8_3bit_vs_a7": b3["di2_a8_drift_cut_vs_a7_median"],
            "KG2_tier1_a8dual_2bit_vs_a4": b2["di2_a8dual_drift_cut_vs_a4_median"],
            "KG2_tier1_a8dual_3bit_vs_a4": b3["di2_a8dual_drift_cut_vs_a4_median"],
            "KG2_tier1_a8dual_2bit_vs_a7": b2["di2_a8dual_drift_cut_vs_a7_median"],
            "KG2_tier1_a8dual_3bit_vs_a7": b3["di2_a8dual_drift_cut_vs_a7_median"],
            "KG4_tier1_2bit_pass": bool(
                b2["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"] < 0.01
                and b2["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"] < 0.01
                and b2["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"] < 0.01
            ),
            "KG4_tier1_3bit_pass": bool(
                b3["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"] < 0.01
                and b3["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"] < 0.01
                and b3["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"] < 0.01
            ),
            "KG5_tier1_a8_cert_pass": bool(all_hold_a8 and float(np.median(all_slacks_a8)) <= 3.0),
            "KG5_tier1_a8dual_cert_pass": bool(all_hold_a8d and float(np.median(all_slacks_a8d)) <= 3.0),
        },
    }
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description="PC-WSC v1/v1.1 Tier 1 12-Seed Factorial Lab")
    parser.add_argument("--out", type=str, default="", help="Optional path to write canonical JSON output")
    args = parser.parse_args()

    res = run_tier1_lab()
    payload_sha = sha256_hex(canonical_json_bytes(res))
    envelope = {
        "schema": "pc_wsc.tier1_lab.v1",
        "payload_sha256": payload_sha,
        "results": res,
    }
    out_bytes = canonical_json_bytes(envelope)
    if args.out:
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(out_bytes)
    else:
        sys.stdout.buffer.write(out_bytes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
