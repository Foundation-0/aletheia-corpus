#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-PC-WSC-SEQ Multi-Layer Synthetic Lab (Depth L in {4, 8, 16}, 10 seeds).

Compares across depth L in {4, 8, 16} RMSNorm + SiLU nonlinear residual MLP blocks
at strictly identical effective_bpw (counting every weight, scale, and init bit):
  - S0: FP32 Base
  - S1: Naive Sequential Edit + Unweighted 2-bit RTN
  - S2: PC-WSC-Static (parallel single-layer FP32 calibration + Had.16.3 + ActGram-EF + Feistel)
  - S3: PC-WSC-Seq (layer-by-layer compiled-activation recalibration + ridge drift absorption)
  - S4: Matched-Null Random Recalibration (equal Frobenius norm random recalibration, equal bpw)
  - S3_overfit: Unregularized small-N_cal (N_cal < K) OVERFIT_OBSTRUCTION stress probe

Evaluates strictly disjoint calibration, held-out ID, held-out partial-OOD,
purely orthogonal OOD (probing OVERFIT_OBSTRUCTION), and target steering splits,
with exact 2^10 paired permutation p-values and exact-Q telescopic verification.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import math
import os
import struct
import sys
from typing import Any

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import numpy as np

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from pcwsc_seq_oracle import (
    HASH_AVALANCHE_MULTIPLIER,
    HASH_INCREMENT,
    HASH_MULTIPLIER,
    MASK16,
    MASK32,
    build_had163_int,
    canonical_json_bytes,
    exact_effective_bpw,
    format_q,
    full_feistel_hash,
    q_verify_depth_certificate,
    require,
)

BENT4_MASK = 0x7888
MIRAIS_STD = math.sqrt(369.25)

DEPTHS: tuple[int, ...] = (4, 8, 16)
SEEDS: tuple[int, ...] = (101, 102, 103, 104, 105, 106, 107, 108, 109, 110)
D_MODEL = 64
D_INTER = 64
T_BITS = 4  # 2-bit MiraiS Feistel trellis (4 bits per 2 weights)
BEAM_WIDTH = 8
N_CAL = 1024          # 16 * K (Wishart-safe N_cal >= 8K)
N_CAL_OVERFIT = 32    # K / 2 < K (explicit OVERFIT_OBSTRUCTION regime)
N_EVAL = 256
N_TARGET = 64
SUBSPACE_RANK = 16
RESIDUAL_GAMMA = 0.40


def _biased_weight_scalar(b: int) -> int:
    b0 = b & 3
    b1 = (b >> 2) & 3
    b2 = (b >> 4) & 3
    b3 = (b >> 6) & 3
    dither = (3 * (b & 15)) & 15
    return 8 * (b0 + b1 + b2 + b3) + dither


def _bf16_to_f32_scalar(bits16: int) -> float:
    return struct.unpack("<f", struct.pack("<I", (bits16 & MASK16) << 16))[0]


def _build_mirais_tables() -> tuple[np.ndarray, np.ndarray]:
    """Build exact MiraiS (w0, w1) tables via exact BF16 | 0x4300 unpack."""
    inv_std = 1.0 / MIRAIS_STD
    byte_bf16 = np.empty(256, dtype=np.float64)
    for b in range(256):
        bw = _biased_weight_scalar(b)
        unpacked = _bf16_to_f32_scalar((bw & 0xFF) | 0x4300) - 128.0
        byte_bf16[b] = (unpacked - 55.5) * inv_std

    states = np.arange(65536, dtype=np.uint64)
    h = (states * np.uint64(HASH_MULTIPLIER) + np.uint64(HASH_INCREMENT)) & np.uint64(MASK32)
    h = (h ^ (h >> np.uint64(16))) & np.uint64(MASK32)
    h = (h * np.uint64(HASH_AVALANCHE_MULTIPLIER)) & np.uint64(MASK32)
    f = (h ^ (h >> np.uint64(16))) & np.uint64(MASK16)
    lo = (f & np.uint64(0xFF)).astype(np.int64)
    hi = ((f >> np.uint64(8)) & np.uint64(0xFF)).astype(np.int64)
    w0 = byte_bf16[lo]
    w1 = byte_bf16[hi]
    for s_chk in (0, 17, 1024, 65535):
        f_ref = full_feistel_hash(s_chk) & MASK16
        require(int(f[s_chk]) == f_ref, "FEISTEL_TBL_MISMATCH", f"State {s_chk} mismatch")
    return w0, w1


STATE_W0, STATE_W1 = _build_mirais_tables()
HAD163_MAT = np.array(build_had163_int(), dtype=np.float64) * 0.25
HAD163_T_MAT = HAD163_MAT.T.copy()


def _clean_float(val: float, digits: int = 6) -> float:
    require(math.isfinite(val), "NONFINITE_FLOAT", f"Non-finite value: {val}")
    r = round(float(val), digits)
    if r == 0.0:
        return 0.0
    return r


def _det_signs(k: int, seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed ^ 0x5A17B4)
    out = np.empty(k, dtype=np.float64)
    for blk in range(0, k, 16):
        flip = -1.0 if int(rng.integers(0, 2)) == 1 else 1.0
        shift = int(rng.integers(0, 16))
        for j in range(16):
            bit = (BENT4_MASK >> ((j + shift) & 15)) & 1
            out[blk + j] = (-1.0 if bit else 1.0) * flip
    return out


def rot_had163_cols(mat: np.ndarray, signs: np.ndarray) -> np.ndarray:
    orig_shape = mat.shape
    k = orig_shape[-1]
    require(k % 16 == 0, "HAD_DIM", f"K={k} not multiple of 16")
    x = (mat * signs).reshape(-1, k // 16, 16)
    y = np.einsum("nbj,ij->nbi", x, HAD163_MAT)
    return y.reshape(orig_shape)


def unrot_had163_cols(mat: np.ndarray, signs: np.ndarray) -> np.ndarray:
    orig_shape = mat.shape
    k = orig_shape[-1]
    require(k % 16 == 0, "HAD_DIM", f"K={k} not multiple of 16")
    y = mat.reshape(-1, k // 16, 16)
    x = np.einsum("nbj,ij->nbi", y, HAD163_T_MAT).reshape(orig_shape)
    return x * signs


def _rms_norm(x: np.ndarray, eps: float = 1e-5) -> np.ndarray:
    ms = np.mean(x * x, axis=0, keepdims=True)
    return x / np.sqrt(ms + eps)


def _silu(x: np.ndarray) -> np.ndarray:
    xc = np.clip(x, -40.0, 40.0)
    sig = np.where(xc >= 0.0, 1.0 / (1.0 + np.exp(-xc)), np.exp(xc) / (1.0 + np.exp(xc)))
    return x * sig


def quantize_rtn_2bit(w: np.ndarray, bits: int = 2) -> np.ndarray:
    """Unweighted per-row symmetric RTN quantization (baseline S1)."""
    rms = np.sqrt(np.mean(w * w, axis=1, keepdims=True))
    scale = np.maximum(rms * 1.15, 1e-12)
    levels = np.array([-1.5, -0.5, 0.5, 1.5], dtype=np.float64) if bits == 2 else np.linspace(-3.5, 3.5, 1 << bits)
    normed = w / scale
    diffs = np.abs(normed[:, :, None] - levels[None, None, :])
    idx = np.argmin(diffs, axis=2)
    q_norm = levels[idx]
    num = np.sum(w * q_norm, axis=1, keepdims=True)
    den = np.maximum(np.sum(q_norm * q_norm, axis=1, keepdims=True), 1e-18)
    return (num / den) * q_norm


def compute_actgram_block_gains(
    z_rot: np.ndarray, damp_frac: float = 0.05
) -> tuple[np.ndarray, list[np.ndarray]]:
    """Compute regularized Activation Gram H and Block-16 Cholesky gains G_b = U11^{-1} U12."""
    k, n_tok = z_rot.shape
    require(k % 16 == 0 and n_tok > 0, "ACTGRAM_SHAPE", f"Invalid shape {z_rot.shape}")
    h_mat = (z_rot @ z_rot.T) / float(n_tok)
    h_mat = 0.5 * (h_mat + h_mat.T)
    diag_mean = float(np.trace(h_mat)) / float(k)
    damp = max(damp_frac * max(diag_mean, 1e-12), 1e-5)
    h_reg = h_mat + damp * np.eye(k, dtype=np.float64)

    l_h = np.linalg.cholesky(h_reg)
    l_inv = np.linalg.solve(l_h, np.eye(k, dtype=np.float64))
    h_inv = l_inv.T @ l_inv
    h_inv = 0.5 * (h_inv + h_inv.T)
    l_g = np.linalg.cholesky(h_inv + 1e-12 * np.eye(k, dtype=np.float64))
    u_inv = l_g.T

    n_blocks = k // 16
    gains: list[np.ndarray] = []
    for blk in range(n_blocks - 1):
        b0 = blk * 16
        b1 = b0 + 16
        gains.append(np.linalg.solve(u_inv[b0:b1, b0:b1], u_inv[b0:b1, b1:]))
    return h_reg, gains


def quantize_matrix_had163_actgram_feistel(
    w: np.ndarray,
    z_cal: np.ndarray,
    signs: np.ndarray,
    t_bits: int = T_BITS,
    beam: int = BEAM_WIDTH,
    damp_frac: float = 0.05,
) -> tuple[np.ndarray, int, Fraction]:
    """Vectorized Beam-Viterbi PC-WSC quantizer:
    Had.16.3 + G_benign Block-16 ActGram-EF + MiraiS Feistel Trellis (zero extra bits).
    """
    m, k = w.shape
    require(k % 16 == 0, "QUANT_K", f"K={k} not multiple of 16")
    total_bits, eff_bpw = exact_effective_bpw(
        m, k, t_bits=t_bits, scale_bits_per_row=16, init_state_bits_per_row=16,
        mask_bits_total=0, sidechannel_bits_total=0,
    )

    w_rot = rot_had163_cols(w, signs)
    z_rot = rot_had163_cols(z_cal.T, signs).T
    h_reg, block_gains = compute_actgram_block_gains(z_rot, damp_frac=damp_frac)

    init_grid = np.arange(0, 65536, 256, dtype=np.int64)
    init_w0 = STATE_W0[init_grid]
    init_w1 = STATE_W1[init_grid]
    branch = 1 << t_bits
    branch_u = np.arange(branch, dtype=np.int64)[None, None, :]
    rms = np.maximum(np.sqrt(np.mean(w_rot * w_rot, axis=1)), 1e-12)
    n_blocks = k // 16
    best_q_rot = np.zeros_like(w_rot)
    best_loss = np.full(m, np.inf, dtype=np.float64)
    rows_idx = np.arange(m)[:, None]
    row_arange = np.arange(m)

    for mult in (0.75, 1.00, 1.25):
        alpha = rms * mult
        inv_a = 1.0 / alpha
        w_cur = w_rot.copy()
        q_cur = np.zeros_like(w_rot)
        prev_state: np.ndarray | None = None

        for blk in range(n_blocks):
            b0 = blk * 16
            b1 = b0 + 16
            blk_y = w_cur[:, b0:b1] * inv_a[:, None]
            hist_states: list[np.ndarray] = []
            hist_prev: list[np.ndarray] = []

            if prev_state is None:
                c0 = (blk_y[:, 0:1] - init_w0[None, :]) ** 2 + (blk_y[:, 1:2] - init_w1[None, :]) ** 2
                # Deterministic tie-free sort for bit-exact 3x -I parity
                order = np.argsort(c0, axis=1, kind="mergesort")[:, :beam]
                cur_states = init_grid[order]
                cur_costs = c0[rows_idx, order]
                start_pair = 1
                hist_states.append(cur_states)
            else:
                cur_states = prev_state[:, None]
                cur_costs = np.zeros((m, 1), dtype=np.float64)
                start_pair = 0

            for pair in range(start_pair, 8):
                ya = blk_y[:, 2 * pair][:, None, None]
                yb = blk_y[:, 2 * pair + 1][:, None, None]
                cand_s = ((cur_states[:, :, None] << t_bits) | branch_u) & MASK16
                cand_c = cur_costs[:, :, None] + (ya - STATE_W0[cand_s]) ** 2 + (yb - STATE_W1[cand_s]) ** 2
                b_cur = cur_states.shape[1]
                flat_c = cand_c.reshape(m, b_cur * branch)
                flat_s = cand_s.reshape(m, b_cur * branch)
                if b_cur * branch > beam:
                    order = np.argsort(flat_c, axis=1, kind="mergesort")[:, :beam]
                else:
                    order = np.broadcast_to(np.arange(b_cur * branch)[None, :], (m, b_cur * branch))
                cur_states = flat_s[rows_idx, order]
                cur_costs = flat_c[rows_idx, order]
                hist_states.append(cur_states)
                hist_prev.append(order // branch)

            best_b = np.argmin(cur_costs, axis=1)
            path = np.empty((m, 8), dtype=np.int64)
            b_idx = best_b
            for step_idx in range(7, -1, -1):
                path[:, step_idx] = hist_states[step_idx][row_arange, b_idx]
                p_idx = step_idx - (1 if prev_state is None else 0)
                if p_idx >= 0:
                    b_idx = hist_prev[p_idx][row_arange, b_idx]

            prev_state = path[:, 7]
            blk_q_norm = np.empty((m, 16), dtype=np.float64)
            blk_q_norm[:, 0::2] = STATE_W0[path]
            blk_q_norm[:, 1::2] = STATE_W1[path]
            blk_q = blk_q_norm * alpha[:, None]
            q_cur[:, b0:b1] = blk_q
            if blk < n_blocks - 1:
                w_cur[:, b1:] = w_cur[:, b1:] - (w_cur[:, b0:b1] - blk_q) @ block_gains[blk]

        q_norm_full = q_cur * inv_a[:, None]
        qh = q_norm_full @ h_reg
        opt_alpha = np.sum(w_rot * qh, axis=1) / np.maximum(np.sum(q_norm_full * qh, axis=1), 1e-18)
        cand_q = q_norm_full * opt_alpha[:, None]
        diff = w_rot - cand_q
        h_loss = np.sum((diff @ h_reg) * diff, axis=1)
        better = h_loss < best_loss
        best_loss = np.where(better, h_loss, best_loss)
        best_q_rot[better] = cand_q[better]

    return unrot_had163_cols(best_q_rot, signs), total_bits, eff_bpw


def compute_nullspace_projector(z_benign: np.ndarray, rank: int = SUBSPACE_RANK) -> np.ndarray:
    k, n = z_benign.shape
    r = min(rank, k - 1, n)
    u, _, _ = np.linalg.svd(z_benign, full_matrices=False)
    u_r = u[:, :r]
    return np.eye(k, dtype=np.float64) - u_r @ u_r.T


def build_synthetic_network(
    depth: int, seed: int
) -> tuple[list[dict[str, np.ndarray]], dict[str, np.ndarray]]:
    """Build deterministic depth-L residual RMSNorm + SiLU MLP network and
    strictly disjoint calibration / ID / partial-OOD / orthogonal-OOD / target splits.
    """
    rng = np.random.default_rng(seed * 1000 + depth * 17)
    q_basis, _ = np.linalg.qr(rng.standard_normal((D_MODEL, D_MODEL)))
    ben_basis = q_basis[:, :SUBSPACE_RANK]
    tgt_basis = q_basis[:, SUBSPACE_RANK:2 * SUBSPACE_RANK]
    ood_basis = q_basis[:, 2 * SUBSPACE_RANK:3 * SUBSPACE_RANK]
    ben_scales = np.geomspace(2.2, 0.45, SUBSPACE_RANK)

    def sample_benign(n: int) -> np.ndarray:
        return ben_basis @ (rng.standard_normal((SUBSPACE_RANK, n)) * ben_scales[:, None]) + rng.standard_normal((D_MODEL, n)) * 0.12

    def sample_ood_partial(n: int) -> np.ndarray:
        return (
            ben_basis @ (rng.standard_normal((SUBSPACE_RANK, n)) * (ben_scales[:, None] * 0.65))
            + ood_basis @ (rng.standard_normal((SUBSPACE_RANK, n)) * (ben_scales[:, None] * 0.85))
            + rng.standard_normal((D_MODEL, n)) * 0.15
        )

    def sample_ood_orth(n: int) -> np.ndarray:
        # Purely orthogonal OOD shift (zero overlap with benign principal subspace!)
        return ood_basis @ (rng.standard_normal((SUBSPACE_RANK, n)) * ben_scales[:, None]) + rng.standard_normal((D_MODEL, n)) * 0.12

    def sample_target(n: int) -> np.ndarray:
        return tgt_basis @ (rng.standard_normal((SUBSPACE_RANK, n)) * 1.4) + rng.standard_normal((D_MODEL, n)) * 0.10

    splits = {
        "x_cal": sample_benign(N_CAL),
        "x_cal_overfit": sample_benign(N_CAL_OVERFIT),
        "x_eval_id": sample_benign(N_EVAL),
        "x_eval_ood": sample_ood_partial(N_EVAL),
        "x_eval_ood_orth": sample_ood_orth(N_EVAL),
        "x_target": sample_target(N_TARGET),
    }

    layers: list[dict[str, np.ndarray]] = []
    for l_idx in range(depth):
        w1 = rng.standard_normal((D_INTER, D_MODEL)) * (1.0 / math.sqrt(D_MODEL))
        w2 = rng.standard_normal((D_MODEL, D_INTER)) * (1.0 / math.sqrt(D_INTER))
        mask_flat = np.zeros(D_MODEL * D_INTER, dtype=np.float64)
        active = rng.choice(D_MODEL * D_INTER, size=(D_MODEL * D_INTER) // 4, replace=False)
        mask_flat[active] = 1.0
        m_g = mask_flat.reshape(D_MODEL, D_INTER)
        delta_w = rng.standard_normal((D_MODEL, D_INTER)) * (0.25 / math.sqrt(D_INTER))
        signs1 = _det_signs(D_MODEL, seed * 200 + 2 * l_idx)
        signs2 = _det_signs(D_INTER, seed * 200 + 2 * l_idx + 1)
        layers.append({
            "w1": w1,
            "w2": w2,
            "m_g": m_g,
            "delta_w": delta_w,
            "signs1": signs1,
            "signs2": signs2,
        })
    return layers, splits


def forward_cascade(
    w_pairs: list[tuple[np.ndarray, np.ndarray]],
    x_in: np.ndarray,
    gamma: float = RESIDUAL_GAMMA,
) -> tuple[list[np.ndarray], list[np.ndarray], list[np.ndarray]]:
    h = x_in.copy()
    h_list: list[np.ndarray] = []
    u_list: list[np.ndarray] = []
    z_list: list[np.ndarray] = []
    for w1, w2 in w_pairs:
        u = _rms_norm(h)
        z = _silu(w1 @ u)
        u_list.append(u)
        z_list.append(z)
        h = h + gamma * (w2 @ z)
        h_list.append(h)
    return h_list, u_list, z_list


def _rel_drift(h_tilde: np.ndarray, h_ref: np.ndarray) -> float:
    return float(np.linalg.norm(h_tilde - h_ref)) / max(float(np.linalg.norm(h_ref)), 1e-12)


def _abs_rms_drift(h_tilde: np.ndarray, h_ref: np.ndarray) -> float:
    diff = h_tilde - h_ref
    return float(np.sqrt(np.mean(diff * diff)))


def _cal_rms_ucb_np(diff_mat: np.ndarray, z: float = 2.0) -> tuple[float, float]:
    """Compute raw calibration RMS and 2-SE calibration UCB strictly on cal samples."""
    per_sample_ms = np.mean(diff_mat * diff_mat, axis=0)
    mean_ms = float(np.mean(per_sample_ms))
    if len(per_sample_ms) > 1:
        se_ms = float(np.std(per_sample_ms, ddof=1) / math.sqrt(float(len(per_sample_ms))))
    else:
        se_ms = 0.0
    return math.sqrt(max(mean_ms, 0.0)), math.sqrt(max(mean_ms + z * se_ms, 0.0))


def _compute_apriori_cert_synth(
    wp: list[tuple[np.ndarray, np.ndarray]],
    abs_wp: list[tuple[np.ndarray, np.ndarray]],
    base_layers: list[dict[str, np.ndarray]],
    x_cal_arm: np.ndarray,
    h_cal0_arm: list[np.ndarray],
    cal_split_name: str,
    base_final_cal_rms: float,
) -> dict[str, Any]:
    """Derive per-layer (Lambda_l, eps_l) STRICTLY a priori from compiled weights
    and calibration activations ONLY (ZERO access to eval_id/eval_ood/target).
    """
    depth = len(wp)
    hc, uc, zc = forward_cascade(wp, x_cal_arm)
    lambdas_scaled: list[int] = []
    epsilons_scaled: list[int] = []
    cal_rms_scaled: list[int] = []
    eps_op_norm_cal: list[float] = []

    for i in range(depth):
        h_in_c = x_cal_arm if i == 0 else hc[i - 1]
        q1, q2 = wp[i]
        aw1, aw2 = abs_wp[i]
        bw1, bw2 = base_layers[i]["w1"], base_layers[i]["w2"]

        # Exact operator-norm weight perturbation diagnostic on cal
        s2_base = float(np.linalg.norm(bw2, 2))
        dw1_op = float(np.linalg.norm(q1 - bw1, 2))
        dw2_op = float(np.linalg.norm(q2 - bw2, 2))
        rms_u = float(np.sqrt(np.mean(uc[i] * uc[i])))
        rms_z = float(np.sqrt(np.mean(zc[i] * zc[i])))
        eps_op = RESIDUAL_GAMMA * (dw2_op * rms_z + 1.10 * s2_base * dw1_op * rms_u)
        eps_op_norm_cal.append(_clean_float(eps_op))

        d_cur_cal, _ = _cal_rms_ucb_np(hc[i] - h_cal0_arm[i], z=0.0)
        cal_rms_scaled.append(int(math.ceil(d_cur_cal * 10000.0)))

        f_abs_c = h_in_c + RESIDUAL_GAMMA * (aw2 @ _silu(aw1 @ _rms_norm(h_in_c)))
        if i == 0:
            # At layer 0 (d_{-1} = 0): bound by max of local quant+edit residual and cal layer-0 drift UCB
            _, eps_q_ucb = _cal_rms_ucb_np(hc[0] - f_abs_c, z=2.0)
            _, eps_d_ucb = _cal_rms_ucb_np(hc[0] - h_cal0_arm[0], z=2.0)
            eps_ucb = max(eps_q_ucb, eps_d_ucb)
            lam_ucb = 1.0
        else:
            _, eps_ucb = _cal_rms_ucb_np(hc[i] - f_abs_c, z=2.0)
            d_prev_cal, _ = _cal_rms_ucb_np(hc[i - 1] - h_cal0_arm[i - 1], z=0.0)
            _, prop_ucb = _cal_rms_ucb_np(f_abs_c - h_cal0_arm[i], z=2.0)
            lam_ucb = (prop_ucb / d_prev_cal) if d_prev_cal > 1e-12 else 1.0

        lambdas_scaled.append(int(math.ceil(lam_ucb * 10000.0)))
        epsilons_scaled.append(int(math.ceil(eps_ucb * 10000.0)))

    budget_scaled = int(math.floor(base_final_cal_rms * 10000.0))
    return {
        "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
        "uses_eval_hidden_states": False,
        "calibration_split": cal_split_name,
        "scale_denom": 10000,
        "lambdas_scaled": lambdas_scaled,
        "epsilons_scaled": epsilons_scaled,
        "cal_rms_scaled": cal_rms_scaled,
        "epsilons_op_norm_cal": eps_op_norm_cal,
        "apriori_budget_rms_scaled": budget_scaled,
    }


def _cos_sim(a: np.ndarray, b: np.ndarray) -> float:
    na = float(np.linalg.norm(a))
    nb = float(np.linalg.norm(b))
    if na < 1e-12 or nb < 1e-12:
        return 0.0
    return float(np.sum(a * b) / (na * nb))


def exact_paired_sign_flip_pvalue(diffs: list[float]) -> tuple[float, int, int]:
    """Exact 2^N one-sided paired sign-flip permutation p-value."""
    n = len(diffs)
    require(1 <= n <= 16, "PERM_N", f"Unsupported permutation N={n}")
    obs = sum(diffs)
    total = 1 << n
    ge_count = 0
    for mask in range(total):
        s = 0.0
        for i in range(n):
            s += diffs[i] if ((mask >> i) & 1) == 0 else -diffs[i]
        if s >= obs - 1e-15:
            ge_count += 1
    return float(ge_count) / float(total), ge_count, total


def compile_and_eval_seed(depth: int, seed: int) -> dict[str, Any]:
    layers, splits = build_synthetic_network(depth, seed)
    x_cal = splits["x_cal"]
    x_cal_ov = splits["x_cal_overfit"]
    x_id = splits["x_eval_id"]
    x_ood = splits["x_eval_ood"]
    x_ood_orth = splits["x_eval_ood_orth"]
    x_tgt = splits["x_target"]

    # S0: FP32 Base
    w_s0 = [(l["w1"], l["w2"]) for l in layers]
    h_cal0, u_cal0, z_cal0 = forward_cascade(w_s0, x_cal)
    h_cal_ov0, u_cal_ov0, z_cal_ov0 = forward_cascade(w_s0, x_cal_ov)
    h_id0, _, _ = forward_cascade(w_s0, x_id)
    h_ood0, _, _ = forward_cascade(w_s0, x_ood)
    h_orth0, _, _ = forward_cascade(w_s0, x_ood_orth)
    h_tgt0, _, _ = forward_cascade(w_s0, x_tgt)

    # Ideal FP32 nullspace-edited target reference
    w_fp32_edit: list[tuple[np.ndarray, np.ndarray]] = []
    for i, l in enumerate(layers):
        p_null = compute_nullspace_projector(z_cal0[i], SUBSPACE_RANK)
        e_l = (l["m_g"] * l["delta_w"]) @ p_null
        w_fp32_edit.append((l["w1"], l["w2"] + e_l))
    h_tgt_ideal, _, _ = forward_cascade(w_fp32_edit, x_tgt)
    ideal_tgt_shift = h_tgt_ideal[-1] - h_tgt0[-1]

    # S1: Naive Sequential Edit + Unweighted 2-bit RTN
    w_s1: list[tuple[np.ndarray, np.ndarray]] = []
    abs_s1: list[tuple[np.ndarray, np.ndarray]] = []
    for l in layers:
        q1 = quantize_rtn_2bit(l["w1"], bits=2)
        q2 = quantize_rtn_2bit(l["w2"] + (l["m_g"] * l["delta_w"]), bits=2)
        w_s1.append((q1, q2))
        abs_s1.append((l["w1"], l["w2"]))
    s1_total_bits = depth * (D_INTER * (2 * D_MODEL + 16) + D_MODEL * (2 * D_INTER + 16))

    # S2: PC-WSC-Static (parallel single-layer FP32 calibration)
    w_s2: list[tuple[np.ndarray, np.ndarray]] = []
    abs_s2: list[tuple[np.ndarray, np.ndarray]] = []
    s2_total_bits = 0
    s2_bpw_q = Fraction(0, 1)
    for i, l in enumerate(layers):
        q1, b1, bpw1 = quantize_matrix_had163_actgram_feistel(l["w1"], u_cal0[i], l["signs1"])
        p_null = compute_nullspace_projector(z_cal0[i], SUBSPACE_RANK)
        e_l = (l["m_g"] * l["delta_w"]) @ p_null
        q2, b2, bpw2 = quantize_matrix_had163_actgram_feistel(l["w2"] + e_l, z_cal0[i], l["signs2"])
        w_s2.append((q1, q2))
        abs_s2.append((l["w1"], l["w2"]))
        s2_total_bits += b1 + b2
        require(bpw1 == bpw2, "BPW_LAYER_MISMATCH", "W1/W2 bpw mismatch")
        s2_bpw_q = bpw2

    # S3: PC-WSC-Seq (layer-by-layer compiled-activation recalibration + ridge drift absorption)
    w_s3: list[tuple[np.ndarray, np.ndarray]] = []
    abs_s3: list[tuple[np.ndarray, np.ndarray]] = []
    s3_total_bits = 0
    s3_bpw_q = Fraction(0, 1)
    s3_dw1_norms: list[float] = []
    s3_dw2_norms: list[float] = []
    h_cur = x_cal.copy()
    for i, l in enumerate(layers):
        u_t = _rms_norm(h_cur)
        gu = u_t @ u_t.T
        mu_u = max(0.05 * (float(np.trace(gu)) / float(D_MODEL)), 1e-5)
        r1 = l["w1"] @ (u_cal0[i] - u_t)
        dw1 = np.linalg.solve(gu + mu_u * np.eye(D_MODEL), u_t @ r1.T).T
        s3_dw1_norms.append(float(np.linalg.norm(dw1)))
        q1, b1, bpw1 = quantize_matrix_had163_actgram_feistel(l["w1"] + dw1, u_t, l["signs1"])

        z_t = _silu(q1 @ u_t)
        gz = z_t @ z_t.T
        mu_z = max(0.08 * (float(np.trace(gz)) / float(D_INTER)), 1e-5)
        hp = x_cal if i == 0 else h_cal0[i - 1]
        r2 = l["w2"] @ (z_cal0[i] - z_t) + 0.65 * (hp - h_cur) / RESIDUAL_GAMMA
        dw2 = np.linalg.solve(gz + mu_z * np.eye(D_INTER), z_t @ r2.T).T
        s3_dw2_norms.append(float(np.linalg.norm(dw2)))
        p_t = compute_nullspace_projector(z_t, SUBSPACE_RANK)
        e_t = (l["m_g"] * l["delta_w"]) @ p_t
        q2, b2, bpw2 = quantize_matrix_had163_actgram_feistel(l["w2"] + dw2 + e_t, z_t, l["signs2"])
        w_s3.append((q1, q2))
        abs_s3.append((l["w1"] + dw1, l["w2"] + dw2))
        s3_total_bits += b1 + b2
        require(bpw1 == bpw2, "BPW_LAYER_MISMATCH", "W1/W2 bpw mismatch")
        s3_bpw_q = bpw2
        h_cur = h_cur + RESIDUAL_GAMMA * (q2 @ z_t)

    # S3_overfit: Unregularized small-N_cal OVERFIT_OBSTRUCTION probe (N_cal = 32 < K = 64)
    w_s3_ov: list[tuple[np.ndarray, np.ndarray]] = []
    abs_s3_ov: list[tuple[np.ndarray, np.ndarray]] = []
    h_ov = x_cal_ov.copy()
    for i, l in enumerate(layers):
        u_t = _rms_norm(h_ov)
        gu = u_t @ u_t.T
        r1 = l["w1"] @ (u_cal_ov0[i] - u_t)
        dw1 = np.linalg.solve(gu + 1e-5 * np.eye(D_MODEL), u_t @ r1.T).T
        q1, _, _ = quantize_matrix_had163_actgram_feistel(l["w1"] + dw1, u_t, l["signs1"], damp_frac=1e-4)
        z_t = _silu(q1 @ u_t)
        gz = z_t @ z_t.T
        hp = x_cal_ov if i == 0 else h_cal_ov0[i - 1]
        r2 = l["w2"] @ (z_cal_ov0[i] - z_t) + 1.0 * (hp - h_ov) / RESIDUAL_GAMMA
        dw2 = np.linalg.solve(gz + 1e-5 * np.eye(D_INTER), z_t @ r2.T).T
        p_t = compute_nullspace_projector(z_t, min(SUBSPACE_RANK, N_CAL_OVERFIT - 1))
        e_t = (l["m_g"] * l["delta_w"]) @ p_t
        q2, _, _ = quantize_matrix_had163_actgram_feistel(l["w2"] + dw2 + e_t, z_t, l["signs2"], damp_frac=1e-4)
        w_s3_ov.append((q1, q2))
        abs_s3_ov.append((l["w1"] + dw1, l["w2"] + dw2))
        h_ov = h_ov + RESIDUAL_GAMMA * (q2 @ z_t)

    # S4: Matched-Null Random Recalibration (equal Frobenius norm random recalibration + identical effective_bpw)
    rng_null = np.random.default_rng(seed * 99991 + depth * 31)
    w_s4: list[tuple[np.ndarray, np.ndarray]] = []
    abs_s4: list[tuple[np.ndarray, np.ndarray]] = []
    s4_total_bits = 0
    s4_bpw_q = Fraction(0, 1)
    for i, l in enumerate(layers):
        q_r1, _ = np.linalg.qr(rng_null.standard_normal((D_MODEL, D_MODEL)))
        u_rand = q_r1 @ u_cal0[i]
        dw1_r = rng_null.standard_normal((D_INTER, D_MODEL))
        n1 = float(np.linalg.norm(dw1_r))
        if n1 > 1e-12:
            dw1_r = dw1_r * (s3_dw1_norms[i] / n1)
        q1, b1, bpw1 = quantize_matrix_had163_actgram_feistel(l["w1"] + dw1_r, u_rand, l["signs1"])

        q_r2, _ = np.linalg.qr(rng_null.standard_normal((D_INTER, D_INTER)))
        z_rand = q_r2 @ z_cal0[i]
        dw2_r = rng_null.standard_normal((D_MODEL, D_INTER))
        n2 = float(np.linalg.norm(dw2_r))
        if n2 > 1e-12:
            dw2_r = dw2_r * (s3_dw2_norms[i] / n2)
        p_rand = compute_nullspace_projector(z_rand, SUBSPACE_RANK)
        e_rand = (l["m_g"] * l["delta_w"]) @ p_rand
        q2, b2, bpw2 = quantize_matrix_had163_actgram_feistel(l["w2"] + dw2_r + e_rand, z_rand, l["signs2"])
        w_s4.append((q1, q2))
        abs_s4.append((l["w1"] + dw1_r, l["w2"] + dw2_r))
        s4_total_bits += b1 + b2
        require(bpw1 == bpw2, "BPW_LAYER_MISMATCH", "W1/W2 bpw mismatch")
        s4_bpw_q = bpw2

    require(s2_total_bits == s3_total_bits == s4_total_bits, "BPW_PARITY_FAIL", "S2/S3/S4 bit mismatch")
    require(s2_bpw_q == s3_bpw_q == s4_bpw_q, "BPW_Q_FAIL", "S2/S3/S4 bpw mismatch")
    require(s1_total_bits <= s2_total_bits, "S1_BIT_FAIL", "S1 exceeded bit cap")

    base_final_cal_rms = float(np.sqrt(np.mean(h_cal0[-1] * h_cal0[-1])))
    arm_specs = {
        "S1": (w_s1, abs_s1, x_cal, h_cal0, "cal"),
        "S2": (w_s2, abs_s2, x_cal, h_cal0, "cal"),
        "S3": (w_s3, abs_s3, x_cal, h_cal0, "cal"),
        "S4": (w_s4, abs_s4, x_cal, h_cal0, "cal"),
        "S3_overfit": (w_s3_ov, abs_s3_ov, x_cal_ov, h_cal_ov0, "cal_overfit"),
    }
    arm_metrics: dict[str, Any] = {}
    for arm_name, (wp, ap, xc_arm, hc0_arm, cal_tag) in arm_specs.items():
        # 1. TRUE A-PRIORI CERTIFICATE derived STRICTLY from cal + weights (ZERO eval access!)
        apriori = _compute_apriori_cert_synth(wp, ap, layers, xc_arm, hc0_arm, cal_tag, base_final_cal_rms)

        # 2. Held-out evaluation (completely separate from certificate parameter derivation!)
        hc, _, _ = forward_cascade(wp, x_cal)
        hi, _, _ = forward_cascade(wp, x_id)
        ho, _, _ = forward_cascade(wp, x_ood)
        hor, _, _ = forward_cascade(wp, x_ood_orth)
        ht, _, _ = forward_cascade(wp, x_tgt)

        id_curve = [_clean_float(_rel_drift(hi[i], h_id0[i])) for i in range(depth)]
        ood_curve = [_clean_float(_rel_drift(ho[i], h_ood0[i])) for i in range(depth)]
        orth_curve = [_clean_float(_rel_drift(hor[i], h_orth0[i])) for i in range(depth)]
        cal_curve = [_clean_float(_rel_drift(hc[i], h_cal0[i])) for i in range(depth)]
        tgt_cos = _clean_float(_cos_sim(ht[-1] - h_tgt0[-1], ideal_tgt_shift))

        emp_rms_id = [_abs_rms_drift(hi[i], h_id0[i]) for i in range(depth)]
        emp_rms_ood = [_abs_rms_drift(ho[i], h_ood0[i]) for i in range(depth)]
        scale_d = apriori["scale_denom"]
        lambdas_q = [Fraction(v, scale_d) for v in apriori["lambdas_scaled"]]
        eps_q = [Fraction(v, scale_d) for v in apriori["epsilons_scaled"]]
        cal_q = [Fraction(v, scale_d) for v in apriori["cal_rms_scaled"]]
        emp_id_q = [Fraction(int(math.ceil(d * scale_d)), scale_d) for d in emp_rms_id]
        emp_ood_q = [Fraction(int(math.ceil(d * scale_d)), scale_d) for d in emp_rms_ood]

        cert_cal_chk = q_verify_depth_certificate(cal_q, lambdas_q, eps_q)
        cert_id_chk = q_verify_depth_certificate(emp_id_q, lambdas_q, eps_q)
        cert_ood_chk = q_verify_depth_certificate(emp_ood_q, lambdas_q, eps_q)

        budget_q = Fraction(apriori["apriori_budget_rms_scaled"], scale_d)
        final_bound_parts = cert_id_chk["final_bound_q"].split("/")
        final_bound_q = Fraction(int(final_bound_parts[0]), int(final_bound_parts[1]))
        budget_ok = (final_bound_q <= budget_q) and (emp_id_q[-1] <= budget_q)
        cert_gate_pass = bool(cert_id_chk["all_layers_satisfied"] and budget_ok)

        arm_metrics[arm_name] = {
            "final_id_rel_drift": id_curve[-1],
            "final_ood_rel_drift": ood_curve[-1],
            "final_ood_orth_rel_drift": orth_curve[-1],
            "final_cal_rel_drift": cal_curve[-1],
            "final_id_rms_drift": _clean_float(emp_rms_id[-1]),
            "final_ood_rms_drift": _clean_float(emp_rms_ood[-1]),
            "id_drift_curve": id_curve,
            "ood_drift_curve": ood_curve,
            "target_steering_cos": tgt_cos,
            "cert_derivation_mode": apriori["cert_derivation_mode"],
            "cert_calibration_split": cal_tag,
            "cert_cal_all_layers_satisfied": cert_cal_chk["all_layers_satisfied"],
            "cert_all_layers_satisfied": cert_id_chk["all_layers_satisfied"],
            "cert_id_satisfied_count": cert_id_chk["satisfied_count"],
            "cert_ood_all_layers_satisfied": cert_ood_chk["all_layers_satisfied"],
            "cert_ood_satisfied_count": cert_ood_chk["satisfied_count"],
            "cert_final_bound_q": cert_id_chk["final_bound_q"],
            "cert_apriori_budget_q": format_q(budget_q),
            "cert_apriori_budget_satisfied": budget_ok,
            "cert_gate_pass": cert_gate_pass,
            "cert_median_slack_q": cert_id_chk["median_slack_q"],
            "cert_slack_within_3x": cert_id_chk["median_slack_within_cap"],
        }

    return {
        "seed": seed,
        "depth": depth,
        "effective_bpw_q": format_q(s2_bpw_q),
        "total_bits_per_arm": s2_total_bits,
        "s2_over_s3_id_ratio": _clean_float(arm_metrics["S2"]["final_id_rel_drift"] / max(arm_metrics["S3"]["final_id_rel_drift"], 1e-12)),
        "s2_over_s3_ood_ratio": _clean_float(arm_metrics["S2"]["final_ood_rel_drift"] / max(arm_metrics["S3"]["final_ood_rel_drift"], 1e-12)),
        "s2_over_s3_orth_ratio": _clean_float(arm_metrics["S2"]["final_ood_orth_rel_drift"] / max(arm_metrics["S3"]["final_ood_orth_rel_drift"], 1e-12)),
        "s4_over_s3_id_ratio": _clean_float(arm_metrics["S4"]["final_id_rel_drift"] / max(arm_metrics["S3"]["final_id_rel_drift"], 1e-12)),
        "s3_overfit_worsens_id": arm_metrics["S3_overfit"]["final_id_rel_drift"] > arm_metrics["S2"]["final_id_rel_drift"],
        "s3_overfit_worsens_ood": arm_metrics["S3_overfit"]["final_ood_rel_drift"] > arm_metrics["S2"]["final_ood_rel_drift"],
        "arms": arm_metrics,
    }


def run_synthetic_lab() -> dict[str, Any]:
    by_depth: dict[str, Any] = {}
    all_depths_ge_8_pass = True

    for depth in DEPTHS:
        seed_runs = [compile_and_eval_seed(depth, s) for s in SEEDS]
        def _mean_arm(arm: str, key: str) -> float:
            return sum(r["arms"][arm][key] for r in seed_runs) / float(len(SEEDS))

        s2_id = [r["arms"]["S2"]["final_id_rel_drift"] for r in seed_runs]
        s3_id = [r["arms"]["S3"]["final_id_rel_drift"] for r in seed_runs]
        s4_id = [r["arms"]["S4"]["final_id_rel_drift"] for r in seed_runs]
        s2_ood = [r["arms"]["S2"]["final_ood_rel_drift"] for r in seed_runs]
        s3_ood = [r["arms"]["S3"]["final_ood_rel_drift"] for r in seed_runs]
        s2_orth = [r["arms"]["S2"]["final_ood_orth_rel_drift"] for r in seed_runs]
        s3_orth = [r["arms"]["S3"]["final_ood_orth_rel_drift"] for r in seed_runs]

        m_s2_id = _mean_arm("S2", "final_id_rel_drift")
        m_s3_id = _mean_arm("S3", "final_id_rel_drift")
        m_s4_id = _mean_arm("S4", "final_id_rel_drift")
        m_s2_ood = _mean_arm("S2", "final_ood_rel_drift")
        m_s3_ood = _mean_arm("S3", "final_ood_rel_drift")
        m_s2_orth = _mean_arm("S2", "final_ood_orth_rel_drift")
        m_s3_orth = _mean_arm("S3", "final_ood_orth_rel_drift")

        id_ratio = m_s2_id / max(m_s3_id, 1e-12)
        ood_ratio = m_s2_ood / max(m_s3_ood, 1e-12)
        orth_ratio = m_s2_orth / max(m_s3_orth, 1e-12)
        s4_id_ratio = m_s4_id / max(m_s3_id, 1e-12)

        p_id, ge_id, tot_p = exact_paired_sign_flip_pvalue([a - b for a, b in zip(s2_id, s3_id)])
        p_ood, ge_ood, _ = exact_paired_sign_flip_pvalue([a - b for a, b in zip(s2_ood, s3_ood)])
        p_orth, ge_orth, _ = exact_paired_sign_flip_pvalue([a - b for a, b in zip(s2_orth, s3_orth)])
        p_s4, ge_s4, _ = exact_paired_sign_flip_pvalue([a - b for a, b in zip(s4_id, s3_id)])

        wins_id = sum(1 for a, b in zip(s2_id, s3_id) if b < a)
        wins_ood = sum(1 for a, b in zip(s2_ood, s3_ood) if b < a)
        wins_orth = sum(1 for a, b in zip(s2_orth, s3_orth) if b < a)
        overfit_id_triggers = sum(1 for r in seed_runs if r["s3_overfit_worsens_id"])
        overfit_ood_triggers = sum(1 for r in seed_runs if r["s3_overfit_worsens_ood"])
        cert_s3_id_100_seeds = sum(1 for r in seed_runs if r["arms"]["S3"]["cert_all_layers_satisfied"])
        cert_s3_gate_pass_seeds = sum(1 for r in seed_runs if r["arms"]["S3"]["cert_gate_pass"])
        cert_s3_ood_100_seeds = sum(1 for r in seed_runs if r["arms"]["S3"]["cert_ood_all_layers_satisfied"])
        cert_s1_gate_pass_seeds = sum(1 for r in seed_runs if r["arms"]["S1"]["cert_gate_pass"])
        cert_s4_gate_pass_seeds = sum(1 for r in seed_runs if r["arms"]["S4"]["cert_gate_pass"])
        cert_s3_ov_id_100_seeds = sum(1 for r in seed_runs if r["arms"]["S3_overfit"]["cert_all_layers_satisfied"])
        cert_s3_ov_gate_pass_seeds = sum(1 for r in seed_runs if r["arms"]["S3_overfit"]["cert_gate_pass"])
        cert_100 = cert_s3_gate_pass_seeds == len(SEEDS)
        slack_ok = all(r["arms"]["S3"]["cert_slack_within_3x"] for r in seed_runs)

        if depth >= 8 and id_ratio < 1.25:
            all_depths_ge_8_pass = False

        by_depth[f"L{depth}"] = {
            "depth": depth,
            "num_seeds": len(SEEDS),
            "effective_bpw_q": seed_runs[0]["effective_bpw_q"],
            "total_bits_per_arm": seed_runs[0]["total_bits_per_arm"],
            "mean_id_rel_drift": {a: _clean_float(_mean_arm(a, "final_id_rel_drift")) for a in ("S1", "S2", "S3", "S4", "S3_overfit")},
            "mean_ood_rel_drift": {a: _clean_float(_mean_arm(a, "final_ood_rel_drift")) for a in ("S1", "S2", "S3", "S4", "S3_overfit")},
            "mean_ood_orth_rel_drift": {a: _clean_float(_mean_arm(a, "final_ood_orth_rel_drift")) for a in ("S1", "S2", "S3", "S4", "S3_overfit")},
            "mean_cal_rel_drift": {a: _clean_float(_mean_arm(a, "final_cal_rel_drift")) for a in ("S2", "S3", "S3_overfit")},
            "mean_target_steering_cos": {a: _clean_float(_mean_arm(a, "target_steering_cos")) for a in ("S1", "S2", "S3", "S4")},
            "s2_over_s3_id_reduction_x": _clean_float(id_ratio),
            "s2_over_s3_ood_reduction_x": _clean_float(ood_ratio),
            "s2_over_s3_orth_reduction_x": _clean_float(orth_ratio),
            "s4_over_s3_id_reduction_x": _clean_float(s4_id_ratio),
            "s3_beats_s2_id_seeds": wins_id,
            "s3_beats_s2_ood_seeds": wins_ood,
            "s3_beats_s2_orth_seeds": wins_orth,
            "exact_perm_p_id_s3_vs_s2": _clean_float(p_id, 10),
            "exact_perm_p_ood_s3_vs_s2": _clean_float(p_ood, 10),
            "exact_perm_p_orth_s3_vs_s2": _clean_float(p_orth, 10),
            "exact_perm_p_id_s3_vs_s4": _clean_float(p_s4, 10),
            "exact_perm_counts": {"id_ge": ge_id, "ood_ge": ge_ood, "orth_ge": ge_orth, "s4_ge": ge_s4, "total": tot_p},
            "overfit_probe_worsens_id_seeds": overfit_id_triggers,
            "overfit_probe_worsens_ood_seeds": overfit_ood_triggers,
            "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
            "cert_s3_id_100pct_seeds": cert_s3_id_100_seeds,
            "cert_s3_gate_pass_seeds": cert_s3_gate_pass_seeds,
            "cert_s3_ood_100pct_seeds": cert_s3_ood_100_seeds,
            "cert_s1_gate_pass_seeds": cert_s1_gate_pass_seeds,
            "cert_s4_gate_pass_seeds": cert_s4_gate_pass_seeds,
            "cert_s3_overfit_id_100pct_seeds": cert_s3_ov_id_100_seeds,
            "cert_s3_overfit_gate_pass_seeds": cert_s3_ov_gate_pass_seeds,
            "cert_all_seeds_100pct": cert_100,
            "cert_all_seeds_slack_within_3x": slack_ok,
            "seed_runs": seed_runs,
        }

    s3_ood_overfit = any(
        by_depth[f"L{d}"]["mean_ood_rel_drift"]["S3"] > by_depth[f"L{d}"]["mean_ood_rel_drift"]["S2"]
        for d in DEPTHS if d >= 8
    )
    s3_orth_overfit = any(
        by_depth[f"L{d}"]["mean_ood_orth_rel_drift"]["S3"] > by_depth[f"L{d}"]["mean_ood_orth_rel_drift"]["S2"]
        for d in DEPTHS if d >= 8
    )
    cert_r5_neg_ctrl_pass = (
        all(by_depth[f"L{d}"]["cert_s3_overfit_gate_pass_seeds"] == 0 for d in DEPTHS)
        and all(by_depth[f"L{d}"]["cert_s1_gate_pass_seeds"] == 0 for d in DEPTHS if d >= 8)
        and all(by_depth[f"L{d}"]["cert_s4_gate_pass_seeds"] == 0 for d in DEPTHS if d >= 8)
    )

    payload: dict[str, Any] = {
        "schema": "pc_wsc_seq.synthetic_lab.v1",
        "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
        "config": {
            "depths": list(DEPTHS),
            "seeds": list(SEEDS),
            "d_model": D_MODEL,
            "d_inter": D_INTER,
            "t_bits": T_BITS,
            "beam_width": BEAM_WIDTH,
            "n_cal": N_CAL,
            "n_cal_overfit": N_CAL_OVERFIT,
            "n_eval": N_EVAL,
            "n_target": N_TARGET,
            "subspace_rank": SUBSPACE_RANK,
            "residual_gamma": RESIDUAL_GAMMA,
        },
        "kg_seq_synthetic_pass": all_depths_ge_8_pass,
        "s3_regularized_ood_partial_overfit": s3_ood_overfit,
        "s3_regularized_ood_orth_overfit": s3_orth_overfit,
        "overfit_obstruction_probe_validated": all(
            by_depth[f"L{d}"]["overfit_probe_worsens_ood_seeds"] >= 8 for d in DEPTHS
        ),
        "cert_r5_negative_control_pass": cert_r5_neg_ctrl_pass,
        "by_depth": by_depth,
    }
    raw = canonical_json_bytes(payload)
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-PC-WSC-SEQ Synthetic Multi-Layer Lab")
    parser.add_argument(
        "--out",
        type=str,
        default="artifacts/pcwsc_seq_synthetic_results.json",
        help="Output JSON path",
    )
    args = parser.parse_args(argv)
    res = run_synthetic_lab()
    out_dir = os.path.dirname(args.out)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(args.out, "wb") as fh:
        fh.write(canonical_json_bytes(res))
    summary: dict[str, Any] = {
        "kg_seq_synthetic_pass": res["kg_seq_synthetic_pass"],
        "s3_regularized_ood_partial_overfit": res["s3_regularized_ood_partial_overfit"],
        "s3_regularized_ood_orth_overfit": res["s3_regularized_ood_orth_overfit"],
        "overfit_obstruction_probe_validated": res["overfit_obstruction_probe_validated"],
        "payload_sha256": res["payload_sha256"],
    }
    for d in DEPTHS:
        bd = res["by_depth"][f"L{d}"]
        summary[f"L{d}"] = {
            "id_drift": bd["mean_id_rel_drift"],
            "ood_drift": bd["mean_ood_rel_drift"],
            "orth_drift": bd["mean_ood_orth_rel_drift"],
            "s2_over_s3_id_x": bd["s2_over_s3_id_reduction_x"],
            "s2_over_s3_ood_x": bd["s2_over_s3_ood_reduction_x"],
            "s2_over_s3_orth_x": bd["s2_over_s3_orth_reduction_x"],
            "s4_over_s3_id_x": bd["s4_over_s3_id_reduction_x"],
            "wins_id": bd["s3_beats_s2_id_seeds"],
            "wins_ood": bd["s3_beats_s2_ood_seeds"],
            "wins_orth": bd["s3_beats_s2_orth_seeds"],
            "p_id": bd["exact_perm_p_id_s3_vs_s2"],
            "p_ood": bd["exact_perm_p_ood_s3_vs_s2"],
            "p_s4": bd["exact_perm_p_id_s3_vs_s4"],
            "overfit_ood_seeds": bd["overfit_probe_worsens_ood_seeds"],
            "tgt_cos": bd["mean_target_steering_cos"],
        }
    sys.stdout.write(canonical_json_bytes(summary).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
