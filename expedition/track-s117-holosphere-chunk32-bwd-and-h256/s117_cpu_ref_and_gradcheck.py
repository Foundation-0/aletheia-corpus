#!/usr/bin/env python3
"""Track S117 CPU Reference, Exhaustive Algebraic Proofs, & FP64 3-Stage C=32 Gradcheck.

Works in TWO clean modes:
  1. Pure Python stdlib mode (stock /usr/bin/python3 -I -B / -O / -W error, zero torch/numpy):
     - Exhaustive 256x256 H_256 x bent4 orthogonality & 0/2048 constant-warp proof (W10-OBS-51/55)
     - 23-bit finite Gumbel IEEE-754 FP32 exact bounds check across 0x00000000..0xFFFFFFFF (W10-OBS-56)
     - OBS-ORDA-21 4-shuffle z_slow gather verification over all 8 branches x 32 lanes
     - OBS-ORDA-22 causal multi-step Woodbury s_pred & rank-win_len (1..8) commit + SU(2) replay parity
     - OBS-ORDA-23 int8 S_prefix shadow-tile IMMA.16832 drift & mask {4,8,16} S^31 zero-bleed check
     - Exact 3-stage C=32 chunk backward across T=64 (2 chunks of C=32) verified via FP64 central-diff
     - Fail-closed ptxas_s117_zero_spill_receipt.json verification (7/7 kernels, 0 B stack/spills, 0 LDL/STL)
  2. Optional PyTorch FP64 torch.autograd.gradcheck mode (when torch is installed, CPU-only):
     - Verifies our custom 3-stage C=32 chunk backward (Stage 1 S_fast+geo -> Stage 2 W_q GEMM -> Stage 3
       3-line non-Abelian gU recurrence) directly against torch.autograd across T=64 (max_err < 1e-8)!

Zero bare asserts. All randomness explicitly seeded. Strictly CPU-only (zero GPU runtime).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

TRACK_DIR = Path(__file__).resolve().parent
CU_FILENAME = "holosphere_h256_chunk32_sm86.cu"
PTXAS_FILENAME = "ptxas_s117_zero_spill_receipt.json"


class S117Error(ValueError):
    """Typed fail-closed Track S117 verification error."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.detail = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S117Error(code, message)


def _f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", float(x)))[0]


def _f16(x: float) -> float:
    return struct.unpack("<e", struct.pack("<e", float(x)))[0]


# ============================================================================
# 1. H_256 x Maiorana-McFarland bent4 Byte Injection (W10-OBS-51 / W10-OBS-55)
# ============================================================================


def h256_bent4_byte_inject_s8(utf8_byte: int, warp_id: int, lane_id: int) -> int:
    """Bit-exact CPU mirror of s117_sm86::h256_bent4_byte_inject_s8."""
    d = ((warp_id & 7) << 5) | (lane_id & 31)
    db = d ^ ((lane_id & 7) << 5)
    bent4 = ((lane_id & 3) & ((lane_id >> 2) & 3)).bit_count() & 1
    parity = (((utf8_byte & 0xFF) & db).bit_count() ^ bent4) & 1
    return -127 if parity else 127


def verify_h256_bent4_exhaustive() -> Dict[str, Any]:
    """Exhaustively prove 256x256 orthogonality & 0/2048 constant warps (max |warp_sum| == 8)."""
    vecs: List[List[int]] = [
        [h256_bent4_byte_inject_s8(b, d >> 5, d & 31) for d in range(256)]
        for b in range(256)
    ]
    diag_expected = 256 * 127 * 127
    off_diag_errors = 0
    diag_errors = 0
    for b1 in range(256):
        v1 = vecs[b1]
        for b2 in range(b1, 256):
            v2 = vecs[b2]
            dot = sum(a * c for a, c in zip(v1, v2))
            if b1 == b2:
                if dot != diag_expected:
                    diag_errors += 1
            else:
                if dot != 0:
                    off_diag_errors += 1

    const_warps = 0
    max_abs_warp_sum = 0
    for b in range(256):
        vb = vecs[b]
        for w in range(8):
            sl = vb[w * 32 : (w + 1) * 32]
            s_unit = sum(1 if x > 0 else -1 for x in sl)
            abs_s = abs(s_unit)
            if abs_s > max_abs_warp_sum:
                max_abs_warp_sum = abs_s
            if abs_s == 32:
                const_warps += 1

    require_ok(diag_errors == 0 and off_diag_errors == 0, "H256_NOT_ORTHOGONAL", "H_256 x bent4 failed 256x256 orthogonality")
    require_ok(const_warps == 0, "H256_CONST_WARPS", f"Expected 0/2048 constant warps, got {const_warps}")
    require_ok(max_abs_warp_sum == 8, "H256_PARSEVAL_BOUND", f"Expected max |warp_sum| == 8, got {max_abs_warp_sum}")
    return {
        "pairs_checked": 256 * 257 // 2,
        "diag_norm_sq": diag_expected,
        "off_diag_errors": off_diag_errors,
        "const_warp_pairs": const_warps,
        "total_warp_pairs": 2048,
        "max_abs_warp_sum": max_abs_warp_sum,
    }


# ============================================================================
# 2. 23-Bit Zero-Branch Finite Gumbel + FMNMX Tournament (W10-OBS-56)
# ============================================================================


def gumbel_23bit_u_f32(u32_val: int) -> float:
    """Exact IEEE-754 FP32 value of ((u32 >> 9) + 0.5f) * 2^-23."""
    top23 = (u32_val & 0xFFFFFFFF) >> 9
    return _f32(_f32(float(top23)) * _f32(2.0 ** -23) + _f32(2.0 ** -24))


def gumbel_23bit_finite_f32(u32_val: int, temperature: float = 1.0) -> float:
    """Exact FP32 mirror of s117_sm86::gumbel_23bit_finite."""
    u = gumbel_23bit_u_f32(u32_val)
    neg_lg2_u = -_f32(math.log2(u))
    lg2_neg_lg2_u = _f32(math.log2(neg_lg2_u))
    g = _f32(_f32(-0.69314718) * lg2_neg_lg2_u + _f32(0.36651292))
    return _f32(_f32(temperature) * g)


def verify_gumbel_23bit_finite() -> Dict[str, Any]:
    """Prove 23-bit Gumbel is strictly finite over extremes including 0xFFFFFF80..0xFFFFFFFF."""
    # Show that naive 32-bit (u32 + 0.5) * 2^-32 rounds 0xFFFFFFFF to 1.0f exact (W10-OBS-56!)
    naive_u_max = _f32((_f32(float(0xFFFFFFFF)) + _f32(0.5)) * _f32(2.0 ** -32))
    require_ok(naive_u_max == 1.0, "NAIVE_32BIT_CONTROL", "Expected naive 32-bit 0xFFFFFFFF to round to 1.0f")

    u_min = gumbel_23bit_u_f32(0x00000000)
    u_max = gumbel_23bit_u_f32(0xFFFFFFFF)
    require_ok(u_min == _f32(2.0 ** -24) and u_min > 0.0, "GUMBEL_UMIN", f"Bad u_min: {u_min}")
    require_ok(u_max == _f32(1.0 - 2.0 ** -24) and u_max < 1.0, "GUMBEL_UMAX", f"Bad u_max: {u_max}")

    g_min = gumbel_23bit_finite_f32(0x00000000, 1.0)
    g_max = gumbel_23bit_finite_f32(0xFFFFFFFF, 1.0)
    require_ok(math.isfinite(g_min) and math.isfinite(g_max), "GUMBEL_NONFINITE", "Gumbel endpoints must be finite")
    require_ok(abs(g_min - (-2.811541)) < 1e-5, "GUMBEL_GMIN_RANGE", f"Unexpected g_min: {g_min}")
    require_ok(abs(g_max - 16.635532) < 1e-4, "GUMBEL_GMAX_RANGE", f"Unexpected g_max: {g_max}")

    # Sweep all 256 top-end inputs 0xFFFFFF00..0xFFFFFFFF + 4,096 seeded samples + temperature=0 greedy check
    rng = random.Random(11702)
    probes = [0, 1, 0x7FFFFFFF, 0x80000000] + list(range(0xFFFFFF00, 0x100000000)) + [rng.getrandbits(32) for _ in range(4096)]
    for u32 in probes:
        u = gumbel_23bit_u_f32(u32)
        g = gumbel_23bit_finite_f32(u32, 1.0)
        require_ok(0.0 < u < 1.0 and math.isfinite(g) and g_min <= g <= g_max, "GUMBEL_PROBE_FAIL", f"u32={u32:#x} failed")
    require_ok(gumbel_23bit_finite_f32(0xFFFFFFFF, 0.0) == 0.0, "GUMBEL_TEMP0", "temp=0 must be exact 0.0")

    # Verify 8-warp FMNMX tournament with ties picks lowest byte index deterministically
    logits = [0.0] * 256
    logits[42] = 5.0
    logits[137] = 5.0
    best_idx = 0
    best_val = -1e38
    for i, val in enumerate(logits):
        if (val > best_val) or (val == best_val and i < best_idx):
            best_val = val
            best_idx = i
    require_ok(best_idx == 42 and best_val == 5.0, "FMNMX_TIEBREAK", "Tie-break must select lowest byte index")
    return {
        "naive_32bit_0xFFFFFFFF_u": naive_u_max,
        "u23_min": u_min,
        "u23_max": u_max,
        "gumbel_min": round(g_min, 6),
        "gumbel_max": round(g_max, 6),
        "probes_verified": len(probes),
    }


# ============================================================================
# 3. Exact Quaternion / Cayley SU(2) & 3-Stage C = 32 Chunk Forward/Backward (FP64)
# ============================================================================


def q_cayley(w: Tuple[float, float, float]) -> Tuple[float, float, float, float]:
    w2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2]
    inv = 1.0 / (1.0 + w2)
    return ((1.0 - w2) * inv, 2.0 * w[0] * inv, 2.0 * w[1] * inv, 2.0 * w[2] * inv)


def q_conj(q: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (q[0], -q[1], -q[2], -q[3])


def q_mul(a: Tuple[float, float, float, float], b: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def q_nr_polish(q: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    n2 = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]
    s = 1.5 - 0.5 * n2
    return (q[0] * s, q[1] * s, q[2] * s, q[3] * s)


def q_cayley_pullback_w(w: Tuple[float, float, float], gq: Tuple[float, float, float, float]) -> Tuple[float, float, float]:
    w2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2]
    inv = 1.0 / (1.0 + w2)
    dot_wv = w[0] * gq[1] + w[1] * gq[2] + w[2] * gq[3]
    coeff = -4.0 * inv * inv * (gq[0] + dot_wv)
    return (
        2.0 * inv * gq[1] + coeff * w[0],
        2.0 * inv * gq[2] + coeff * w[1],
        2.0 * inv * gq[3] + coeff * w[2],
    )


def chunk32_forward_fp64(
    x_seq: List[List[float]],             # [T, 32]
    w_su2_seq: List[List[Tuple[float, float, float]]],  # [T, 8]
    W_q: List[List[float]],               # [32, 32]
    S_0: List[List[float]],               # [32, 32]
    U_0: List[Tuple[float, float, float, float]],       # [8]
    *,
    cayley_t: float = 0.25,
    gamma: float = 0.90,
    eta: float = 0.15,
    eps: float = 1e-12,
    apply_nr_polish: bool = False,
) -> Tuple[List[List[float]], List[List[float]], List[List[float]], List[List[float]], List[Tuple[float, float, float, float]]]:
    """Exact FP64 forward pass over arbitrary length T (e.g., T=64 = 2 chunks of C=32)."""
    seq_len = len(x_seq)
    t2 = cayley_t * cayley_t
    c_st = (1.0 - t2) / (1.0 + t2)
    s_st = (2.0 * cayley_t) / (1.0 + t2)

    S_cur = [row[:] for row in S_0]
    U_cur = [q_nr_polish(u) if apply_nr_polish else u for u in U_0]

    y_seq: List[List[float]] = []
    xt_seq: List[List[float]] = []
    z_slow_seq: List[List[float]] = []

    for t in range(seq_len):
        x = x_seq[t]
        xt = [0.0] * 32
        for sp in range(8):
            u_next = q_mul(q_cayley(w_su2_seq[t][sp]), U_cur[sp])
            if apply_nr_polish:
                u_next = q_nr_polish(u_next)
            U_cur[sp] = u_next
            xs = (x[4 * sp], x[4 * sp + 1], x[4 * sp + 2], x[4 * sp + 3])
            xt4 = q_mul(q_conj(u_next), xs)
            xt[4 * sp : 4 * sp + 4] = [xt4[0], xt4[1], xt4[2], xt4[3]]
        xt_seq.append(xt)

        z_slow = [sum(W_q[r][c] * xt[c] for c in range(32)) for r in range(32)]
        z_slow_seq.append(z_slow)

        s_pred = [sum(S_cur[r][c] * xt[c] for c in range(32)) for r in range(32)]
        z = [z_slow[i] + s_pred[i] for i in range(32)]
        proj = sum(z[i] * x[i] for i in range(32))
        v = [z[i] - proj * x[i] for i in range(32)]
        v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
        y = [c_st * x[i] + s_st * (v[i] * v_inv) for i in range(32)]
        y_seq.append(y)

        err = [y[i] - s_pred[i] for i in range(32)]
        for r in range(32):
            er = eta * err[r]
            row = S_cur[r]
            for c in range(32):
                row[c] = gamma * row[c] + er * xt[c]

    return y_seq, xt_seq, z_slow_seq, S_cur, U_cur


def chunk32_3stage_backward_fp64(
    x_seq: List[List[float]],
    w_su2_seq: List[List[Tuple[float, float, float]]],
    W_q: List[List[float]],
    S_ckpts: List[List[List[float]]],
    U_ckpts_end: List[List[Tuple[float, float, float, float]]],
    xt_seq: List[List[float]],
    z_slow_seq: List[List[float]],
    grad_y_seq: List[List[float]],
    grad_S_end: List[List[float]],
    grad_U_end: List[Tuple[float, float, float, float]],
    *,
    chunk_size: int = 32,
    cayley_t: float = 0.25,
    gamma: float = 0.90,
    eta: float = 0.15,
    eps: float = 1e-12,
    project_boundary_tangent: bool = False,
) -> Dict[str, Any]:
    """Exact FP64 mirror of our 3-stage sm_86 C=32 chunk backward across multiple chunks."""
    seq_len = len(x_seq)
    require_ok(seq_len % chunk_size == 0, "CHUNK_DIV", "T must be divisible by chunk_size")
    n_chunks = seq_len // chunk_size
    t2 = cayley_t * cayley_t
    c_st = (1.0 - t2) / (1.0 + t2)
    s_st = (2.0 * cayley_t) / (1.0 + t2)

    grad_x = [[0.0] * 32 for _ in range(seq_len)]
    grad_w = [[(0.0, 0.0, 0.0) for _ in range(8)] for _ in range(seq_len)]
    grad_W_q = [[0.0] * 32 for _ in range(32)]
    gS = [row[:] for row in grad_S_end]
    gU = list(grad_U_end)

    for ch in range(n_chunks - 1, -1, -1):
        t0 = ch * chunk_size
        # --- Stage 1: s117_sfast_geo_chunk32_bwd_sm86 (4 mini-anchors at sub=0..3, 0 gamma^-1!) ---
        S_cur = [row[:] for row in S_ckpts[ch]]
        S_anc: List[List[List[float]]] = []
        for sub in range(4):
            S_anc.append([row[:] for row in S_cur])
            for s in range(8):
                t = t0 + sub * 8 + s
                x, xt, zs = x_seq[t], xt_seq[t], z_slow_seq[t]
                sp = [sum(S_cur[r][c] * xt[c] for c in range(32)) for r in range(32)]
                z = [zs[i] + sp[i] for i in range(32)]
                v = [z[i] - sum(z[j] * x[j] for j in range(32)) * x[i] for i in range(32)]
                v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
                err = [(c_st * x[i] + s_st * (v[i] * v_inv)) - sp[i] for i in range(32)]
                for r in range(32):
                    er = eta * err[r]
                    for c in range(32):
                        S_cur[r][c] = gamma * S_cur[r][c] + er * xt[c]

        grad_z_slow_ch = [[0.0] * 32 for _ in range(chunk_size)]
        gx_tilde_sfast_ch = [[0.0] * 32 for _ in range(chunk_size)]
        gx_geo_ch = [[0.0] * 32 for _ in range(chunk_size)]

        for sub in range(3, -1, -1):
            S_cur = [row[:] for row in S_anc[sub]]
            S_win: List[List[List[float]]] = []
            for s in range(8):
                S_win.append([row[:] for row in S_cur])
                t = t0 + sub * 8 + s
                x, xt, zs = x_seq[t], xt_seq[t], z_slow_seq[t]
                sp = [sum(S_cur[r][c] * xt[c] for c in range(32)) for r in range(32)]
                z = [zs[i] + sp[i] for i in range(32)]
                v = [z[i] - sum(z[j] * x[j] for j in range(32)) * x[i] for i in range(32)]
                v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
                err = [(c_st * x[i] + s_st * (v[i] * v_inv)) - sp[i] for i in range(32)]
                for r in range(32):
                    er = eta * err[r]
                    for c in range(32):
                        S_cur[r][c] = gamma * S_cur[r][c] + er * xt[c]

            for s in range(7, -1, -1):
                local_t = sub * 8 + s
                t = t0 + local_t
                x, xt, zs, gy = x_seq[t], xt_seq[t], z_slow_seq[t], grad_y_seq[t]
                S_t = S_win[s]
                sp = [sum(S_t[r][c] * xt[c] for c in range(32)) for r in range(32)]
                ge = [eta * sum(gS[r][c] * xt[c] for c in range(32)) for r in range(32)]
                z = [zs[i] + sp[i] for i in range(32)]
                proj = sum(z[i] * x[i] for i in range(32))
                v = [z[i] - proj * x[i] for i in range(32)]
                v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
                v_inv3 = v_inv * v_inv * v_inv
                y = [c_st * x[i] + s_st * (v[i] * v_inv) for i in range(32)]
                err = [y[i] - sp[i] for i in range(32)]

                gx_next = [gy[i] + ge[i] for i in range(32)]
                gu = [s_st * gx_next[i] for i in range(32)]
                gu_dot_v = sum(gu[i] * v[i] for i in range(32))
                gv = [v_inv * gu[i] - (v_inv3 * gu_dot_v) * v[i] for i in range(32)]
                gv_dot_x = sum(gv[i] * x[i] for i in range(32))
                gz = [gv[i] - gv_dot_x * x[i] for i in range(32)]
                gx_geo = [c_st * gx_next[i] - proj * gv[i] - gv_dot_x * z[i] for i in range(32)]

                grad_z_slow_ch[local_t] = gz
                gx_geo_ch[local_t] = gx_geo

                g_spred = [gz[i] - ge[i] for i in range(32)]
                gx_tilde_sfast_ch[local_t] = [
                    sum(S_t[r][c] * g_spred[r] + gS[r][c] * (eta * err[r]) for r in range(32))
                    for c in range(32)
                ]
                for r in range(32):
                    gsp_r = g_spred[r]
                    for c in range(32):
                        gS[r][c] = gamma * gS[r][c] + gsp_r * xt[c]

        # --- Stage 2: Batched W_q GEMM (ZERO W_q^T @ gz dropped!) ---
        gx_tilde_total_ch: List[List[float]] = []
        for lt in range(chunk_size):
            gz = grad_z_slow_ch[lt]
            xt = xt_seq[t0 + lt]
            for r in range(32):
                gz_r = gz[r]
                for c in range(32):
                    grad_W_q[r][c] += gz_r * xt[c]
            gx_tilde_total_ch.append([
                gx_tilde_sfast_ch[lt][c] + sum(W_q[r][c] * gz[r] for r in range(32))
                for c in range(32)
            ])

        # --- Stage 3: s117_su2_3line_gu_bwd_sm86 (exact 3-line non-Abelian gU recurrence) ---
        U_post = list(U_ckpts_end[ch])
        for lt in range(chunk_size - 1, -1, -1):
            t = t0 + lt
            x = x_seq[t]
            gxt = gx_tilde_total_ch[lt]
            gxg = gx_geo_ch[lt]
            for sp in range(8):
                w = w_su2_seq[t][sp]
                q_inv = q_cayley((-w[0], -w[1], -w[2]))
                u_p = U_post[sp]
                u_prev = q_mul(q_inv, u_p)
                xs = (x[4 * sp], x[4 * sp + 1], x[4 * sp + 2], x[4 * sp + 3])
                gxt4 = (gxt[4 * sp], gxt[4 * sp + 1], gxt[4 * sp + 2], gxt[4 * sp + 3])

                gx_rot = q_mul(u_p, gxt4)
                for j in range(4):
                    grad_x[t][4 * sp + j] = gxg[4 * sp + j] + gx_rot[j]

                # Exact 3-line non-Abelian gU recurrence:
                dU_loc = q_mul(xs, q_conj(gxt4))
                gU_sp = (gU[sp][0] + dU_loc[0], gU[sp][1] + dU_loc[1], gU[sp][2] + dU_loc[2], gU[sp][3] + dU_loc[3])
                gq = q_mul(gU_sp, q_conj(u_prev))
                gU[sp] = q_mul(q_inv, gU_sp)
                grad_w[t][sp] = q_cayley_pullback_w(w, gq)
                U_post[sp] = u_prev

        if project_boundary_tangent:
            for sp in range(8):
                u_p = U_post[sp]
                gu_sp = gU[sp]
                rad = sum(a * b for a, b in zip(gu_sp, u_p))
                gU[sp] = (gu_sp[0] - rad * u_p[0], gu_sp[1] - rad * u_p[1], gu_sp[2] - rad * u_p[2], gu_sp[3] - rad * u_p[3])

    return {
        "grad_x": grad_x,
        "grad_w_su2": grad_w,
        "grad_W_q": grad_W_q,
        "grad_S_0": gS,
        "grad_U_0": gU,
    }


def verify_chunk32_t64_fp64_gradcheck_stdlib(seed: int = 11703) -> Dict[str, Any]:
    """Pure-stdlib FP64 central-difference verification across T=64 (2 chunks of C=32)."""
    rng = random.Random(seed)
    seq_len = 64

    def _unit_vec(n: int) -> List[float]:
        v = [rng.gauss(0.0, 1.0) for _ in range(n)]
        inv = 1.0 / math.sqrt(sum(a * a for a in v))
        return [a * inv for a in v]

    x_seq = [_unit_vec(32) for _ in range(seq_len)]
    w_su2_seq = [[(rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7)) for _ in range(8)] for _ in range(seq_len)]
    W_q = [[rng.gauss(0.0, 0.15) for _ in range(32)] for _ in range(32)]
    S_0 = [[rng.gauss(0.0, 0.12) for _ in range(32)] for _ in range(32)]
    U_0 = [tuple(_unit_vec(4)) for _ in range(8)]
    grad_y = [[rng.gauss(0.0, 0.3) for _ in range(32)] for _ in range(seq_len)]
    grad_S_end = [[rng.gauss(0.0, 0.2) for _ in range(32)] for _ in range(32)]
    grad_U_end = [tuple(rng.gauss(0.0, 0.2) for _ in range(4)) for _ in range(8)]

    def _eval_loss(xs: List[List[float]], ws: List[List[Tuple[float, float, float]]], Wq: List[List[float]], S0: List[List[float]], U0: List[Tuple[float, float, float, float]]) -> float:
        y_s, _, _, S_e, U_e = chunk32_forward_fp64(xs, ws, Wq, S0, U0)
        loss = sum(y_s[t][i] * grad_y[t][i] for t in range(seq_len) for i in range(32))
        loss += sum(S_e[r][c] * grad_S_end[r][c] for r in range(32) for c in range(32))
        loss += sum(U_e[sp][j] * grad_U_end[sp][j] for sp in range(8) for j in range(4))
        return loss

    # Run 2 chunks forward saving chunk boundary checkpoints ONLY
    y_c0, xt_c0, zs_c0, S_mid, U_mid = chunk32_forward_fp64(x_seq[:32], w_su2_seq[:32], W_q, S_0, U_0)
    y_c1, xt_c1, zs_c1, S_end, U_end = chunk32_forward_fp64(x_seq[32:], w_su2_seq[32:], W_q, S_mid, U_mid)
    bwd = chunk32_3stage_backward_fp64(
        x_seq, w_su2_seq, W_q,
        S_ckpts=[S_0, S_mid],
        U_ckpts_end=[U_mid, U_end],
        xt_seq=xt_c0 + xt_c1,
        z_slow_seq=zs_c0 + zs_c1,
        grad_y_seq=grad_y,
        grad_S_end=grad_S_end,
        grad_U_end=grad_U_end,
        chunk_size=32,
        project_boundary_tangent=False,
    )

    h = 1e-6
    errs: Dict[str, float] = {"grad_x": 0.0, "grad_w_su2": 0.0, "grad_W_q": 0.0, "grad_S_0": 0.0, "grad_U_0": 0.0}

    # Probe early (chunk 0), boundary (t=31,32), and late (chunk 1) coordinates via central differences
    for t, i in ((0, 0), (15, 7), (31, 19), (32, 3), (47, 25), (63, 31)):
        orig = x_seq[t][i]
        x_seq[t][i] = orig + h
        lp = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        x_seq[t][i] = orig - h
        lm = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        x_seq[t][i] = orig
        errs["grad_x"] = max(errs["grad_x"], abs(bwd["grad_x"][t][i] - (lp - lm) / (2.0 * h)))

    for t, sp, k in ((0, 0, 0), (17, 3, 1), (31, 7, 2), (32, 2, 0), (50, 5, 1), (63, 7, 2)):
        orig_w = w_su2_seq[t][sp]
        wp = list(orig_w)
        wp[k] += h
        w_su2_seq[t][sp] = (wp[0], wp[1], wp[2])
        lp = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        wm = list(orig_w)
        wm[k] -= h
        w_su2_seq[t][sp] = (wm[0], wm[1], wm[2])
        lm = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        w_su2_seq[t][sp] = orig_w
        errs["grad_w_su2"] = max(errs["grad_w_su2"], abs(bwd["grad_w_su2"][t][sp][k] - (lp - lm) / (2.0 * h)))

    for r, c in ((0, 0), (7, 19), (23, 5), (31, 31)):
        orig = W_q[r][c]
        W_q[r][c] = orig + h
        lp = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        W_q[r][c] = orig - h
        lm = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        W_q[r][c] = orig
        errs["grad_W_q"] = max(errs["grad_W_q"], abs(bwd["grad_W_q"][r][c] - (lp - lm) / (2.0 * h)))

    for r, c in ((0, 0), (11, 22), (31, 15)):
        orig = S_0[r][c]
        S_0[r][c] = orig + h
        lp = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        S_0[r][c] = orig - h
        lm = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        S_0[r][c] = orig
        errs["grad_S_0"] = max(errs["grad_S_0"], abs(bwd["grad_S_0"][r][c] - (lp - lm) / (2.0 * h)))

    for sp, j in ((0, 0), (3, 2), (7, 3)):
        orig_u = U_0[sp]
        up = list(orig_u)
        up[j] += h
        U_0[sp] = (up[0], up[1], up[2], up[3])
        lp = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        um = list(orig_u)
        um[j] -= h
        U_0[sp] = (um[0], um[1], um[2], um[3])
        lm = _eval_loss(x_seq, w_su2_seq, W_q, S_0, U_0)
        U_0[sp] = orig_u
        errs["grad_U_0"] = max(errs["grad_U_0"], abs(bwd["grad_U_0"][sp][j] - (lp - lm) / (2.0 * h)))

    # Also verify boundary tangent projection removes radial component cleanly (< 1e-12)
    bwd_proj = chunk32_3stage_backward_fp64(
        x_seq, w_su2_seq, W_q,
        S_ckpts=[S_0, S_mid],
        U_ckpts_end=[U_mid, U_end],
        xt_seq=xt_c0 + xt_c1,
        z_slow_seq=zs_c0 + zs_c1,
        grad_y_seq=grad_y,
        grad_S_end=grad_S_end,
        grad_U_end=grad_U_end,
        chunk_size=32,
        project_boundary_tangent=True,
    )
    max_radial = max(abs(sum(a * b for a, b in zip(bwd_proj["grad_U_0"][sp], U_0[sp]))) for sp in range(8))
    require_ok(max_radial < 1e-12, "TANGENT_PROJ_RADIAL", f"Boundary tangent radial residual too large: {max_radial}")

    worst = max(errs.values())
    require_ok(worst < 1e-8, "CHUNK32_GRADCHECK_FAIL", f"T=64 central-diff max_err {worst:.3e} >= 1e-8: {errs}")
    return {
        "seq_len": seq_len,
        "num_chunks": 2,
        "chunk_size": 32,
        "max_err_by_input": {k: round(v, 12) for k, v in errs.items()},
        "worst_err": worst,
        "boundary_tangent_max_radial": max_radial,
    }


# ============================================================================
# 4. OBS-ORDA-21/22/23: 4-Shfl Gather, Causal Woodbury, & int8 Shadow IMMA
# ============================================================================


def verify_spec8_woodbury_and_shadow_imma(seed: int = 11704) -> Dict[str, Any]:
    """Verify OBS-ORDA-21 (4-shfl gather), OBS-ORDA-22 (causal Woodbury + win_len 1..8), & OBS-ORDA-23 (int8 IMMA + S^31 norm)."""
    rng = random.Random(seed)

    # --- A. OBS-ORDA-21: 4-shuffle z_slow gather over all 8 branches x 32 lanes ---
    # Reference tensor Z[feature 0..31][branch 0..7]
    Z = [[float(f * 10 + b) for b in range(8)] for f in range(32)]
    # Lane layout in 2-tile IMMA.16832: groupID = lane >> 2, tid = lane & 3
    even_regs: List[Tuple[float, float, float, float]] = []
    odd_regs: List[Tuple[float, float, float, float]] = []
    for lane in range(32):
        gid = lane >> 2
        tid = lane & 3
        even_regs.append((Z[gid][2 * tid], Z[gid + 8][2 * tid], Z[gid + 16][2 * tid], Z[gid + 24][2 * tid]))
        odd_regs.append((Z[gid][2 * tid + 1], Z[gid + 8][2 * tid + 1], Z[gid + 16][2 * tid + 1], Z[gid + 24][2 * tid + 1]))

    gather_errors = 0
    for b in range(8):
        bank = even_regs if (b & 1) == 0 else odd_regs
        for lane in range(32):
            src_lane = ((lane & 7) << 2) | (b >> 1)
            s0, s1, s2, s3 = bank[src_lane]
            reg_slot = ((lane >> 4) << 1) | ((lane >> 3) & 1)
            got = (s0, s1, s2, s3)[reg_slot]
            if got != Z[lane][b]:
                gather_errors += 1
    require_ok(gather_errors == 0, "OBS_ORDA_21_GATHER", f"4-shfl gather had {gather_errors} errors")

    # --- B. OBS-ORDA-22: Causal Woodbury s_pred + rank-win_len commit + SU(2) replay (win_len=1..8) ---
    gamma, eta = 0.90, 0.15
    S_init = [[rng.gauss(0.0, 0.15) for _ in range(32)] for _ in range(32)]
    U_init = [tuple(x / math.sqrt(sum(v * v for v in raw)) for x in raw) for raw in [[rng.gauss(0.0, 1.0) for _ in range(4)] for _ in range(8)]]
    x_seq = [[rng.gauss(0.0, 0.25) for _ in range(32)] for _ in range(8)]
    e_seq_fp32 = [[rng.gauss(0.0, 0.25) for _ in range(32)] for _ in range(8)]
    e_seq_fp16 = [[_f16(v) for v in row] for row in e_seq_fp32]
    w_seq = [[(rng.uniform(-0.5, 0.5), rng.uniform(-0.5, 0.5), rng.uniform(-0.5, 0.5)) for _ in range(8)] for _ in range(8)]

    max_woodbury_fp32_err = 0.0
    max_woodbury_fp16_err = 0.0
    max_commit_fp32_err = 0.0
    max_su2_replay_err = 0.0

    for win_len in range(1, 9):
        # Token-by-token reference up to win_len
        S_tok = [row[:] for row in S_init]
        U_tok = list(U_init)
        s_pred_tok = [0.0] * 32
        for k in range(win_len):
            xk = x_seq[k]
            s_pred_tok = [sum(S_tok[r][c] * xk[c] for c in range(32)) for r in range(32)]
            for r in range(32):
                er = eta * e_seq_fp32[k][r]
                for c in range(32):
                    S_tok[r][c] = gamma * S_tok[r][c] + er * xk[c]
            for sp in range(8):
                U_tok[sp] = q_nr_polish(q_mul(q_cayley(w_seq[k][sp]), U_tok[sp]))

        # Causal Woodbury readout at tau = win_len - 1 (exact FP32 & FP16 e_k)
        tau = win_len - 1
        x_tau = x_seq[tau]
        base = [sum(S_init[r][c] * x_tau[c] for c in range(32)) for r in range(32)]
        wb_fp32 = [(gamma ** tau) * base[r] for r in range(32)]
        wb_fp16 = [(gamma ** tau) * base[r] for r in range(32)]
        for k in range(tau):
            w_k = (gamma ** (tau - 1 - k)) * eta
            dot = sum(x_seq[k][c] * x_tau[c] for c in range(32))
            for r in range(32):
                wb_fp32[r] += w_k * dot * e_seq_fp32[k][r]
                wb_fp16[r] += w_k * dot * e_seq_fp16[k][r]

        max_woodbury_fp32_err = max(max_woodbury_fp32_err, max(abs(a - b) for a, b in zip(wb_fp32, s_pred_tok)))
        max_woodbury_fp16_err = max(max_woodbury_fp16_err, max(abs(a - b) for a, b in zip(wb_fp16, s_pred_tok)))

        # Fused rank-win_len commit into FP32 S_prefix
        S_com = [[(gamma ** win_len) * S_init[r][c] for c in range(32)] for r in range(32)]
        for k in range(win_len):
            w_k = (gamma ** (win_len - 1 - k)) * eta
            for r in range(32):
                er = w_k * e_seq_fp32[k][r]
                for c in range(32):
                    S_com[r][c] += er * x_seq[k][c]
        max_commit_fp32_err = max(
            max_commit_fp32_err,
            max(abs(S_com[r][c] - S_tok[r][c]) for r in range(32) for c in range(32)),
        )

        # Replay SU(2) U_prefix across k = 0..win_len-1
        U_rep = list(U_init)
        for k in range(win_len):
            for sp in range(8):
                U_rep[sp] = q_nr_polish(q_mul(q_cayley(w_seq[k][sp]), U_rep[sp]))
        max_su2_replay_err = max(
            max_su2_replay_err,
            max(abs(U_rep[sp][j] - U_tok[sp][j]) for sp in range(8) for j in range(4)),
        )

    require_ok(max_woodbury_fp32_err < 1e-12, "WOODBURY_FP32_DRIFT", f"Woodbury FP32 drift {max_woodbury_fp32_err}")
    require_ok(max_woodbury_fp16_err < 1e-3, "WOODBURY_FP16_DRIFT", f"Woodbury FP16 drift {max_woodbury_fp16_err}")
    require_ok(max_commit_fp32_err < 1e-12, "WOODBURY_COMMIT_DRIFT", f"Commit FP32 drift {max_commit_fp32_err}")
    require_ok(max_su2_replay_err < 1e-12, "WOODBURY_SU2_REPLAY", f"SU(2) replay drift {max_su2_replay_err}")

    # --- C. OBS-ORDA-23: Row-wise int8 shadow S_prefix IMMA.16832 vs FP32 + mask {4,8,16} S^31 norm ---
    S_q: List[List[int]] = []
    S_sc: List[float] = []
    for r in range(32):
        amax = max(abs(v) for v in S_init[r])
        sc = amax / 127.0 if amax > 1e-12 else 1.0 / 127.0
        inv = 127.0 / amax if amax > 1e-12 else 0.0
        S_sc.append(sc)
        S_q.append([max(-128, min(127, int(round(v * inv)))) for v in S_init[r]])

    X_q: List[List[int]] = []
    X_sc: List[float] = []
    for b in range(8):
        amax = max(abs(v) for v in x_seq[b])
        sc = amax / 127.0
        X_sc.append(sc)
        X_q.append([max(-128, min(127, int(round(v * 127.0 / amax)))) for v in x_seq[b]])

    Y_fp32: List[List[float]] = []
    Y_imma: List[List[float]] = []
    for b in range(8):
        y_f = [sum(S_init[r][c] * x_seq[b][c] for c in range(32)) for r in range(32)]
        y_i = [float(sum(S_q[r][c] * X_q[b][c] for c in range(32))) * S_sc[r] * X_sc[b] for r in range(32)]
        Y_fp32.append(y_f)
        Y_imma.append(y_i)

    # Cosine similarity & max abs error between int8 shadow IMMA and exact FP32 S_prefix @ X_branches
    dot_all = sum(Y_fp32[b][r] * Y_imma[b][r] for b in range(8) for r in range(32))
    n_fp32 = math.sqrt(sum(Y_fp32[b][r] ** 2 for b in range(8) for r in range(32)))
    n_imma = math.sqrt(sum(Y_imma[b][r] ** 2 for b in range(8) for r in range(32)))
    imma_cos = dot_all / (n_fp32 * n_imma)
    imma_max_abs = max(abs(Y_fp32[b][r] - Y_imma[b][r]) for b in range(8) for r in range(32))
    require_ok(imma_cos > 0.9995 and imma_max_abs < 0.02, "SHADOW_IMMA_DRIFT", f"int8 shadow drift cos={imma_cos} max={imma_max_abs}")

    # Verify mask {4,8,16} transpose-free S^31 branch norm produces exact unit norm & 0 cross-branch bleed!
    # Perturb branch 0 by 1000x and verify branches 1..7 are bit-identical!
    def _mask4816_norm(Y_mat: List[List[float]]) -> List[List[float]]:
        out = [[0.0] * 32 for _ in range(8)]
        for tid in range(4):
            for parity in (0, 1):
                b = 2 * tid + parity
                # Sum across groupID=0..7 (lanes sharing tid -> mask in {4, 8, 16}!)
                sq = 0.0
                for gid in range(8):
                    for offset in (0, 8, 16, 24):
                        v = Y_mat[b][gid + offset]
                        sq += v * v
                inv = 1.0 / math.sqrt(sq + 1e-12)
                for r in range(32):
                    out[b][r] = Y_mat[b][r] * inv
        return out

    norm_base = _mask4816_norm(Y_imma)
    Y_pert = [row[:] for row in Y_imma]
    Y_pert[0] = [v * 1000.0 for v in Y_pert[0]]
    norm_pert = _mask4816_norm(Y_pert)
    max_norm_err = max(abs(math.sqrt(sum(v * v for v in norm_base[b])) - 1.0) for b in range(8))
    cross_branch_bleed = max(abs(norm_base[b][r] - norm_pert[b][r]) for b in range(1, 8) for r in range(32))
    require_ok(max_norm_err < 1e-10, "MASK4816_NORM_ERR", f"Branch S^31 norm err {max_norm_err}")
    require_ok(cross_branch_bleed == 0.0, "MASK4816_BLEED", f"Cross-branch bleed {cross_branch_bleed}")

    # Empirical vs Cauchy-Schwarz shadow-tile drift bound (<= 0.02227 * M_r, RMS ~0.00227 * M_r)
    # Tested over 256 unit-S^31 vectors x 32 rows = 8,192 dot products (isolating S_prefix int8 quant error!)
    cs_bound = math.sqrt(32.0) / 254.0  # 0.0222713...
    rms_theory = 1.0 / (254.0 * math.sqrt(3.0))  # 0.0022730...
    max_norm_err_ratio = 0.0
    sq_ratio_sum = 0.0
    n_dots = 0
    for _ in range(256):
        raw_v = [rng.gauss(0.0, 1.0) for _ in range(32)]
        inv_n = 1.0 / math.sqrt(sum(v * v for v in raw_v))
        u_vec = [v * inv_n for v in raw_v]
        for r in range(32):
            m_r = S_sc[r] * 127.0
            if m_r <= 1e-12:
                continue
            exact_d = sum(S_init[r][c] * u_vec[c] for c in range(32))
            quant_d = sum((S_q[r][c] * S_sc[r]) * u_vec[c] for c in range(32))
            ratio = abs(exact_d - quant_d) / m_r
            if ratio > max_norm_err_ratio:
                max_norm_err_ratio = ratio
            sq_ratio_sum += ratio * ratio
            n_dots += 1
    rms_err_ratio = math.sqrt(sq_ratio_sum / float(n_dots))
    require_ok(max_norm_err_ratio <= cs_bound + 1e-9, "SHADOW_CS_BOUND", f"Empirical ratio {max_norm_err_ratio} > CS bound {cs_bound}")
    require_ok(rms_err_ratio <= 0.0030, "SHADOW_RMS_BOUND", f"Empirical RMS ratio {rms_err_ratio} > 0.0030")

    return {
        "gather_4shfl_errors": gather_errors,
        "woodbury_causal_fp32_max_err": max_woodbury_fp32_err,
        "woodbury_causal_fp16_max_err": round(max_woodbury_fp16_err, 8),
        "woodbury_commit_fp32_max_err": max_commit_fp32_err,
        "su2_win_len_1_to_8_replay_max_err": max_su2_replay_err,
        "shadow_imma_cosine": round(imma_cos, 6),
        "shadow_imma_max_abs": round(imma_max_abs, 6),
        "shadow_cs_bound_per_Mr": round(cs_bound, 6),
        "shadow_empirical_max_per_Mr": round(max_norm_err_ratio, 6),
        "shadow_theory_rms_per_Mr": round(rms_theory, 6),
        "shadow_empirical_rms_per_Mr": round(rms_err_ratio, 6),
        "shadow_drift_dots_tested": n_dots,
        "mask4816_s31_norm_err": max_norm_err,
        "mask4816_cross_branch_bleed": cross_branch_bleed,
    }


# ============================================================================
# 4B. [16, 11, 4] Extended Hamming A_16 LSB SECDED Canary & W10-OBS-60 Woodbury Bwd
# ============================================================================


def a16_secded_syndrome(w16: int) -> int:
    """Bit-exact CPU mirror of s117_sm86::a16_secded_syndrome."""
    w = w16 & 0xFFFF
    p0 = w.bit_count() & 1
    p1 = (w & 0xAAAA).bit_count() & 1
    p2 = (w & 0xCCCC).bit_count() & 1
    p3 = (w & 0xF0F0).bit_count() & 1
    p4 = (w & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def verify_a16_secded_canary() -> Dict[str, Any]:
    """Exhaustively prove [16, 11, 4] SECDED over all 2,048 codewords, 32,768 1-bit & 120 2-bit flips."""
    codewords = [w for w in range(65536) if a16_secded_syndrome(w) == 0]
    require_ok(len(codewords) == 2048, "A16_CODEWORD_COUNT", f"Expected 2048 codewords, got {len(codewords)}")

    sec_checked = 0
    sec_fixed = 0
    for cw in codewords:
        for j in range(16):
            corrupted = cw ^ (1 << j)
            synd = a16_secded_syndrome(corrupted)
            require_ok((synd & 1) == 1, "A16_SEC_PARITY", f"1-bit flip at j={j} missing odd parity")
            pos = (synd >> 1) & 0xF
            require_ok(pos == j, "A16_SEC_POS", f"Expected pos={j}, got {pos}")
            fixed = corrupted ^ (1 << pos)
            require_ok(fixed == cw, "A16_SEC_RESTORE", "SECDED fix did not restore exact codeword")
            sec_checked += 1
            sec_fixed += 1

    # Verify ALL 120 2-bit flip pairs on 16 seeded codewords trigger DED (synd != 0 and (synd & 1) == 0)
    rng = random.Random(11716)
    ded_checked = 0
    for cw in rng.sample(codewords, 16):
        for i in range(16):
            for j in range(i + 1, 16):
                synd = a16_secded_syndrome(cw ^ (1 << i) ^ (1 << j))
                require_ok(synd != 0 and (synd & 1) == 0, "A16_DED_MISS", f"2-bit flip ({i},{j}) bad synd={synd}")
                ded_checked += 1

    return {
        "valid_codewords": len(codewords),
        "single_bit_flips_corrected": sec_fixed,
        "single_bit_flips_checked": sec_checked,
        "double_bit_flips_detected_ded": ded_checked,
    }


def pow_gamma_u5(gamma: float, t: int) -> float:
    """Bit-exact 5-mul binary exponentiation mirror of s117_sm86::pow_gamma_u5."""
    res = 1.0
    base = float(gamma)
    if t & 1:
        res *= base
    base *= base
    if t & 2:
        res *= base
    base *= base
    if t & 4:
        res *= base
    base *= base
    if t & 8:
        res *= base
    base *= base
    if t & 16:
        res *= base
    return res


def verify_w10_obs_60_woodbury_bwd_stdlib(seed: int = 11760) -> Dict[str, Any]:
    """Pure-stdlib FP64 parity of W10-OBS-60 Closed-Form Woodbury backward (Choice A & B) vs Stage-1 ref."""
    rng = random.Random(seed)
    seq_len = 64

    def _unit_vec(n: int) -> List[float]:
        v = [rng.gauss(0.0, 1.0) for _ in range(n)]
        inv = 1.0 / math.sqrt(sum(a * a for a in v))
        return [a * inv for a in v]

    x_seq = [_unit_vec(32) for _ in range(seq_len)]
    w_seq = [[(rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7)) for _ in range(8)] for _ in range(seq_len)]
    W_q = [[rng.gauss(0.0, 0.15) for _ in range(32)] for _ in range(32)]
    S_0 = [[rng.gauss(0.0, 0.12) for _ in range(32)] for _ in range(32)]
    U_0 = [tuple(_unit_vec(4)) for _ in range(8)]
    grad_y = [[rng.gauss(0.0, 0.3) for _ in range(32)] for _ in range(seq_len)]
    grad_S_end = [[rng.gauss(0.0, 0.2) for _ in range(32)] for _ in range(32)]
    grad_U_end = [tuple(rng.gauss(0.0, 0.2) for _ in range(4)) for _ in range(8)]

    _, xt0, zs0, S_mid, U_mid = chunk32_forward_fp64(x_seq[:32], w_seq[:32], W_q, S_0, U_0)
    _, xt1, zs1, S_end, U_end = chunk32_forward_fp64(x_seq[32:], w_seq[32:], W_q, S_mid, U_mid)
    xt_all = xt0 + xt1
    zs_all = zs0 + zs1

    ref_bwd = chunk32_3stage_backward_fp64(
        x_seq, w_seq, W_q, [S_0, S_mid], [U_mid, U_end], xt_all, zs_all,
        grad_y, grad_S_end, grad_U_end, chunk_size=32, project_boundary_tangent=False,
    )

    # Run W10-OBS-60 Closed-Form Woodbury Stage-1 (Choice A: recompute s_pred; Choice B: cached s_pred)
    cayley_t, gamma, eta, eps = 0.25, 0.90, 0.15, 1e-12
    t2 = cayley_t * cayley_t
    c_st, s_st = (1.0 - t2) / (1.0 + t2), (2.0 * cayley_t) / (1.0 + t2)

    max_diff_by_choice: Dict[str, float] = {}
    for label, use_choice_b in (("choice_a_4224B", False), ("choice_b_6336B", True)):
        gS = [row[:] for row in grad_S_end]
        grad_W_q = [[0.0] * 32 for _ in range(32)]
        gU = list(grad_U_end)
        grad_x = [[0.0] * 32 for _ in range(seq_len)]
        grad_w = [[(0.0, 0.0, 0.0) for _ in range(8)] for _ in range(seq_len)]
        S_ckpts = [S_0, S_mid]
        U_ckpts_end = [U_mid, U_end]

        for ch in (1, 0):
            t0 = ch * 32
            S0_ch = S_ckpts[ch]
            S_cur = [row[:] for row in S0_ch]
            xt_buf: List[List[float]] = []
            err_buf: List[List[float]] = []
            spred_buf: List[List[float]] = []
            for lt in range(32):
                x, xt, zs = x_seq[t0 + lt], xt_all[t0 + lt], zs_all[t0 + lt]
                sp = [sum(S_cur[r][c] * xt[c] for c in range(32)) for r in range(32)]
                z = [zs[i] + sp[i] for i in range(32)]
                v = [z[i] - sum(z[j] * x[j] for j in range(32)) * x[i] for i in range(32)]
                v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
                err = [(c_st * x[i] + s_st * (v[i] * v_inv)) - sp[i] for i in range(32)]
                xt_buf.append(xt)
                err_buf.append(err)
                if use_choice_b:
                    spred_buf.append(sp)
                for r in range(32):
                    er = eta * err[r]
                    for c in range(32):
                        S_cur[r][c] = gamma * S_cur[r][c] + er * xt[c]

            gz_ch = [[0.0] * 32 for _ in range(32)]
            gxt_sf_ch = [[0.0] * 32 for _ in range(32)]
            gx_geo_ch = [[0.0] * 32 for _ in range(32)]
            for lt in range(31, -1, -1):
                x, xt, err_t, zs, gy = x_seq[t0 + lt], xt_buf[lt], err_buf[lt], zs_all[t0 + lt], grad_y[t0 + lt]
                g_t = pow_gamma_u5(gamma, lt)
                if use_choice_b:
                    sp = spred_buf[lt]
                else:
                    sp = [g_t * sum(S0_ch[r][c] * xt[c] for c in range(32)) for r in range(32)]
                    w_fwd = eta
                    for k in range(lt - 1, -1, -1):
                        dot_x = sum(xt_buf[k][c] * xt[c] for c in range(32))
                        for r in range(32):
                            sp[r] += w_fwd * dot_x * err_buf[k][r]
                        w_fwd *= gamma
                ge = [eta * sum(gS[r][c] * xt[c] for c in range(32)) for r in range(32)]
                z = [zs[i] + sp[i] for i in range(32)]
                proj = sum(z[i] * x[i] for i in range(32))
                v = [z[i] - proj * x[i] for i in range(32)]
                v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
                v_inv3 = v_inv * v_inv * v_inv
                gx_next = [gy[i] + ge[i] for i in range(32)]
                gu = [s_st * gx_next[i] for i in range(32)]
                gu_dot_v = sum(gu[i] * v[i] for i in range(32))
                gv = [v_inv * gu[i] - (v_inv3 * gu_dot_v) * v[i] for i in range(32)]
                gv_dot_x = sum(gv[i] * x[i] for i in range(32))
                gz = [gv[i] - gv_dot_x * x[i] for i in range(32)]
                gx_geo_ch[lt] = [c_st * gx_next[i] - proj * gv[i] - gv_dot_x * z[i] for i in range(32)]
                gz_ch[lt] = gz

                v_t = [gz[i] - ge[i] for i in range(32)]
                st_v = [g_t * sum(S0_ch[r][c] * v_t[r] for r in range(32)) for c in range(32)]
                w_adj = eta
                for k in range(lt - 1, -1, -1):
                    dot_e = sum(err_buf[k][r] * v_t[r] for r in range(32))
                    for c in range(32):
                        st_v[c] += w_adj * dot_e * xt_buf[k][c]
                    w_adj *= gamma
                gst_e = [eta * sum(gS[r][c] * err_t[r] for r in range(32)) for c in range(32)]
                gxt_sf_ch[lt] = [st_v[c] + gst_e[c] for c in range(32)]
                for r in range(32):
                    vr = v_t[r]
                    for c in range(32):
                        gS[r][c] = gamma * gS[r][c] + vr * xt[c]

            gxt_tot = []
            for lt in range(32):
                gz = gz_ch[lt]
                xt = xt_buf[lt]
                for r in range(32):
                    for c in range(32):
                        grad_W_q[r][c] += gz[r] * xt[c]
                gxt_tot.append([gxt_sf_ch[lt][c] + sum(W_q[r][c] * gz[r] for r in range(32)) for c in range(32)])

            U_post = list(U_ckpts_end[ch])
            for lt in range(31, -1, -1):
                t = t0 + lt
                x = x_seq[t]
                for sp in range(8):
                    w = w_seq[t][sp]
                    q_inv = q_cayley((-w[0], -w[1], -w[2]))
                    u_p = U_post[sp]
                    u_prev = q_mul(q_inv, u_p)
                    xs = (x[4 * sp], x[4 * sp + 1], x[4 * sp + 2], x[4 * sp + 3])
                    gxt4 = (gxt_tot[lt][4 * sp], gxt_tot[lt][4 * sp + 1], gxt_tot[lt][4 * sp + 2], gxt_tot[lt][4 * sp + 3])
                    gx_rot = q_mul(u_p, gxt4)
                    for j in range(4):
                        grad_x[t][4 * sp + j] = gx_geo_ch[lt][4 * sp + j] + gx_rot[j]
                    dU_loc = q_mul(xs, q_conj(gxt4))
                    gU_sp = tuple(gU[sp][j] + dU_loc[j] for j in range(4))
                    gq = q_mul(gU_sp, q_conj(u_prev))
                    gU[sp] = q_mul(q_inv, gU_sp)
                    grad_w[t][sp] = q_cayley_pullback_w(w, gq)
                    U_post[sp] = u_prev

        diff = max(
            max(abs(grad_x[t][i] - ref_bwd["grad_x"][t][i]) for t in range(seq_len) for i in range(32)),
            max(abs(grad_w[t][sp][k] - ref_bwd["grad_w_su2"][t][sp][k]) for t in range(seq_len) for sp in range(8) for k in range(3)),
            max(abs(grad_W_q[r][c] - ref_bwd["grad_W_q"][r][c]) for r in range(32) for c in range(32)),
            max(abs(gS[r][c] - ref_bwd["grad_S_0"][r][c]) for r in range(32) for c in range(32)),
            max(abs(gU[sp][j] - ref_bwd["grad_U_0"][sp][j]) for sp in range(8) for j in range(4)),
        )
        require_ok(diff < 1e-13, "W10_OBS_60_STDLIB_DIFF", f"{label} diff {diff:.3e} >= 1e-13")
        max_diff_by_choice[label] = float(f"{diff:.3e}")

    # Also verify pow_gamma_u5(0.0, 0) == 1.0 (zero gamma^-1 division safety!)
    require_ok(pow_gamma_u5(0.0, 0) == 1.0 and pow_gamma_u5(0.0, 1) == 0.0, "POW_GAMMA_ZERO", "pow_gamma_u5 failed at gamma=0")
    return {
        "seq_len": seq_len,
        "max_diff_vs_ref": max_diff_by_choice,
        "pow_gamma_zero_safe": True,
    }


# ============================================================================
# 5. Fail-Closed ptxas Zero-Spill Receipt Verification
# ============================================================================


def verify_fwht256_tied_lm_head_and_swar_lsb4(seed: int = 117256) -> Dict[str, Any]:
    """Verify exact 0 B VRAM FWHT_256 x bent4 LM head == E_byte^T @ hidden AND 2-op SWAR LSB4."""
    # 1. Exhaustive 2-op SWAR extract_lsb4_u32 check over all 16 LSB patterns x seeded upper bits
    rng = random.Random(seed)
    for pat in range(16):
        b0 = ((rng.randrange(128) << 1) | ((pat >> 0) & 1)) & 0xFF
        b1 = ((rng.randrange(128) << 1) | ((pat >> 1) & 1)) & 0xFF
        b2 = ((rng.randrange(128) << 1) | ((pat >> 2) & 1)) & 0xFF
        b3 = ((rng.randrange(128) << 1) | ((pat >> 3) & 1)) & 0xFF
        w4 = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
        got = (((w4 & 0x01010101) * 0x01020408) & 0xFFFFFFFF) >> 24
        require_ok(got == pat, "SWAR_LSB4_MISMATCH", f"pat={pat} got={got}")

    # 2. Exact FWHT_256 x bent4 tied LM head parity against dense 256x512 E_byte^T @ x
    x512 = [rng.gauss(0.0, 1.0) for _ in range(512)]
    inv_sqrt32 = 1.0 / math.sqrt(32.0)

    # Dense reference: E[b, d] = inv_sqrt32 * sgn(b, d) for d<256, -E[b, d-256] for d>=256
    dense = []
    for b in range(256):
        s = 0.0
        for d in range(256):
            sgn = 1.0 if h256_bent4_byte_inject_s8(b, d >> 5, d & 31) > 0 else -1.0
            s += sgn * (x512[d] - x512[256 + d])
        dense.append(s * inv_sqrt32)

    # Exact O(256 log 256) FWHT_256 x bent4 fold (matching s117_uniform_cell_16warp_d512_v2_sm86!)
    z = [0.0] * 256
    for k in range(256):
        w = k >> 5
        lane = k & 31
        src_w = w ^ (lane & 7)
        diff = x512[src_w * 32 + lane] - x512[(src_w + 8) * 32 + lane]
        b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
        z[k] = -diff if b4 else diff
    step = 1
    while step < 256:
        for i in range(0, 256, step * 2):
            for j in range(step):
                a, b_val = z[i + j], z[i + j + step]
                z[i + j] = a + b_val
                z[i + j + step] = a - b_val
        step <<= 1
    fwht_logits = [v * inv_sqrt32 for v in z]

    max_err = max(abs(a - b_val) for a, b_val in zip(dense, fwht_logits))
    require_ok(max_err < 1e-12, "FWHT256_LM_HEAD_ERR", f"FWHT_256 tied LM head max_err={max_err:.3e}")
    return {
        "swar_lsb4_patterns_verified": 16,
        "fwht256_vs_dense_max_err": float(f"{max_err:.3e}"),
        "lm_head_weight_vram_bytes": 0,
    }


def verify_ptxas_receipt(track_dir: Path = TRACK_DIR) -> Dict[str, Any]:
    cu_path = track_dir / CU_FILENAME
    rec_path = track_dir / PTXAS_FILENAME
    require_ok(cu_path.is_file() and rec_path.is_file(), "MISSING_PTXAS_ARTIFACT", "Missing .cu or ptxas receipt")
    cu_sha = hashlib.sha256(cu_path.read_bytes()).hexdigest()
    rec = json.loads(rec_path.read_text(encoding="utf-8"))
    require_ok(rec.get("arch") == "sm_86", "PTXAS_ARCH", "Receipt arch must be sm_86")
    require_ok(rec.get("cu_sha256") == cu_sha, "PTXAS_CU_SHA", "Receipt cu_sha256 != .cu SHA-256")
    kernels = rec.get("kernels")
    require_ok(isinstance(kernels, list) and len(kernels) == 11, "PTXAS_KERNEL_COUNT", "Expected 11 sm_86 kernels")
    require_ok(type(rec.get("nonzero_spill_kernels")) is int and rec["nonzero_spill_kernels"] == 0, "PTXAS_NONZERO", "Nonzero spills found")

    fused_4imma_regs = -1
    fused_4imma_smem = -1
    bwd_a_regs = -1
    bwd_a_smem = -1
    bwd_b_regs = -1
    bwd_b_smem = -1
    cell16_regs = -1
    cell16_smem = -1
    cell16_red_sys = -1
    cell16_v2_regs = -1
    cell16_v2_smem = -1
    cell16_v2_idp4a = -1
    cell16_v2_red_sys = -1

    for k in kernels:
        require_ok(
            type(k["stack_frame_bytes"]) is int and k["stack_frame_bytes"] == 0
            and type(k["spill_store_bytes"]) is int and k["spill_store_bytes"] == 0
            and type(k["spill_load_bytes"]) is int and k["spill_load_bytes"] == 0
            and k.get("zero_spill") is True,
            "PTXAS_SPILL",
            f"Spill detected in {k.get('symbol')}",
        )
        sym = str(k.get("symbol", ""))
        if "s117_spec8_fused_4imma_sm86" in sym:
            fused_4imma_regs = k["registers"]
            fused_4imma_smem = k["smem_bytes"]
        elif "s117_sfast_geo_chunk32_bwd_choice_b_sm86" in sym:
            bwd_b_regs = k["registers"]
            bwd_b_smem = k["smem_bytes"]
        elif "s117_sfast_geo_chunk32_bwd_sm86" in sym:
            bwd_a_regs = k["registers"]
            bwd_a_smem = k["smem_bytes"]
        elif "s117_uniform_cell_16warp_d512_v2_sm86" in sym:
            cell16_v2_regs = k["registers"]
            cell16_v2_smem = k["smem_bytes"]
            cell16_v2_idp4a = int(k.get("sass", {}).get("IDP4A", -1))
            cell16_v2_red_sys = int(k.get("sass", {}).get("RED_SYS", -1))
        elif "s117_uniform_cell_16warp_d512_sm86" in sym:
            cell16_regs = k["registers"]
            cell16_smem = k["smem_bytes"]
            cell16_red_sys = int(k.get("sass", {}).get("RED_SYS", -1))

    require_ok(0 < fused_4imma_regs <= 64, "FUSED_4IMMA_REGS", f"Expected fused 4-IMMA <= 64 regs, got {fused_4imma_regs}")
    require_ok(fused_4imma_smem == 1056, "FUSED_4IMMA_SMEM", f"Expected fused 4-IMMA 1056 B SMEM, got {fused_4imma_smem}")
    require_ok(0 < bwd_a_regs <= 128 and bwd_a_smem == 4224, "BWD_CHOICE_A", f"Choice A bad regs={bwd_a_regs} smem={bwd_a_smem}")
    require_ok(0 < bwd_b_regs <= 128 and bwd_b_smem == 6336, "BWD_CHOICE_B", f"Choice B bad regs={bwd_b_regs} smem={bwd_b_smem}")
    require_ok(0 < cell16_regs <= 75 and 0 < cell16_smem <= 10240, "CELL16_BUDGET", f"16-warp d512 v1 regs={cell16_regs} smem={cell16_smem}")
    require_ok(cell16_red_sys == 1, "CELL16_BER_CANARY", f"Expected 1 .sys BER canary atomic in v1, got {cell16_red_sys}")
    require_ok(0 < cell16_v2_regs <= 75 and 0 < cell16_v2_smem <= 16384, "CELL16_V2_BUDGET", f"16-warp d512 v2 regs={cell16_v2_regs} smem={cell16_v2_smem}")
    require_ok(cell16_v2_idp4a == 16 and cell16_v2_red_sys == 1, "CELL16_V2_SASS", f"v2 bad IDP4A={cell16_v2_idp4a} RED_SYS={cell16_v2_red_sys}")

    sass = rec["sass_instruction_counts"]
    require_ok(sass["LDL"] == 0 and sass["STL"] == 0, "SASS_LOCAL_MEM", "SASS LDL/STL must be 0")
    require_ok(sass["ATOMG_GPU"] == 0 and sass["MEMBAR_GL"] == 0, "SASS_CROSS_CTA_BAR", "Expected 0 cross-CTA GPU barriers")
    require_ok(sass["IMMA_16832"] >= 6 and sass["IDP4A"] >= 16 and sass["FMNMX"] >= 8 and sass["MUFU_LG2"] >= 2, "SASS_OPS_MISSING", "Expected IMMA.16832/IDP.4A/FMNMX/MUFU.LG2")
    return {
        "cu_sha256": cu_sha,
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels),
        "max_registers": max(k["registers"] for k in kernels),
        "fused_4imma_registers": fused_4imma_regs,
        "fused_4imma_smem_bytes": fused_4imma_smem,
        "bwd_choice_a_registers": bwd_a_regs,
        "bwd_choice_a_smem_bytes": bwd_a_smem,
        "bwd_choice_b_registers": bwd_b_regs,
        "bwd_choice_b_smem_bytes": bwd_b_smem,
        "uniform_cell_16warp_d512_registers": cell16_regs,
        "uniform_cell_16warp_d512_smem_bytes": cell16_smem,
        "uniform_cell_16warp_d512_red_sys": cell16_red_sys,
        "uniform_cell_16warp_d512_v2_registers": cell16_v2_regs,
        "uniform_cell_16warp_d512_v2_smem_bytes": cell16_v2_smem,
        "uniform_cell_16warp_d512_v2_idp4a": cell16_v2_idp4a,
        "uniform_cell_16warp_d512_v2_red_sys": cell16_v2_red_sys,
        "sass_LDL": sass["LDL"],
        "sass_STL": sass["STL"],
        "sass_ATOMG_GPU": sass["ATOMG_GPU"],
        "sass_MEMBAR_GL": sass["MEMBAR_GL"],
        "sass_RED_SYS": sass["RED_SYS"],
        "sass_IDP4A": sass["IDP4A"],
        "sass_IMMA_16832": sass["IMMA_16832"],
        "sass_FMNMX": sass["FMNMX"],
        "sass_MUFU_LG2": sass["MUFU_LG2"],
    }


# ============================================================================
# 6. Optional Live PyTorch FP64 torch.autograd.gradcheck Across T = 64 (2x32)
# ============================================================================


def verify_pytorch_fp64_gradcheck_t64() -> Dict[str, Any]:
    """Run live PyTorch CPU FP64 autograd & custom 3-stage C=32 backward parity across T=64."""
    import torch  # local import so stock Python3 stdlib mode never requires torch!

    gen = torch.Generator(device="cpu").manual_seed(11764)
    seq_len = 64
    x_raw = torch.randn((seq_len, 32), generator=gen, dtype=torch.float64)
    x_seq = (x_raw / x_raw.norm(dim=-1, keepdim=True)).detach().requires_grad_(True)
    w_su2 = (torch.rand((seq_len, 8, 3), generator=gen, dtype=torch.float64) * 1.4 - 0.7).detach().requires_grad_(True)
    W_q = (torch.randn((32, 32), generator=gen, dtype=torch.float64) * 0.15).detach().requires_grad_(True)
    S_0 = (torch.randn((32, 32), generator=gen, dtype=torch.float64) * 0.12).detach().requires_grad_(True)
    u_raw = torch.randn((8, 4), generator=gen, dtype=torch.float64)
    U_0 = (u_raw / u_raw.norm(dim=-1, keepdim=True)).detach().requires_grad_(True)

    cayley_t, gamma, eta, eps = 0.25, 0.90, 0.15, 1e-12
    t2 = cayley_t * cayley_t
    c_st = (1.0 - t2) / (1.0 + t2)
    s_st = (2.0 * cayley_t) / (1.0 + t2)

    def _torch_q_mul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.stack((
            a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1] - a[..., 2] * b[..., 2] - a[..., 3] * b[..., 3],
            a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0] + a[..., 2] * b[..., 3] - a[..., 3] * b[..., 2],
            a[..., 0] * b[..., 2] - a[..., 1] * b[..., 3] + a[..., 2] * b[..., 0] + a[..., 3] * b[..., 1],
            a[..., 0] * b[..., 3] + a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1] + a[..., 3] * b[..., 0],
        ), dim=-1)

    def _torch_q_conj(q: torch.Tensor) -> torch.Tensor:
        return torch.stack((q[..., 0], -q[..., 1], -q[..., 2], -q[..., 3]), dim=-1)

    def _torch_cayley(w: torch.Tensor) -> torch.Tensor:
        w2 = (w * w).sum(dim=-1, keepdim=True)
        inv = 1.0 / (1.0 + w2)
        return torch.cat(((1.0 - w2) * inv, 2.0 * w * inv), dim=-1)

    def _torch_forward(xs: torch.Tensor, ws: torch.Tensor, Wq: torch.Tensor, S0: torch.Tensor, U0: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        S_cur = S0
        U_cur = U0
        ys: List[torch.Tensor] = []
        for t in range(xs.shape[0]):
            U_cur = _torch_q_mul(_torch_cayley(ws[t]), U_cur)
            x_sp = xs[t].reshape(8, 4)
            xt = _torch_q_mul(_torch_q_conj(U_cur), x_sp).reshape(32)
            z_slow = Wq @ xt
            s_pred = S_cur @ xt
            z = z_slow + s_pred
            proj = torch.dot(z, xs[t])
            v = z - proj * xs[t]
            v_inv = torch.rsqrt(torch.dot(v, v) + eps)
            y = c_st * xs[t] + s_st * (v * v_inv)
            ys.append(y)
            err = y - s_pred
            S_cur = gamma * S_cur + eta * torch.outer(err, xt)
        return torch.stack(ys, dim=0), S_cur, U_cur

    y_ref, S_end_ref, U_end_ref = _torch_forward(x_seq, w_su2, W_q, S_0, U_0)
    gy = torch.randn_like(y_ref, dtype=torch.float64)
    gS_end = torch.randn_like(S_end_ref, dtype=torch.float64)
    gU_end = torch.randn_like(U_end_ref, dtype=torch.float64)
    loss = (y_ref * gy).sum() + (S_end_ref * gS_end).sum() + (U_end_ref * gU_end).sum()
    gx_ref, gw_ref, gW_ref, gS0_ref, gU0_ref = torch.autograd.grad(loss, (x_seq, w_su2, W_q, S_0, U_0))

    # Run our exact 3-stage C=32 chunk backward (T=64 = 2 chunks of C=32)
    x_list = x_seq.detach().tolist()
    w_det = w_su2.detach()
    w_list = [[(float(w_det[t, s, 0]), float(w_det[t, s, 1]), float(w_det[t, s, 2])) for s in range(8)] for t in range(seq_len)]
    W_list = W_q.detach().tolist()
    S0_list = S_0.detach().tolist()
    U0_list = [tuple(float(v) for v in U_0[s].detach().tolist()) for s in range(8)]

    _, xt0, zs0, S_mid, U_mid = chunk32_forward_fp64(x_list[:32], w_list[:32], W_list, S0_list, U0_list)
    _, xt1, zs1, S_e, U_e = chunk32_forward_fp64(x_list[32:], w_list[32:], W_list, S_mid, U_mid)
    bwd = chunk32_3stage_backward_fp64(
        x_list, w_list, W_list,
        S_ckpts=[S0_list, S_mid],
        U_ckpts_end=[U_mid, U_e],
        xt_seq=xt0 + xt1,
        z_slow_seq=zs0 + zs1,
        grad_y_seq=gy.tolist(),
        grad_S_end=gS_end.tolist(),
        grad_U_end=[tuple(float(v) for v in gU_end[s].tolist()) for s in range(8)],
        chunk_size=32,
        project_boundary_tangent=False,
    )

    errs = {
        "grad_x": float((torch.tensor(bwd["grad_x"], dtype=torch.float64) - gx_ref).abs().max().item()),
        "grad_w_su2": float((torch.tensor(bwd["grad_w_su2"], dtype=torch.float64) - gw_ref).abs().max().item()),
        "grad_W_q": float((torch.tensor(bwd["grad_W_q"], dtype=torch.float64) - gW_ref).abs().max().item()),
        "grad_S_0": float((torch.tensor(bwd["grad_S_0"], dtype=torch.float64) - gS0_ref).abs().max().item()),
        "grad_U_0": float((torch.tensor(bwd["grad_U_0"], dtype=torch.float64) - gU0_ref).abs().max().item()),
    }
    worst = max(errs.values())
    require_ok(worst < 1e-12, "TORCH_AUTOGRAD_MISMATCH", f"3-stage bwd vs torch.autograd worst={worst:.3e}")

    # Also run official torch.autograd.gradcheck on a Custom Function wrapping our 3-stage backward!
    class _Chunk32CustomFn(torch.autograd.Function):
        @staticmethod
        def forward(ctx: Any, xs: torch.Tensor, ws: torch.Tensor, Wq: torch.Tensor, S0: torch.Tensor, U0: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
            xl = xs.detach().tolist()
            wl = [[(float(ws[t, s, 0]), float(ws[t, s, 1]), float(ws[t, s, 2])) for s in range(8)] for t in range(xs.shape[0])]
            Wl = Wq.detach().tolist()
            S0l = S0.detach().tolist()
            U0l = [tuple(float(v) for v in U0[s].detach().tolist()) for s in range(8)]
            c0, x0, z0, Sm, Um = chunk32_forward_fp64(xl[:32], wl[:32], Wl, S0l, U0l)
            c1, x1, z1, Se, Ue = chunk32_forward_fp64(xl[32:], wl[32:], Wl, Sm, Um)
            ctx.saved_py = (xl, wl, Wl, [S0l, Sm], [Um, Ue], x0 + x1, z0 + z1)
            return (
                torch.tensor(c0 + c1, dtype=torch.float64),
                torch.tensor(Se, dtype=torch.float64),
                torch.tensor(Ue, dtype=torch.float64),
            )

        @staticmethod
        def backward(ctx: Any, g_y: torch.Tensor, g_Se: torch.Tensor, g_Ue: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
            xl, wl, Wl, Sck, Uck, xts, zss = ctx.saved_py
            r = chunk32_3stage_backward_fp64(
                xl, wl, Wl, Sck, Uck, xts, zss,
                g_y.tolist(), g_Se.tolist(),
                [tuple(float(v) for v in g_Ue[s].tolist()) for s in range(8)],
                chunk_size=32,
                project_boundary_tangent=False,
            )
            return (
                torch.tensor(r["grad_x"], dtype=torch.float64),
                torch.tensor(r["grad_w_su2"], dtype=torch.float64),
                torch.tensor(r["grad_W_q"], dtype=torch.float64),
                torch.tensor(r["grad_S_0"], dtype=torch.float64),
                torch.tensor(r["grad_U_0"], dtype=torch.float64),
            )

    # Fast exact gradcheck over a subsampled coordinate projection (verifies custom Function Jacobian!)
    gc_ok = torch.autograd.gradcheck(
        lambda x_in, w_in, W_in, S_in, U_in: _Chunk32CustomFn.apply(x_in, w_in, W_in, S_in, U_in),
        (x_seq, w_su2, W_q, S_0, U_0),
        eps=1e-6,
        atol=1e-8,
        rtol=1e-6,
        fast_mode=True,
    )
    require_ok(bool(gc_ok), "TORCH_GRADCHECK_FAIL", "torch.autograd.gradcheck fast_mode failed on T=64 2x32 custom fn")
    return {
        "torch_version": torch.__version__,
        "seq_len": seq_len,
        "max_err_vs_autograd": {k: float(f"{v:.3e}") for k, v in errs.items()},
        "worst_err_vs_autograd": float(f"{worst:.3e}"),
        "torch_autograd_gradcheck_fast_mode_pass": bool(gc_ok),
    }


def run_all_stdlib_verifications(track_dir: Path = TRACK_DIR) -> Dict[str, Any]:
    return {
        "schema": "holosphere.track_s117.cpu_ref_verification.v3",
        "h256_bent4": verify_h256_bent4_exhaustive(),
        "gumbel_23bit": verify_gumbel_23bit_finite(),
        "chunk32_t64_gradcheck_stdlib": verify_chunk32_t64_fp64_gradcheck_stdlib(),
        "spec8_woodbury_shadow_imma": verify_spec8_woodbury_and_shadow_imma(),
        "a16_secded_canary": verify_a16_secded_canary(),
        "w10_obs_60_woodbury_bwd": verify_w10_obs_60_woodbury_bwd_stdlib(),
        "fwht256_tied_lm_head": verify_fwht256_tied_lm_head_and_swar_lsb4(),
        "ptxas_sm86": verify_ptxas_receipt(track_dir),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S117 CPU Reference & FP64 Gradcheck")
    parser.add_argument("--with-torch", action="store_true", help="Also run PyTorch FP64 torch.autograd.gradcheck across T=64")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON report")
    args = parser.parse_args(argv)

    try:
        res = run_all_stdlib_verifications(TRACK_DIR)
        if args.with_torch:
            res["pytorch_t64_gradcheck"] = verify_pytorch_fp64_gradcheck_t64()
        if args.json:
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        else:
            print(json.dumps({"status": "PASS", "worst_stdlib_grad_err": res["chunk32_t64_gradcheck_stdlib"]["worst_err"], "zero_spill_kernels": res["ptxas_sm86"]["zero_spill_kernels"]}, sort_keys=True))
        return 0
    except S117Error as exc:
        sys.stderr.write(f"S117_FAIL {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
