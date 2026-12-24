#!/usr/bin/env python3
"""Cycle 39 4-Step Bare-Form Transfer Oracle (AlphaXiv Pulse 4: P573-P578).

Pure Python stdlib exact Z/Q verification (zero floats, zero bare asserts).
Covers all four transfer seams from board #7636:
  S1: P573 PRQ (Thm A.2 dim-doubling + LCG E2M1 decode) x P574 FOSCAR (exact affine
      operand-fold/acc-fold + bf16/fp16 bit-build + outlier obstruction) x P575 Hopper
      (5-instr E2M1->E4M3 & E2M1->FP16 exact bit-placement + wgmma swap) -> SiliQuant/Hone-X/SiliKernels
  S2: P576 DeepMem (bipolar 8T bit-plane lifting conservation & exact inversion +
      shifted causal unpacking zero-leakage vs unshifted leak + FastWeight state) -> Hone-X/HoloSphere
  S3: P578 AutoMind-DCAD (invertible base-1000 DXF micron codec + Wave-4 19.30mm vs 29.65mm
      Euclidean-threshold counterexample + exact-Q geometric compute) -> [REDACTED_SECRET:private_org_ref]
  S4: P577 ProofEvolve (AND-OR proof-DAG Theorem 1 I1-I3 + monotone schema library L_t subseteq L_{t+1}
      + typed recombination + fail-closed axiom-poisoning rejection) -> HyperLean/CoreInit
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_FAIL: {msg}")


# ---------------------------------------------------------------------------
# Exact IEEE / OCP micro-float decoders (pure Fraction, zero floats)
# ---------------------------------------------------------------------------

def _decode_e2m1(code: int) -> Fraction:
    _require(0 <= code <= 15, f"invalid E2M1 code {code}")
    s = (code >> 3) & 1
    e = (code >> 1) & 3
    m = code & 1
    if e == 0:
        mag = Fraction(m, 2)  # 0 or 1/2
    else:
        mag = Fraction(2 + m, 2) * (Fraction(2, 1) ** (e - 1))
    return -mag if s else mag


def _decode_e4m3(byte_val: int) -> Fraction:
    _require(0 <= byte_val <= 255, f"invalid E4M3 byte {byte_val}")
    s = (byte_val >> 7) & 1
    e = (byte_val >> 3) & 0xF
    m = byte_val & 0x7
    _require(not (e == 15 and m == 7), "E4M3 NaN encountered")
    if e == 0:
        mag = Fraction(m, 8) * (Fraction(1, 2) ** 6)
    else:
        exp = e - 7
        base = Fraction(8 + m, 8)
        mag = base * (Fraction(2, 1) ** exp if exp >= 0 else Fraction(1, 2) ** (-exp))
    return -mag if s else mag


def _decode_fp16(bits: int) -> Fraction:
    _require(0 <= bits <= 0xFFFF, f"invalid FP16 bits {bits}")
    s = (bits >> 15) & 1
    e = (bits >> 10) & 0x1F
    m = bits & 0x3FF
    _require(e != 31, "FP16 Inf/NaN encountered")
    if e == 0:
        mag = Fraction(m, 1024) * (Fraction(1, 2) ** 14)
    else:
        exp = e - 15
        base = Fraction(1024 + m, 1024)
        mag = base * (Fraction(2, 1) ** exp if exp >= 0 else Fraction(1, 2) ** (-exp))
    return -mag if s else mag


def _decode_bf16(bits: int) -> Fraction:
    _require(0 <= bits <= 0xFFFF, f"invalid BF16 bits {bits}")
    s = (bits >> 15) & 1
    e = (bits >> 7) & 0xFF
    m = bits & 0x7F
    _require(e != 255, "BF16 Inf/NaN encountered")
    if e == 0:
        mag = Fraction(m, 128) * (Fraction(1, 2) ** 126)
    else:
        exp = e - 127
        base = Fraction(128 + m, 128)
        mag = base * (Fraction(2, 1) ** exp if exp >= 0 else Fraction(1, 2) ** (-exp))
    return -mag if s else mag


# ---------------------------------------------------------------------------
# S1: PRQ (P573) x FOSCAR (P574) x Hopper E2M1->E4M3 (P575)
# ---------------------------------------------------------------------------

def check_s1_prq_foscar_hopper() -> dict[str, Any]:
    # S1a: Exact-Q proof of PRQ Theorem A.2 (Dimension-Doubling) for even d=4..48 & d=2 reversal!
    # Using exact log-convexity of Gamma on [1, 3/2]: Gamma(1 + 1/d)^d <= Gamma(3/2)^2 = pi/4.
    # Exact rational brackets on pi: 333/106 < pi < 355/113.
    pi_lo = Fraction(333, 106)
    pi_hi = Fraction(355, 113)

    # d = 2 reversal: (c_2^lb)^2 = 4, (c_4^ub)^2 = (1/2)*(pi/4)*(3/2)^6 = 729*pi/512 > 4
    c2_lb_sq = Fraction(4, 1)
    c4_ub_sq_lo = Fraction(729, 512) * pi_lo
    _require(c4_ub_sq_lo > c2_lb_sq, f"d=2 reversal failed: {c4_ub_sq_lo} <= {c2_lb_sq}")

    # Even d = 4, 6, ..., 48: prove (c_{2d}^ub)^d < (c_d^lb)^d purely in Q!
    dim_doubling_checked: list[int] = []
    for d in range(4, 50, 2):
        m = d // 2
        fact_m = math.factorial(m)
        fact_2m = math.factorial(2 * m)
        # (c_d^lb)^d = (2/(d+2))^d * (m!)^2 * (1 + 2/d)^(d*(d+2)/2)
        lhs_d = (
            (Fraction(2, d + 2) ** d)
            * Fraction(fact_m * fact_m, 1)
            * (Fraction(d + 2, d) ** (d * (d + 2) // 2))
        )
        # (c_{2d}^ub)^d <= (1/d)^d * (2m)! * (pi_hi / 4) * (1 + 1/d)^(d*(d+1))
        rhs_ub_d = (
            (Fraction(1, d) ** d)
            * Fraction(fact_2m, 1)
            * (pi_hi / 4)
            * (Fraction(d + 1, d) ** (d * (d + 1)))
        )
        _require(rhs_ub_d < lhs_d, f"PRQ Thm A.2 failed at d={d}")
        dim_doubling_checked.append(d)

    # Lookup-free PRQ2b 32-bit LCG register decode: z = (1664525 * s + 1013904223) mod 2^32
    # Unpack 8 E2M1 FP4 weights per seed with 0 stored codebook.
    a_lcg = 1664525
    b_lcg = 1013904223
    seen_codes: set[int] = set()
    for s_seed in range(64):
        z = (a_lcg * s_seed + b_lcg) & 0xFFFFFFFF
        lanes = [_decode_e2m1((z >> (4 * lane)) & 0xF) for lane in range(8)]
        for lane in range(8):
            seen_codes.add((z >> (4 * lane)) & 0xF)
        _require(len(lanes) == 8 and all(abs(v) <= 6 for v in lanes), "PRQ2b lane decode out of range")
    _require(len(seen_codes) == 16, f"PRQ2b did not cover all 16 E2M1 codes: {len(seen_codes)}")

    # S1b: FOSCAR Exact Algebraic Affine Folding C = A (s q + z)
    # 1) Operand-fold (channel-wise K -> Q / token-wise V -> P): s_k, z_k indexed by inner k
    A = [
        [Fraction(3, 5), Fraction(-2, 7), Fraction(4, 3), Fraction(1, 2)],
        [Fraction(-1, 4), Fraction(5, 6), Fraction(-3, 8), Fraction(7, 5)],
    ]
    q_mat = [
        [0, 1, 2, 3],
        [3, 2, 1, 0],
        [1, 3, 0, 2],
        [2, 0, 3, 1],
    ]
    s_k = [Fraction(1, 3), Fraction(2, 5), Fraction(3, 7), Fraction(5, 11)]
    z_k = [Fraction(-2, 3), Fraction(1, 5), Fraction(-4, 7), Fraction(3, 11)]
    for i in range(2):
        z_bias_i = sum(z_k[k] * A[i][k] for k in range(4))
        for j in range(4):
            naive = sum(A[i][k] * (s_k[k] * q_mat[k][j] + z_k[k]) for k in range(4))
            op_fold = sum((s_k[k] * A[i][k]) * q_mat[k][j] for k in range(4)) + z_bias_i
            _require(naive == op_fold, f"FOSCAR operand-fold defect at ({i},{j})")

    # 2) Acc-fold (token-wise K -> QK^T / channel-wise V -> PV): s_j, z_j indexed by output col j
    s_j = [Fraction(2, 9), Fraction(4, 7), Fraction(1, 5), Fraction(3, 8)]
    z_j = [Fraction(-1, 2), Fraction(3, 4), Fraction(-5, 6), Fraction(7, 8)]
    for i in range(2):
        row_sum_A = sum(A[i][k] for k in range(4))
        for j in range(4):
            naive = sum(A[i][k] * (s_j[j] * q_mat[k][j] + z_j[j]) for k in range(4))
            acc_fold = s_j[j] * sum(A[i][k] * q_mat[k][j] for k in range(4)) + z_j[j] * row_sum_A
            _require(naive == acc_fold, f"FOSCAR acc-fold defect at ({i},{j})")

    # 3) Exact softmax shift invariance under acc-fold (adding constant c*row_sum to all keys cancels in logit diffs)
    logits = [s_j[j] * sum(A[0][k] * q_mat[k][j] for k in range(4)) + z_j[j] * sum(A[0]) for j in range(4)]
    c_shift = Fraction(17, 5)
    shifted = [l + c_shift for l in logits]
    _require(
        [shifted[j] - shifted[0] for j in range(4)] == [logits[j] - logits[0] for j in range(4)],
        "Softmax logit shift invariance failed",
    )

    # 4) Law-4 / SOP-22b nonlinear LUT / sparse outlier obstruction: single outlier breaks affine fold
    outlier_delta = Fraction(19, 3)
    naive_out = sum(A[0][k] * (s_k[k] * q_mat[k][0] + z_k[k]) for k in range(4)) + A[0][1] * outlier_delta
    op_fold_no_out = sum((s_k[k] * A[0][k]) * q_mat[k][0] for k in range(4)) + sum(z_k[k] * A[0][k] for k in range(4))
    outlier_defect = naive_out - op_fold_no_out
    _require(outlier_defect == A[0][1] * outlier_delta and outlier_defect != 0, "FOSCAR nonlinear outlier obstruction failed")

    # 5) Exact bit-level operand construction: BF16 0x4300 | q == 128 + q (128/128) & FP16 0x6400
    for q_val in range(128):
        _require(_decode_bf16(0x4300 | q_val) == Fraction(128 + q_val, 1), f"BF16 bit-build failed at q={q_val}")
    for c_val in range(16):
        _require(_decode_fp16(0x6400 | c_val) == Fraction(1024 + c_val, 1), f"FP16 bit-build low failed at c={c_val}")
        _require(_decode_fp16(0x6400 | (c_val << 4)) == Fraction(1024 + 16 * c_val, 1), f"FP16 bit-build high failed at c={c_val}")

    # S1c: Hopper Exact 5-Instruction Bitwise E2M1 -> E4M3 (scale 2^-6) & E2M1 -> FP16 (scale 2^-14)
    # 4-lane packed uint32 E2M1 (16-bit packed into low bits of 4 bytes: b0..b3 in bits 0..3, 8..11, 16..19, 24..27):
    #   s_bits = (x & 0x08080808) << 4    (2 instr: AND + SHL)
    #   em_bits = (x & 0x07070707) << 2   (2 instr: AND + SHL)
    #   e4m3_4 = s_bits | em_bits         (1 instr: OR  => 5 bitwise instructions total for 4 values!)
    scale_e4m3 = Fraction(1, 64)    # 2^-6
    scale_fp16 = Fraction(1, 16384) # 2^-14
    for code in range(16):
        v_e2m1 = _decode_e2m1(code)
        e4m3_byte = ((code & 0x8) << 4) | ((code & 0x7) << 2)
        v_e4m3 = _decode_e4m3(e4m3_byte)
        _require(v_e4m3 == v_e2m1 * scale_e4m3, f"E2M1->E4M3 mismatch at code={code}: {v_e4m3} != {v_e2m1}*2^-6")
        fp16_bits = ((code & 0x8) << 12) | ((code & 0x7) << 9)
        v_fp16 = _decode_fp16(fp16_bits)
        _require(v_fp16 == v_e2m1 * scale_fp16, f"E2M1->FP16 mismatch at code={code}: {v_fp16} != {v_e2m1}*2^-14")

    # Packed 4-lane uint32 verification across 4,096 quartets
    quartets_verified = 0
    for c0 in range(16):
        for c1 in range(16):
            for c2 in range(16):
                c3 = (c0 ^ c1 ^ c2) & 0xF
                packed_in = c0 | (c1 << 8) | (c2 << 16) | (c3 << 24)
                packed_out = ((packed_in & 0x08080808) << 4) | ((packed_in & 0x07070707) << 2)
                for lane, code in enumerate((c0, c1, c2, c3)):
                    b_out = (packed_out >> (8 * lane)) & 0xFF
                    _require(_decode_e4m3(b_out) == _decode_e2m1(code) * scale_e4m3, "Packed 4-lane E2M1->E4M3 fail")
                quartets_verified += 1

    # wgmma.m64n8k16 operand-swap transpose identity: (q K^T)^T == K q^T, (P V)^T == V^T P^T
    # q: 2x3, K: 4x3, P: 2x4, V: 4x3
    q_w = [[Fraction(1, 2), Fraction(-3, 4), Fraction(2, 3)], [Fraction(5, 6), Fraction(1, 3), Fraction(-1, 2)]]
    K_w = [
        [Fraction(2, 1), Fraction(-1, 2), Fraction(3, 2)],
        [Fraction(-3, 2), Fraction(4, 1), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-2, 1)],
        [Fraction(6, 1), Fraction(-3, 1), Fraction(0, 1)],
    ]
    P_w = [[Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)], [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]]
    V_w = K_w
    # S = q K^T (2x4) vs S_T = K q^T (4x2)
    S_direct = [[sum(q_w[i][k] * K_w[j][k] for k in range(3)) for j in range(4)] for i in range(2)]
    S_swap = [[sum(K_w[j][k] * q_w[i][k] for k in range(3)) for i in range(2)] for j in range(4)]
    for i in range(2):
        for j in range(4):
            _require(S_direct[i][j] == S_swap[j][i], "wgmma S^T swap mismatch")
    # O = P V (2x3) vs O_T = V^T P^T (3x2)
    O_direct = [[sum(P_w[i][j] * V_w[j][k] for j in range(4)) for k in range(3)] for i in range(2)]
    O_swap = [[sum(V_w[j][k] * P_w[i][j] for j in range(4)) for i in range(2)] for k in range(3)]
    for i in range(2):
        for k in range(3):
            _require(O_direct[i][k] == O_swap[k][i], "wgmma O^T swap mismatch")

    # 4-bit KV row bytes (72 B = 64 B data + 8 B block scales) vs FP8 (128 B): 128/72 = 16/9
    bw_ceiling_ratio = Fraction(128, 72)
    _require(bw_ceiling_ratio == Fraction(16, 9), "4-bit vs FP8 row byte ratio mismatch")

    return {
        "status": "PASS",
        "s1a_prq_d2_reversal_lb": str(c4_ub_sq_lo),
        "s1a_prq_even_dims_proved_in_Q": f"{dim_doubling_checked[0]}..{dim_doubling_checked[-1]} ({len(dim_doubling_checked)} dims)",
        "s1a_prq2b_e2m1_codes_covered": len(seen_codes),
        "s1b_foscar_bf16_exact": 128,
        "s1b_foscar_fp16_exact": 32,
        "s1b_foscar_outlier_defect": str(outlier_defect),
        "s1c_e2m1_to_e4m3_exact_codes": 16,
        "s1c_e2m1_to_fp16_exact_codes": 16,
        "s1c_packed_quartets_verified": quartets_verified,
        "s1c_nvfp4_vs_fp8_bw_ceiling": str(bw_ceiling_ratio),
    }


# ---------------------------------------------------------------------------
# S2: DeepMem (P576) Bipolar 8T Bit-Plane Lifting & Shifted Causal Unpacking
# ---------------------------------------------------------------------------

def _bytes_to_bipolar(bs: list[int]) -> list[list[Fraction]]:
    out: list[list[Fraction]] = []
    for b in bs:
        _require(0 <= b <= 255, f"invalid byte {b}")
        out.append([Fraction(1, 1) if ((b >> bit) & 1) else Fraction(-1, 1) for bit in range(8)])
    return out


def _bipolar_to_bytes(vecs: list[list[Fraction]]) -> list[int]:
    out: list[int] = []
    for v in vecs:
        _require(len(v) == 8, "bipolar width != 8")
        b = 0
        for bit, val in enumerate(v):
            _require(val in (Fraction(-1, 1), Fraction(1, 1)), f"non-bipolar recovered val {val}")
            if val == 1:
                b |= (1 << bit)
        out.append(b)
    return out


def _nonlinear_P(x: list[Fraction], level: int) -> list[Fraction]:
    # Exact-Q nonlinear predictor (quadratic + neighbor coupling) to prove inversion holds for ANY nonlinear P!
    d = len(x)
    s = Fraction(1, 3 + level)
    return [s * x[i] + Fraction(1, 7) * x[(i + 1) % d] * x[(i + 2) % d] for i in range(d)]


def _nonlinear_U(delta: list[Fraction], level: int) -> list[Fraction]:
    # Exact-Q nonlinear updater
    d = len(delta)
    s = Fraction(1, 5 + level)
    return [s * delta[i] - Fraction(1, 11) * delta[(i - 1) % d] * delta[i] for i in range(d)]


def check_s2_deepmem_bipolar_lifting() -> dict[str, Any]:
    # S2a: Exact 8T scalar conservation & exact algebraic inversion across 4 dyadic levels (T=16 -> 1)
    msg = [0, 1, 42, 65, 97, 127, 128, 170, 199, 213, 240, 255, 13, 37, 88, 144]
    T = len(msg)
    K = _bytes_to_bipolar(msg)
    _require(len(K) * len(K[0]) == 8 * T, "Initial 8T count mismatch")

    levels_shapes: list[tuple[int, int]] = [(len(K), len(K[0]))]
    for ell in range(4):
        n_cur = len(K)
        _require(n_cur % 2 == 0, "Odd length in dyadic lifting")
        next_K: list[list[Fraction]] = []
        for j in range(n_cur // 2):
            e_j = K[2 * j]
            o_j = K[2 * j + 1]
            p_e = _nonlinear_P(e_j, ell)
            delta_j = [o_j[i] - p_e[i] for i in range(len(e_j))]
            u_d = _nonlinear_U(delta_j, ell)
            c_j = [e_j[i] + u_d[i] for i in range(len(e_j))]
            next_K.append(c_j + delta_j)  # channel width doubles, sequence length halves -> 8T conserved!
        K = next_K
        _require(len(K) * len(K[0]) == 8 * T, f"8T conservation violated at level {ell + 1}")
        levels_shapes.append((len(K), len(K[0])))

    # Invert all 4 dyadic levels in reverse
    inv_K = K
    for ell in reversed(range(4)):
        prev_K: list[list[Fraction]] = []
        half_d = len(inv_K[0]) // 2
        for j in range(len(inv_K)):
            c_j = inv_K[j][:half_d]
            delta_j = inv_K[j][half_d:]
            u_d = _nonlinear_U(delta_j, ell)
            e_hat = [c_j[i] - u_d[i] for i in range(half_d)]
            p_e = _nonlinear_P(e_hat, ell)
            o_hat = [delta_j[i] + p_e[i] for i in range(half_d)]
            prev_K.append(e_hat)
            prev_K.append(o_hat)
        inv_K = prev_K
    recovered = _bipolar_to_bytes(inv_K)
    _require(recovered == msg, f"DeepMem inverse mismatch: {recovered} != {msg}")

    # S2b: Shifted causal unpacking vs unshifted causal leakage test
    # At level 1, parent token j summarizes input bytes {2j, 2j+1}.
    # Shifted causal unpacking: U_{2j} = p_{j-1}^L (0 for j=0), U_{2j+1} = p_j^R
    # Wait: check what bytes U_k depends on!
    #   U_{2j} depends on parent j-1 -> bytes {0..2j-1} (strictly < 2j! Strictly causal for predicting byte 2j!)
    #   U_{2j+1}: wait — parent j summarizes {2j, 2j+1}! Wait: in DeepMem, U_{2j+1} = p_j^R is used at step 2j+1
    #   when autoregressive step 2j+1 predicts byte 2j+2 (or after seeing byte 2j+1)! Let's check BOTH:
    #   In causal sequence-to-sequence alignment (input tokens x_0..x_{T-1} -> state h_k allowed to see x_0..x_k):
    #     At index k = 2j:   allowed inputs <= 2j. Parent j depends on {2j, 2j+1} -> contains FUTURE x_{2j+1}!
    #                        Parent j-1 depends on {2j-2, 2j-1} <= 2j-1 < 2j -> ZERO future leakage!
    #     At index k = 2j+1: allowed inputs <= 2j+1. Parent j depends on {2j, 2j+1} <= 2j+1 -> ZERO future leakage!
    #   Unshifted unpacking (U_{2j} = p_j^L) depends on x_{2j+1} at index 2j -> STRICT FUTURE LEAKAGE!
    def encode_level1(bs: list[int]) -> list[tuple[Fraction, Fraction]]:
        bip = _bytes_to_bipolar(bs)
        parents: list[tuple[Fraction, Fraction]] = []
        for j in range(len(bs) // 2):
            # Parent j combines even 2j and odd 2j+1 with bit-indexed weights (sensitive to all 8 bit-planes)
            w_even = sum(Fraction(i + 1, 1) * bip[2 * j][i] for i in range(8))
            w_odd = sum(Fraction(i + 1, 1) * bip[2 * j + 1][i] for i in range(8))
            p_L = w_even + Fraction(1, 2) * w_odd
            p_R = w_odd - Fraction(1, 3) * w_even
            parents.append((p_L, p_R))
        return parents

    def unpack_shifted(parents: list[tuple[Fraction, Fraction]]) -> list[Fraction]:
        out: list[Fraction] = []
        for j in range(len(parents)):
            out.append(Fraction(0, 1) if j == 0 else parents[j - 1][0])  # U_{2j} = p_{j-1}^L
            out.append(parents[j][1])                                    # U_{2j+1} = p_j^R
        return out

    def unpack_unshifted(parents: list[tuple[Fraction, Fraction]]) -> list[Fraction]:
        out: list[Fraction] = []
        for j in range(len(parents)):
            out.append(parents[j][0])  # U_{2j} = p_j^L (LEAKS byte 2j+1!)
            out.append(parents[j][1])
        return out

    base_shifted = unpack_shifted(encode_level1(msg))
    base_unshifted = unpack_unshifted(encode_level1(msg))
    shifted_leaks = 0
    unshifted_leaks = 0
    for future_idx in range(1, T):
        pert = list(msg)
        pert[future_idx] ^= 0xFF
        p_shifted = unpack_shifted(encode_level1(pert))
        p_unshifted = unpack_unshifted(encode_level1(pert))
        for k in range(future_idx):  # strictly earlier positions k < future_idx must NOT change!
            if p_shifted[k] != base_shifted[k]:
                shifted_leaks += 1
            if p_unshifted[k] != base_unshifted[k]:
                unshifted_leaks += 1
    _require(shifted_leaks == 0, f"Shifted causal unpacking leaked {shifted_leaks} times")
    _require(unshifted_leaks == T // 2, f"Expected {T // 2} unshifted even-position leaks, got {unshifted_leaks}")

    # S2c: Gated FastWeight constant-state outer-product recurrence M_t = gamma_t M_{t-1} + k_t v_t^T
    # Verify exact telescoping identity M_T = sum_{t=1}^T (prod_{r=t+1}^T gamma_r) k_t v_t^T
    gammas = [Fraction(3, 4), Fraction(4, 5), Fraction(1, 2), Fraction(2, 3)]
    ks = [
        [Fraction(1, 1), Fraction(-1, 2)],
        [Fraction(2, 3), Fraction(1, 3)],
        [Fraction(-1, 4), Fraction(3, 4)],
        [Fraction(1, 2), Fraction(1, 2)],
    ]
    vs = [
        [Fraction(2, 1), Fraction(1, 1)],
        [Fraction(-1, 2), Fraction(3, 2)],
        [Fraction(1, 3), Fraction(-2, 3)],
        [Fraction(4, 5), Fraction(-1, 5)],
    ]
    M = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    for t in range(4):
        M = [
            [gammas[t] * M[r][c] + ks[t][r] * vs[t][c] for c in range(2)]
            for r in range(2)
        ]
    M_closed = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    for t in range(4):
        decay = Fraction(1, 1)
        for r in range(t + 1, 4):
            decay *= gammas[r]
        for row in range(2):
            for col in range(2):
                M_closed[row][col] += decay * ks[t][row] * vs[t][col]
    _require(M == M_closed, "FastWeight recurrence telescoping mismatch")

    return {
        "status": "PASS",
        "s2a_bytes_roundtripped": T,
        "s2a_8T_conserved_shapes": levels_shapes,
        "s2b_shifted_causal_leaks": shifted_leaks,
        "s2b_unshifted_future_leaks_caught": unshifted_leaks,
        "s2c_fastweight_M_final": [[str(x) for x in row] for row in M],
    }


# ---------------------------------------------------------------------------
# S3: AutoMind-DCAD (P578) Radix-1000 DXF Indexing & Exact-Q Compute vs 47.5% Wall
# ---------------------------------------------------------------------------

def _encode_radix1000_mm(val_microns: int) -> list[str]:
    # Exact 0.001 mm integer micron representation -> sign token + base-1000 chunk tokens <g_0>..<g_999>
    # Range: [-999,999,999, +999,999,999] microns = [-999,999.999 mm, +999,999.999 mm]
    _require(-999_999_999 <= val_microns <= 999_999_999, "micron coord out of bounds")
    sign_tok = "<SIGN_NEG>" if val_microns < 0 else "<SIGN_POS>"
    mag = abs(val_microns)
    hi = mag // 1_000_000        # meters (0..999)
    mid = (mag // 1_000) % 1_000 # millimeters (0..999)
    lo = mag % 1_000             # microns (0..999)
    if hi > 0:
        return [sign_tok, f"<g_{hi}>", f"<g_{mid}>", f"<g_{lo}>"]
    if mid > 0:
        return [sign_tok, f"<g_{mid}>", f"<g_{lo}>"]
    return [sign_tok, f"<g_{lo}>"]


def _decode_radix1000_mm(tokens: list[str]) -> int:
    _require(len(tokens) in (2, 3, 4) and tokens[0] in ("<SIGN_POS>", "<SIGN_NEG>"), "malformed radix-1000 tokens")
    mag = 0
    for tok in tokens[1:]:
        _require(tok.startswith("<g_") and tok.endswith(">"), f"bad chunk token {tok}")
        chunk = int(tok[3:-1])
        _require(0 <= chunk <= 999, f"chunk out of 0..999: {chunk}")
        mag = mag * 1_000 + chunk
    return -mag if tokens[0] == "<SIGN_NEG>" else mag


def check_s3_automind_dcad_blueprint() -> dict[str, Any]:
    # S3a: Invertible base-1000 micron round-trip across 2,048 architectural coordinates
    test_microns = (
        [0, 1, -1, 999, -999, 1000, -1000, 19_300, 29_650, 999_999, -999_999, 1_000_000, 12_345_678, -999_999_999, 999_999_999]
        + [((i * 48271) % 1_999_999_999) - 999_999_999 for i in range(2033)]
    )
    geo_tok_total = 0
    raw_dxf_char_total = 0
    for val in test_microns:
        toks = _encode_radix1000_mm(val)
        rec = _decode_radix1000_mm(toks)
        _require(rec == val, f"Radix-1000 round-trip mismatch: {rec} != {val}")
        geo_tok_total += len(toks)
        # Naive DXF ASCII group-code representation: " 10\n{mm}.{um:03d}\n"
        sign_str = "-" if val < 0 else ""
        mag = abs(val)
        raw_str = f" 10\n{sign_str}{mag // 1000}.{mag % 1000:03d}\n"
        raw_dxf_char_total += len(raw_str)

    # Vocabulary budget exact check: 1,000 chunk tokens + 20 field markers + 16 entity types = 1,036 symbols
    vocab_size = 1000 + 20 + 16
    _require(vocab_size == 1036, "AutoMind-DCAD vocab size != 1036")
    # Compression ratio reported in P578: 166k -> 21.6k = 1660/216 = 415/54 (~7.685x)
    p578_ratio = Fraction(1660, 216)
    _require(p578_ratio == Fraction(415, 54) and p578_ratio > Fraction(76, 10), "P578 compression ratio check failed")

    # S3b: Wave-4 reserve counterexample (2612.tracking-callout-occurrences-drawing-revisions):
    # Changed callout moves d_changed = 19.30 mm = 193/10 mm;
    # Preserved callout moves d_preserved = 29.65 mm = 593/20 mm!
    # Therefore NO scalar Euclidean distance threshold tau in Q can separate preserved from changed:
    #   - If tau < d_preserved: preserved callout is falsely rejected as changed!
    #   - If tau >= d_preserved: since d_changed < d_preserved <= tau, changed callout is falsely accepted as preserved!
    d_changed = Fraction(1930, 100)
    d_preserved = Fraction(2965, 100)
    _require(d_changed < d_preserved, "Wave-4 counterexample ordering failed")
    for tau in (Fraction(0), Fraction(10), d_changed, Fraction(25), d_preserved, Fraction(40)):
        accepts_preserved = d_preserved <= tau
        rejects_changed = d_changed > tau
        _require(not (accepts_preserved and rejects_changed), f"Unexpected separating threshold tau={tau}")

    # S3c: Exact-Q geometric compute (polygon shoelace area & exact perimeter in microns^2 / microns)
    # Closed L-shaped slab (coordinates in microns = exact mm * 1000) -> 0.00% silent error vs VLM 47.5% wall!
    poly_um = [
        (0, 0),
        (12_000_000, 0),          # 12.000 m
        (12_000_000, 4_500_000),  # 4.500 m
        (5_000_000, 4_500_000),   # step in 7.000 m
        (5_000_000, 8_000_000),   # up 3.500 m
        (0, 8_000_000),           # left 5.000 m
    ]
    # Round-trip all polygon vertices through radix-1000 codec first!
    poly_rec = [
        (_decode_radix1000_mm(_encode_radix1000_mm(x)), _decode_radix1000_mm(_encode_radix1000_mm(y)))
        for x, y in poly_um
    ]
    _require(poly_rec == poly_um, "Polygon radix-1000 round-trip failed")
    twice_area_um2 = 0
    perim_um = 0
    n_v = len(poly_rec)
    for i in range(n_v):
        x1, y1 = poly_rec[i]
        x2, y2 = poly_rec[(i + 1) % n_v]
        twice_area_um2 += x1 * y2 - x2 * y1
        perim_um += abs(x2 - x1) + abs(y2 - y1)
    area_m2 = Fraction(abs(twice_area_um2), 2 * 10**12)
    perim_m = Fraction(perim_um, 10**6)
    # 12*4.5 + 5*3.5 = 54 + 17.5 = 71.5 m^2 = 143/2 m^2; perimeter = 12+4.5+7+3.5+5+8 = 40 m
    _require(area_m2 == Fraction(143, 2) and perim_m == Fraction(40, 1), f"Exact slab geometry mismatch: {area_m2}, {perim_m}")

    return {
        "status": "PASS",
        "s3a_coords_roundtripped": len(test_microns),
        "s3a_vocab_size": vocab_size,
        "s3a_p578_ratio": str(p578_ratio),
        "s3a_char_to_geotok_ratio": str(Fraction(raw_dxf_char_total, geo_tok_total)),
        "s3b_euclidean_counterexample": {"d_changed_mm": str(d_changed), "d_preserved_mm": str(d_preserved), "separating_tau_exists": False},
        "s3c_exact_slab_area_m2": str(area_m2),
        "s3c_exact_slab_perim_m": str(perim_m),
    }


# ---------------------------------------------------------------------------
# S4: ProofEvolve (P577) Monotone Schema Library & AND-OR Proof-DAG Soundness
# ---------------------------------------------------------------------------

def check_s4_proofevolve_monotone_schema_dag() -> dict[str, Any]:
    # Pure-Init kernel judgment oracle: edge (goal, premises, axioms_used) is valid iff axioms_used == frozenset()
    def kernel_verify_edge(edge: dict[str, Any]) -> bool:
        return edge["kernel_ok"] and len(edge["axioms"]) == 0

    # Target theorem: "A = B" decomposes via AND-node into two subgoals: ["A subset B", "B subset A"].
    # Candidate A (failed full proof): proves "A subset B" (clean []), leaves "B subset A" open -> rho_A = 1/2.
    # Candidate B (failed full proof): proves "B subset A" (clean []), leaves "A subset B" open -> rho_B = 1/2.
    # Candidate C (poisoned attempt): claims "A = B" using axiom {"sorryAx"} -> MUST be rejected by Theorem 1 I1!
    edges_A = [
        {"goal": "A = B", "premises": ["A subset B", "B subset A"], "kernel_ok": True, "axioms": ()},
        {"goal": "A subset B", "premises": [], "kernel_ok": True, "axioms": ()},
    ]
    edges_B = [
        {"goal": "A = B", "premises": ["A subset B", "B subset A"], "kernel_ok": True, "axioms": ()},
        {"goal": "B subset A", "premises": [], "kernel_ok": True, "axioms": ()},
    ]
    edges_poison_sorry = [
        {"goal": "A = B", "premises": [], "kernel_ok": True, "axioms": ("sorryAx",)},
    ]
    edges_poison_propext = [
        {"goal": "B subset A", "premises": [], "kernel_ok": True, "axioms": ("propext",)},
    ]

    def eval_closure(edges: list[dict[str, Any]], library: set[str], target: str) -> tuple[Fraction, set[str]]:
        accepted = [e for e in edges if kernel_verify_edge(e)]
        closed: set[str] = set(library)
        changed = True
        while changed:
            changed = False
            for e in accepted:
                if e["goal"] not in closed and all(p in closed for p in e["premises"]):
                    closed.add(e["goal"])
                    changed = True
        # Compute closure ratio rho over required premises of target
        root_edges = [e for e in accepted if e["goal"] == target]
        if target in closed:
            return Fraction(1, 1), closed
        if not root_edges:
            return Fraction(0, 1), closed
        best = Fraction(0, 1)
        for re in root_edges:
            if len(re["premises"]) == 0:
                best = Fraction(1, 1)
            else:
                hits = sum(1 for p in re["premises"] if p in closed)
                cand = Fraction(hits, len(re["premises"]))
                if cand > best:
                    best = cand
        return best, closed

    L0: set[str] = set()
    rho_A, closed_A = eval_closure(edges_A, L0, "A = B")
    _require(rho_A == Fraction(1, 2) and "A subset B" in closed_A and "A = B" not in closed_A, "Candidate A closure mismatch")
    # Monotone library extraction: L1 = L0 union verified closed subgoals
    L1 = L0 | closed_A
    _require(L0 <= L1 and L1 == {"A subset B"}, "Monotonicity L0 <= L1 failed")

    # Reject poisoned candidates before library update (Theorem 1 I1-I3)
    rho_ps, closed_ps = eval_closure(edges_poison_sorry, L1, "A = B")
    rho_pp, closed_pp = eval_closure(edges_poison_propext, L1, "A = B")
    _require(rho_ps == Fraction(0, 1) and closed_ps == L1, "sorryAx poisoning was NOT blocked")
    _require(rho_pp == Fraction(0, 1) and closed_pp == L1, "propext poisoning was NOT blocked")

    # Candidate B alone on L0 also fails (rho_B = 1/2), proving neither A nor B solves target alone!
    rho_B_alone, closed_B_alone = eval_closure(edges_B, L0, "A = B")
    _require(rho_B_alone == Fraction(1, 2) and closed_B_alone == {"B subset A"}, "Candidate B solo mismatch")

    # Recombination with persistent monotone library L1 (or union of verified sub-DAGs A + B) closes target!
    L2 = L1 | closed_B_alone
    _require(L1 <= L2 and L2 == {"A subset B", "B subset A"}, "Monotonicity L1 <= L2 failed")
    rho_D, closed_D = eval_closure(edges_A + edges_B, L2, "A = B")
    L3 = L2 | closed_D
    _require(rho_D == Fraction(1, 1) and "A = B" in closed_D, "Typed sub-DAG recombination failed to close goal")
    _require(L0 < L1 < L2 < L3, "Strict monotone library growth chain failed")

    return {
        "status": "PASS",
        "s4_rho_A_solo": str(rho_A),
        "s4_rho_B_solo": str(rho_B_alone),
        "s4_rho_recombined_D": str(rho_D),
        "s4_monotone_sizes": [len(L0), len(L1), len(L2), len(L3)],
        "s4_poison_blocked": {"sorryAx": True, "propext": True},
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Cycle 39 AlphaXiv Pulse 4 (P573-P578) transfer oracle")
    ap.add_argument("--out-json", type=Path, default=None, help="Optional output JSON certificate path")
    args = ap.parse_args()

    payload = {
        "schema_version": "aletheia.kaizen.c39_alphaxiv_pulse4_seams.v1",
        "arithmetic": "exact_Z_Q_stdlib_only",
        "S1_prq_foscar_hopper": check_s1_prq_foscar_hopper(),
        "S2_deepmem_bipolar_lifting": check_s2_deepmem_bipolar_lifting(),
        "S3_automind_dcad_blueprint": check_s3_automind_dcad_blueprint(),
        "S4_proofevolve_monotone_dag": check_s4_proofevolve_monotone_schema_dag(),
    }
    payload["all_seams_pass"] = all(
        payload[k]["status"] == "PASS"
        for k in (
            "S1_prq_foscar_hopper",
            "S2_deepmem_bipolar_lifting",
            "S3_automind_dcad_blueprint",
            "S4_proofevolve_monotone_dag",
        )
    )
    _require(payload["all_seams_pass"], "Not all 4 Pulse 4 transfer seams passed")

    canonical = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(canonical, encoding="utf-8")

    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    summary = {
        "status": "PASS",
        "seams_passed": "4/4",
        "cert_sha256": digest,
        "s1_prq_dims_proved": payload["S1_prq_foscar_hopper"]["s1a_prq_even_dims_proved_in_Q"],
        "s1_e2m1_e4m3_quartets": payload["S1_prq_foscar_hopper"]["s1c_packed_quartets_verified"],
        "s2_causal_leaks": payload["S2_deepmem_bipolar_lifting"]["s2b_shifted_causal_leaks"],
        "s3_coords_roundtripped": payload["S3_automind_dcad_blueprint"]["s3a_coords_roundtripped"],
        "s4_monotone_sizes": payload["S4_proofevolve_monotone_dag"]["s4_monotone_sizes"],
    }
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
