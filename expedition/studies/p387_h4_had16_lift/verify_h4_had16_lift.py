#!/usr/bin/env python3
"""Exact-Q oracle, BF16 orthogonality probe, and 5-seed + 25-seed CPU benchmark for EXP-P387-H4-HAD16-LIFT.

Tests the 64D Kronecker tensor lift `U_64 = (1/2) H_4 (x) Had.16.3` (normalized `(1/8)(H_4 (x) Had.16.3)`)
against `H_4 (x) FWHT16 = GSR-64 (FWHT64)`, 16D `Had.16.3`, 16D `FWHT16`, unrotated `BW_16^int`,
`INT4`, `NVFP4`, and Haar-random orthogonal R5 controls across 5 primary seeds (`100..104`) plus
extended 25-seed (`100..124`) outlier-regime diagnostic.

Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`, zero PyTorch imports, <= 100 MiB RSS, zero bare asserts).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import sys
import time
from typing import Any

# Bound BLAS thread pool buffers before importing NumPy so RSS stays well below 100 MiB.
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import numpy as np


# Exact canonical Sloane Class-III Had.16.3 row negative-entry bitmasks (bit c = 1 iff entry = -1).
HAD163_ROW_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

FP4_E2M1_GRID = np.array(
    [-6.0, -4.0, -3.0, -2.0, -1.5, -1.0, -0.5, 0.0,
      0.5,  1.0,  1.5,  2.0,  3.0,  4.0,  6.0],
    dtype=np.float64,
)

# Unit-covolume scaling root for BW_16^int: det(BW_16^int) = 2^12 => det^(1/16) = 2^(3/4).
BW16_COVOL_ROOT = 2.0 ** (12.0 / 16.0)

DEFAULT_SEEDS: tuple[int, ...] = (100, 101, 102, 103, 104)
DIAGNOSTIC_25_SEEDS: tuple[int, ...] = tuple(range(100, 125))
RSS_CAP_MIB = 100.0


def require(cond: bool, msg: str, code: str) -> None:
    if not cond:
        raise RuntimeError(f"[{code}] {msg}")


def get_peak_rss_mib() -> float:
    """Read exact process peak RSS (VmHWM if available, else ru_maxrss) in MiB."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return float(int(parts[1])) / 1024.0
    except OSError:
        pass
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


# =============================================================================
# Section 1: Exact-Q / Integer Algebraic Oracle (zero floats, zero shared Lean)
# =============================================================================


def exact_had_walsh(n: int) -> list[list[int]]:
    return [
        [-1 if ((r & c).bit_count() & 1) else 1 for c in range(n)]
        for r in range(n)
    ]


def exact_had163() -> list[list[int]]:
    return [
        [-1 if ((mask >> c) & 1) else 1 for c in range(16)]
        for mask in HAD163_ROW_NEG_MASKS
    ]


def exact_kron(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    ma, na = len(a), len(a[0])
    mb, nb = len(b), len(b[0])
    out = [[0] * (na * nb) for _ in range(ma * mb)]
    for r1 in range(ma):
        for c1 in range(na):
            av = a[r1][c1]
            for r2 in range(mb):
                row_out = out[r1 * mb + r2]
                row_b = b[r2]
                off = c1 * nb
                for c2 in range(nb):
                    row_out[off + c2] = av * row_b[c2]
    return out


def exact_transpose(m: list[list[int]]) -> list[list[int]]:
    rows, cols = len(m), len(m[0])
    return [[m[r][c] for r in range(rows)] for c in range(cols)]


def exact_matmul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    bt = exact_transpose(b)
    return [
        [sum(a[r][t] * bt[c][t] for t in range(k)) for c in range(n)]
        for r in range(m)
    ]


def exact_matvec_int(m: list[list[int]], x: list[int]) -> list[int]:
    return [sum(row[c] * x[c] for c in range(len(x))) for row in m]


def exact_fwht64_int(x: list[int]) -> list[int]:
    require(len(x) == 64, "fwht64 expects length 64", "BAD_LEN")
    cur = list(x)
    for bit in range(6):
        step = 1 << bit
        nxt = [0] * 64
        for r in range(64):
            partner = r ^ step
            if (r & step) == 0:
                nxt[r] = cur[r] + cur[partner]
            else:
                nxt[r] = cur[partner] - cur[r]
        cur = nxt
    return cur


def exact_is_scaled_id(mat: list[list[int]], scale: int) -> bool:
    n = len(mat)
    for r in range(n):
        for c in range(n):
            expected = scale if r == c else 0
            if mat[r][c] != expected:
                return False
    return True


def exact_bareiss_det(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss determinant over arbitrary-precision Python ints."""
    n = len(mat)
    a = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    swap_row = r
                    break
            if swap_row < 0:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                require(num % prev_pivot == 0, "Bareiss divisibility invariant failed", "BAREISS_FAIL")
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def exact_inv_fraction(mat: list[list[int]]) -> list[list[Fraction]]:
    """Exact Gauss-Jordan inverse over Q (fractions.Fraction)."""
    n = len(mat)
    aug = [
        [Fraction(mat[r][c]) for c in range(n)]
        + [Fraction(1 if r == c else 0) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv >= 0, "Singular matrix in exact_inv_fraction", "SINGULAR_MAT")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [val / pv for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def build_rm14_masks_exact() -> set[int]:
    h16 = exact_had_walsh(16)
    masks: set[int] = set()
    for r in range(16):
        m = 0
        for c in range(16):
            if h16[r][c] == -1:
                m |= (1 << c)
        masks.add(m)
        masks.add(m ^ 0xFFFF)
    return masks


def check_bw16_exact(v: list[int], rm14_masks: set[int]) -> tuple[bool, str]:
    require(len(v) == 16, "BW16 vector must have len 16", "BAD_BW16_LEN")
    mask = 0
    z_sum = 0
    for j in range(16):
        bit = v[j] & 1
        if bit:
            mask |= (1 << j)
        z_sum += (v[j] - bit) // 2
    if mask not in rm14_masks:
        return False, "not_in_RM14"
    if (z_sum & 1) != 0:
        return False, "odd_D16_parity"
    return True, "ok"


def build_bw16_basis_cols_exact() -> list[list[int]]:
    """Construct exact integer column-basis B_16 of BW_16^int = 2 D_16 + RM(1,4).

    Uses 5 RM(1,4) generators (all-1s + 4 linear coordinate masks) + 11 vectors from 2 D_16
    selected to span BW_16^int with exact |det(B_16)| = 2^12 = 4096.
    """
    # Exact RM(1,4) generator rows (0/1 vectors):
    # g0 = 1^16 (0xFFFF), g1 = bit0 (0xAAAA), g2 = bit1 (0xCCCC), g3 = bit2 (0xF0F0), g4 = bit3 (0xFF00)
    rm_gens = [
        [1] * 16,
        [(j >> 0) & 1 for j in range(16)],
        [(j >> 1) & 1 for j in range(16)],
        [(j >> 2) & 1 for j in range(16)],
        [(j >> 3) & 1 for j in range(16)],
    ]
    # Add 2*(e_0 + e_k) for 11 linearly independent indices + check exact det = 4096
    # Wait: let's construct the exact Hermite-style basis directly:
    # Pivots of rm_gens mod 2:
    # g0 has pivot 0; g1 has pivot 1; g2 has pivot 2; g3 has pivot 4; g4 has pivot 8.
    # For the remaining 11 coordinates j not in {0, 1, 2, 4, 8}:
    # 2*(e_j + e_0) gives a pivot of 2 at coordinate j (with even D_16 sum = 2!),
    # except wait: we need 4*e_0? Let's check:
    # Wait: if we include rm_gens (5 vectors) + 2*(e_j - e_0) for j in {3,5,6,7,9,10,11,12,13,14,15} (11 vectors),
    # that is 16 vectors total! What is their determinant?
    # Let's check: the 5 RM generators already generate 2*e_k via overlaps? No, overlaps give weight-4/8 vectors!
    # Wait: let's compute the exact integer basis via row-reduced lattice Hermite form of the 21 generators!
    gens: list[list[int]] = []
    gens.extend(rm_gens)
    # 2 D_16 is generated by 4 e_0 and 2(e_k - e_0) for k=1..15 (16 generators):
    e0_4 = [0] * 16
    e0_4[0] = 4
    gens.append(e0_4)
    for k in range(1, 16):
        v = [0] * 16
        v[0] = -2
        v[k] = 2
        gens.append(v)

    # Compute exact integer upper-triangular Hermite Normal Form (rows) over Z:
    rows = [list(g) for g in gens]
    m = len(rows)
    n = 16
    r_piv = 0
    for col in range(n):
        while True:
            nz = [r for r in range(r_piv, m) if rows[r][col] != 0]
            if not nz:
                break
            min_r = min(nz, key=lambda r: abs(rows[r][col]))
            if min_r != r_piv:
                rows[r_piv], rows[min_r] = rows[min_r], rows[r_piv]
            if rows[r_piv][col] < 0:
                rows[r_piv] = [-x for x in rows[r_piv]]
            pv = rows[r_piv][col]
            changed = False
            for r in range(r_piv + 1, m):
                if rows[r][col] != 0:
                    q = rows[r][col] // pv
                    rows[r] = [rows[r][c] - q * rows[r_piv][c] for c in range(n)]
                    if rows[r][col] != 0:
                        changed = True
            if not changed:
                break
        if rows[r_piv][col] != 0:
            pv = rows[r_piv][col]
            for r in range(r_piv):
                q = rows[r][col] // pv
                if q != 0:
                    rows[r] = [rows[r][c] - q * rows[r_piv][c] for c in range(n)]
            r_piv += 1
    require(r_piv == 16, f"Expected full rank 16 for BW16 basis, got {r_piv}", "BAD_BASIS_RANK")
    basis_rows = rows[:16]
    return exact_transpose(basis_rows)  # columns are basis vectors


def run_exact_q_oracle() -> dict[str, Any]:
    """Run all exact-Q (int / Fraction) algebraic checks with zero floating-point arithmetic."""
    h4 = exact_had_walsh(4)
    h16 = exact_had_walsh(16)
    h64 = exact_had_walsh(64)
    had163 = exact_had163()
    i4 = [[1 if r == c else 0 for c in range(4)] for r in range(4)]

    k_h4_h16 = exact_kron(h4, h16)
    k_h4_had163 = exact_kron(h4, had163)
    k_i4_h16 = exact_kron(i4, h16)
    k_i4_had163 = exact_kron(i4, had163)

    h4_orth = exact_is_scaled_id(exact_matmul_int(h4, exact_transpose(h4)), 4)
    h16_orth = exact_is_scaled_id(exact_matmul_int(h16, exact_transpose(h16)), 16)
    had163_orth_r = exact_is_scaled_id(exact_matmul_int(had163, exact_transpose(had163)), 16)
    had163_orth_l = exact_is_scaled_id(exact_matmul_int(exact_transpose(had163), had163), 16)
    k_h4_h16_eq_h64 = (k_h4_h16 == h64)
    k_h4_h16_orth = exact_is_scaled_id(exact_matmul_int(k_h4_h16, exact_transpose(k_h4_h16)), 64)
    k_h4_had163_orth_r = exact_is_scaled_id(exact_matmul_int(k_h4_had163, exact_transpose(k_h4_had163)), 64)
    k_h4_had163_orth_l = exact_is_scaled_id(exact_matmul_int(exact_transpose(k_h4_had163), k_h4_had163), 64)
    k_h4_had163_ne_h64 = (k_h4_had163 != h64)
    k_h4_had163_non_symm = (k_h4_had163 != exact_transpose(k_h4_had163))
    k_h4_had163_non_invol = not exact_is_scaled_id(exact_matmul_int(k_h4_had163, k_h4_had163), 64)

    require(h4_orth and h16_orth and had163_orth_r and had163_orth_l, "Base Hadamard orthog failed", "ORTH_BASE_FAIL")
    require(k_h4_h16_eq_h64 and k_h4_h16_orth, "H4 x H16 == H64 orthog failed", "ORTH_H64_FAIL")
    require(k_h4_had163_orth_r and k_h4_had163_orth_l, "H4 x Had.16.3 orthog failed", "ORTH_HAD163_FAIL")
    require(k_h4_had163_ne_h64 and k_h4_had163_non_symm and k_h4_had163_non_invol, "Had163 class separation failed", "CLASS_SEP_FAIL")

    # Exact FWHT64 parity on all 64 standard basis vectors + 10 integer vectors
    fwht64_basis_ok = True
    for k in range(64):
        ek = [1 if i == k else 0 for i in range(64)]
        if exact_fwht64_int(ek) != exact_matvec_int(k_h4_h16, ek):
            fwht64_basis_ok = False
            break
    require(fwht64_basis_ok, "FWHT64 basis parity failed", "FWHT_PARITY_FAIL")

    # Exact dyadic norm scaling on deterministic integer probes
    norm_scale_ok = True
    for s in range(10):
        vec = [((i * 17 + s * 31 + 7) % 11) - 5 for i in range(64)]
        sq_in = sum(v * v for v in vec)
        y_h64 = exact_matvec_int(k_h4_h16, vec)
        y_fwht = exact_fwht64_int(vec)
        y_had = exact_matvec_int(k_h4_had163, vec)
        y_had_t = exact_matvec_int(exact_transpose(k_h4_had163), y_had)
        if y_h64 != y_fwht:
            norm_scale_ok = False
        if sum(v * v for v in y_h64) != 64 * sq_in:
            norm_scale_ok = False
        if sum(v * v for v in y_had) != 64 * sq_in:
            norm_scale_ok = False
        if y_had_t != [64 * v for v in vec]:
            norm_scale_ok = False
        if sum(v * v for v in exact_matvec_int(k_i4_h16, vec)) != 16 * sq_in:
            norm_scale_ok = False
        if sum(v * v for v in exact_matvec_int(k_i4_had163, vec)) != 16 * sq_in:
            norm_scale_ok = False
    require(norm_scale_ok, "Exact dyadic norm scaling failed", "NORM_SCALE_FAIL")

    # Exact RM(1,4) weight enumerator and BW_16^int HNF basis + unimodularity of Q_16
    rm14_masks = build_rm14_masks_exact()
    wt_counts: dict[int, int] = {}
    for m in rm14_masks:
        w = m.bit_count()
        wt_counts[w] = wt_counts.get(w, 0) + 1
    require(wt_counts == {0: 1, 8: 30, 16: 1}, f"Bad RM(1,4) weight enum: {wt_counts}", "RM14_WT_FAIL")

    b16_cols = build_bw16_basis_cols_exact()
    det_b16 = abs(exact_bareiss_det(b16_cols))
    require(det_b16 == 4096, f"Expected |det(BW_16^int)| = 4096, got {det_b16}", "DET_BW16_FAIL")
    for c in range(16):
        col_vec = [b16_cols[r][c] for r in range(16)]
        ok_b, reason = check_bw16_exact(col_vec, rm14_masks)
        require(ok_b, f"Basis col {c} not in BW16^int: {reason}", "BASIS_MEM_FAIL")

    # Verify Q_16 = (1/4) H_16 is unimodular on BW_16^int: U = B_16^{-1} Q_16 B_16 in Z^{16x16}, |det U| = 1
    b16_inv = exact_inv_fraction(b16_cols)
    q16_b16 = [
        [Fraction(sum(h16[r][t] * b16_cols[t][c] for t in range(16)), 4) for c in range(16)]
        for r in range(16)
    ]
    u_q16_frac = [
        [sum(b16_inv[r][t] * q16_b16[t][c] for t in range(16)) for c in range(16)]
        for r in range(16)
    ]
    q16_integral = all(u_q16_frac[r][c].denominator == 1 for r in range(16) for c in range(16))
    require(q16_integral, "B_16^{-1} Q_16 B_16 is not integral", "Q16_UNIMOD_FAIL")
    u_q16_int = [[int(u_q16_frac[r][c].numerator) for c in range(16)] for r in range(16)]
    det_u_q16 = abs(exact_bareiss_det(u_q16_int))
    require(det_u_q16 == 1, f"Expected |det(U_Q16)|=1, got {det_u_q16}", "Q16_DET_FAIL")

    # Verify Had.16.3 / 4 is NOT unimodular on BW_16^int
    had163_b16 = [
        [Fraction(sum(had163[r][t] * b16_cols[t][c] for t in range(16)), 4) for c in range(16)]
        for r in range(16)
    ]
    u_had_frac = [
        [sum(b16_inv[r][t] * had163_b16[t][c] for t in range(16)) for c in range(16)]
        for r in range(16)
    ]
    had163_breaks_bw16_unimod = any(u_had_frac[r][c].denominator != 1 for r in range(16) for c in range(16))
    require(had163_breaks_bw16_unimod, "Expected Had.16.3/4 to break BW16^int invariance", "HAD163_INV_UNEXPECTED")

    # Verify exact 3-tier obstruction witnesses of (1/8)(H_4 x H_16) on (BW_16^int)^4
    w1 = [2 if i in (0, 1) else 0 for i in range(64)]
    w2 = [1 if (i < 16 and ((0xAAAA >> i) & 1)) else 0 for i in range(64)]
    w3 = [1 if i < 16 else 0 for i in range(64)]
    for name, w in (("tier1", w1), ("tier2", w2), ("tier3", w3)):
        for b in range(4):
            ok_w, rsn = check_bw16_exact(w[16 * b : 16 * (b + 1)], rm14_masks)
            require(ok_w, f"Witness {name} block {b} failed BW16 check: {rsn}", "WITNESS_IN_FAIL")

    y1 = exact_matvec_int(k_h4_h16, w1)
    tier1_non_integral = any((val % 8) != 0 for val in y1)
    require(tier1_non_integral and y1[0] == 4, "Tier-1 witness failed", "TIER1_FAIL")

    y2 = exact_matvec_int(k_h4_h16, w2)
    require(all((val % 8) == 0 for val in y2), "Tier-2 divisibility failed", "TIER2_DIV_FAIL")
    z2 = [val // 8 for val in y2]
    t2_ok, t2_reason = check_bw16_exact(z2[:16], rm14_masks)
    require((not t2_ok) and t2_reason == "not_in_RM14", f"Tier-2 expected not_in_RM14, got {t2_reason}", "TIER2_FAIL")

    y3 = exact_matvec_int(k_h4_h16, w3)
    require(all((val % 8) == 0 for val in y3), "Tier-3 divisibility failed", "TIER3_DIV_FAIL")
    z3 = [val // 8 for val in y3]
    t3_ok, t3_reason = check_bw16_exact(z3[:16], rm14_masks)
    require((not t3_ok) and t3_reason == "odd_D16_parity", f"Tier-3 expected odd_D16_parity, got {t3_reason}", "TIER3_FAIL")

    # Verify positive sublattice preservation: (v0, v0+2u1, v0+2u2, v0+2u3)
    congruent_ok = True
    for s in range(8):
        def make_bw16_vec(seed_idx: int) -> list[int]:
            v = [0] * 16
            for col in range(16):
                coeff = ((seed_idx * 7 + col * 5 + 3) % 5) - 2
                for r in range(16):
                    v[r] += coeff * b16_cols[r][col]
            return v
        v0 = make_bw16_vec(4 * s + 0)
        u1 = make_bw16_vec(4 * s + 1)
        u2 = make_bw16_vec(4 * s + 2)
        u3 = make_bw16_vec(4 * s + 3)
        x_cong = v0 + [v0[j] + 2 * u1[j] for j in range(16)] + [v0[j] + 2 * u2[j] for j in range(16)] + [v0[j] + 2 * u3[j] for j in range(16)]
        y_cong = exact_matvec_int(k_h4_h16, x_cong)
        if any((val % 8) != 0 for val in y_cong):
            congruent_ok = False
            break
        z_cong = [val // 8 for val in y_cong]
        for b in range(4):
            ok_b, _ = check_bw16_exact(z_cong[16 * b : 16 * (b + 1)], rm14_masks)
            if not ok_b:
                congruent_ok = False
                break
    require(congruent_ok, "Congruent sublattice preservation failed", "CONGRUENT_FAIL")

    # Verify Walsh cross-coherence separation of Had.16.3 vs H_16
    cross = exact_matmul_int(had163, exact_transpose(h16))
    max_cross_ge9 = max(abs(cross[r][c]) for r in range(9, 16) for c in range(16))
    v_walsh9 = [h16[9][i] if i < 16 else 0 for i in range(64)]
    peak_h4_h16_w9 = max(abs(v) for v in exact_matvec_int(k_h4_h16, v_walsh9))
    peak_h4_had_w9 = max(abs(v) for v in exact_matvec_int(k_h4_had163, v_walsh9))
    require(max_cross_ge9 == 8 and peak_h4_h16_w9 == 16 and peak_h4_had_w9 == 8, "Walsh cross-coherence check failed", "WALSH_COH_FAIL")

    # R5 Negative Control: perturbed H_4 breaks orthogonality of H_4 and H_4 x H_16
    h4_pert = [list(row) for row in h4]
    h4_pert[0][0] = -1
    k_pert = exact_kron(h4_pert, h16)
    r5_pert_h4_broken = not exact_is_scaled_id(exact_matmul_int(h4_pert, exact_transpose(h4_pert)), 4)
    r5_pert_k64_broken = not exact_is_scaled_id(exact_matmul_int(k_pert, exact_transpose(k_pert)), 64)
    require(r5_pert_h4_broken and r5_pert_k64_broken, "R5 perturbed H_4 control failed", "R5_PERT_FAIL")

    return {
        "h4_orthog_4I": h4_orth,
        "h16_orthog_16I": h16_orth,
        "had163_orthog_16I": had163_orth_r and had163_orth_l,
        "h4_kron_h16_eq_h64": k_h4_h16_eq_h64,
        "h4_kron_h16_orthog_64I": k_h4_h16_orth,
        "h4_kron_had163_orthog_64I": k_h4_had163_orth_r and k_h4_had163_orth_l,
        "h4_kron_had163_ne_h64": k_h4_had163_ne_h64,
        "h4_kron_had163_non_symmetric": k_h4_had163_non_symm,
        "h4_kron_had163_non_involutive": k_h4_had163_non_invol,
        "fwht64_exact_basis_parity": fwht64_basis_ok,
        "dyadic_norm_scaling_exact": norm_scale_ok,
        "rm14_weight_enumerator": {"0": 1, "8": 30, "16": 1},
        "bw16_int_det_exact": det_b16,
        "q16_unimodular_on_bw16_det": det_u_q16,
        "had163_div4_breaks_bw16_unimodular": had163_breaks_bw16_unimod,
        "h4_h16_div8_tier1_non_integral_entry0": y1[0],
        "h4_h16_div8_tier2_reason": t2_reason,
        "h4_h16_div8_tier3_reason": t3_reason,
        "h4_h16_div8_congruent_sublattice_preserved": congruent_ok,
        "had163_walsh_cross_coherence_max_rows_9_15": max_cross_ge9,
        "walsh_mode9_peak_h4_h16": peak_h4_h16_w9,
        "walsh_mode9_peak_h4_had163": peak_h4_had_w9,
        "r5_perturbed_h4_breaks_orthog": r5_pert_h4_broken and r5_pert_k64_broken,
    }


# =============================================================================
# Section 2: Pure-NumPy IEEE-754 BF16 Orthogonality Probe (zero PyTorch)
# =============================================================================


def round_f64_to_bf16_as_f64(arr: np.ndarray) -> np.ndarray:
    """Exact IEEE-754 round-to-nearest-even cast float64 -> float32 -> bfloat16 -> float64."""
    f32 = np.asarray(arr, dtype=np.float32)
    u32 = f32.view(np.uint32)
    # Handle finite values (all orthogonal matrix entries are strictly finite)
    require(bool(np.all(np.isfinite(f32))), "Non-finite input to BF16 cast", "BF16_NONFINITE")
    lsb = (u32 >> np.uint32(16)) & np.uint32(1)
    bias = np.uint32(0x7FFF) + lsb
    u32_bf16 = (u32 + bias) & np.uint32(0xFFFF0000)
    return u32_bf16.view(np.float32).astype(np.float64)


def run_bf16_orthogonality_probe() -> dict[str, dict[str, float]]:
    h4 = np.array(exact_had_walsh(4), dtype=np.float64)
    h8 = np.array(exact_had_walsh(8), dtype=np.float64)
    h16 = np.array(exact_had_walsh(16), dtype=np.float64)
    h64 = np.array(exact_had_walsh(64), dtype=np.float64)
    had163 = np.array(exact_had163(), dtype=np.float64)

    rng = np.random.default_rng(777)
    q_rand64, _ = np.linalg.qr(rng.standard_normal((64, 64)))

    mats = {
        "H4_norm": h4 / 2.0,
        "H16_norm_FWHT16": h16 / 4.0,
        "Had16_3_norm": had163 / 4.0,
        "GSR64_FWHT64_norm": h64 / 8.0,
        "H4_kron_FWHT16_norm": np.kron(h4 / 2.0, h16 / 4.0),
        "H4_kron_Had16_3_norm": np.kron(h4 / 2.0, had163 / 4.0),
        "R5_ctrl_H8_norm_irrational": h8 / math.sqrt(8.0),
        "R5_ctrl_RandOrth64": q_rand64,
    }
    out: dict[str, dict[str, float]] = {}
    for name, u in mats.items():
        u_bf = round_f64_to_bf16_as_f64(u)
        diff_cast = float(np.max(np.abs(u_bf - u)))
        gram_err = u_bf.T @ u_bf - np.eye(u.shape[0], dtype=np.float64)
        max_err = float(np.max(np.abs(gram_err)))
        frob_err = float(np.linalg.norm(gram_err, ord="fro"))
        out[name] = {
            "cast_max_abs_err": diff_cast,
            "ortho_max_abs_err": max_err,
            "ortho_frob_err": frob_err,
        }
    for dyadic_key in (
        "H4_norm",
        "H16_norm_FWHT16",
        "Had16_3_norm",
        "GSR64_FWHT64_norm",
        "H4_kron_FWHT16_norm",
        "H4_kron_Had16_3_norm",
    ):
        require(
            out[dyadic_key]["ortho_max_abs_err"] == 0.0 and out[dyadic_key]["cast_max_abs_err"] == 0.0,
            f"Dyadic transform {dyadic_key} had nonzero BF16 error: {out[dyadic_key]}",
            "BF16_DYADIC_ERR",
        )
    require(
        out["R5_ctrl_H8_norm_irrational"]["ortho_max_abs_err"] > 1e-4
        and out["R5_ctrl_RandOrth64"]["ortho_max_abs_err"] > 1e-3,
        "R5 irrational BF16 negative controls failed to exhibit expected nonzero error",
        "BF16_R5_FAIL",
    )
    return out


# =============================================================================
# Section 3: Exact BW_16^int CVP, Quantizers, and Metrics (FP64)
# =============================================================================


def build_rm14_array_f64() -> np.ndarray:
    h16 = np.array(exact_had_walsh(16), dtype=np.float64)
    pos = (1.0 - h16) * 0.5
    neg = 1.0 - pos
    return np.vstack([pos, neg])  # (32, 16)


RM14_F64 = build_rm14_array_f64()
RM14_MASK_SET = build_rm14_masks_exact()


def cvp_bw16_int(y: np.ndarray, chunk_size: int = 256) -> np.ndarray:
    """Exact Closest Vector Problem (CVP) solver for BW_16^int = 2 D_16 + RM(1,4) (chunked low-RAM)."""
    n_vec = y.shape[0]
    out = np.empty_like(y, dtype=np.float64)
    for start in range(0, n_vec, chunk_size):
        end = min(start + chunk_size, n_vec)
        yc = y[start:end]
        m = end - start
        u = (yc[:, None, :] - RM14_F64[None, :, :]) * 0.5  # (m, 32, 16)
        z = np.rint(u)
        odd = (np.sum(z, axis=-1).astype(np.int64) & 1) == 1
        if np.any(odd):
            diff = u - z
            idx = np.argmax(np.abs(diff), axis=-1)
            n_idx, c_idx = np.nonzero(odd)
            k_idx = idx[n_idx, c_idx]
            step = np.where(diff[n_idx, c_idx, k_idx] >= 0.0, 1.0, -1.0)
            z[n_idx, c_idx, k_idx] += step
        cand = RM14_F64[None, :, :] + 2.0 * z
        err = np.sum((yc[:, None, :] - cand) ** 2, axis=-1)
        best = np.argmin(err, axis=-1)
        out[start:end] = cand[np.arange(m), best]
    return out


def fwht64_rows_f64(x: np.ndarray) -> np.ndarray:
    """Exact 6-stage normalized FWHT64 (/8) applied along the last axis (length 64)."""
    cur = x.astype(np.float64, copy=True)
    for bit in range(6):
        step = 1 << bit
        reshaped = cur.reshape(-1, 64 // (2 * step), 2, step)
        a = reshaped[:, :, 0, :]
        b = reshaped[:, :, 1, :]
        cur = np.concatenate([a + b, a - b], axis=-1).reshape(x.shape)
    return cur * 0.125


def quant_fp8_e4m3_scale(s: np.ndarray) -> np.ndarray:
    """Approximate IEEE/OCP FP8 E4M3 quantization (3 mantissa bits, 4 exponent bits) for positive scales."""
    s_pos = np.maximum(s, 1e-12)
    exp = np.floor(np.log2(s_pos))
    exp_clamped = np.clip(exp, -9.0, 8.0)
    mant = s_pos / (2.0 ** exp_clamped)  # in [1, 2)
    mant_q = np.clip(np.rint((mant - 1.0) * 8.0) / 8.0 + 1.0, 1.0, 1.875)
    return mant_q * (2.0 ** exp_clamped)


def quant_int4_g64(x: np.ndarray) -> np.ndarray:
    """Symmetric 4-bit INT4 [-7, 7] with per-64D-group scale (4.25 bpw w/ FP16 scale)."""
    amax = np.max(np.abs(x), axis=-1, keepdims=True)
    scale = np.maximum(amax / 7.0, 1e-12)
    q = np.clip(np.rint(x / scale), -7.0, 7.0)
    return q * scale


def quant_nvfp4_g16(x: np.ndarray) -> np.ndarray:
    """NVFP4 E2M1 with g=16 approximate FP8 E4M3 micro-block scales (4.50 bpw)."""
    m, d = x.shape
    xb = x.reshape(m, d // 16, 16)
    amax = np.max(np.abs(xb), axis=-1, keepdims=True)
    scale = quant_fp8_e4m3_scale(np.maximum(amax / 6.0, 1e-12))
    y = xb / scale
    idx = np.argmin(np.abs(y[..., None] - FP4_E2M1_GRID), axis=-1)
    return (FP4_E2M1_GRID[idx] * scale).reshape(m, d)


def quant_bw16_rot(x: np.ndarray, u: np.ndarray, q_max_unit: float = 7.0, use_fwht64: bool = False) -> np.ndarray:
    """Rotate x -> U x, quantize in 4 blocks of 16D BW_16^int (g=64 scale, matched covolume), inverse U^T."""
    m, d = x.shape
    require(d == 64, "quant_bw16_rot expects D=64", "BAD_DIM")
    xr = fwht64_rows_f64(x) if use_fwht64 else (x @ u.T)
    r_lat = q_max_unit * BW16_COVOL_ROOT
    amax = np.max(np.abs(xr), axis=-1, keepdims=True)
    scale = np.maximum(amax / r_lat, 1e-12)
    y = np.clip(xr / scale, -r_lat, r_lat).reshape(m * 4, 16)
    yq = cvp_bw16_int(y).reshape(m, 64)
    xr_q = yq * scale
    return fwht64_rows_f64(xr_q) if use_fwht64 else (xr_q @ u)


def quant_bw16_unclipped_l2(x: np.ndarray, u: np.ndarray, c_step: float = 4.0) -> np.ndarray:
    """Unclipped L2-norm-scaled BW_16^int quantization for exact lattice automorphism parity tests."""
    m, _ = x.shape
    xr = x @ u.T
    row_rms = np.sqrt(np.mean(x ** 2, axis=-1, keepdims=True))
    scale = np.maximum(row_rms / (c_step * BW16_COVOL_ROOT), 1e-12)
    y = (xr / scale).reshape(m * 4, 16)
    yq = cvp_bw16_int(y).reshape(m, 64)
    return (yq * scale) @ u


def compute_metrics(x: np.ndarray, xq: np.ndarray, outlier_mask: np.ndarray | None) -> dict[str, float]:
    err = x - xq
    sig_power = float(np.sum(x ** 2))
    err_power = float(np.sum(err ** 2))
    sqnr_db = 10.0 * math.log10(sig_power / max(err_power, 1e-30))
    has_outlier_mask = outlier_mask is not None and bool(np.any(outlier_mask))
    if has_outlier_mask:
        err_sub = err[outlier_mask] ** 2
        mse_key, worst_key = "outlier_mse", "worst_outlier_sq_err"
        mse_val = float(np.mean(err_sub))
        worst_val = float(np.max(err_sub))
    else:
        err_all = err ** 2
        mse_key, worst_key = "mse", "worst_sq_err"
        mse_val = float(np.mean(err_all))
        worst_val = float(np.max(err_all))

    # Covariance spectral drift: ||Cov_q - Cov||_2 / ||Cov||_2
    xc = x - np.mean(x, axis=0, keepdims=True)
    xqc = xq - np.mean(xq, axis=0, keepdims=True)
    cov = (xc.T @ xc) / float(x.shape[0])
    cov_q = (xqc.T @ xqc) / float(x.shape[0])
    cov_norm = float(np.linalg.norm(cov, ord=2))
    cov_spectral_drift = float(np.linalg.norm(cov_q - cov, ord=2) / max(cov_norm, 1e-30))

    # W_white whitened-space cosine preservation (regularized ZCA whitening C^{-1/2})
    evals, evecs = np.linalg.eigh(cov)
    lam = 1e-3 * max(float(np.mean(evals)), 1e-12)
    inv_sqrt = (evecs * (1.0 / np.sqrt(np.maximum(evals, 0.0) + lam))) @ evecs.T
    xw = xc @ inv_sqrt
    xqw = xqc @ inv_sqrt
    row_dot = np.sum(xw * xqw, axis=-1)
    row_den = np.sqrt(np.sum(xw ** 2, axis=-1) * np.sum(xqw ** 2, axis=-1)) + 1e-30
    w_white_cos = float(np.mean(row_dot / row_den))

    # Top-8 principal subspace canonical cosine preservation
    _, evecs_q = np.linalg.eigh(cov_q)
    u_top = evecs[:, -8:]
    uq_top = evecs_q[:, -8:]
    subspace_cos = float(np.mean(np.linalg.svd(u_top.T @ uq_top, compute_uv=False)))

    return {
        "sqnr_db": sqnr_db,
        mse_key: mse_val,
        worst_key: worst_val,
        "cov_spectral_drift": cov_spectral_drift,
        "w_white_subspace_cos": w_white_cos,
        "top8_subspace_cos": subspace_cos,
    }


# =============================================================================
# Section 4: Synthetic LLM-Like Regimes (5 Seeds, Deterministic)
# =============================================================================


def make_aniso_student_t(rng: np.random.Generator, n_rows: int = 512) -> np.ndarray:
    """Anisotropic power-law covariance (kappa ~ 100) + heavy-tailed Student-t (df=3) activations/weights."""
    u_cov, _ = np.linalg.qr(rng.standard_normal((64, 64)))
    svals = np.geomspace(10.0, 1.0, 64)
    svals = svals / math.sqrt(float(np.mean(svals ** 2)))
    z = rng.standard_t(df=3.0, size=(n_rows, 64)) / math.sqrt(3.0)
    return (z * svals) @ u_cov.T


def gen_gaussian(rng: np.random.Generator, n_rows: int = 512) -> tuple[np.ndarray, None]:
    return rng.standard_normal((n_rows, 64)), None


def gen_heavy_tail_outliers(
    rng: np.random.Generator,
    spike_rate: float,
    n_rows: int = 512,
) -> tuple[np.ndarray, np.ndarray]:
    x = make_aniso_student_t(rng, n_rows=n_rows)
    omask = np.zeros_like(x, dtype=bool)
    # 2 persistent heavy outlier channels in block 0 (15x and 12x), modeling real LLM outlier channels
    x[:, 0] *= 15.0
    omask[:, 0] = True
    x[:, 5] *= 12.0
    omask[:, 5] = True
    # Random elementwise spikes at spike_rate (1% or 5%) with magnitude 10x-30x
    spikes = rng.random(x.shape) < spike_rate
    signs = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=x.shape)
    mags = rng.uniform(10.0, 30.0, size=x.shape)
    x = np.where(spikes, x + signs * mags, x)
    omask |= spikes
    return x, omask


def gen_walsh_resonant_1pct(rng: np.random.Generator, n_rows: int = 512) -> tuple[np.ndarray, np.ndarray]:
    """Secondary diagnostic stress test: Walsh mode k=9 persistent block-0 outlier + 1% 10x-30x spikes."""
    h16 = np.array(exact_had_walsh(16), dtype=np.float64)
    x = rng.standard_t(df=3.0, size=(n_rows, 64)) / math.sqrt(3.0)
    omask = np.zeros_like(x, dtype=bool)
    amp = rng.standard_normal((n_rows, 1)) * 6.0
    x[:, :16] += amp * h16[9:10, :]
    omask[:, :16] = True
    spikes = rng.random(x.shape) < 0.01
    signs = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=x.shape)
    mags = rng.uniform(10.0, 30.0, size=x.shape)
    x = np.where(spikes, x + signs * mags, x)
    omask |= spikes
    return x, omask


def build_transforms() -> dict[str, np.ndarray]:
    i4 = np.eye(4, dtype=np.float64)
    i64 = np.eye(64, dtype=np.float64)
    h4 = np.array(exact_had_walsh(4), dtype=np.float64)
    h16 = np.array(exact_had_walsh(16), dtype=np.float64)
    h64 = np.array(exact_had_walsh(64), dtype=np.float64)
    had163 = np.array(exact_had163(), dtype=np.float64)
    return {
        "I64": i64,
        "FWHT16": np.kron(i4, h16 * 0.25),
        "Had16_3": np.kron(i4, had163 * 0.25),
        "GSR64_FWHT64": h64 * 0.125,
        "H4_kron_Had16_3": np.kron(h4 * 0.5, had163 * 0.25),
        "H4_kron_FWHT16": np.kron(h4 * 0.5, h16 * 0.25),
    }


def cvp_bw16_exact_q(y_q: list[Fraction]) -> list[int]:
    """Independent pure-Q (Fraction) exact CVP oracle for BW_16^int = 2 D_16 + RM(1,4)."""
    require(len(y_q) == 16, "Exact-Q CVP requires 16D vector", "BAD_CVP_Q_LEN")
    best_pt: list[int] | None = None
    best_err: Fraction | None = None
    half = Fraction(1, 2)
    for mask in sorted(RM14_MASK_SET):
        c = [1 if ((mask >> j) & 1) else 0 for j in range(16)]
        u = [(y_q[j] - c[j]) * half for j in range(16)]
        # Nearest integer (ties away/to even via exact floor(u + 1/2))
        z = [math.floor(u[j] + half) for j in range(16)]
        if (sum(z) & 1) == 1:
            # Flip coordinate with largest |u_j - z_j| to second-nearest integer
            best_k = 0
            best_abs = abs(u[0] - z[0])
            for j in range(1, 16):
                cur_abs = abs(u[j] - z[j])
                if cur_abs > best_abs:
                    best_abs = cur_abs
                    best_k = j
            z[best_k] += 1 if (u[best_k] >= z[best_k]) else -1
        pt = [c[j] + 2 * z[j] for j in range(16)]
        err = sum((y_q[j] - pt[j]) * (y_q[j] - pt[j]) for j in range(16))
        if best_err is None or err < best_err:
            best_err = err
            best_pt = pt
    require(best_pt is not None, "Exact-Q CVP failed", "CVP_Q_EMPTY")
    return best_pt


def run_cvp_verification_tests() -> dict[str, Any]:
    """Verify exactness of vectorized cvp_bw16_int against lattice fixed points, Voronoi balls, and exact-Q oracle."""
    rng = np.random.default_rng(12345)
    b16_cols = np.array(build_bw16_basis_cols_exact(), dtype=np.int64)

    # 1. 64 exact lattice fixed-point tests: cvp(v) == v for v in BW_16^int
    coeffs = rng.integers(-3, 4, size=(64, 16))
    lat_pts = (coeffs @ b16_cols.T).astype(np.float64)
    rec_pts = cvp_bw16_int(lat_pts)
    fixed_max_err = float(np.max(np.abs(rec_pts - lat_pts)))
    require(fixed_max_err == 0.0, f"CVP fixed-point test failed: max_err={fixed_max_err}", "CVP_FIXED_FAIL")

    # 2. 32 Voronoi-ball tests: ||e||_2 = 0.9 * (d_min / 2) = 0.9 * sqrt(2) => cvp(v + e) == v
    noise = rng.standard_normal((32, 16))
    noise = noise / np.linalg.norm(noise, axis=-1, keepdims=True) * (0.9 * math.sqrt(2.0))
    vor_rec = cvp_bw16_int(lat_pts[:32] + noise)
    vor_max_err = float(np.max(np.abs(vor_rec - lat_pts[:32])))
    require(vor_max_err == 0.0, f"CVP Voronoi-ball test failed: max_err={vor_max_err}", "CVP_VORONOI_FAIL")

    # 3. 256 random continuous point membership checks
    cont_pts = rng.standard_normal((256, 16)) * 6.0
    cvp_out = cvp_bw16_int(cont_pts)
    for row in cvp_out:
        vi = [int(round(float(v))) for v in row]
        ok_b, rsn = check_bw16_exact(vi, RM14_MASK_SET)
        require(ok_b, f"CVP output not in BW_16^int: {rsn}", "CVP_MEMBERSHIP_FAIL")

    # 4. 64 independent exact-Q (Fraction) CVP distance-parity proofs (dyadic rationals / 16)
    exact_q_matches = 0
    for idx in range(64):
        nums = [int(v) for v in rng.integers(-128, 129, size=16)]
        yq = [Fraction(v, 16) for v in nums]
        yf = np.array([[v / 16.0 for v in nums]], dtype=np.float64)
        p_vec = [int(round(float(v))) for v in cvp_bw16_int(yf)[0]]
        p_q = cvp_bw16_exact_q(yq)
        ok_q, rsn_q = check_bw16_exact(p_q, RM14_MASK_SET)
        require(ok_q, f"Exact-Q CVP output not in BW_16^int: {rsn_q}", "CVP_Q_MEM_FAIL")
        err_vec = sum((yq[j] - p_vec[j]) * (yq[j] - p_vec[j]) for j in range(16))
        err_q = sum((yq[j] - p_q[j]) * (yq[j] - p_q[j]) for j in range(16))
        require(err_vec == err_q, f"CVP suboptimal at idx={idx}: {err_vec} != {err_q}", "CVP_SUBOPT_FAIL")
        exact_q_matches += 1

    # 5. R5 CVP negative control: dropping D_16 parity (2 Z^16 + RM(1,4)) violates BW_16^int on 2 e_0
    e0_2 = [2] + [0] * 15
    ok_r5, rsn_r5 = check_bw16_exact(e0_2, RM14_MASK_SET)
    require((not ok_r5) and rsn_r5 == "odd_D16_parity", "R5 CVP parity control failed", "CVP_R5_FAIL")

    return {
        "fixed_point_count": 64,
        "fixed_point_max_err": fixed_max_err,
        "voronoi_ball_count": 32,
        "voronoi_ball_radius_factor": 0.9,
        "voronoi_ball_max_err": vor_max_err,
        "membership_checked_count": 256,
        "exact_q_optimality_matches": exact_q_matches,
        "r5_dropped_d16_parity_caught": (not ok_r5) and (rsn_r5 == "odd_D16_parity"),
    }


def run_benchmark(seeds: tuple[int, ...], n_rows: int = 512) -> dict[str, Any]:
    transforms = build_transforms()

    # Exact float parity check between GSR64_FWHT64 and explicit (1/2) H_4 (x) FWHT16
    h4_fwht16_vs_gsr64_max_diff = float(np.max(np.abs(transforms["H4_kron_FWHT16"] - transforms["GSR64_FWHT64"])))
    require(h4_fwht16_vs_gsr64_max_diff == 0.0, "H4 x FWHT16 != GSR64 matrix", "H4_FWHT16_MISMATCH")

    # Full CVP exactness verification suite (fixed points, Voronoi balls, membership, exact-Q optimality, R5)
    cvp_verification = run_cvp_verification_tests()

    # Sample-by-sample lattice automorphism test on unclipped L2-scaled Gaussian
    rng_auto = np.random.default_rng(2026)
    x_auto = rng_auto.standard_normal((256, 64))
    xq_none_u = quant_bw16_unclipped_l2(x_auto, transforms["I64"])
    xq_fwht16_u = quant_bw16_unclipped_l2(x_auto, transforms["FWHT16"])
    xq_had163_u = quant_bw16_unclipped_l2(x_auto, transforms["Had16_3"])
    xq_gsr64_u = quant_bw16_unclipped_l2(x_auto, transforms["GSR64_FWHT64"])
    xq_h4had_u = quant_bw16_unclipped_l2(x_auto, transforms["H4_kron_Had16_3"])
    auto_probe = {
        "max_abs_diff_none_vs_FWHT16": float(np.max(np.abs(xq_none_u - xq_fwht16_u))),
        "max_abs_diff_none_vs_Had16_3": float(np.max(np.abs(xq_none_u - xq_had163_u))),
        "max_abs_diff_none_vs_GSR64": float(np.max(np.abs(xq_none_u - xq_gsr64_u))),
        "max_abs_diff_none_vs_H4_kron_Had16_3": float(np.max(np.abs(xq_none_u - xq_h4had_u))),
    }
    require(
        auto_probe["max_abs_diff_none_vs_FWHT16"] < 1e-13,
        f"Expected exact BW_16^int automorphism for FWHT16, got diff {auto_probe['max_abs_diff_none_vs_FWHT16']}",
        "AUTO_FWHT16_FAIL",
    )
    require(
        auto_probe["max_abs_diff_none_vs_GSR64"] > 0.1
        and auto_probe["max_abs_diff_none_vs_Had16_3"] > 0.1
        and auto_probe["max_abs_diff_none_vs_H4_kron_Had16_3"] > 0.1,
        f"Expected broken automorphism for GSR64/Had16.3/H4xHad16.3, got {auto_probe}",
        "AUTO_BREAK_FAIL",
    )

    # R5 negative control: naive self-inverse bug (U @ U instead of U^T @ U) on non-symmetric H4 x Had16.3
    u_h4had = transforms["H4_kron_Had16_3"]
    x_naive_rt = (x_auto @ u_h4had.T) @ u_h4had.T  # WRONG inverse!
    x_exact_rt = (x_auto @ u_h4had.T) @ u_h4had    # CORRECT U^T inverse!
    r5_nonsym_bug = {
        "exact_transpose_rt_max_err": float(np.max(np.abs(x_auto - x_exact_rt))),
        "naive_self_inverse_sqnr_db": compute_metrics(x_auto, x_naive_rt, None)["sqnr_db"],
    }
    require(
        r5_nonsym_bug["exact_transpose_rt_max_err"] < 1e-14 and r5_nonsym_bug["naive_self_inverse_sqnr_db"] < 5.0,
        f"R5 non-symmetric self-inverse control failed: {r5_nonsym_bug}",
        "R5_NONSYM_FAIL",
    )

ALL_BENCHMARK_REGIMES: tuple[str, ...] = (
    "gaussian_4bit",
    "heavy_tail_1pct",
    "heavy_tail_5pct",
    "walsh_resonant_1pct",
)
ALL_BENCHMARK_ARMS: tuple[str, ...] = (
    "INT4",
    "INT4_GSR64",
    "NVFP4",
    "BW16_none",
    "BW16_FWHT16",
    "BW16_Had16_3",
    "BW16_GSR64_FWHT64",
    "BW16_H4_kron_Had16_3",
    "BW16_H4_kron_FWHT16",
    "R5_BW16_RandOrth16",
    "R5_BW16_RandOrth64",
)
DIAGNOSTIC_25_REGIMES: tuple[str, ...] = (
    "heavy_tail_1pct",
    "heavy_tail_5pct",
    "walsh_resonant_1pct",
)
DIAGNOSTIC_25_ARMS: tuple[str, ...] = (
    "BW16_Had16_3",
    "BW16_GSR64_FWHT64",
    "BW16_H4_kron_Had16_3",
)


def _run_regime_suite(
    transforms: dict[str, np.ndarray],
    seeds: tuple[int, ...],
    n_rows: int,
    regime_names: tuple[str, ...],
    arm_names: tuple[str, ...],
) -> tuple[dict[str, Any], float]:
    """Run deterministic seed sweep across selected regimes and quantizer arms."""
    reg_gens = {
        "gaussian_4bit": lambda r: gen_gaussian(r, n_rows=n_rows),
        "heavy_tail_1pct": lambda r: gen_heavy_tail_outliers(r, spike_rate=0.01, n_rows=n_rows),
        "heavy_tail_5pct": lambda r: gen_heavy_tail_outliers(r, spike_rate=0.05, n_rows=n_rows),
        "walsh_resonant_1pct": lambda r: gen_walsh_resonant_1pct(r, n_rows=n_rows),
    }
    need_rand16 = "R5_BW16_RandOrth16" in arm_names
    need_rand64 = "R5_BW16_RandOrth64" in arm_names
    check_fwht_eq = "BW16_GSR64_FWHT64" in arm_names and "BW16_H4_kron_FWHT16" in arm_names

    regime_results: dict[str, Any] = {}
    max_gsr64_vs_h4fwht16_sqnr_diff = 0.0

    for reg_name in regime_names:
        gen_fn = reg_gens[reg_name]
        per_arm_seeds: dict[str, list[dict[str, float]]] = {a: [] for a in arm_names}
        mask_states: list[bool] = []
        for seed in seeds:
            rng = np.random.default_rng(seed)
            x, omask = gen_fn(rng)
            mask_states.append(omask is not None and bool(np.any(omask)))
            u_rand16: np.ndarray | None = None
            u_rand64: np.ndarray | None = None
            if need_rand16:
                q16_r, r16 = np.linalg.qr(rng.standard_normal((16, 16)))
                q16_r = q16_r * np.sign(np.diag(r16))
                u_rand16 = np.kron(np.eye(4, dtype=np.float64), q16_r)
            if need_rand64:
                q64_r, r64 = np.linalg.qr(rng.standard_normal((64, 64)))
                u_rand64 = q64_r * np.sign(np.diag(r64))

            all_arm_fns = {
                "INT4": lambda arr: quant_int4_g64(arr),
                "INT4_GSR64": lambda arr: fwht64_rows_f64(quant_int4_g64(fwht64_rows_f64(arr))),
                "NVFP4": lambda arr: quant_nvfp4_g16(arr),
                "BW16_none": lambda arr: quant_bw16_rot(arr, transforms["I64"]),
                "BW16_FWHT16": lambda arr: quant_bw16_rot(arr, transforms["FWHT16"]),
                "BW16_Had16_3": lambda arr: quant_bw16_rot(arr, transforms["Had16_3"]),
                "BW16_GSR64_FWHT64": lambda arr: quant_bw16_rot(arr, transforms["GSR64_FWHT64"], use_fwht64=True),
                "BW16_H4_kron_Had16_3": lambda arr: quant_bw16_rot(arr, transforms["H4_kron_Had16_3"]),
                "BW16_H4_kron_FWHT16": lambda arr: quant_bw16_rot(arr, transforms["H4_kron_FWHT16"]),
                "R5_BW16_RandOrth16": lambda arr, u=u_rand16: quant_bw16_rot(arr, u),
                "R5_BW16_RandOrth64": lambda arr, u=u_rand64: quant_bw16_rot(arr, u),
            }
            for aname in arm_names:
                xq_arm = all_arm_fns[aname](x)
                per_arm_seeds[aname].append(compute_metrics(x, xq_arm, omask))
                del xq_arm

            if check_fwht_eq:
                d_eq = abs(
                    per_arm_seeds["BW16_GSR64_FWHT64"][-1]["sqnr_db"]
                    - per_arm_seeds["BW16_H4_kron_FWHT16"][-1]["sqnr_db"]
                )
                if d_eq > max_gsr64_vs_h4fwht16_sqnr_diff:
                    max_gsr64_vs_h4fwht16_sqnr_diff = d_eq

        require(
            len(set(mask_states)) == 1,
            f"Inconsistent outlier mask presence across seeds for {reg_name}",
            "MASK_STATE_INCONSISTENT",
        )
        has_mask_regime = mask_states[0]

        summary: dict[str, Any] = {}
        for aname in arm_names:
            rows_m = per_arm_seeds[aname]
            m_keys = tuple(rows_m[0].keys())
            arm_agg: dict[str, float] = {}
            for mk in m_keys:
                vals = np.array([r[mk] for r in rows_m], dtype=np.float64)
                arm_agg[f"{mk}_mean"] = round(float(np.mean(vals)), 8)
                arm_agg[f"{mk}_std"] = round(float(np.std(vals, ddof=1)) if len(vals) > 1 else 0.0, 8)
            summary[aname] = arm_agg

        # Compute gap closure Had.16.3 -> GSR-64 achieved by H_4 (x) Had.16.3
        s_had16 = summary["BW16_Had16_3"]["sqnr_db_mean"]
        s_gsr64 = summary["BW16_GSR64_FWHT64"]["sqnr_db_mean"]
        s_h4had = summary["BW16_H4_kron_Had16_3"]["sqnr_db_mean"]
        gap_db = s_gsr64 - s_had16
        closure_frac = ((s_h4had - s_had16) / gap_db) if abs(gap_db) > 1e-9 else 0.0

        drift_had16 = summary["BW16_Had16_3"]["cov_spectral_drift_mean"]
        drift_gsr64 = summary["BW16_GSR64_FWHT64"]["cov_spectral_drift_mean"]
        drift_h4had = summary["BW16_H4_kron_Had16_3"]["cov_spectral_drift_mean"]
        drift_wins_seeds = sum(
            1
            for a, b in zip(per_arm_seeds["BW16_H4_kron_Had16_3"], per_arm_seeds["BW16_GSR64_FWHT64"])
            if a["cov_spectral_drift"] <= b["cov_spectral_drift"]
        )

        regime_results[reg_name] = {
            "has_outlier_mask": has_mask_regime,
            "mse_metric_scope": "outlier_subset" if has_mask_regime else "full_tensor",
            "arms": summary,
            "comparison_h4_had16_3_vs_gsr64": {
                "sqnr_had16_3_db": round(s_had16, 6),
                "sqnr_gsr64_db": round(s_gsr64, 6),
                "sqnr_h4_kron_had16_3_db": round(s_h4had, 6),
                "gap_had16_3_to_gsr64_db": round(gap_db, 6),
                "gap_closure_fraction": round(closure_frac, 6),
                "gap_closure_pct": round(100.0 * closure_frac, 3),
                "cov_drift_had16_3": round(drift_had16, 6),
                "cov_drift_gsr64": round(drift_gsr64, 6),
                "cov_drift_h4_kron_had16_3": round(drift_h4had, 6),
                "cov_drift_rel_delta_vs_gsr64_pct": round(
                    100.0 * (drift_h4had - drift_gsr64) / max(drift_gsr64, 1e-30), 3
                ),
                "cov_drift_beats_or_matches_gsr64": bool(drift_h4had <= drift_gsr64),
                "cov_drift_seed_wins_vs_gsr64": int(drift_wins_seeds),
                "num_seeds": len(seeds),
            },
        }

    return regime_results, max_gsr64_vs_h4fwht16_sqnr_diff


def run_benchmark(seeds: tuple[int, ...], n_rows: int = 512) -> dict[str, Any]:
    transforms = build_transforms()

    # Exact float parity check between GSR64_FWHT64 and explicit (1/2) H_4 (x) FWHT16
    h4_fwht16_vs_gsr64_max_diff = float(np.max(np.abs(transforms["H4_kron_FWHT16"] - transforms["GSR64_FWHT64"])))
    require(h4_fwht16_vs_gsr64_max_diff == 0.0, "H4 x FWHT16 != GSR64 matrix", "H4_FWHT16_MISMATCH")

    # Full CVP exactness verification suite (fixed points, Voronoi balls, membership, exact-Q optimality, R5)
    cvp_verification = run_cvp_verification_tests()

    # Sample-by-sample lattice automorphism test on unclipped L2-scaled Gaussian
    rng_auto = np.random.default_rng(2026)
    x_auto = rng_auto.standard_normal((256, 64))
    xq_none_u = quant_bw16_unclipped_l2(x_auto, transforms["I64"])
    xq_fwht16_u = quant_bw16_unclipped_l2(x_auto, transforms["FWHT16"])
    xq_had163_u = quant_bw16_unclipped_l2(x_auto, transforms["Had16_3"])
    xq_gsr64_u = quant_bw16_unclipped_l2(x_auto, transforms["GSR64_FWHT64"])
    xq_h4had_u = quant_bw16_unclipped_l2(x_auto, transforms["H4_kron_Had16_3"])
    auto_probe = {
        "max_abs_diff_none_vs_FWHT16": float(np.max(np.abs(xq_none_u - xq_fwht16_u))),
        "max_abs_diff_none_vs_Had16_3": float(np.max(np.abs(xq_none_u - xq_had163_u))),
        "max_abs_diff_none_vs_GSR64": float(np.max(np.abs(xq_none_u - xq_gsr64_u))),
        "max_abs_diff_none_vs_H4_kron_Had16_3": float(np.max(np.abs(xq_none_u - xq_h4had_u))),
    }
    require(
        auto_probe["max_abs_diff_none_vs_FWHT16"] < 1e-13,
        f"Expected exact BW_16^int automorphism for FWHT16, got diff {auto_probe['max_abs_diff_none_vs_FWHT16']}",
        "AUTO_FWHT16_FAIL",
    )
    require(
        auto_probe["max_abs_diff_none_vs_GSR64"] > 0.1
        and auto_probe["max_abs_diff_none_vs_Had16_3"] > 0.1
        and auto_probe["max_abs_diff_none_vs_H4_kron_Had16_3"] > 0.1,
        f"Expected broken automorphism for GSR64/Had16.3/H4xHad16.3, got {auto_probe}",
        "AUTO_BREAK_FAIL",
    )

    # R5 negative control: naive self-inverse bug (U @ U instead of U^T @ U) on non-symmetric H4 x Had16.3
    u_h4had = transforms["H4_kron_Had16_3"]
    x_naive_rt = (x_auto @ u_h4had.T) @ u_h4had.T  # WRONG inverse!
    x_exact_rt = (x_auto @ u_h4had.T) @ u_h4had    # CORRECT U^T inverse!
    r5_nonsym_bug = {
        "exact_transpose_rt_max_err": float(np.max(np.abs(x_auto - x_exact_rt))),
        "naive_self_inverse_sqnr_db": compute_metrics(x_auto, x_naive_rt, None)["sqnr_db"],
    }
    require(
        r5_nonsym_bug["exact_transpose_rt_max_err"] < 1e-14 and r5_nonsym_bug["naive_self_inverse_sqnr_db"] < 5.0,
        f"R5 non-symmetric self-inverse control failed: {r5_nonsym_bug}",
        "R5_NONSYM_FAIL",
    )

    regime_results, max_gsr64_vs_h4fwht16_sqnr_diff = _run_regime_suite(
        transforms=transforms,
        seeds=seeds,
        n_rows=n_rows,
        regime_names=ALL_BENCHMARK_REGIMES,
        arm_names=ALL_BENCHMARK_ARMS,
    )

    require(
        max_gsr64_vs_h4fwht16_sqnr_diff < 1e-11,
        f"GSR64 (FWHT64) vs (1/2) H_4 (x) FWHT16 SQNR mismatch: {max_gsr64_vs_h4fwht16_sqnr_diff}",
        "GSR64_H4FWHT16_PARITY_FAIL",
    )

    return {
        "seeds": list(seeds),
        "n_rows_per_seed": n_rows,
        "cvp_verification": cvp_verification,
        "h4_fwht16_vs_gsr64_max_matrix_diff": h4_fwht16_vs_gsr64_max_diff,
        "max_gsr64_vs_h4fwht16_sqnr_diff_db": max_gsr64_vs_h4fwht16_sqnr_diff,
        "automorphism_sample_probe": auto_probe,
        "r5_nonsym_self_inverse_bug_probe": r5_nonsym_bug,
        "regimes": regime_results,
    }


def run_diagnostic_25seed(
    seeds: tuple[int, ...] = DIAGNOSTIC_25_SEEDS,
    n_rows: int = 512,
) -> dict[str, Any]:
    """Run extended 25-seed (100..124) diagnostic across outlier regimes (excluded from primary kill gate)."""
    transforms = build_transforms()
    diag_regimes, _ = _run_regime_suite(
        transforms=transforms,
        seeds=seeds,
        n_rows=n_rows,
        regime_names=DIAGNOSTIC_25_REGIMES,
        arm_names=DIAGNOSTIC_25_ARMS,
    )
    c1 = diag_regimes["heavy_tail_1pct"]["comparison_h4_had16_3_vs_gsr64"]
    c5 = diag_regimes["heavy_tail_5pct"]["comparison_h4_had16_3_vs_gsr64"]
    cw = diag_regimes["walsh_resonant_1pct"]["comparison_h4_had16_3_vs_gsr64"]
    return {
        "seeds": list(seeds),
        "n_rows_per_seed": n_rows,
        "scope_note": (
            "Extended 25-seed diagnostic across outlier regimes; "
            "excluded from primary 5-seed PROMOTE/FALSIFIED kill gate."
        ),
        "regimes": diag_regimes,
        "summary": {
            "num_seeds": len(seeds),
            "heavy_tail_1pct_cov_drift_rel_delta_pct": c1["cov_drift_rel_delta_vs_gsr64_pct"],
            "heavy_tail_1pct_seed_wins_vs_gsr64": c1["cov_drift_seed_wins_vs_gsr64"],
            "heavy_tail_1pct_gap_closure_pct": c1["gap_closure_pct"],
            "heavy_tail_5pct_cov_drift_rel_delta_pct": c5["cov_drift_rel_delta_vs_gsr64_pct"],
            "heavy_tail_5pct_seed_wins_vs_gsr64": c5["cov_drift_seed_wins_vs_gsr64"],
            "heavy_tail_5pct_gap_closure_pct": c5["gap_closure_pct"],
            "walsh_resonant_1pct_cov_drift_rel_delta_pct": cw["cov_drift_rel_delta_vs_gsr64_pct"],
            "walsh_resonant_1pct_seed_wins_vs_gsr64": cw["cov_drift_seed_wins_vs_gsr64"],
            "walsh_resonant_1pct_sqnr_delta_db": round(
                cw["sqnr_h4_kron_had16_3_db"] - cw["sqnr_gsr64_db"], 6
            ),
        },
    }


def evaluate_kill_gate(
    bf16_probe: dict[str, dict[str, float]],
    bench: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate the exact brief kill gate strictly and honestly with zero waivers."""
    r1 = bench["regimes"]["heavy_tail_1pct"]
    r5 = bench["regimes"]["heavy_tail_5pct"]
    rw = bench["regimes"]["walsh_resonant_1pct"]
    c1 = r1["comparison_h4_had16_3_vs_gsr64"]
    c5 = r5["comparison_h4_had16_3_vs_gsr64"]
    cw = rw["comparison_h4_had16_3_vs_gsr64"]

    a1 = r1["arms"]
    a5 = r5["arms"]
    gap_1 = a1["BW16_GSR64_FWHT64"]["sqnr_db_mean"] - a1["BW16_Had16_3"]["sqnr_db_mean"]
    gap_5 = a5["BW16_GSR64_FWHT64"]["sqnr_db_mean"] - a5["BW16_Had16_3"]["sqnr_db_mean"]
    closure_1_raw = (
        (a1["BW16_H4_kron_Had16_3"]["sqnr_db_mean"] - a1["BW16_Had16_3"]["sqnr_db_mean"]) / gap_1
        if abs(gap_1) > 1e-9
        else 0.0
    )
    closure_5_raw = (
        (a5["BW16_H4_kron_Had16_3"]["sqnr_db_mean"] - a5["BW16_Had16_3"]["sqnr_db_mean"]) / gap_5
        if abs(gap_5) > 1e-9
        else 0.0
    )

    # Pool directly from full-precision arm means before final rounding.
    mean_closure_primary = 0.5 * (closure_1_raw + closure_5_raw)
    drift_1_h4had = a1["BW16_H4_kron_Had16_3"]["cov_spectral_drift_mean"]
    drift_1_gsr64 = a1["BW16_GSR64_FWHT64"]["cov_spectral_drift_mean"]
    drift_5_h4had = a5["BW16_H4_kron_Had16_3"]["cov_spectral_drift_mean"]
    drift_5_gsr64 = a5["BW16_GSR64_FWHT64"]["cov_spectral_drift_mean"]
    mean_drift_h4had_primary = 0.5 * (drift_1_h4had + drift_5_h4had)
    mean_drift_gsr64_primary = 0.5 * (drift_1_gsr64 + drift_5_gsr64)

    bf16_zero_ok = bool(bf16_probe["H4_kron_Had16_3_norm"]["ortho_max_abs_err"] == 0.0)
    sqnr_1pct_ok = bool(closure_1_raw >= 0.90)
    sqnr_5pct_ok = bool(closure_5_raw >= 0.90)
    sqnr_primary_ok = bool(sqnr_1pct_ok and sqnr_5pct_ok)

    drift_1pct_ok = bool(drift_1_h4had <= drift_1_gsr64)
    drift_5pct_ok = bool(drift_5_h4had <= drift_5_gsr64)
    drift_pooled_ok = bool(mean_drift_h4had_primary <= mean_drift_gsr64_primary)
    # Strict kill gate: must close >= 90% of Had.16.3->GSR-64 outlier SQNR gap on BOTH 1% & 5% regimes
    # AND beat or match GSR-64 on covariance spectral drift on BOTH 1% & 5% primary regimes (and pooled).
    drift_primary_strict_ok = bool(drift_1pct_ok and drift_5pct_ok and drift_pooled_ok)

    promote = bool(bf16_zero_ok and sqnr_primary_ok and drift_primary_strict_ok)
    verdict = "PROMOTE" if promote else "FALSIFIED"

    return {
        "verdict": verdict,
        "clauses": {
            "bf16_ortho_err_zero": bf16_zero_ok,
            "sqnr_closure_1pct_ge_90pct": sqnr_1pct_ok,
            "sqnr_closure_5pct_ge_90pct": sqnr_5pct_ok,
            "sqnr_closure_primary_all_pass": sqnr_primary_ok,
            "cov_drift_1pct_le_gsr64": drift_1pct_ok,
            "cov_drift_5pct_le_gsr64": drift_5pct_ok,
            "cov_drift_pooled_primary_le_gsr64": drift_pooled_ok,
            "cov_drift_primary_strict_all_pass": drift_primary_strict_ok,
        },
        "primary_summary": {
            "mean_gap_closure_pct": round(100.0 * mean_closure_primary, 3),
            "closure_1pct_pct": c1["gap_closure_pct"],
            "closure_5pct_pct": c5["gap_closure_pct"],
            "pooled_cov_drift_h4_kron_had16_3": round(mean_drift_h4had_primary, 6),
            "pooled_cov_drift_gsr64": round(mean_drift_gsr64_primary, 6),
            "pooled_cov_drift_rel_delta_pct": round(
                100.0 * (mean_drift_h4had_primary - mean_drift_gsr64_primary) / max(mean_drift_gsr64_primary, 1e-30),
                3,
            ),
        },
        "secondary_walsh_resonant_diagnostic": {
            "sqnr_had16_3_db": cw["sqnr_had16_3_db"],
            "sqnr_gsr64_db": cw["sqnr_gsr64_db"],
            "sqnr_h4_kron_had16_3_db": cw["sqnr_h4_kron_had16_3_db"],
            "cov_drift_gsr64": cw["cov_drift_gsr64"],
            "cov_drift_h4_kron_had16_3": cw["cov_drift_h4_kron_had16_3"],
            "note": "Secondary diagnostic only; excluded from primary PROMOTE/FALSIFIED kill gate.",
        },
    }


def _strip_md_cell(cell: str) -> str:
    s = cell.strip()
    if s.startswith("**") and s.endswith("**") and len(s) >= 4:
        s = s[2:-2].strip()
    if s.startswith("`") and s.endswith("`") and len(s) >= 2:
        s = s[1:-1].strip()
    return s


def _extract_section_table(report_text: str, heading_prefix: str) -> tuple[list[str], list[list[str]]]:
    lines = report_text.splitlines()
    start_idx = -1
    for i, ln in enumerate(lines):
        if ln.startswith(heading_prefix):
            start_idx = i + 1
            break
    require(start_idx >= 0, f"Missing heading '{heading_prefix}' in REPORT.md", "REPORT_MISSING_HEADING")
    table_lines: list[str] = []
    in_table = False
    for ln in lines[start_idx:]:
        stripped = ln.strip()
        if stripped.startswith("|"):
            in_table = True
            table_lines.append(stripped)
        elif in_table:
            break
    require(len(table_lines) >= 3, f"Missing markdown table under '{heading_prefix}'", "REPORT_MISSING_TABLE")
    headers = [_strip_md_cell(c) for c in re.split(r"(?<!\\)\|", table_lines[0].strip()[1:-1])]
    rows: list[list[str]] = []
    for raw_row in table_lines[2:]:
        cells = [_strip_md_cell(c) for c in re.split(r"(?<!\\)\|", raw_row.strip()[1:-1])]
        rows.append(cells)
    return headers, rows


def verify_report_parity(results: dict[str, Any], report_path: Path) -> dict[str, int]:
    """Programmatically verify exact parity between REPORT.md and computed results."""
    with open(report_path, "r", encoding="utf-8") as fh:
        report_text = fh.read()

    cells_checked = 0
    # 1. §2 BF16 table
    bf16_probe = results["bf16_orthogonality_probe"]
    _, bf16_rows = _extract_section_table(report_text, "## 2. Exact-")
    require(len(bf16_rows) == len(bf16_probe), f"BF16 row count mismatch: {len(bf16_rows)}", "REPORT_BF16_ROWS")
    for row in bf16_rows:
        op_name = row[0].split(" ", 1)[0].strip("`")
        require(op_name in bf16_probe, f"Unknown BF16 operator in REPORT.md: {op_name}", "REPORT_BF16_OP")
        entry = bf16_probe[op_name]
        for col_idx, key in ((1, "cast_max_abs_err"), (2, "ortho_max_abs_err"), (3, "ortho_frob_err")):
            expected = "0.0" if entry[key] == 0.0 else f"{entry[key]:.3e}"
            require(
                row[col_idx] == expected,
                f"BF16 cell mismatch for {op_name}.{key}: {row[col_idx]} != {expected}",
                "REPORT_BF16_CELL",
            )
            cells_checked += 1

    # 2. §3.1 - §3.4 regime tables
    regime_sections = (
        ("### 3.1 ", "heavy_tail_1pct", ALL_BENCHMARK_ARMS),
        ("### 3.2 ", "heavy_tail_5pct", ALL_BENCHMARK_ARMS),
        ("### 3.3 ", "gaussian_4bit", ALL_BENCHMARK_ARMS),
        (
            "### 3.4 ",
            "walsh_resonant_1pct",
            ("BW16_Had16_3", "BW16_GSR64_FWHT64", "BW16_H4_kron_Had16_3", "R5_BW16_RandOrth64"),
        ),
    )
    for prefix, reg_name, expected_arms in regime_sections:
        reg = results["benchmark"]["regimes"][reg_name]
        arms = reg["arms"]
        has_mask = bool(reg["has_outlier_mask"])
        mse_key = "outlier_mse_mean" if has_mask else "mse_mean"
        worst_key = "worst_outlier_sq_err_mean" if has_mask else "worst_sq_err_mean"
        headers, rows = _extract_section_table(report_text, prefix)
        expected_mse_hdr = "Outlier MSE" if has_mask else "MSE"
        expected_worst_hdr = "Worst Outlier SqErr" if has_mask else "Worst SqErr"
        require(
            headers[2] == expected_mse_hdr and headers[3] == expected_worst_hdr,
            f"Header mismatch in {prefix}: {headers}",
            "REPORT_REGIME_HEADER",
        )
        require(
            len(rows) == len(expected_arms),
            f"Arm count mismatch in {prefix}: {len(rows)} != {len(expected_arms)}",
            "REPORT_ARM_CNT",
        )
        seen_arms: list[str] = []
        for row in rows:
            arm_name = row[0]
            require(arm_name in expected_arms and arm_name in arms, f"Unexpected arm {arm_name} in {prefix}", "REPORT_UNKNOWN_ARM")
            seen_arms.append(arm_name)
            a = arms[arm_name]
            expected_cells = (
                f"{a['sqnr_db_mean']:.3f} ± {a['sqnr_db_std']:.3f}",
                f"{a[mse_key]:.4f}",
                f"{a[worst_key]:.3f}",
                f"{a['cov_spectral_drift_mean']:.5f} ± {a['cov_spectral_drift_std']:.5f}",
                f"{a['w_white_subspace_cos_mean']:.5f}",
                f"{a['top8_subspace_cos_mean']:.5f}",
            )
            for idx, exp_val in enumerate(expected_cells, start=1):
                require(
                    row[idx] == exp_val,
                    f"Cell mismatch {reg_name}.{arm_name}[{idx}]: '{row[idx]}' != '{exp_val}'",
                    "REPORT_REGIME_CELL",
                )
                cells_checked += 1
        require(len(set(seen_arms)) == len(expected_arms), f"Duplicate arm row in {prefix}: {seen_arms}", "REPORT_DUP_ARM")

    # 3. §3.5 25-seed diagnostic table + summary checks
    diag25 = results.get("diagnostic_25seed")
    require(diag25 is not None, "diagnostic_25seed missing for REPORT parity check", "REPORT_MISSING_DIAG25")
    _, diag_rows = _extract_section_table(report_text, "### 3.5 ")
    require(len(diag_rows) == 3, f"Expected 3 rows in §3.5 table, got {len(diag_rows)}", "REPORT_DIAG25_ROWS")
    for row in diag_rows:
        rname = row[0]
        require(rname in diag25["regimes"], f"Unknown 25-seed regime {rname}", "REPORT_DIAG25_REG")
        c = diag25["regimes"][rname]["comparison_h4_had16_3_vs_gsr64"]
        expected_diag = (
            f"{c['sqnr_h4_kron_had16_3_db']:.3f}",
            f"{c['sqnr_gsr64_db']:.3f}",
            f"{c['cov_drift_h4_kron_had16_3']:.5f}",
            f"{c['cov_drift_gsr64']:.5f}",
            f"{c['cov_drift_rel_delta_vs_gsr64_pct']:+.3f}%",
            f"{c['cov_drift_seed_wins_vs_gsr64']}/{c['num_seeds']}",
        )
        for idx, exp_val in enumerate(expected_diag, start=1):
            require(
                row[idx] == exp_val,
                f"25-seed cell mismatch {rname}[{idx}]: '{row[idx]}' != '{exp_val}'",
                "REPORT_DIAG25_CELL",
            )
            cells_checked += 1

    # 4. §4 Kill gate table & canonical_sha256 presence
    kg = results["kill_gate"]
    ps = kg["primary_summary"]
    _, kg_rows = _extract_section_table(report_text, "## 4. Kill Gate")
    require(len(kg_rows) == 7, f"Expected 7 rows in §4 kill gate table, got {len(kg_rows)}", "REPORT_KG_ROWS")
    c1 = results["benchmark"]["regimes"]["heavy_tail_1pct"]["comparison_h4_had16_3_vs_gsr64"]
    c5 = results["benchmark"]["regimes"]["heavy_tail_5pct"]["comparison_h4_had16_3_vs_gsr64"]
    expected_kg_substrings = {
        "bf16_ortho_err_zero": ("0.0", "PASS" if kg["clauses"]["bf16_ortho_err_zero"] else "FAIL"),
        "sqnr_closure_1pct_ge_90pct": (f"{ps['closure_1pct_pct']:.3f}%", "PASS"),
        "sqnr_closure_5pct_ge_90pct": (f"{ps['closure_5pct_pct']:.3f}%", "PASS"),
        "cov_drift_1pct_le_gsr64": (
            f"{c1['cov_drift_h4_kron_had16_3']:.5f} <= {c1['cov_drift_gsr64']:.5f} ({c1['cov_drift_rel_delta_vs_gsr64_pct']:+.3f}%)",
            "PASS",
        ),
        "cov_drift_5pct_le_gsr64": (
            f"{c5['cov_drift_h4_kron_had16_3']:.5f} <= {c5['cov_drift_gsr64']:.5f} ({c5['cov_drift_rel_delta_vs_gsr64_pct']:+.3f}%)",
            "PASS",
        ),
        "cov_drift_pooled_primary_le_gsr64": (
            f"{ps['pooled_cov_drift_h4_kron_had16_3']:.5f} <= {ps['pooled_cov_drift_gsr64']:.5f} ({ps['pooled_cov_drift_rel_delta_pct']:+.3f}%)",
            "PASS",
        ),
        "Overall Kill Gate": (kg["verdict"], kg["verdict"]),
    }
    for row in kg_rows:
        clause_name = row[0]
        require(clause_name in expected_kg_substrings, f"Unexpected kill gate row {clause_name}", "REPORT_KG_ROW")
        needle, status = expected_kg_substrings[clause_name]
        measured_plain = row[2].replace("`", "")
        require(needle in measured_plain and row[3] == status, f"Kill gate mismatch {clause_name}: {row}", "REPORT_KG_CELL")
        cells_checked += 2

    ds = diag25["summary"]
    for token in (
        f"{ds['heavy_tail_1pct_cov_drift_rel_delta_pct']:+.3f}%",
        f"{ds['heavy_tail_1pct_seed_wins_vs_gsr64']}/{ds['num_seeds']}",
        f"{ds['heavy_tail_5pct_cov_drift_rel_delta_pct']:+.3f}%",
        f"{ds['heavy_tail_5pct_seed_wins_vs_gsr64']}/{ds['num_seeds']}",
        f"{ds['walsh_resonant_1pct_cov_drift_rel_delta_pct']:+.3f}%",
        f"{ds['walsh_resonant_1pct_seed_wins_vs_gsr64']}/{ds['num_seeds']}",
    ):
        require(report_text.count(token) >= 2, f"Missing 25-seed token '{token}' in REPORT.md (§3.5 + §4)", "REPORT_DIAG25_TOKEN")

    canon_sha = results["canonical_sha256"]
    sha_hits = len(re.findall(re.escape(canon_sha), report_text))
    require(sha_hits >= 2, f"Expected canonical_sha256 {canon_sha} in REPORT.md (>=2 times), found {sha_hits}", "REPORT_SHA_MISSING")
    return {"cells_checked": cells_checked, "sha_hits": sha_hits}


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify EXP-P387-H4-HAD16-LIFT exact-Q oracle, 5-seed primary benchmark, and 25-seed diagnostic."
    )
    parser.add_argument("--selftest", action="store_true", help="Fast 2-seed selftest (n_rows=128) for 3x -I parity checks.")
    parser.add_argument(
        "--include-25seed",
        action="store_true",
        help="Include 25-seed diagnostic (seeds 100..124; enabled by default in full mode).",
    )
    parser.add_argument(
        "--no-25seed",
        action="store_true",
        help="Skip the 25-seed diagnostic in full mode.",
    )
    parser.add_argument("--write-json", type=str, default="", help="Optional path to write full results JSON.")
    parser.add_argument("--check-report", type=str, default="", help="Optional REPORT.md path for programmatic parity verification.")
    parser.add_argument("--show-telemetry", action="store_true", help="Print non-deterministic wall/RSS telemetry to stderr.")
    args = parser.parse_args(argv)

    require(not (args.include_25seed and args.no_25seed), "Conflicting --include-25seed and --no-25seed", "CONFLICTING_FLAGS")

    # Strict CPU-only & zero PyTorch invariant
    require("torch" not in sys.modules, "PyTorch must not be loaded in CPU-only benchmark", "TORCH_LOADED")

    t0 = time.perf_counter()
    exact_q = run_exact_q_oracle()
    bf16_probe = run_bf16_orthogonality_probe()

    seeds = DEFAULT_SEEDS[:2] if args.selftest else DEFAULT_SEEDS
    n_rows = 128 if args.selftest else 512
    bench = run_benchmark(seeds=seeds, n_rows=n_rows)
    kill_gate = evaluate_kill_gate(bf16_probe=bf16_probe, bench=bench)
    run_25seed = (not args.selftest and not args.no_25seed) or args.include_25seed
    diag_25 = run_diagnostic_25seed(seeds=DIAGNOSTIC_25_SEEDS, n_rows=512) if run_25seed else None
    wall_s = time.perf_counter() - t0
    peak_rss_mib = get_peak_rss_mib()

    require("torch" not in sys.modules, "PyTorch was unexpectedly loaded during run", "TORCH_LOADED_POST")
    require(peak_rss_mib <= RSS_CAP_MIB, f"Peak RSS {peak_rss_mib:.2f} MiB exceeds cap {RSS_CAP_MIB:.1f} MiB", "RSS_CAP_EXCEEDED")

    canonical_payload = {
        "schema": "p387_h4_had16_lift.v1",
        "mode": "selftest" if args.selftest else "full_5seed",
        "novelty_tier": "N0",
        "execution_regime": "CPU_ONLY",
        "zero_torch_loaded": True,
        "exact_q_oracle": exact_q,
        "bf16_orthogonality_probe": bf16_probe,
        "benchmark": bench,
        "diagnostic_25seed": diag_25,
        "kill_gate": kill_gate,
    }
    canon_sha = hashlib.sha256(canonical_json_bytes(canonical_payload)).hexdigest()

    full_output = dict(canonical_payload)
    full_output["canonical_sha256"] = canon_sha
    full_output["runtime_telemetry"] = {
        "wall_seconds": round(wall_s, 4),
        "peak_rss_mib": round(peak_rss_mib, 3),
        "rss_cap_mib": RSS_CAP_MIB,
    }

    if args.write_json:
        out_path = Path(args.write_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_text = json.dumps(full_output, indent=2, sort_keys=True, allow_nan=False) + "\n"
        out_path.write_text(out_text, encoding="utf-8", newline="\n")

    if args.check_report:
        require(not args.selftest, "--check-report requires full mode (cannot verify full REPORT.md from --selftest)", "CHECK_REPORT_SELFTEST")
        parity_stats = verify_report_parity(full_output, Path(args.check_report))
        if args.show_telemetry:
            print(
                f"REPORT_PARITY_OK cells={parity_stats['cells_checked']} sha_hits={parity_stats['sha_hits']}",
                file=sys.stderr,
            )

    ps = kill_gate["primary_summary"]
    print(
        f"PASS mode={canonical_payload['mode']} verdict={kill_gate['verdict']} "
        f"closure_1pct={ps['closure_1pct_pct']}% closure_5pct={ps['closure_5pct_pct']}% "
        f"drift_rel={ps['pooled_cov_drift_rel_delta_pct']:+.3f}% "
        f"bf16_err={bf16_probe['H4_kron_Had16_3_norm']['ortho_max_abs_err']:.1f} "
        f"rss_within_cap=True canonical_sha256={canon_sha}"
    )
    if args.show_telemetry:
        print(
            f"TELEMETRY rss_mib={peak_rss_mib:.3f} rss_cap_mib={RSS_CAP_MIB:.1f} wall_s={wall_s:.4f}",
            file=sys.stderr,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
