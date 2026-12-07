#!/usr/bin/env python3
"""EXP-P387-BW16-HAD16: Exact-Q Algebraic Oracle & CPU Lattice Quantizer Benchmark.

Zero-shared-code independent verifier for the exact algebraic convergence between:
  - Unnormalized Walsh-Hadamard operators H_4, H_16 = H_4 (x) H_4, H_64 = H_4 (x) H_16
    and Sloane Class-III Had.16.3
  - First- and second-order Reed-Muller codes RM(1,4) = [16,5,8]_2 and RM(2,4) = [16,11,4]_2
  - GeoRefine's literal D_RM14_MASKS[32] decoder ambient lattice Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)
  - Dual Construction-A lattice Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)
  - True Barnes-Wall lattice BW_16^int = 2 D_16 + RM(1,4) (and dual tower 4 Z^16 + 2 RM(2,4) + RM(0,4))

Plus fast CPU-only synthetic quantizer benchmark (<= 100 MiB RAM, multi-seed) comparing:
  Z^16 (INT4), NVFP4 (E2M1), E_8^2, Lambda_A(RM(1,4)), BW_16^int, and Lambda_A(RM(2,4))
  across None, FWHT16, Sloane Had.16.3, and FWHT64 (GSR-64) rotations on Gaussian,
  heavy-tailed outlier, and Haar-orthogonal R5 null matrices.
"""

from __future__ import annotations

import os

# Default unset/empty BLAS/OpenMP thread pools to 1 BEFORE importing numpy so full
# 5-seed 3x -I runs stay deterministic and under the 100 MiB VmHWM budget with zero
# external env overrides (while honoring explicit non-empty external settings if set).
for _blas_env in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    if not os.environ.get(_blas_env):
        os.environ[_blas_env] = "1"

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import resource
import stat
import sys
import time
from typing import Any

import numpy as np

# Exact 32 uint16 masks from GeoRefine glc_uni_kernels.cu:11-16 & glc_uni_core.c:15-20
GEOREFINE_D_RM14_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x55AA, 0x33CC, 0x9966, 0x0FF0, 0xA55A, 0xC33C, 0x6996,
    0xFFFF, 0x5555, 0x3333, 0x9999, 0x0F0F, 0xA5A5, 0xC3C3, 0x6969,
    0x00FF, 0xAA55, 0xCC33, 0x6699, 0xF00F, 0x5AA5, 0x3CC3, 0x9669,
)

# Exact 16 row neg-sign masks of Sloane Class-III (Hall Class III) Had.16.3
SLOANE_HAD163_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

# NVFP4 E2M1 symmetric codebook values (15 unique levels across 16 4-bit codes including +-0)
NVFP4_E2M1_LEVELS = np.array(
    [-6.0, -4.0, -3.0, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0],
    dtype=np.float64,
)

# Exact vendored Apache-2.0 upstream metadata receipt from
# Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet @ 895215b92f8aefd9a408dbe64ff3b4a6dbdc6a31
# matching official upstream SHA256SUMS bit-for-bit.
SELENITE_REPO = "Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet"
SELENITE_COMMIT_SHA = "895215b92f8aefd9a408dbe64ff3b4a6dbdc6a31"
SELENITE_RECEIPT_RELPATH = "vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json"
SELENITE_RECEIPT_SHA256 = "6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a"
GEOREFINE_REPO = "Tsotchke-Corporation/GeoRefine"
GEOREFINE_COMMIT_SHA = "dde862b4e0d69da1a33f02e07cd6b8b6eda5421c"
GEOREFINE_CORE_C_SHA256 = "a7b7f07d61131e52b957640556c8b97b865feea841e58c86862bcb3c1fcf82e4"
GEOREFINE_KERNELS_CU_SHA256 = "08ed3175025651aaff0d4f2167611e91052eb7288d9034eef347f4df072c34dc"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(k not in out, f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite_const(token: str) -> Any:
    raise RuntimeError(f"VERIFICATION_FAILED: Non-finite JSON constant {token!r}")


def _read_regular_file_nofollow(base_dir: Path, rel_parts: tuple[str, ...]) -> bytes:
    """Read a regular file under base_dir with segment-by-segment O_NOFOLLOW checks."""
    _require(len(rel_parts) >= 1, "Empty relative path")
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    file_flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    dir_fd = os.open(str(base_dir), dir_flags)
    try:
        for seg in rel_parts[:-1]:
            _require(seg not in ("", ".", "..") and "/" not in seg, f"Invalid path segment: {seg!r}")
            nxt_fd = os.open(seg, dir_flags, dir_fd=dir_fd)
            os.close(dir_fd)
            dir_fd = nxt_fd
        leaf = rel_parts[-1]
        _require(leaf not in ("", ".", "..") and "/" not in leaf, f"Invalid filename: {leaf!r}")
        fd = os.open(leaf, file_flags, dir_fd=dir_fd)
        try:
            st_pre = os.fstat(fd)
            _require(stat.S_ISREG(st_pre.st_mode), f"Not a regular file: {leaf}")
            chunks: list[bytes] = []
            while True:
                blk = os.read(fd, 65536)
                if not blk:
                    break
                chunks.append(blk)
            st_post = os.fstat(fd)
            _require(
                stat.S_ISREG(st_post.st_mode) and st_pre.st_ino == st_post.st_ino and st_pre.st_dev == st_post.st_dev,
                f"File identity changed during read: {leaf}",
            )
            return b"".join(chunks)
        finally:
            os.close(fd)
    finally:
        os.close(dir_fd)


def _load_vendored_selenite_receipt() -> dict[str, Any]:
    """Load and cryptographically verify the vendored Apache-2.0 Selenite metadata receipt."""
    study_dir = Path(__file__).resolve().parent
    raw_bytes = _read_regular_file_nofollow(
        study_dir, ("vendor", "selenite_trackb_lossless_5p5bpw_sae64_receipt.json")
    )
    _require(b"\r" not in raw_bytes, "Vendored Selenite receipt contains CRLF")
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    _require(
        actual_sha == SELENITE_RECEIPT_SHA256,
        f"Vendored Selenite receipt SHA-256 mismatch: got {actual_sha}, expected {SELENITE_RECEIPT_SHA256}",
    )
    data = json.loads(
        raw_bytes.decode("utf-8"),
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_nonfinite_const,
    )
    _require(isinstance(data, dict), "Vendored Selenite receipt must be a JSON object")
    for req_key in ("avg_bpw_packed", "avg_bpw_parity_free", "text_gb_packed", "text_gb_parity_free", "method"):
        _require(req_key in data, f"Missing key {req_key!r} in vendored Selenite receipt")

    def _to_exact_frac(val: Any, key: str) -> Fraction:
        _require(
            type(val) in (int, float) and math.isfinite(float(val)),
            f"Expected finite number for {key}, got {val!r}",
        )
        return Fraction(str(val))

    packed_bpw = _to_exact_frac(data["avg_bpw_packed"], "avg_bpw_packed")
    pf_bpw = _to_exact_frac(data["avg_bpw_parity_free"], "avg_bpw_parity_free")
    text_gb_packed = _to_exact_frac(data["text_gb_packed"], "text_gb_packed")
    text_gb_pf = _to_exact_frac(data["text_gb_parity_free"], "text_gb_parity_free")
    bpw_diff = pf_bpw - packed_bpw
    text_gb_diff = text_gb_pf - text_gb_packed
    exact_parity_bpw = Fraction(1, 16)
    gap_vs_exact = exact_parity_bpw - bpw_diff
    _require(bpw_diff > 0 and text_gb_diff > 0, "Expected positive parity-free overhead in Selenite receipt")
    return {
        "upstream_repo": SELENITE_REPO,
        "upstream_commit_sha": SELENITE_COMMIT_SHA,
        "vendored_path": SELENITE_RECEIPT_RELPATH,
        "vendored_sha256": actual_sha,
        "vendored_bytes": len(raw_bytes),
        "georefine_repo": GEOREFINE_REPO,
        "georefine_commit_sha": GEOREFINE_COMMIT_SHA,
        "georefine_core_c_sha256": GEOREFINE_CORE_C_SHA256,
        "georefine_kernels_cu_sha256": GEOREFINE_KERNELS_CU_SHA256,
        "method": str(data["method"]),
        "avg_bpw_packed_exact": str(packed_bpw),
        "avg_bpw_parity_free_exact": str(pf_bpw),
        "bpw_diff_exact": str(bpw_diff),
        "bpw_diff_decimal": float(bpw_diff),
        "exact_index2_parity_bpw": str(exact_parity_bpw),
        "exact_index2_parity_decimal": float(exact_parity_bpw),
        "gap_vs_exact_1_16_bpw": str(gap_vs_exact),
        "gap_vs_exact_1_16_decimal": float(gap_vs_exact),
        "text_gb_packed_exact": str(text_gb_packed),
        "text_gb_parity_free_exact": str(text_gb_pf),
        "text_gb_diff_exact": str(text_gb_diff),
        "text_mb_diff_decimal": float(text_gb_diff * 1000),
        "attribution_note": (
            "Observed 0.0623 bpw (+0.2094 GB = +209.4 MB on text weights) is consistent with "
            "the 1/16 = 0.0625 bpw index-2 parity bit (0.0002 bpw / 0.32% residual within "
            "4-decimal receipt rounding, unquantized-tensor weighting, and entropy-coding granularity)."
        ),
    }


# =============================================================================
# Part 1: Pure Exact-Q (int / fractions.Fraction) Algebraic Oracle
# =============================================================================

def _kron_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    out: list[list[int]] = []
    for ra in a:
        for rb in b:
            row: list[int] = []
            for va in ra:
                for vb in rb:
                    row.append(va * vb)
            out.append(row)
    return out


def _matmul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    m = len(b[0])
    k_dim = len(b)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(k_dim):
            aik = ai[k]
            if aik:
                bk = b[k]
                for j in range(m):
                    oi[j] += aik * bk[j]
    return out


def _transpose_int(a: list[list[int]]) -> list[list[int]]:
    return [[a[r][c] for r in range(len(a))] for c in range(len(a[0]))]


def _matvec_int(a: list[list[int]], x: list[int]) -> list[int]:
    return [sum(ai * xi for ai, xi in zip(row, x)) for row in a]


def _fwht_exact_int(x: list[int]) -> list[int]:
    """Exact unnormalized integer Fast Walsh-Hadamard Transform (power-of-2 length)."""
    n = len(x)
    _require(n > 0 and (n & (n - 1)) == 0, f"FWHT length must be power of 2, got {n}")
    v = list(x)
    step = 1
    while step < n:
        for i in range(0, n, step * 2):
            for j in range(i, i + step):
                a = v[j]
                b = v[j + step]
                v[j] = a + b
                v[j + step] = a - b
        step *= 2
    return v


def _det_fraction(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Q via pivoting Gaussian elimination (zero floats)."""
    n = len(mat)
    m = [list(row) for row in mat]
    sign = Fraction(1, 1)
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if m[row][col] != 0:
                piv = row
                break
        if piv == -1:
            return Fraction(0, 1)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pv = m[col][col]
        for row in range(col + 1, n):
            factor = m[row][col] / pv
            if factor != 0:
                for j in range(col, n):
                    m[row][j] -= factor * m[col][j]
    det = sign
    for i in range(n):
        det *= m[i][i]
    return det


def _solve_linear_fraction(a: list[list[Fraction]], rhs: list[list[Fraction]]) -> list[list[Fraction]]:
    """Solve A X = RHS exactly over Q (Gauss-Jordan)."""
    n = len(a)
    k_cols = len(rhs[0])
    aug = [list(a[i]) + list(rhs[i]) for i in range(n)]
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        _require(piv != -1, "Singular matrix in exact Q linear solve")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + k_cols):
            aug[col][j] /= pv
        for row in range(n):
            if row != col and aug[row][col] != 0:
                factor = aug[row][col]
                for j in range(col, n + k_cols):
                    aug[row][j] -= factor * aug[col][j]
    return [row[n:] for row in aug]


def _bits_from_mask16(mask: int) -> tuple[int, ...]:
    return tuple((mask >> j) & 1 for j in range(16))


def _mask16_from_bits(bits: tuple[int, ...]) -> int:
    m = 0
    for j, b in enumerate(bits):
        if b & 1:
            m |= (1 << j)
    return m


def _build_rm_codes() -> tuple[list[int], list[int]]:
    """Construct RM(1,4) (32 codewords) and RM(2,4) = RM(1,4)^perp (2048 codewords) as 16-bit ints."""
    gens_rm14 = [
        0xAAAA,  # x0
        0xCCCC,  # x1
        0xF0F0,  # x2
        0xFF00,  # x3
        0xFFFF,  # 1
    ]
    rm14: list[int] = []
    for u in range(32):
        cw = 0
        for g_idx, g_mask in enumerate(gens_rm14):
            if (u >> g_idx) & 1:
                cw ^= g_mask
        rm14.append(cw)
    _require(len(set(rm14)) == 32, "RM(1,4) must have 32 distinct codewords")

    # RM(2,4) = dual of RM(1,4) = {b in F_2^16 : popcount(b & g) % 2 == 0 for all 5 generators}
    rm24: list[int] = []
    for x in range(1 << 16):
        ok = True
        for g_mask in gens_rm14:
            if ((x & g_mask).bit_count() & 1) != 0:
                ok = False
                break
        if ok:
            rm24.append(x)
    _require(len(rm24) == 2048, f"RM(2,4) must have 2048 codewords, got {len(rm24)}")
    return rm14, rm24


def _weight_enumerator(codewords: list[int]) -> dict[int, int]:
    counts: dict[int, int] = {}
    for cw in codewords:
        w = cw.bit_count()
        counts[w] = counts.get(w, 0) + 1
    return dict(sorted(counts.items()))


def _exact_lattice_bases(rm24_set: set[int] | None = None) -> dict[str, list[list[Fraction]]]:
    """Construct exact 16x16 row bases over Q for all 7 lattices in the 16D hierarchy."""
    # 1. Z^16
    b_z16 = [[Fraction(1 if i == j else 0) for j in range(16)] for i in range(16)]

    # 2. D_16 = {z in Z^16 : sum(z) even}
    b_d16 = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    b_d16[0][0] = Fraction(2)
    for i in range(1, 16):
        b_d16[i][0] = Fraction(1)
        b_d16[i][i] = Fraction(1)

    # 3. Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)
    # 5 generators of RM(1,4) in systematic pivot order on columns {0, 1, 2, 4, 8}
    # Pivot 0: 1 (0xFFFF), Pivot 1: x0 (0xAAAA), Pivot 2: x1 (0xCCCC), Pivot 4: x2 (0xF0F0), Pivot 8: x3 (0xFF00)
    # Using row-reduced basis over Z: rows for pivot cols are RM(1,4) generators, remaining 11 cols are 2*e_j
    rm14_gens = [0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
    pivots_rm14 = [0, 1, 2, 4, 8]
    b_rm14_a: list[list[Fraction]] = []
    for mask in rm14_gens:
        b_rm14_a.append([Fraction((mask >> j) & 1) for j in range(16)])
    for j in range(16):
        if j not in pivots_rm14:
            b_rm14_a.append([Fraction(2 if k == j else 0) for k in range(16)])

    # 4. E_8 (+) E_8 (unimodular standard scale: vol = 1, d_min^2 = 2)
    e8_rows = [
        [2, 0, 0, 0, 0, 0, 0, 0],
        [-1, 1, 0, 0, 0, 0, 0, 0],
        [0, -1, 1, 0, 0, 0, 0, 0],
        [0, 0, -1, 1, 0, 0, 0, 0],
        [0, 0, 0, -1, 1, 0, 0, 0],
        [0, 0, 0, 0, -1, 1, 0, 0],
        [0, 0, 0, 0, 0, -1, 1, 0],
        [Fraction(1, 2)] * 8,
    ]
    b_e8x2: list[list[Fraction]] = []
    for r in e8_rows:
        b_e8x2.append([Fraction(v) for v in r] + [Fraction(0)] * 8)
    for r in e8_rows:
        b_e8x2.append([Fraction(0)] * 8 + [Fraction(v) for v in r])

    # 5. Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)
    # 11 generators of RM(2,4): 1, x0, x1, x2, x3, x0x1, x0x2, x0x3, x1x2, x1x3, x2x3
    # Non-pivot cols (check positions for standard RM(2,4) RREF): compute exact RREF over GF(2)
    def _monomial_mask(bits_idx: tuple[int, ...]) -> int:
        m = 0
        for j in range(16):
            ok = True
            for b in bits_idx:
                if ((j >> b) & 1) == 0:
                    ok = False
                    break
            if ok:
                m |= (1 << j)
        return m

    rm24_raw = [
        _monomial_mask(()),
        _monomial_mask((0,)), _monomial_mask((1,)), _monomial_mask((2,)), _monomial_mask((3,)),
        _monomial_mask((0, 1)), _monomial_mask((0, 2)), _monomial_mask((0, 3)),
        _monomial_mask((1, 2)), _monomial_mask((1, 3)), _monomial_mask((2, 3)),
    ]
    # GF(2) RREF to get exact 11 pivot columns
    rref = list(rm24_raw)
    piv_cols: list[int] = []
    row_idx = 0
    for col in range(16):
        found = -1
        for r in range(row_idx, len(rref)):
            if (rref[r] >> col) & 1:
                found = r
                break
        if found != -1:
            rref[row_idx], rref[found] = rref[found], rref[row_idx]
            for r in range(len(rref)):
                if r != row_idx and ((rref[r] >> col) & 1):
                    rref[r] ^= rref[row_idx]
            piv_cols.append(col)
            row_idx += 1
    _require(len(piv_cols) == 11, f"RM(2,4) rank must be 11, got {len(piv_cols)}")
    if rm24_set is not None:
        # Exhaustively verify the 11 RREF monomial rows generate the exact 2048-word RM(2,4) dual code
        rref_span: set[int] = set()
        for mask_idx in range(1 << 11):
            cw = 0
            for b_idx in range(11):
                if (mask_idx >> b_idx) & 1:
                    cw ^= rref[b_idx]
            rref_span.add(cw)
        _require(len(rref_span) == 2048 and rref_span == rm24_set, "RREF RM(2,4) monomial basis does not span RM(2,4)")
    b_rm24_a: list[list[Fraction]] = []
    for mask in rref:
        b_rm24_a.append([Fraction((mask >> j) & 1) for j in range(16)])
    for j in range(16):
        if j not in piv_cols:
            b_rm24_a.append([Fraction(2 if k == j else 0) for k in range(16)])

    # 6. True Barnes-Wall BW_16^int = 2 D_16 + RM(1,4)
    # Start from RM(1,4) 5 generators (all have sum = 0 mod 4 and lie in BW_16^int),
    # plus 10 vectors (2 e_j + 2 e_15) for non-pivot j in non_pivs[:-1], plus 4 e_15!
    # Check: non_pivs has 11 elements; index of 2 D_16 inside 2 Z^16 is 2 -> det = 2 * 2^11 = 2^12!
    non_pivs_rm14 = [j for j in range(16) if j not in pivots_rm14]
    _require(len(non_pivs_rm14) == 11, "Expected 11 non-pivot columns for RM(1,4)")
    anchor = non_pivs_rm14[-1]  # col 15
    b_bw16: list[list[Fraction]] = []
    for mask in rm14_gens:
        b_bw16.append([Fraction((mask >> j) & 1) for j in range(16)])
    for j in non_pivs_rm14[:-1]:
        b_bw16.append([Fraction(2 if k in (j, anchor) else 0) for k in range(16)])
    b_bw16.append([Fraction(4 if k == anchor else 0) for k in range(16)])

    # 7. Dual 2-level RM(2,4) tower M' = 4 Z^16 + 2 RM(2,4) + RM(0,4) = 4 * (BW_16^int)^*
    # Since RM(0,4) = {0, 1} and 1 in RM(2,4): replace the all-ones row (2*1) in 2*Lambda_A(RM(2,4))
    # by 1 (0xFFFF)! Check: 1 is in RM(2,4) row span (specifically pivot 0 in RREF?), wait:
    # Let's build exact basis of 2*Lambda_A(RM(2,4)) + {0, 1}:
    # All 11 RREF rows of RM(2,4) have sum 1 on some subset; note 1 = XOR of all RREF rows whose
    # non-pivot/pivot parity gives 0xFFFF. Specifically, find the subset of rref rows XORing to 0xFFFF:
    ones_combo: list[int] = []
    for idx_p, col in enumerate(piv_cols):
        ones_combo.append(idx_p)
    xor_check = 0
    for idx_p in ones_combo:
        xor_check ^= rref[idx_p]
    _require(xor_check == 0xFFFF, "All-ones vector must be XOR of all 11 RREF rows of RM(2,4)")
    # Replacing row 0 of 2*rref by 1 (0xFFFF) halves covolume from 2^16 * 2^5 = 2^21 to 2^20!
    b_dual_tower: list[list[Fraction]] = [[Fraction(1) for _ in range(16)]]
    for mask in rref[1:]:
        b_dual_tower.append([Fraction(2 * ((mask >> j) & 1)) for j in range(16)])
    for j in range(16):
        if j not in piv_cols:
            b_dual_tower.append([Fraction(4 if k == j else 0) for k in range(16)])

    return {
        "Z16": b_z16,
        "D16": b_d16,
        "LambdaA_RM14": b_rm14_a,
        "E8xE8": b_e8x2,
        "LambdaA_RM24": b_rm24_a,
        "BW16_int": b_bw16,
        "DualTower_4BW16star": b_dual_tower,
    }


def _dot_q(a: list[Fraction], b: list[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def _matmul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    m = len(b[0])
    k_dim = len(b)
    out = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(k_dim):
            aik = ai[k]
            if aik:
                bk = b[k]
                for j in range(m):
                    oi[j] += aik * bk[j]
    return out


def _round_nearest_q(q: Fraction) -> int:
    """Exact nearest integer to rational q (half-up tie break)."""
    num, den = q.numerator, q.denominator
    return (2 * num + den) // (2 * den)


def _gram_schmidt_q(
    basis: list[list[Fraction]],
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[Fraction]]:
    """Exact rational Gram-Schmidt orthogonalization B = mu * B* (zero floats)."""
    n = len(basis)
    dim = len(basis[0])
    bstar: list[list[Fraction]] = []
    mu = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    d: list[Fraction] = []
    for i in range(n):
        vec = list(basis[i])
        for j in range(i):
            c = _dot_q(basis[i], bstar[j]) / d[j]
            mu[i][j] = c
            if c != 0:
                bj = bstar[j]
                vec = [vec[m] - c * bj[m] for m in range(dim)]
        norm_sq = _dot_q(vec, vec)
        _require(norm_sq > 0, f"Degenerate Gram-Schmidt vector at row {i}")
        bstar.append(vec)
        d.append(norm_sq)
    return bstar, mu, d


def _lll_reduce_q(
    basis: list[list[Fraction]],
    delta: Fraction = Fraction(99, 100),
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[Fraction]]:
    """Exact rational LLL reduction with verified unimodular transform U (|det U| == 1)."""
    n = len(basis)
    dim = len(basis[0])
    b = [list(row) for row in basis]
    u = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    bstar, mu, d = _gram_schmidt_q(b)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = _round_nearest_q(mu[k][j])
                if q != 0:
                    b[k] = [b[k][m] - q * b[j][m] for m in range(dim)]
                    u[k] = [u[k][m] - q * u[j][m] for m in range(n)]
                    bstar, mu, d = _gram_schmidt_q(b)
        if d[k] >= (delta - mu[k][k - 1] ** 2) * d[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            u[k], u[k - 1] = u[k - 1], u[k]
            bstar, mu, d = _gram_schmidt_q(b)
            k = max(k - 1, 1)

    # Self-verify unimodularity and exact lattice preservation B_lll == U * B
    _require(all(val.denominator == 1 for row in u for val in row), "LLL transform U not integral")
    _require(abs(_det_fraction(u)) == Fraction(1), "LLL transform U not unimodular")
    _require(_matmul_q(u, basis) == b, "LLL basis != U * B")
    # Verify Gram-Schmidt orthogonality and reconstruction B_lll == mu * B*
    for i in range(n):
        for j in range(i):
            _require(_dot_q(bstar[i], bstar[j]) == 0, f"Gram-Schmidt non-orthogonal ({i}, {j})")
        recon = [sum((mu[i][j] * bstar[j][m] for j in range(i + 1)), Fraction(0)) for m in range(dim)]
        _require(recon == b[i], f"Gram-Schmidt reconstruction mismatch at row {i}")
    return b, mu, d


def _exact_int_interval_for_sq(center: Fraction, rhs: Fraction) -> tuple[int, int]:
    """Return exact (lo, hi) integer bounds for all ck in Z with (ck + center)^2 <= rhs."""
    if rhs < 0:
        return 1, 0
    num = center.numerator
    den = center.denominator
    limit_sq = (rhs.numerator * den * den) // rhs.denominator
    rad = math.isqrt(limit_sq)
    lo = (-rad - num + den - 1) // den
    hi = (rad - num) // den
    while lo <= hi and (lo + center) ** 2 > rhs:
        lo += 1
    while lo <= hi and (hi + center) ** 2 > rhs:
        hi -= 1
    _require((lo - 1 + center) ** 2 > rhs, "Fincke-Pohst lower bound not tight")
    _require((hi + 1 + center) ** 2 > rhs, "Fincke-Pohst upper bound not tight")
    if lo <= hi:
        _require((lo + center) ** 2 <= rhs and (hi + center) ** 2 <= rhs, "Fincke-Pohst interval interior invalid")
    return lo, hi


def _exact_fincke_pohst_min_shell(
    b_lll: list[list[Fraction]],
    mu: list[list[Fraction]],
    d: list[Fraction],
) -> tuple[Fraction, int, int, list[Fraction]]:
    """Exhaustive exact-Q Fincke-Pohst shortest-vector & minimal-shell enumeration (zero floats).

    Returns (d_min_sq, kissing_number, nodes_visited, witness_vector).
    """
    n = len(b_lll)
    dim = len(b_lll[0])
    min_norm = min(_dot_q(row, row) for row in b_lll)
    count_half = 0
    nodes = 0
    witness_c: list[int] | None = None
    c = [0] * n

    def _rec(k: int, cur_norm: Fraction, has_nonzero: bool) -> None:
        nonlocal min_norm, count_half, nodes, witness_c
        nodes += 1
        if k < 0:
            if has_nonzero:
                if cur_norm < min_norm:
                    min_norm = cur_norm
                    count_half = 1
                    witness_c = list(c)
                elif cur_norm == min_norm:
                    count_half += 1
                    if witness_c is None:
                        witness_c = list(c)
            return
        shift = Fraction(0)
        for j in range(k + 1, n):
            cj = c[j]
            if cj != 0:
                mjk = mu[j][k]
                if mjk != 0:
                    shift += mjk * cj
        rem = min_norm - cur_norm
        lo, hi = _exact_int_interval_for_sq(shift, rem / d[k])
        if not has_nonzero:
            # Break +/- symmetry cleanly: highest-index nonzero coordinate must be > 0
            lo = max(lo, 0)
        for ck in range(lo, hi + 1):
            val = ck + shift
            next_norm = cur_norm + d[k] * val * val
            if next_norm > min_norm:
                continue
            c[k] = ck
            _rec(k - 1, next_norm, has_nonzero or (ck != 0))
        c[k] = 0

    _rec(n - 1, Fraction(0), False)
    _require(witness_c is not None and count_half > 0, "Fincke-Pohst found no nonzero minimal vector")
    assert_wc = witness_c if witness_c is not None else [0] * n
    witness_v = [sum((assert_wc[i] * b_lll[i][m] for i in range(n)), Fraction(0)) for m in range(dim)]
    _require(_dot_q(witness_v, witness_v) == min_norm, "Fincke-Pohst witness norm mismatch")
    return min_norm, 2 * count_half, nodes, witness_v


def _exact_cvp_prove_optimal(
    b_lll: list[list[Fraction]],
    mu: list[list[Fraction]],
    d: list[Fraction],
    x_q: list[Fraction],
    cand_dist_sq: Fraction,
) -> tuple[bool, Fraction, int]:
    """Exact-Q Fincke-Pohst CVP branch-and-bound ground-truth optimality verifier.

    Searches ALL integer coordinate vectors c in Z^n for any lattice point v = c * B_lll
    strictly closer to x_q than cand_dist_sq. Returns (found_strictly_better, best_dist_sq, nodes).
    """
    n = len(b_lll)
    bt = [[b_lll[r][col] for r in range(n)] for col in range(n)]
    t_col = _solve_linear_fraction(bt, [[val] for val in x_q])
    t = [row[0] for row in t_col]
    best_sq = cand_dist_sq
    found_better = False
    nodes = 0
    diff_c = [Fraction(0)] * n

    def _rec(k: int, cur_norm: Fraction) -> None:
        nonlocal best_sq, found_better, nodes
        nodes += 1
        if k < 0:
            if cur_norm < best_sq:
                best_sq = cur_norm
                found_better = True
            return
        shift = -t[k]
        for j in range(k + 1, n):
            dj = diff_c[j]
            if dj != 0:
                mjk = mu[j][k]
                if mjk != 0:
                    shift += mjk * dj
        rem = best_sq - cur_norm
        if rem <= 0:
            return
        lo, hi = _exact_int_interval_for_sq(shift, rem / d[k])
        order = sorted(range(lo, hi + 1), key=lambda ck: abs(ck + shift))
        for ck in order:
            val = ck + shift
            next_norm = cur_norm + d[k] * val * val
            if next_norm >= best_sq:
                continue
            diff_c[k] = ck - t[k]
            _rec(k - 1, next_norm)

    _rec(n - 1, Fraction(0))
    return found_better, best_sq, nodes


def run_exact_q_oracle() -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Run all exact int / Fraction algebraic theorems and exhaustive Fincke-Pohst shell search."""
    h2 = [[1, 1], [1, -1]]
    h4 = _kron_int(h2, h2)
    h16 = _kron_int(h4, h4)
    h64 = _kron_int(h4, h16)

    # 1. Orthogonality H_n * H_n^T = n * I_n for n in {4, 16, 64}
    for n, hmat in ((4, h4), (16, h16), (64, h64)):
        _require(_transpose_int(hmat) == hmat, f"H_{n} must be symmetric")
        prod = _matmul_int(hmat, _transpose_int(hmat))
        expected = [[n if i == j else 0 for j in range(n)] for i in range(n)]
        _require(prod == expected, f"H_{n} * H_{n}^T != {n} * I_{n}")

    # Exact Parseval & FWHT butterfly equivalence over exact integers
    x16 = [3, -5, 2, 7, -1, 0, 4, -6, 8, -2, 1, -3, 5, -4, 2, 9]
    hx16_dense = _matvec_int(h16, x16)
    hx16_fwht = _fwht_exact_int(x16)
    _require(hx16_dense == hx16_fwht, "FWHT16 mismatch vs dense H_16")
    _require(sum(v * v for v in hx16_fwht) == 16 * sum(v * v for v in x16), "H_16 Parseval failed")

    x64 = [((k * 17 + 5) % 13) - 6 for k in range(64)]
    hx64_dense = _matvec_int(h64, x64)
    hx64_fwht = _fwht_exact_int(x64)
    _require(hx64_dense == hx64_fwht, "FWHT64 mismatch vs dense H_64")
    _require(sum(v * v for v in hx64_fwht) == 64 * sum(v * v for v in x64), "H_64 Parseval failed")

    # 2. Sloane Had.16.3 exact orthogonality & RM membership check
    had163 = [[-1 if ((mask >> c) & 1) else 1 for c in range(16)] for mask in SLOANE_HAD163_NEG_MASKS]
    had163_prod = _matmul_int(had163, _transpose_int(had163))
    expected_16 = [[16 if i == j else 0 for j in range(16)] for i in range(16)]
    _require(had163_prod == expected_16, "Sloane Had.16.3 not orthogonal")
    had163_x = _matvec_int(had163, x16)
    _require(sum(v * v for v in had163_x) == 16 * sum(v * v for v in x16), "Had.16.3 Parseval failed")

    # 3. RM(1,4) & RM(2,4) exact codes, weight enumerators, MacWilliams duality, GeoRefine bijection
    rm14, rm24 = _build_rm_codes()
    rm14_set = set(rm14)
    rm24_set = set(rm24)
    _require(rm14_set.issubset(rm24_set), "RM(1,4) must be subset of RM(2,4)")

    # Check exact bijection +- rows(H_16) <-> RM(1,4) <-> GeoRefine D_RM14_MASKS[32]
    signed_h16_masks: list[int] = []
    for r in range(16):
        bits = tuple((1 - h16[r][j]) // 2 for j in range(16))
        signed_h16_masks.append(_mask16_from_bits(bits))
    for r in range(16):
        bits = tuple((1 - (-h16[r][j])) // 2 for j in range(16))
        signed_h16_masks.append(_mask16_from_bits(bits))
    _require(signed_h16_masks == rm14, "+- rows(H_16) != RM(1,4) in natural order")
    _require(list(GEOREFINE_D_RM14_MASKS) == rm14, "GeoRefine D_RM14_MASKS != RM(1,4)")

    # GF(2) linearity & self-orthogonality of RM(1,4)
    for a in rm14:
        for b in rm14:
            _require((a ^ b) in rm14_set, "RM(1,4) not XOR-closed")
            _require(((a & b).bit_count() & 1) == 0, "RM(1,4) not self-orthogonal")

    # Where do Sloane Had.16.3 rows sit relative to RM(1,4) and RM(2,4)?
    had163_in_rm14 = [r for r, m in enumerate(SLOANE_HAD163_NEG_MASKS) if m in rm14_set]
    had163_in_rm24 = [r for r, m in enumerate(SLOANE_HAD163_NEG_MASKS) if m in rm24_set]
    _require(had163_in_rm14 == list(range(9)), "Expected Had.16.3 rows 0..8 in RM(1,4)")
    _require(had163_in_rm24 == list(range(16)), "Expected all 16 Had.16.3 rows in RM(2,4)")

    we_rm14 = _weight_enumerator(rm14)
    we_rm24 = _weight_enumerator(rm24)
    _require(we_rm14 == {0: 1, 8: 30, 16: 1}, f"Unexpected RM(1,4) WE: {we_rm14}")
    _require(
        we_rm24 == {0: 1, 4: 140, 6: 448, 8: 870, 10: 448, 12: 140, 16: 1},
        f"Unexpected RM(2,4) WE: {we_rm24}",
    )

    # Exact MacWilliams identity in Q: W_{RM(2,4)}(x, y) = (1/32) W_{RM(1,4)}(x+y, x-y)
    for x_q, y_q in ((Fraction(3, 1), Fraction(2, 1)), (Fraction(5, 3), Fraction(-7, 4))):
        lhs = sum(Fraction(cnt) * (x_q ** (16 - w)) * (y_q ** w) for w, cnt in we_rm24.items())
        rhs = Fraction(1, 32) * sum(
            Fraction(cnt) * ((x_q + y_q) ** (16 - w)) * ((x_q - y_q) ** w)
            for w, cnt in we_rm14.items()
        )
        _require(lhs == rhs, f"MacWilliams duality failed at ({x_q}, {y_q})")

    # 4. Exact lattice parameters, determinants, and exhaustive Fincke-Pohst d_min^2 & tau search
    bases = _exact_lattice_bases(rm24_set=rm24_set)
    expected_specs: dict[str, dict[str, Any]] = {
        "Z16": {"vol": Fraction(1), "d_min_sq": Fraction(1), "kissing": 32},
        "LambdaA_RM14": {"vol": Fraction(2 ** 11), "d_min_sq": Fraction(4), "kissing": 32},
        "D16": {"vol": Fraction(2), "d_min_sq": Fraction(2), "kissing": 480},
        "E8xE8": {"vol": Fraction(1), "d_min_sq": Fraction(2), "kissing": 480},
        "LambdaA_RM24": {"vol": Fraction(2 ** 5), "d_min_sq": Fraction(4), "kissing": 2272},
        "BW16_int": {"vol": Fraction(2 ** 12), "d_min_sq": Fraction(8), "kissing": 4320},
        "DualTower_4BW16star": {"vol": Fraction(2 ** 20), "d_min_sq": Fraction(16), "kissing": 4320},
    }

    # Cross-check combinatorial kissing counts from RM(1,4) and RM(2,4) codewords
    kiss_rm14_a = 2 * 16  # only +-2 e_j at norm^2 = 4 (nonzero cosets have norm^2 >= 8)
    kiss_rm24_a = 2 * 16 + we_rm24[4] * (2 ** 4)  # 32 + 140 * 16 = 2272
    kiss_bw16 = (16 * 15 // 2) * 4 + we_rm14[8] * (2 ** 7)  # 480 + 30 * 128 = 4320
    kiss_dual_tower = kiss_rm24_a + len(rm24)  # 2272 + 2048 = 4320
    _require(kiss_rm14_a == 32 and kiss_rm24_a == 2272 and kiss_bw16 == 4320 and kiss_dual_tower == 4320,
             "Combinatorial kissing count mismatch")

    # Verify every generator row of BW16_int satisfies BW_16 membership (mod 2 in RM(1,4) and sum % 4 == 0)
    for row in bases["BW16_int"]:
        int_row = [int(v) for v in row]
        _require(all(Fraction(iv) == rv for iv, rv in zip(int_row, row)), "BW16_int basis not integral")
        mod_mask = _mask16_from_bits(tuple(iv & 1 for iv in int_row))
        _require(mod_mask in rm14_set, "BW16_int basis row mod 2 not in RM(1,4)")
        _require(sum(int_row) % 4 == 0, "BW16_int basis row sum != 0 mod 4")

    # Verify exact duality: B_BW16 * B_DualTower^T in 4 * Z^{16x16}
    b_bw = bases["BW16_int"]
    b_dt = bases["DualTower_4BW16star"]
    for i in range(16):
        for j in range(16):
            ip = sum(b_bw[i][k] * b_dt[j][k] for k in range(16))
            _require(ip.denominator == 1 and (ip.numerator % 4) == 0, "Dual tower inner product not 0 mod 4")

    lattice_table: dict[str, dict[str, Any]] = {}
    lll_cache: dict[str, dict[str, Any]] = {}
    for name, spec in expected_specs.items():
        b_mat = bases[name]
        det_b = abs(_det_fraction(b_mat))
        _require(det_b == spec["vol"], f"{name} vol mismatch: got {det_b}, expected {spec['vol']}")
        b_lll, mu_lll, d_lll = _lll_reduce_q(b_mat)
        d2, tau_found, fp_nodes, min_witness = _exact_fincke_pohst_min_shell(b_lll, mu_lll, d_lll)
        _require(d2 == spec["d_min_sq"], f"{name} Fincke-Pohst d_min^2 mismatch: got {d2}, expected {spec['d_min_sq']}")
        _require(
            tau_found == spec["kissing"],
            f"{name} Fincke-Pohst kissing mismatch: got {tau_found}, expected {spec['kissing']}",
        )
        lll_cache[name] = {
            "basis": b_mat,
            "b_lll": b_lll,
            "mu": mu_lll,
            "d": d_lll,
            "d_min_sq": d2,
            "kissing": tau_found,
            "min_witness": min_witness,
        }
        gamma16 = (d2 ** 16) / (det_b ** 2)
        center_density = (d2 ** 8) / (Fraction(4 ** 8) * det_b)
        coding_gain_db = 10.0 * math.log10(float(gamma16)) / 16.0
        lattice_table[name] = {
            "vol_exact": str(det_b),
            "det_gram_exact": str(det_b ** 2),
            "d_min_sq_exact": str(d2),
            "kissing_number": tau_found,
            "min_shell_verification": "exact_q_lll_fincke_pohst",
            "fincke_pohst_nodes": fp_nodes,
            "gamma16_exact": str(gamma16),
            "gamma_approx": round(float(gamma16) ** (1.0 / 16.0), 8),
            "nominal_coding_gain_db": round(coding_gain_db, 6),
            "center_density_exact": str(center_density),
        }

    # R5 negative control on Fincke-Pohst minimal-shell enumerator: stretch axis 0 of Z^16 by 2 -> tau drops 32 -> 30
    b_z16_stretched = [list(row) for row in bases["Z16"]]
    b_z16_stretched[0][0] = Fraction(2)
    b_st_lll, mu_st, d_st = _lll_reduce_q(b_z16_stretched)
    d2_st, tau_st, _, _ = _exact_fincke_pohst_min_shell(b_st_lll, mu_st, d_st)
    _require(d2_st == Fraction(1) and tau_st == 30, f"Fincke-Pohst R5 control failed: d2={d2_st}, tau={tau_st}")

    # Cross-check combinatorial RM formulas against Fincke-Pohst enumerated kissing numbers
    _require(
        lattice_table["LambdaA_RM14"]["kissing_number"] == kiss_rm14_a
        and lattice_table["LambdaA_RM24"]["kissing_number"] == kiss_rm24_a
        and lattice_table["BW16_int"]["kissing_number"] == kiss_bw16
        and lattice_table["DualTower_4BW16star"]["kissing_number"] == kiss_dual_tower,
        "Fincke-Pohst vs RM combinatorial kissing mismatch",
    )

    # 5. Exact Q_16 = (1/4) H_16 automorphism on BW16_int vs breaking Lambda_A(RM(1,4)) & Had.16.3 test
    # Row vectors: v -> v * Q_16^T. Solve U * B_BW = B_BW * Q_16^T  <=>  B_BW^T * U^T = Q_16 * B_BW^T
    b_bw_t = [[b_bw[r][c] for r in range(16)] for c in range(16)]
    q16_frac = [[Fraction(h16[r][c], 4) for c in range(16)] for r in range(16)]
    rhs_bw = [
        [sum(q16_frac[r][k] * b_bw_t[k][c] for k in range(16)) for c in range(16)]
        for r in range(16)
    ]
    u_t = _solve_linear_fraction(b_bw_t, rhs_bw)
    _require(all(val.denominator == 1 for row in u_t for val in row), "Q_16(BW16) transform not integral!")
    det_u = abs(_det_fraction(u_t))
    _require(det_u == Fraction(1), f"Q_16(BW16) unimodular det != 1, got {det_u}")

    # Test Q_16 on Lambda_A(RM(1,4)) via 2 e_0
    q16_two_e0 = [Fraction(h16[r][0] * 2, 4) for r in range(16)]
    _require(all(v == Fraction(1, 2) for v in q16_two_e0), "Q_16(2 e_0) must be (1/2) * 1")
    q16_preserves_rm14_a = all(v.denominator == 1 for v in q16_two_e0)
    _require(not q16_preserves_rm14_a, "Q_16 must NOT preserve Lambda_A(RM(1,4))")

    # Test (1/4) Had.16.3 on BW16_int
    q_had163 = [[Fraction(had163[r][c], 4) for c in range(16)] for r in range(16)]
    rhs_h163 = [
        [sum(q_had163[r][k] * b_bw_t[k][c] for k in range(16)) for c in range(16)]
        for r in range(16)
    ]
    u_h163_t = _solve_linear_fraction(b_bw_t, rhs_h163)
    had163_preserves_bw16 = all(val.denominator == 1 for row in u_h163_t for val in row)
    _require(not had163_preserves_bw16, "Sloane Had.16.3 must NOT be an automorphism of BW_16")

    # Exact parity-bit overhead check against cryptographically verified vendored Selenite receipt
    selenite_prov = _load_vendored_selenite_receipt()
    exact_parity_overhead = Fraction(1, 16)

    oracle_res = {
        "status": "PASS",
        "hadamard_orthogonality_verified": [4, 16, 64],
        "fwht_exact_match_dims": [16, 64],
        "had163_orthog_and_parseval": True,
        "had163_rows_in_rm14": had163_in_rm14,
        "had163_rows_in_rm24": had163_in_rm24,
        "rm14_bijects_signed_h16_and_georefine_masks": True,
        "rm24_rref_span_verified": True,
        "rm14_weight_enumerator": {str(k): v for k, v in we_rm14.items()},
        "rm24_weight_enumerator": {str(k): v for k, v in we_rm24.items()},
        "macwilliams_duality_verified": True,
        "fincke_pohst_all_7_lattices_verified": True,
        "fincke_pohst_r5_stretched_z16_tau": tau_st,
        "q16_bw16_automorphism_unimodular_det": int(det_u),
        "q16_preserves_lambdaA_rm14": q16_preserves_rm14_a,
        "had163_preserves_bw16": had163_preserves_bw16,
        "bw16_vs_lambdaA_rm14_center_density_ratio": 128,
        "bw16_vs_lambdaA_rm14_kissing_ratio": 135,
        "parity_bit_overhead_exact_bpw": str(exact_parity_overhead),
        "parity_bit_overhead_decimal": float(exact_parity_overhead),
        "selenite_receipt_bpw_diff": selenite_prov["bpw_diff_exact"],
        "selenite_receipt_bpw_diff_decimal": selenite_prov["bpw_diff_decimal"],
        "selenite_provenance": selenite_prov,
        "lattices": lattice_table,
    }
    return oracle_res, lll_cache


# =============================================================================
# Part 2: Exact CVP Decoders & CPU Synthetic Quantizer Benchmark (numpy, f64)
# =============================================================================

def _build_codeword_arrays() -> tuple[np.ndarray, np.ndarray]:
    rm14, rm24 = _build_rm_codes()
    c14 = np.array([[(m >> j) & 1 for j in range(16)] for m in rm14], dtype=np.float64)
    c24 = np.array([[(m >> j) & 1 for j in range(16)] for m in rm24], dtype=np.float64)
    return c14, c24


def _cvp_d_n(x: np.ndarray) -> np.ndarray:
    """Exact Conway-Sloane closest lattice point in D_n (even coordinate sum) for shape (..., n)."""
    z = np.rint(x)
    parity = (np.sum(z.astype(np.int64), axis=-1) & 1) != 0
    if not np.any(parity):
        return z
    err = x - z
    # Coordinate with largest |x_j - z_j| has smallest flip cost (1 - 2|e_j|)
    idx = np.argmax(np.abs(err), axis=-1)
    rows = np.nonzero(parity)
    sel_idx = idx[rows]
    sel_err = err[rows + (sel_idx,)]
    step = np.where(sel_err >= 0.0, 1.0, -1.0)
    z[rows + (sel_idx,)] += step
    return z


def _cvp_e8_pair(x: np.ndarray) -> np.ndarray:
    """Exact closest lattice point in E_8 (+) E_8 for shape (N, 16) (vol = 1)."""
    n_blk = x.shape[0]
    x8 = x.reshape(n_blk * 2, 8)
    c0 = _cvp_d_n(x8)
    c1 = _cvp_d_n(x8 - 0.5) + 0.5
    d0 = np.sum((x8 - c0) ** 2, axis=-1)
    d1 = np.sum((x8 - c1) ** 2, axis=-1)
    best = np.where((d0 <= d1)[:, None], c0, c1)
    return best.reshape(n_blk, 16)


def _cvp_lambda_a_rm14(x: np.ndarray, c14: np.ndarray, chunk: int = 256) -> np.ndarray:
    """Exact closest lattice point in Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4) for shape (N, 16)."""
    n_blk = x.shape[0]
    out = np.empty_like(x)
    for start in range(0, n_blk, chunk):
        end = min(start + chunk, n_blk)
        xb = x[start:end]
        u = (xb[:, None, :] - c14[None, :, :]) * 0.5
        z = np.rint(u)
        cand = 2.0 * z + c14[None, :, :]
        dist = np.sum((xb[:, None, :] - cand) ** 2, axis=-1)
        best_cid = np.argmin(dist, axis=-1)
        out[start:end] = cand[np.arange(end - start), best_cid, :]
    return out


def _cvp_bw16_int(x: np.ndarray, c14: np.ndarray, chunk: int = 256) -> np.ndarray:
    """Exact closest lattice point in true Barnes-Wall BW_16^int = 2 D_16 + RM(1,4) for shape (N, 16)."""
    n_blk = x.shape[0]
    out = np.empty_like(x)
    for start in range(0, n_blk, chunk):
        end = min(start + chunk, n_blk)
        xb = x[start:end]
        u = (xb[:, None, :] - c14[None, :, :]) * 0.5
        z = _cvp_d_n(u)
        cand = 2.0 * z + c14[None, :, :]
        dist = np.sum((xb[:, None, :] - cand) ** 2, axis=-1)
        best_cid = np.argmin(dist, axis=-1)
        out[start:end] = cand[np.arange(end - start), best_cid, :]
    return out


def _cvp_lambda_a_rm24(x: np.ndarray, c24: np.ndarray, chunk: int = 8) -> np.ndarray:
    """Exact closest lattice point in Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4) (chunked <= 8 MiB)."""
    n_blk = x.shape[0]
    out = np.empty_like(x)
    for start in range(0, n_blk, chunk):
        end = min(start + chunk, n_blk)
        xb = x[start:end]
        u = (xb[:, None, :] - c24[None, :, :]) * 0.5
        z = np.rint(u)
        cand = 2.0 * z + c24[None, :, :]
        dist = np.sum((xb[:, None, :] - cand) ** 2, axis=-1)
        best_cid = np.argmin(dist, axis=-1)
        out[start:end] = cand[np.arange(end - start), best_cid, :]
    return out


def _is_in_d16(v: np.ndarray) -> bool:
    """Return True iff v (shape (16,)) is an integer vector with even coordinate sum."""
    r = np.rint(v)
    if not bool(np.all(np.abs(v - r) <= 1e-9)):
        return False
    return (int(np.sum(r.astype(np.int64))) & 1) == 0


def _is_in_e8_pair(v: np.ndarray) -> bool:
    """Return True iff v (shape (16,)) lies in E_8 (+) E_8."""
    for half in (v[:8], v[8:]):
        r_int = np.rint(half)
        if bool(np.all(np.abs(half - r_int) <= 1e-9)):
            if (int(np.sum(r_int.astype(np.int64))) & 1) != 0:
                return False
            continue
        shifted = half - 0.5
        r_half = np.rint(shifted)
        if bool(np.all(np.abs(shifted - r_half) <= 1e-9)):
            # sum(r_half + 0.5) = sum(r_half) + 4, even iff sum(r_half) is even
            if (int(np.sum(r_half.astype(np.int64))) & 1) != 0:
                return False
            continue
        return False
    return True


def _is_in_lambda_a_rm14(v: np.ndarray, rm14_set: set[int]) -> bool:
    """Return True iff v (shape (16,)) is integral with (v mod 2) in RM(1,4)."""
    r = np.rint(v)
    if not bool(np.all(np.abs(v - r) <= 1e-9)):
        return False
    iv = [int(x) for x in r.astype(np.int64)]
    mask = _mask16_from_bits(tuple(x & 1 for x in iv))
    return mask in rm14_set


def _is_in_bw16_int(v: np.ndarray, rm14_set: set[int]) -> bool:
    """Return True iff v (shape (16,)) lies in BW_16^int = 2 D_16 + RM(1,4)."""
    if not _is_in_lambda_a_rm14(v, rm14_set):
        return False
    iv = [int(x) for x in np.rint(v).astype(np.int64)]
    return (sum(iv) % 4) == 0


def _is_in_lambda_a_rm24(v: np.ndarray, rm24_set: set[int]) -> bool:
    """Return True iff v (shape (16,)) is integral with (v mod 2) in RM(2,4)."""
    r = np.rint(v)
    if not bool(np.all(np.abs(v - r) <= 1e-9)):
        return False
    iv = [int(x) for x in r.astype(np.int64)]
    mask = _mask16_from_bits(tuple(x & 1 for x in iv))
    return mask in rm24_set


def _vec_f64_to_exact_lattice_q(v: np.ndarray, half_int: bool) -> list[Fraction]:
    """Convert a decoded lattice vector (integers or half-integers) to exact Fractions."""
    scale = 2 if half_int else 1
    scaled = v * float(scale)
    rounded = np.rint(scaled)
    _require(bool(np.all(np.abs(scaled - rounded) <= 1e-9)), "Decoded lattice point not on expected grid")
    return [Fraction(int(x), scale) for x in rounded.astype(np.int64)]


def run_cvp_verification_tests(
    c14: np.ndarray,
    c24: np.ndarray,
    lll_cache: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Fail-closed exact CVP verification across all 5 decoders with Fincke-Pohst ground truth & R5 controls."""
    rm14, rm24 = _build_rm_codes()
    rm14_set = set(rm14)
    rm24_set = set(rm24)
    rng = np.random.default_rng(3872026)

    decoder_specs: list[tuple[str, Any, Any, bool]] = [
        ("D16", _cvp_d_n, _is_in_d16, False),
        ("E8xE8", _cvp_e8_pair, _is_in_e8_pair, True),
        ("LambdaA_RM14", lambda x: _cvp_lambda_a_rm14(x, c14), lambda v: _is_in_lambda_a_rm14(v, rm14_set), False),
        ("BW16_int", lambda x: _cvp_bw16_int(x, c14), lambda v: _is_in_bw16_int(v, rm14_set), False),
        ("LambdaA_RM24", lambda x: _cvp_lambda_a_rm24(x, c24, chunk=8), lambda v: _is_in_lambda_a_rm24(v, rm24_set), False),
    ]

    per_lattice_report: dict[str, Any] = {}
    for name, dec_fn, mem_fn, is_half_int in decoder_specs:
        entry = lll_cache[name]
        b_q = entry["basis"]
        b_lll = entry["b_lll"]
        mu = entry["mu"]
        d_gs = entry["d"]
        d_min_sq = entry["d_min_sq"]
        min_witness = entry["min_witness"]
        b_f64 = np.array([[float(val) for val in row] for row in b_q], dtype=np.float64)
        bt_q = [[b_q[r][col] for r in range(16)] for col in range(16)]

        # 1. Fixed-point checks: all 16 basis rows, negations, pairwise sums, and 16 random integer combos
        pair_sums = np.array([b_f64[i] + b_f64[(i + 1) % 16] for i in range(16)], dtype=np.float64)
        rand_coeffs = rng.integers(-4, 5, size=(16, 16)).astype(np.float64)
        rand_combos = rand_coeffs @ b_f64
        fp_vecs = np.vstack([b_f64, -b_f64, pair_sums, rand_combos])
        fp_decoded = dec_fn(fp_vecs)
        _require(
            bool(np.array_equal(fp_decoded, fp_vecs)),
            f"{name} CVP fixed-point check failed (max_err={float(np.max(np.abs(fp_decoded - fp_vecs)))})",
        )
        for row_v in fp_decoded:
            _require(mem_fn(row_v), f"{name} fixed-point decoded output failed membership check")

        # 2. Open Voronoi-ball perturbation checks: ||eps||_2 = 0.45 * d_min < d_min / 2 => unique nearest point
        d_min = math.sqrt(float(d_min_sq))
        raw_eps = rng.standard_normal((16, 16), dtype=np.float64)
        eps_norms = np.linalg.norm(raw_eps, axis=-1, keepdims=True)
        eps = raw_eps * (0.45 * d_min / np.where(eps_norms > 0.0, eps_norms, 1.0))
        pert_decoded = dec_fn(rand_combos + eps)
        _require(
            bool(np.array_equal(pert_decoded, rand_combos)),
            f"{name} CVP open-Voronoi-ball perturbation check failed",
        )

        # 3. Membership checks on 256 random continuous float64 Gaussian vectors + translation equivariance
        g_queries = rng.standard_normal((256, 16), dtype=np.float64) * 3.5
        g_decoded = dec_fn(g_queries)
        for idx_g in range(g_queries.shape[0]):
            _require(mem_fn(g_decoded[idx_g]), f"{name} continuous Gaussian sample {idx_g} failed membership")

        shift_vecs = rand_combos
        shifted_decoded = dec_fn(g_queries[:16] + shift_vecs)
        d_orig = np.sum((g_queries[:16] - g_decoded[:16]) ** 2, axis=-1)
        d_shift = np.sum(((g_queries[:16] + shift_vecs) - shifted_decoded) ** 2, axis=-1)
        _require(
            float(np.max(np.abs(d_orig - d_shift))) < 1e-11,
            f"{name} translation equivariance distance mismatch",
        )

        # 4. Exact-Q Fincke-Pohst GLOBAL CVP optimality ground truth (32 dyadic + 4 continuous float64 vectors)
        dyadic_int = rng.integers(-64, 65, size=(32, 16))
        dyadic_x = dyadic_int.astype(np.float64) / 16.0
        dyadic_y = dec_fn(dyadic_x)
        fp_nodes_total = 0
        for i in range(32):
            _require(mem_fn(dyadic_y[i]), f"{name} dyadic sample {i} failed membership")
            x_q = [Fraction(int(dyadic_int[i, j]), 16) for j in range(16)]
            y_q = _vec_f64_to_exact_lattice_q(dyadic_y[i], half_int=is_half_int)
            # Basis-independent membership proof: solve c * B == y_q => c in Z^16
            c_col = _solve_linear_fraction(bt_q, [[val] for val in y_q])
            _require(
                all(row[0].denominator == 1 for row in c_col),
                f"{name} dyadic sample {i} decoded vector not in integer span of basis B",
            )
            cand_sq = sum(((a - b) ** 2 for a, b in zip(x_q, y_q)), Fraction(0))
            found_better, best_sq, nds = _exact_cvp_prove_optimal(b_lll, mu, d_gs, x_q, cand_sq)
            fp_nodes_total += nds
            _require(
                not found_better,
                f"{name} dyadic sample {i} NOT globally optimal: cand={cand_sq}, best={best_sq}",
            )

        # Also prove exact global optimality on 4 continuous float64 Gaussian queries via exact Fraction(float)
        for i in range(4):
            x_q = [Fraction(float(g_queries[i, j])) for j in range(16)]
            y_q = _vec_f64_to_exact_lattice_q(g_decoded[i], half_int=is_half_int)
            cand_sq = sum(((a - b) ** 2 for a, b in zip(x_q, y_q)), Fraction(0))
            found_better, best_sq, nds = _exact_cvp_prove_optimal(b_lll, mu, d_gs, x_q, cand_sq)
            fp_nodes_total += nds
            _require(
                not found_better,
                f"{name} continuous float64 sample {i} NOT globally optimal: cand={cand_sq}, best={best_sq}",
            )

        # 5. R5 Negative Control B (per lattice): shifting optimal y by shortest nonzero lattice vector
        # yields a valid lattice member that Fincke-Pohst MUST prove strictly suboptimal!
        x0_q = [Fraction(int(dyadic_int[0, j]), 16) for j in range(16)]
        y0_q = _vec_f64_to_exact_lattice_q(dyadic_y[0], half_int=is_half_int)
        y_sub_q = [yv + mv for yv, mv in zip(y0_q, min_witness)]
        y_sub_f64 = np.array([float(val) for val in y_sub_q], dtype=np.float64)
        _require(mem_fn(y_sub_f64), f"{name} R5 suboptimal witness not in lattice")
        sub_sq = sum(((a - b) ** 2 for a, b in zip(x0_q, y_sub_q)), Fraction(0))
        sub_better, sub_best_sq, _ = _exact_cvp_prove_optimal(b_lll, mu, d_gs, x0_q, sub_sq)
        _require(
            sub_better and sub_best_sq < sub_sq,
            f"{name} R5 suboptimal control failed to detect strictly closer lattice point",
        )

        per_lattice_report[name] = {
            "fixed_points_tested": int(fp_vecs.shape[0]),
            "voronoi_ball_perturbations_tested": 16,
            "continuous_membership_tested": int(g_queries.shape[0]),
            "translation_equivariance_tested": 16,
            "fincke_pohst_global_optimal_dyadic": 32,
            "fincke_pohst_global_optimal_f64": 4,
            "fincke_pohst_nodes_total": fp_nodes_total,
            "r5_suboptimal_control_caught": True,
        }

    # R5 Negative Control A: non-member +2 e_0 perturbation splits Lambda_A(RM(1,4)) vs BW_16^int
    sample_bw = _cvp_bw16_int(rng.standard_normal((16, 16), dtype=np.float64) * 3.0, c14)
    corrupted_nonmember = sample_bw.copy()
    corrupted_nonmember[:, 0] += 2.0
    nonmember_rejected_by_bw16 = sum(1 for row in corrupted_nonmember if not _is_in_bw16_int(row, rm14_set))
    nonmember_accepted_by_rm14 = sum(1 for row in corrupted_nonmember if _is_in_lambda_a_rm14(row, rm14_set))
    _require(
        nonmember_rejected_by_bw16 == 16 and nonmember_accepted_by_rm14 == 16,
        f"R5 non-member +2e0 control failed: bw16_rej={nonmember_rejected_by_bw16}, rm14_acc={nonmember_accepted_by_rm14}",
    )

    # R5 Negative Control C: broken parity-free BW_16 decoder (skipping D_16 parity) caught by BW_16 membership
    probe_x = rng.standard_normal((64, 16), dtype=np.float64) * 3.0
    broken_bw_out = _cvp_lambda_a_rm14(probe_x, c14)
    broken_violations = sum(1 for row in broken_bw_out if not _is_in_bw16_int(row, rm14_set))
    _require(
        broken_violations > 0,
        "R5 broken parity-free BW_16 decoder control unexpectedly had 0 BW_16 membership violations",
    )

    return {
        "status": "PASS",
        "decoders_verified": len(decoder_specs),
        "global_optimality_proofs_total": len(decoder_specs) * 36,
        "r5_controls": {
            "nonmember_2e0_rejected_by_bw16": nonmember_rejected_by_bw16,
            "nonmember_2e0_accepted_by_lambdaA_rm14": nonmember_accepted_by_rm14,
            "all_5_suboptimal_shifts_caught": True,
            "broken_parity_free_bw16_violations_of_64": broken_violations,
        },
        "per_lattice": per_lattice_report,
    }


def measure_voronoi_nsm(
    c14: np.ndarray,
    c24: np.ndarray,
    n_samples: int = 16384,
    batch_size: int = 2048,
) -> dict[str, Any]:
    """Measure exact Voronoi Normalized Second Moment G(Lambda) via chunked parallelotope sampling."""
    bases_q = _exact_lattice_bases()
    rng = np.random.default_rng(20261203)
    specs = [
        ("Z16", 1.0, lambda u: np.rint(u)),
        ("E8xE8", 1.0, _cvp_e8_pair),
        ("LambdaA_RM14", float(2 ** 11), lambda u: _cvp_lambda_a_rm14(u, c14)),
        ("BW16_int", float(2 ** 12), lambda u: _cvp_bw16_int(u, c14)),
        ("LambdaA_RM24", float(2 ** 5), lambda u: _cvp_lambda_a_rm24(u, c24, chunk=8)),
    ]
    g_z16_exact = 1.0 / 12.0
    results: dict[str, Any] = {}
    for name, vol, cvp_fn in specs:
        b_f64 = np.array([[float(v) for v in row] for row in bases_q[name]], dtype=np.float64)
        vol_scale = vol ** (2.0 / 16.0)
        g_vals = np.empty(n_samples, dtype=np.float64)
        for start in range(0, n_samples, batch_size):
            end = min(start + batch_size, n_samples)
            t = rng.random((end - start, 16), dtype=np.float64)
            u = t @ b_f64
            y = cvp_fn(u)
            err_sq = np.sum((u - y) ** 2, axis=-1)
            g_vals[start:end] = err_sq / (16.0 * vol_scale)
        g_mean = float(np.mean(g_vals))
        g_se = float(np.std(g_vals, ddof=1) / math.sqrt(n_samples))
        shaping_db = 10.0 * math.log10(g_z16_exact / g_mean)
        results[name] = {
            "G_nsm": round(g_mean, 6),
            "G_se": round(g_se, 6),
            "shaping_gain_over_Z16_db": round(shaping_db, 4),
            "n_samples": n_samples,
        }
    return results


def _orthogonal_matrices() -> dict[str, np.ndarray]:
    """Build exact orthogonal 64x64 transform matrices: None, FWHT16, Had.16.3, FWHT64 (GSR-64)."""
    # Exact H_16 / 4
    h2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.float64)
    h4 = np.kron(h2, h2)
    h16 = np.kron(h4, h4) / 4.0
    h64 = np.kron(h4, np.kron(h4, h4)) / 8.0

    # Block-diagonal 4x H_16/4
    fwht16_64 = np.zeros((64, 64), dtype=np.float64)
    for b in range(4):
        fwht16_64[b * 16:(b + 1) * 16, b * 16:(b + 1) * 16] = h16

    # Block-diagonal 4x Sloane Had.16.3 / 4
    had163 = np.empty((16, 16), dtype=np.float64)
    for r, mask in enumerate(SLOANE_HAD163_NEG_MASKS):
        for c in range(16):
            had163[r, c] = -0.25 if ((mask >> c) & 1) else 0.25
    had163_64 = np.zeros((64, 64), dtype=np.float64)
    for b in range(4):
        had163_64[b * 16:(b + 1) * 16, b * 16:(b + 1) * 16] = had163

    # GSR-64: deterministic Rademacher right/column sign-flip (H_64 / 8) * diag(+-1)
    rng_gsr = np.random.default_rng(3870064)
    signs = rng_gsr.choice(np.array([-1.0, 1.0], dtype=np.float64), size=64)
    gsr64 = h64 * signs[None, :]

    mats = {
        "none": np.eye(64, dtype=np.float64),
        "fwht16": fwht16_64,
        "had16_3": had163_64,
        "fwht64_gsr64": gsr64,
    }
    for name, m in mats.items():
        err = float(np.max(np.abs(m @ m.T - np.eye(64))))
        _require(err < 1e-12, f"Rotation {name} not orthogonal (err={err})")
    return mats


def _quantize_dequantize_block(
    w_rot: np.ndarray,
    method: str,
    c14: np.ndarray,
    c24: np.ndarray,
    mode: str,
    clip_mult: float = 7.5,
) -> tuple[np.ndarray, float, dict[str, float]]:
    """Quantize and dequantize matrix (M, 64) in rotated coordinates.

    Modes:
      - 'matched_covolume_4bpw': Volume-matched unclipped lattice step delta_g = 0.26 * rms_g
        so every lattice (including unclipped scalar Z^16) has identical 16D cell covolume
        delta_g^16 (nominal ~4.0 bpw high-rate Gaussian regime; NVFP4 E2M1 uses idealized
        float64 block-16 scale amax/6 at nominal 4.5 bpw format budget).
      - 'clipped_4bit_budget': Finite-range 4-bit budget per group-64 absmax:
        INT4 clipped to [-7, 7] at delta = amax / 7.0 (nominal 4.125 bpw = 4b + 8b/64),
        NVFP4 E2M1 block-16 with float64 scale (nominal 4.5 bpw = 4b + 8b/16), and
        covolume-matched lattices at delta = amax / 7.0, step = delta / vol(L)^(1/16)
        (nominal 4.125 bpw; 4.1875 bpw for parity-free Lambda_A(RM(1,4))).
        Exact CVP is computed pre-clip; rare out-of-range coordinates exceeding the
        +-7.5 * vol^(1/16) Voronoi outer bound are coordinate-clipped and tracked via
        clipped_coord_frac / clipped_block_frac.
    Returns (w_hat_rot, nominal_bpw, clip_stats).
    """
    m_rows, k_cols = w_rot.shape
    _require(k_cols == 64, "Benchmark expects 64 columns")
    _require(math.isfinite(clip_mult) and clip_mult > 0.0, f"Invalid clip_mult: {clip_mult!r}")
    zero_clip = {"clipped_coord_frac": 0.0, "clipped_block_frac": 0.0}

    if method == "nvfp4_e2m1":
        x16 = w_rot.reshape(-1, 16)
        amax = np.max(np.abs(x16), axis=-1, keepdims=True)
        scale = np.where(amax > 0.0, amax / 6.0, 1.0)
        xn = x16 / scale
        idx = np.argmin(np.abs(xn[:, :, None] - NVFP4_E2M1_LEVELS[None, None, :]), axis=-1)
        q = NVFP4_E2M1_LEVELS[idx] * scale
        return q.reshape(m_rows, k_cols), 4.5, zero_clip  # nominal 4b payload + 8b scale / 16 (f64 scale)

    if method == "int4_z16":
        if mode == "matched_covolume_4bpw":
            # Group-64 RMS-calibrated scalar Z^16 (unclipped volume-matched baseline)
            rms = np.sqrt(np.mean(w_rot ** 2, axis=-1, keepdims=True))
            delta = np.where(rms > 0.0, rms * 0.26, 1.0)
            q = np.rint(w_rot / delta) * delta
            return q, 4.0, zero_clip
        # Hard-clipped 4-bit symmetric [-7, 7] per group-64 absmax
        amax = np.max(np.abs(w_rot), axis=-1, keepdims=True)
        delta = np.where(amax > 0.0, amax / 7.0, 1.0)
        q_raw = np.rint(w_rot / delta)
        clip_mask = np.abs(q_raw) > 7.0
        clip_stats = {
            "clipped_coord_frac": float(np.mean(clip_mask)),
            "clipped_block_frac": float(np.mean(np.any(clip_mask.reshape(-1, 16), axis=-1))),
        }
        q = np.clip(q_raw, -7.0, 7.0) * delta
        return q, 4.125, clip_stats  # nominal 4b + 8b scale / 64

    # Lattice quantizers: exact covolume normalization alpha_L = delta / vol(L)^(1/16)
    vol_map = {
        "e8_2x": 1.0,
        "lambda_rm14_h16": float(2 ** 11),
        "bw16_true": float(2 ** 12),
        "lambda_rm24": float(2 ** 5),
    }
    vol = vol_map[method]
    vol_root = vol ** (1.0 / 16.0)

    if mode == "matched_covolume_4bpw":
        rms = np.sqrt(np.mean(w_rot ** 2, axis=-1, keepdims=True))
        delta = np.where(rms > 0.0, rms * 0.26, 1.0)
        step = delta / vol_root  # Guarantees vol(step * Lambda) == delta^16 for ALL 5 lattices!
    else:
        # Finite 4-bit budget per group-64 absmax, volume-normalized across lattices
        amax = np.max(np.abs(w_rot), axis=-1, keepdims=True)
        delta = np.where(amax > 0.0, amax / 7.0, 1.0)
        step = delta / vol_root

    step_16 = np.repeat(step, 4, axis=0)  # 4 blocks of 16 per row of 64
    x16 = w_rot.reshape(-1, 16)
    xs = x16 / step_16

    if method == "e8_2x":
        y = _cvp_e8_pair(xs)
        bpw = 4.0 if mode == "matched_covolume_4bpw" else 4.125
    elif method == "lambda_rm14_h16":
        y = _cvp_lambda_a_rm14(xs, c14)
        # Note: parity-free decoder (Lambda_A(RM(1,4))) carries +1/16 bpw nominal vs true BW_16
        bpw = 4.0 if mode == "matched_covolume_4bpw" else 4.1875
    elif method == "bw16_true":
        y = _cvp_bw16_int(xs, c14)
        bpw = 4.0 if mode == "matched_covolume_4bpw" else 4.125
    elif method == "lambda_rm24":
        y = _cvp_lambda_a_rm24(xs, c24, chunk=8)
        bpw = 4.0 if mode == "matched_covolume_4bpw" else 4.125
    else:
        raise ValueError(f"Unknown quantizer method: {method}")

    clip_stats = zero_clip
    if mode == "clipped_4bit_budget":
        # Pre-clip CVP is exact; saturate rare coordinates exceeding +-clip_mult * vol_root
        bound = clip_mult * vol_root
        clip_mask = np.abs(y) > bound
        clip_stats = {
            "clipped_coord_frac": float(np.mean(clip_mask)),
            "clipped_block_frac": float(np.mean(np.any(clip_mask, axis=-1))),
        }
        y = np.clip(y, -bound, bound)

    return (y * step_16).reshape(m_rows, k_cols), bpw, clip_stats


def _compute_metrics(w: np.ndarray, w_hat: np.ndarray) -> dict[str, float]:
    """Compute f64 SQNR (dB), worst-case top-1% outlier MSE, cosine sim, and W_white subspace error."""
    diff = w - w_hat
    sig_power = float(np.sum(w * w))
    err_power = float(np.sum(diff * diff))
    sqnr_db = 10.0 * math.log10(sig_power / max(err_power, 1e-30))

    # Top-1% outlier MSE & max absolute error
    abs_w = np.abs(w).ravel()
    thresh = float(np.quantile(abs_w, 0.99))
    mask = np.abs(w) >= thresh
    outlier_mse = float(np.mean(diff[mask] ** 2))
    max_abs_err = float(np.max(np.abs(diff)))

    # Global Frobenius cosine similarity
    denom = math.sqrt(sig_power * max(float(np.sum(w_hat * w_hat)), 1e-30))
    cos_sim = float(np.sum(w * w_hat) / denom)

    # Exact ZCA W_white subspace preservation (matching transverse-interp W_white gauge)
    # W_white = (W W^T + lam I)^{-1/2} W; compare W_white vs (W W^T + lam I)^{-1/2} W_hat
    gram = (w @ w.T) / float(w.shape[1])
    eigvals, eigvecs = np.linalg.eigh(gram)
    lam = 1e-2 * float(np.mean(np.maximum(eigvals, 0.0)))
    inv_sqrt = (eigvecs * (1.0 / np.sqrt(np.maximum(eigvals, 0.0) + lam))[None, :]) @ eigvecs.T
    w_white = inv_sqrt @ w
    w_hat_white = inv_sqrt @ w_hat
    white_sig = float(np.sum(w_white * w_white))
    white_err = float(np.sum((w_white - w_hat_white) ** 2))
    w_white_rel_err = math.sqrt(white_err / max(white_sig, 1e-30))
    w_white_cos = float(
        np.sum(w_white * w_hat_white)
        / math.sqrt(white_sig * max(float(np.sum(w_hat_white * w_hat_white)), 1e-30))
    )

    return {
        "sqnr_db": sqnr_db,
        "outlier_top1pct_mse": outlier_mse,
        "max_abs_err": max_abs_err,
        "cosine_sim": cos_sim,
        "w_white_rel_err": w_white_rel_err,
        "w_white_cosine": w_white_cos,
    }


def _generate_matrix(dist_name: str, seed: int, shape: tuple[int, int] = (64, 64)) -> np.ndarray:
    rng = np.random.default_rng(seed)
    m, k = shape
    if dist_name == "gaussian":
        return rng.standard_normal((m, k), dtype=np.float64)
    if dist_name == "heavy_tail_outlier":
        # Student-t (df=3) scaled to unit bulk variance + 2 persistent LLM outlier channels + sparse spikes
        t_mat = rng.standard_t(df=3.0, size=(m, k)).astype(np.float64) / math.sqrt(3.0)
        # Persistent outlier columns (cols 3 and 37, like real transformer weight/activation outliers)
        t_mat[:, 3] *= 6.0
        t_mat[:, 37] *= 5.0
        # 1% extreme sparse spikes (+- 12..18 sigma)
        n_spikes = max(1, (m * k) // 100)
        flat_idx = rng.choice(m * k, size=n_spikes, replace=False)
        signs = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=n_spikes)
        mags = rng.uniform(12.0, 18.0, size=n_spikes)
        t_mat.ravel()[flat_idx] += signs * mags
        return t_mat
    if dist_name == "random_orthog_r5_null":
        # Haar-random O(64) orthogonal matrix applied to Gaussian (strict R5 rotation-invariance null)
        g = rng.standard_normal((k, k), dtype=np.float64)
        q_mat, r_mat = np.linalg.qr(g)
        diag_sign = np.where(np.diag(r_mat) >= 0.0, 1.0, -1.0)
        q_haar = q_mat * diag_sign[None, :]
        base = rng.standard_normal((m, k), dtype=np.float64)
        return base @ q_haar
    raise ValueError(f"Unknown distribution: {dist_name}")


def _eval_quantizer_cell(
    dist_name: str,
    q_rot: np.ndarray,
    method: str,
    c14: np.ndarray,
    c24: np.ndarray,
    mode: str,
    seeds: tuple[int, ...],
    clip_mult: float = 7.5,
) -> dict[str, Any]:
    """Run multi-seed quantize/dequantize evaluation for one (mode, dist, rot, method) cell."""
    per_seed: list[dict[str, float]] = []
    clip_coords: list[float] = []
    clip_blocks: list[float] = []
    bpw_val = 0.0
    for seed in seeds:
        w = _generate_matrix(dist_name, seed, shape=(64, 64))
        w_rot = w @ q_rot.T
        w_hat_rot, bpw_val, clip_st = _quantize_dequantize_block(
            w_rot, method, c14, c24, mode, clip_mult=clip_mult
        )
        clip_coords.append(clip_st["clipped_coord_frac"])
        clip_blocks.append(clip_st["clipped_block_frac"])
        w_hat = w_hat_rot @ q_rot
        per_seed.append(_compute_metrics(w, w_hat))
    agg: dict[str, Any] = {"nominal_bpw": bpw_val}
    for metric_key in per_seed[0]:
        vals = [row[metric_key] for row in per_seed]
        agg[f"{metric_key}_mean"] = round(float(np.mean(vals)), 6)
        agg[f"{metric_key}_std"] = round(float(np.std(vals, ddof=1)), 6)
    if mode == "clipped_4bit_budget":
        agg["clipped_coord_frac_mean"] = round(float(np.mean(clip_coords)), 6)
        agg["clipped_block_frac_mean"] = round(float(np.mean(clip_blocks)), 6)
    return agg


def run_quantizer_benchmark(
    lll_cache: dict[str, dict[str, Any]],
    seeds: tuple[int, ...] = (101, 202, 303, 404, 505),
) -> dict[str, Any]:
    """Run fail-closed CVP verification + multi-seed CPU-only quantizer benchmark."""
    c14, c24 = _build_codeword_arrays()
    cvp_verification = run_cvp_verification_tests(c14, c24, lll_cache)
    voronoi_nsm = measure_voronoi_nsm(c14, c24, n_samples=16384, batch_size=2048)
    rotations = _orthogonal_matrices()

    distributions = ("gaussian", "heavy_tail_outlier", "random_orthog_r5_null")
    methods = ("int4_z16", "nvfp4_e2m1", "e8_2x", "lambda_rm14_h16", "bw16_true", "lambda_rm24")
    modes = ("matched_covolume_4bpw", "clipped_4bit_budget")

    summary: dict[str, Any] = {}
    for mode in modes:
        mode_res: dict[str, Any] = {}
        for dist_name in distributions:
            dist_res: dict[str, Any] = {}
            for rot_name, q_rot in rotations.items():
                rot_res: dict[str, Any] = {}
                for method in methods:
                    rot_res[method] = _eval_quantizer_cell(
                        dist_name, q_rot, method, c14, c24, mode, seeds, clip_mult=7.5
                    )
                dist_res[rot_name] = rot_res
            mode_res[dist_name] = dist_res
        summary[mode] = mode_res

    # Sanity checks (fail-closed)
    # 1. Complete 5-lattice Voronoi NSM ordering:
    #    G(BW_16) < G(Lambda_A(RM(1,4))) < G(Lambda_A(RM(2,4))) < G(E_8^2) < G(Z^16)
    #    (equivalently shaping gain: Z^16 < E_8^2 < Lambda_A(RM(2,4)) < Lambda_A(RM(1,4)) < BW_16)
    _require(
        voronoi_nsm["BW16_int"]["G_nsm"]
        < voronoi_nsm["LambdaA_RM14"]["G_nsm"]
        < voronoi_nsm["LambdaA_RM24"]["G_nsm"]
        < voronoi_nsm["E8xE8"]["G_nsm"]
        < voronoi_nsm["Z16"]["G_nsm"],
        f"Full 5-lattice Voronoi NSM ordering violated: {voronoi_nsm}",
    )
    rm14_rm24_z = (
        (voronoi_nsm["LambdaA_RM24"]["G_nsm"] - voronoi_nsm["LambdaA_RM14"]["G_nsm"])
        / math.hypot(voronoi_nsm["LambdaA_RM14"]["G_se"], voronoi_nsm["LambdaA_RM24"]["G_se"])
    )
    _require(rm14_rm24_z >= 3.0, f"RM14 vs RM24 NSM separation below 3 sigma: z={rm14_rm24_z:.2f}")
    # 2. On heavy-tailed outliers (clipped 4-bit), FWHT64 and FWHT16/Had.16.3 must strongly beat None!
    ht_clip = summary["clipped_4bit_budget"]["heavy_tail_outlier"]
    _require(
        ht_clip["fwht64_gsr64"]["bw16_true"]["sqnr_db_mean"] > ht_clip["none"]["bw16_true"]["sqnr_db_mean"] + 5.0,
        "FWHT64 failed to deliver >= +5 dB SQNR gain on heavy-tailed outliers under BW_16",
    )
    _require(
        ht_clip["fwht16"]["bw16_true"]["sqnr_db_mean"] > ht_clip["none"]["bw16_true"]["sqnr_db_mean"] + 2.0,
        "FWHT16 failed to deliver >= +2 dB SQNR gain on heavy-tailed outliers under BW_16",
    )
    # 3. On isotropic Gaussian & R5 null (matched covolume), true BW_16 must beat Z^16 and E_8^2!
    g_cov = summary["matched_covolume_4bpw"]["gaussian"]["none"]
    _require(
        g_cov["bw16_true"]["sqnr_db_mean"] > g_cov["e8_2x"]["sqnr_db_mean"] > g_cov["int4_z16"]["sqnr_db_mean"],
        f"Matched-covolume Gaussian SQNR ordering violated: {g_cov}",
    )
    # 4. Direct empirical check of H16_automorphism_BW16: unclipped Gaussian none vs fwht16 match bit-identically
    g_fwht = summary["matched_covolume_4bpw"]["gaussian"]["fwht16"]
    _require(
        g_cov["bw16_true"]["sqnr_db_mean"] == g_fwht["bw16_true"]["sqnr_db_mean"],
        f"BW_16 Q_16 automorphism empirical parity mismatch: {g_cov['bw16_true']} vs {g_fwht['bw16_true']}",
    )
    # 5. R5 null invariance: BW_16 under None vs FWHT16 vs Had.16.3 vs FWHT64 must agree within 0.15 dB!
    r5_cov = summary["matched_covolume_4bpw"]["random_orthog_r5_null"]
    r5_bw16_sqnrs = [r5_cov[r]["bw16_true"]["sqnr_db_mean"] for r in rotations]
    _require(
        max(r5_bw16_sqnrs) - min(r5_bw16_sqnrs) < 0.15,
        f"R5 null rotation invariance violated: {r5_bw16_sqnrs}",
    )
    # 6. P1-1 clip-tightening ablation: +-7.0 * vol^(1/16) vs +-7.5 * vol^(1/16) on BW_16 + FWHT64
    ablation_7p0_cell = _eval_quantizer_cell(
        "heavy_tail_outlier",
        rotations["fwht64_gsr64"],
        "bw16_true",
        c14,
        c24,
        "clipped_4bit_budget",
        seeds,
        clip_mult=7.0,
    )
    bw16_7p5_cell = ht_clip["fwht64_gsr64"]["bw16_true"]
    int4_cell = ht_clip["fwht64_gsr64"]["int4_z16"]
    _require(
        ablation_7p0_cell["sqnr_db_mean"] > bw16_7p5_cell["sqnr_db_mean"],
        f"7.0*vol^(1/16) clip ablation SQNR did not exceed 7.5 baseline: {ablation_7p0_cell} vs {bw16_7p5_cell}",
    )
    _require(
        ablation_7p0_cell["clipped_coord_frac_mean"] >= bw16_7p5_cell["clipped_coord_frac_mean"],
        "7.0*vol^(1/16) clip ablation unexpectedly reduced clipped coordinate fraction",
    )
    clip_7p0_vol_ablation: dict[str, Any] = {
        "mode": "clipped_4bit_budget",
        "distribution": "heavy_tail_outlier",
        "rotation": "fwht64_gsr64",
        "method": "bw16_true",
        "clip_mult": 7.0,
        "baseline_clip_mult": 7.5,
        "baseline_sqnr_db_mean": bw16_7p5_cell["sqnr_db_mean"],
        "int4_z16_sqnr_db_mean": int4_cell["sqnr_db_mean"],
        "delta_vs_7p5_sqnr_db": round(ablation_7p0_cell["sqnr_db_mean"] - bw16_7p5_cell["sqnr_db_mean"], 6),
        "gain_over_int4_at_7p5_db": round(bw16_7p5_cell["sqnr_db_mean"] - int4_cell["sqnr_db_mean"], 6),
        "gain_over_int4_at_7p0_db": round(ablation_7p0_cell["sqnr_db_mean"] - int4_cell["sqnr_db_mean"], 6),
        "metrics": ablation_7p0_cell,
    }

    return {
        "seeds": list(seeds),
        "matrix_shape": [64, 64],
        "cvp_verification": cvp_verification,
        "voronoi_nsm": voronoi_nsm,
        "voronoi_rm14_vs_rm24_z_score": round(rm14_rm24_z, 2),
        "clip_7p0_vol_ablation": clip_7p0_vol_ablation,
        "regimes": summary,
    }


def _write_bytes_atomic_nofollow(target_path: Path, data: bytes) -> None:
    """Atomically write bytes via O_CREAT|O_EXCL|O_NOFOLLOW temp file + os.replace."""
    parent = target_path.parent
    tmp_name = f".{target_path.name}.tmp.{os.getpid()}"
    tmp_path = parent / tmp_name
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open(str(tmp_path), flags, 0o644)
    try:
        view = memoryview(data)
        written = 0
        while written < len(view):
            n = os.write(fd, view[written:])
            _require(n > 0, "Short write during atomic JSON output")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        if tmp_path.exists():
            os.unlink(tmp_path)
        raise
    else:
        os.close(fd)
    os.replace(tmp_path, target_path)


def _read_vmhwm_mib() -> float:
    """Read true process peak RSS (VmHWM) from /proc/self/status on Linux (avoids inherited ru_maxrss)."""
    status_path = Path("/proc/self/status")
    if status_path.is_file():
        for line in status_path.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    return round(int(parts[1]) / 1024.0, 2)
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def _sha256_regular_file(study_dir: Path, rel_parts: tuple[str, ...]) -> tuple[bytes, str]:
    raw = _read_regular_file_nofollow(study_dir, rel_parts)
    return raw, hashlib.sha256(raw).hexdigest()


def _verify_report_parity(study_dir: Path, payload: dict[str, Any]) -> None:
    """Fail-closed programmatic parity check across payload, results.json, and REPORT.md."""
    report_bytes, _ = _sha256_regular_file(study_dir, ("REPORT.md",))
    _require(b"\r" not in report_bytes, "REPORT.md contains CRLF")
    report_text = report_bytes.decode("utf-8")

    # 1. Verify persisted results.json matches computed canonical payload strictly
    results_bytes, _ = _sha256_regular_file(study_dir, ("results.json",))
    _require(b"\r" not in results_bytes, "results.json contains CRLF")
    results_disk = json.loads(
        results_bytes.decode("utf-8"),
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_nonfinite_const,
    )
    _require(isinstance(results_disk, dict), "results.json must be a JSON object")
    _require(
        results_disk.get("canonical_sha256") == payload["canonical_sha256"],
        f"results.json canonical_sha256 mismatch: {results_disk.get('canonical_sha256')} != {payload['canonical_sha256']}",
    )
    for key in ("schema", "execution_regime", "exact_q_oracle", "quantizer_benchmark"):
        _require(
            results_disk.get(key) == payload[key],
            f"results.json mismatch for canonical field {key!r}",
        )

    # 2. Verify SHA-256 provenance references in REPORT.md
    _, script_sha = _sha256_regular_file(study_dir, ("verify_bw16_had16.py",))
    _, lean_main_sha = _sha256_regular_file(study_dir, ("BW16Hadamard.lean",))
    _, lean_ax_sha = _sha256_regular_file(study_dir, ("VerifyAxioms.lean",))
    for label, expected_token in (
        ("canonical_sha256", payload["canonical_sha256"]),
        ("canonical_sha256_prefix", payload["canonical_sha256"][:16]),
        ("verify_bw16_had16.py sha256", script_sha),
        ("BW16Hadamard.lean sha256", lean_main_sha),
        ("VerifyAxioms.lean sha256", lean_ax_sha),
        ("selenite_receipt sha256", SELENITE_RECEIPT_SHA256),
        ("audit-check --scripts flag", "--scripts"),
    ):
        _require(expected_token in report_text, f"REPORT.md missing {label}: {expected_token}")

    # 3. Verify P2-1 exact 4-decimal coding gains (never double-rounded 4.5155)
    _require("4.5155" not in report_text, "REPORT.md still contains stale double-rounded 4.5155")
    lattices = payload["exact_q_oracle"]["lattices"]
    for lat_name in ("Z16", "LambdaA_RM14", "D16", "E8xE8", "LambdaA_RM24", "BW16_int", "DualTower_4BW16star"):
        exact_gain = 10.0 * math.log10(int(lattices[lat_name]["gamma16_exact"])) / 16.0
        gain_token = f"+{exact_gain:.4f}"
        _require(gain_token in report_text, f"REPORT.md missing exact 4dp coding gain {gain_token} for {lat_name}")
    _require(
        report_text.count("4.5154") >= 3,
        "REPORT.md must report +4.5154 dB in all 3 locations (exec summary, BW16 row, DualTower row)",
    )

    # 4. Verify Voronoi NSM cells & Selenite receipt attribution numbers
    bench = payload["quantizer_benchmark"]
    nsm = bench["voronoi_nsm"]
    for lat_name in ("Z16", "LambdaA_RM14", "E8xE8", "LambdaA_RM24", "BW16_int"):
        g_tok = f"{nsm[lat_name]['G_nsm']:.5f}"
        sg_tok = f"{nsm[lat_name]['shaping_gain_over_Z16_db']:+.4f} dB"
        _require(g_tok in report_text, f"REPORT.md missing Voronoi G(Lambda) {g_tok} for {lat_name}")
        _require(sg_tok in report_text, f"REPORT.md missing Voronoi shaping gain {sg_tok} for {lat_name}")
    z_tok = f"{bench['voronoi_rm14_vs_rm24_z_score']:.2f}"
    _require(z_tok in report_text, f"REPORT.md missing RM14-vs-RM24 z-score {z_tok}")

    sel = payload["exact_q_oracle"]["selenite_provenance"]
    for tok in (
        f"{sel['bpw_diff_decimal']:.4f}",
        f"{sel['exact_index2_parity_decimal']:.4f}",
        f"{sel['gap_vs_exact_1_16_decimal']:.4f}",
        f"{sel['text_mb_diff_decimal']:.1f} MB",
    ):
        _require(tok in report_text, f"REPORT.md missing Selenite provenance figure {tok}")

    # 5. Verify matched-covolume Q16 automorphism parity & clipped heavy-tail + P1-1 ablation numbers
    m_cov = bench["regimes"]["matched_covolume_4bpw"]
    g_none = m_cov["gaussian"]["none"]
    g_fwht16 = m_cov["gaussian"]["fwht16"]
    ht_cov_none = m_cov["heavy_tail_outlier"]["none"]
    _require(
        f"{g_none['bw16_true']['sqnr_db_mean']:.6f} dB" in report_text
        and f"{ht_cov_none['bw16_true']['sqnr_db_mean']:.6f} dB" in report_text
        and f"{g_none['lambda_rm14_h16']['sqnr_db_mean']:.6f} dB" in report_text
        and f"{g_fwht16['lambda_rm14_h16']['sqnr_db_mean']:.6f} dB" in report_text,
        "REPORT.md missing 6-decimal H16_automorphism_BW16 empirical SQNR cells",
    )

    ht_clip = bench["regimes"]["clipped_4bit_budget"]["heavy_tail_outlier"]
    bw_64 = ht_clip["fwht64_gsr64"]["bw16_true"]
    int4_64 = ht_clip["fwht64_gsr64"]["int4_z16"]
    bw_16 = ht_clip["fwht16"]["bw16_true"]
    abl = bench["clip_7p0_vol_ablation"]
    for tok in (
        f"{bw_64['sqnr_db_mean']:.2f} dB",
        f"{int4_64['sqnr_db_mean']:.2f} dB",
        f"{bw_64['clipped_coord_frac_mean']:.6f}",
        f"{bw_64['clipped_block_frac_mean']:.6f}",
        f"{bw_16['clipped_coord_frac_mean']:.6f}",
        f"{bw_16['clipped_block_frac_mean']:.6f}",
        f"+{abl['gain_over_int4_at_7p5_db']:.2f} dB",
        f"{abl['metrics']['sqnr_db_mean']:.2f} dB",
        f"{abl['metrics']['sqnr_db_mean']:.6f} dB",
        f"{abl['metrics']['clipped_coord_frac_mean']:.6f}",
        f"{abl['metrics']['clipped_block_frac_mean']:.6f}",
    ):
        _require(tok in report_text, f"REPORT.md missing clipped/ablation figure {tok}")


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-P387-BW16-HAD16 exact-Q oracle and CPU benchmark")
    parser.add_argument("--write-json", action="store_true", help="Write deterministic results.json alongside script")
    parser.add_argument("--selftest", action="store_true", help="Run exact-Q oracle + fast 2-seed benchmark check")
    parser.add_argument(
        "--check-report",
        action="store_true",
        help="Explicitly run programmatic REPORT.md and results.json parity verification",
    )
    args = parser.parse_args()
    _require(not (args.selftest and args.check_report), "--check-report requires full 5-seed mode (not --selftest)")

    t0 = time.perf_counter()
    oracle, lll_cache = run_exact_q_oracle()
    seeds = (101, 202) if args.selftest else (101, 202, 303, 404, 505)
    bench = run_quantizer_benchmark(lll_cache=lll_cache, seeds=seeds)
    wall_s = round(time.perf_counter() - t0, 3)
    rss_mib = _read_vmhwm_mib()
    _require(rss_mib <= 100.0, f"Peak VmHWM exceeded 100 MiB budget: {rss_mib} MiB")

    payload: dict[str, Any] = {
        "schema": "exp_p387_bw16_had16.v1",
        "execution_regime": "CPU_ONLY",
        "exact_q_oracle": oracle,
        "quantizer_benchmark": bench,
        "runtime_diag": {
            "mode": "selftest" if args.selftest else "full",
            "wall_s": wall_s,
            "peak_rss_mib": rss_mib,
        },
    }

    # Verify strict finite JSON serialization
    canonical_payload = {k: v for k, v in payload.items() if k != "runtime_diag"}
    canonical_bytes = json.dumps(canonical_payload, sort_keys=True, indent=2, allow_nan=False).encode("utf-8") + b"\n"
    payload["canonical_sha256"] = hashlib.sha256(canonical_bytes).hexdigest()

    study_dir = Path(__file__).resolve().parent
    if args.write_json:
        out_path = study_dir / "results.json"
        out_bytes = json.dumps(payload, sort_keys=True, indent=2, allow_nan=False).encode("utf-8") + b"\n"
        _write_bytes_atomic_nofollow(out_path, out_bytes)

    if args.check_report or (not args.selftest and not args.write_json):
        _verify_report_parity(study_dir, payload)

    # Strictly deterministic stdout summary (non-deterministic runtime_diag goes to stderr only)
    nsm = bench["voronoi_nsm"]
    g_cov = bench["regimes"]["matched_covolume_4bpw"]["gaussian"]["none"]
    ht_c = bench["regimes"]["clipped_4bit_budget"]["heavy_tail_outlier"]
    abl = bench["clip_7p0_vol_ablation"]
    print(f"EXP-P387-BW16-HAD16 PASS | canonical_sha256={payload['canonical_sha256']}")
    print(
        "Voronoi G(Lambda): "
        f"Z16={nsm['Z16']['G_nsm']:.5f}, "
        f"LambdaA_RM14={nsm['LambdaA_RM14']['G_nsm']:.5f} ({nsm['LambdaA_RM14']['shaping_gain_over_Z16_db']:+.3f} dB), "
        f"E8xE8={nsm['E8xE8']['G_nsm']:.5f} ({nsm['E8xE8']['shaping_gain_over_Z16_db']:+.3f} dB), "
        f"LambdaA_RM24={nsm['LambdaA_RM24']['G_nsm']:.5f} ({nsm['LambdaA_RM24']['shaping_gain_over_Z16_db']:+.3f} dB), "
        f"BW16={nsm['BW16_int']['G_nsm']:.5f} ({nsm['BW16_int']['shaping_gain_over_Z16_db']:+.3f} dB)"
    )
    print(
        "Gaussian Matched-Covolume SQNR (dB): "
        f"Z16={g_cov['int4_z16']['sqnr_db_mean']:.3f}, "
        f"LambdaA_RM14={g_cov['lambda_rm14_h16']['sqnr_db_mean']:.3f}, "
        f"E8xE8={g_cov['e8_2x']['sqnr_db_mean']:.3f}, "
        f"LambdaA_RM24={g_cov['lambda_rm24']['sqnr_db_mean']:.3f}, "
        f"BW16={g_cov['bw16_true']['sqnr_db_mean']:.3f}"
    )
    print(
        "Heavy-Tail Clipped 4-bit BW_16 SQNR (dB): "
        f"none={ht_c['none']['bw16_true']['sqnr_db_mean']:.3f}, "
        f"fwht16={ht_c['fwht16']['bw16_true']['sqnr_db_mean']:.3f}, "
        f"had16_3={ht_c['had16_3']['bw16_true']['sqnr_db_mean']:.3f}, "
        f"fwht64_gsr64={ht_c['fwht64_gsr64']['bw16_true']['sqnr_db_mean']:.3f}, "
        f"clip_7p0_vol={abl['metrics']['sqnr_db_mean']:.6f}"
    )
    print(
        f"runtime_diag: mode={payload['runtime_diag']['mode']} | rss={rss_mib} MiB | wall={wall_s}s",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
