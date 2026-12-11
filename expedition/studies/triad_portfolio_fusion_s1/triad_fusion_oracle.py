#!/usr/bin/env python3
"""
LPI-26 Triad Portfolio Fusion Exact-Q Oracle (Opportunities A, B, C).

Zero floats (strictly int & fractions.Fraction), zero bare asserts, zero GPU,
zero private competition slugs, zero host-path leakage in emitted JSON.
Designed for 3-mode (-I -B, -I -O -B, -I -B -W error) bit-exact determinism.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys


F = Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def fstr(q: Fraction) -> str:
    q = F(q)
    return f"{q.numerator}/{q.denominator}"


def fdec(q: Fraction, places: int = 6) -> str:
    """Exact half-up decimal rendering of Fraction using integer arithmetic only."""
    q = F(q)
    neg = q < 0
    q = abs(q)
    scale = 10**places
    scaled = q * scale
    whole, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem >= scaled.denominator:
        whole += 1
    ip, fp = divmod(whole, scale)
    sign = "-" if neg and (ip > 0 or fp > 0) else ""
    return f"{sign}{ip}.{fp:0{places}d}"


def exact_sqrt_dec(q: Fraction, places: int = 6) -> str:
    """Exact floor-rounded decimal rendering of sqrt(q) via integer math.isqrt (0 floats)."""
    q = F(q)
    require(q >= 0, "exact_sqrt_dec requires nonnegative rational")
    scale = 10**places
    # floor(sqrt(num/den) * scale) = isqrt((num * scale^2) // den)
    # Use +1 extra digit for half-up rounding
    scale10 = scale * 10
    val10 = math.isqrt((q.numerator * scale10 * scale10) // q.denominator)
    whole, last = divmod(val10, 10)
    if last >= 5:
        whole += 1
    ip, fp = divmod(whole, scale)
    return f"{ip}.{fp:0{places}d}"


def exact_rational_exp(x: Fraction, terms: int = 24) -> Fraction:
    """Exact rational Taylor partial sum for exp(x), accurate to < 1e-18 for |x| <= 1."""
    s = F(1, 1)
    term = F(1, 1)
    for k in range(1, terms + 1):
        term = term * x / k
        s += term
    return s


def exact_rational_ln(y: Fraction, terms: int = 36) -> Fraction:
    """Exact rational ln(y) via atanh series ln(y) = 2 * sum_{k>=0} z^(2k+1)/(2k+1), z=(y-1)/(y+1)."""
    require(y > 0, "exact_rational_ln requires y > 0")
    z = (y - 1) / (y + 1)
    z2 = z * z
    pw = z
    acc = F(0, 1)
    for k in range(terms):
        acc += pw / (2 * k + 1)
        pw *= z2
    return 2 * acc


def dot_q(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    require(len(u) == len(v), "dot_q length mismatch")
    return sum((a * b for a, b in zip(u, v)), F(0, 1))


def norm_sq_q(u: tuple[Fraction, ...]) -> Fraction:
    return dot_q(u, u)


def mat_inv_q(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact Gauss-Jordan matrix inversion over Q."""
    n = len(A)
    aug = [row[:] + [F(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, "Singular matrix in mat_inv_q")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def mat_det_q(A: list[list[Fraction]]) -> Fraction:
    """Exact determinant via bare Gaussian elimination over Q."""
    n = len(A)
    M = [row[:] for row in A]
    det = F(1, 1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0, 1)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n):
                M[r][c] -= fac * M[col][c]
    return det


def mat_vec_q(A: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((a * b for a, b in zip(row, x)), F(0, 1)) for row in A]


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), F(0, 1)) for j in range(n)] for i in range(m)]


# =============================================================================
# OPPORTUNITY A: D4 / E8 Spherical Lattice Codebooks vs 5-Trit Hypercube Ternary
# =============================================================================


def build_d4_roots() -> list[tuple[Fraction, ...]]:
    roots: list[tuple[Fraction, ...]] = []
    for i, j in itertools.combinations(range(4), 2):
        for si in (-1, 1):
            for sj in (-1, 1):
                v = [F(0)] * 4
                v[i] = F(si)
                v[j] = F(sj)
                roots.append(tuple(v))
    return sorted(roots)


def build_d4_dual_roots() -> list[tuple[Fraction, ...]]:
    """24 minimal vectors of D4* scaled to norm^2 = 2: 8 axis (+-1,0,0,0)*sqrt2 -> use norm^2=1:
    8 axis (+-1,0,0,0) + 16 half-corners (+-1/2)^4, all having norm^2 = 1."""
    vecs: list[tuple[Fraction, ...]] = []
    for i in range(4):
        for s in (-1, 1):
            v = [F(0)] * 4
            v[i] = F(s)
            vecs.append(tuple(v))
    for signs in itertools.product((-1, 1), repeat=4):
        vecs.append(tuple(F(s, 2) for s in signs))
    return sorted(vecs)


def build_e8_roots() -> list[tuple[Fraction, ...]]:
    roots: list[tuple[Fraction, ...]] = []
    # 112 Type-1 roots: (+-1, +-1, 0^6)
    for i, j in itertools.combinations(range(8), 2):
        for si in (-1, 1):
            for sj in (-1, 1):
                v = [F(0)] * 8
                v[i] = F(si)
                v[j] = F(sj)
                roots.append(tuple(v))
    # 128 Type-2 roots: (+-1/2)^8 with even number of minus signs
    for signs in itertools.product((-1, 1), repeat=8):
        if sum(1 for s in signs if s == -1) % 2 == 0:
            roots.append(tuple(F(s, 2) for s in signs))
    return sorted(roots)


def build_signed_perms(base: tuple[Fraction, ...]) -> list[tuple[Fraction, ...]]:
    seen: set[tuple[Fraction, ...]] = set()
    for p in set(itertools.permutations(base)):
        nz_idx = [i for i, x in enumerate(p) if x != 0]
        for signs in itertools.product((-1, 1), repeat=len(nz_idx)):
            arr = list(p)
            for idx, s in zip(nz_idx, signs):
                arr[idx] = arr[idx] * s
            seen.add(tuple(arr))
    return sorted(seen)


def eval_spherical_codebook(
    test_pts: list[tuple[Fraction, ...]],
    codebook: list[tuple[Fraction, ...]],
) -> dict[str, object]:
    """Exact-Q max cos^2 alignment and sin^2 = 1 - cos^2 spherical distortion (zero sqrt)."""
    cb_norms = [norm_sq_q(c) for c in codebook]
    require(all(n > 0 for n in cb_norms), "Codebook contains zero vector")
    min_cos2 = F(2, 1)
    sum_cos2 = F(0, 1)
    sum_sin2 = F(0, 1)
    for u in test_pts:
        u_n2 = norm_sq_q(u)
        require(u_n2 == F(1, 1), "Test point must lie on unit sphere S^(d-1)")
        best = F(-1, 1)
        for c, c_n2 in zip(codebook, cb_norms):
            dp = dot_q(u, c)
            # We allow sign-symmetric or full signed codebook; since all codebooks here are
            # antipodally symmetric (-c in C), max_{c} (u.c)^2 / ||c||^2 is exact cos^2(theta_min).
            c2 = (dp * dp) / c_n2
            if c2 > best:
                best = c2
        if best < min_cos2:
            min_cos2 = best
        sum_cos2 += best
        sum_sin2 += F(1, 1) - best
    n_pts = len(test_pts)
    mean_cos2 = sum_cos2 / n_pts
    mean_sin2 = sum_sin2 / n_pts
    max_sin2 = F(1, 1) - min_cos2
    return {
        "codebook_size": len(codebook),
        "test_points": n_pts,
        "worst_cos2_exact": fstr(min_cos2),
        "worst_cos2_dec": fdec(min_cos2, 6),
        "worst_sin2_exact": fstr(max_sin2),
        "mean_cos2_exact": fstr(mean_cos2),
        "mean_cos2_dec": fdec(mean_cos2, 6),
        "mean_sin2_exact": fstr(mean_sin2),
        "mean_sin2_dec": fdec(mean_sin2, 6),
    }


def run_opportunity_a() -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def add_check(name: str, cond: bool, detail: dict[str, object]) -> None:
        require(cond, f"Opportunity A check failed: {name} | {detail}")
        checks.append({"name": name, "passed": True, "detail": detail})

    # 1. Root systems D4 (24) & E8 (240)
    d4_roots = build_d4_roots()
    d4_dual = build_d4_dual_roots()
    e8_roots = build_e8_roots()

    add_check(
        "d4_root_count_and_norm",
        len(d4_roots) == 24 and all(norm_sq_q(v) == F(2) for v in d4_roots),
        {"d4_roots": len(d4_roots), "norm_sq": "2/1"},
    )
    add_check(
        "e8_root_count_norm_and_even_integrality",
        len(e8_roots) == 240
        and all(norm_sq_q(v) == F(2) for v in e8_roots)
        and all(dot_q(e8_roots[0], v).denominator == 1 for v in e8_roots),
        {"e8_roots": len(e8_roots), "norm_sq": "2/1"},
    )

    # 2. First-principles Voronoi simplex exact-Q NSM derivations
    # D4 fundamental simplex of 24-cell: 384 congruent copies
    d4_verts = [
        (F(0), F(0), F(0), F(0)),
        (F(1), F(0), F(0), F(0)),
        (F(1, 2), F(1, 2), F(0), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
    ]
    d4_vmat = [list(v) for v in d4_verts[1:]]
    d4_vol_simplex = abs(mat_det_q(d4_vmat)) / math.factorial(4)
    d4_vol = d4_vol_simplex * 384
    d4_sum_v = tuple(sum((v[k] for v in d4_verts), F(0)) for k in range(4))
    d4_avg_r2 = (sum((norm_sq_q(v) for v in d4_verts), F(0)) + norm_sq_q(d4_sum_v)) / (5 * 6)
    d4_r2_max = max(norm_sq_q(v) for v in d4_verts)
    # G(D4)^2 = (E[||x||^2] / (4 * sqrt(2)))^2 = E[||x||^2]^2 / (16 * 2) = E[||x||^2]^2 / 32
    g_d4_sq = (d4_avg_r2 * d4_avg_r2) / (16 * d4_vol)
    g_z_sq = F(1, 144)
    d4_vs_z4_nsm_sq = g_d4_sq / g_z_sq

    add_check(
        "d4_voronoi_exact_nsm_derivation",
        d4_vol == F(2) and d4_avg_r2 == F(13, 30) and d4_r2_max == F(1) and g_d4_sq == F(169, 28800) and d4_vs_z4_nsm_sq == F(169, 200),
        {
            "V_D4": fstr(d4_vol),
            "E_r2_D4": fstr(d4_avg_r2),
            "R2_D4": fstr(d4_r2_max),
            "G_D4_sq": fstr(g_d4_sq),
            "G_D4_dec": exact_sqrt_dec(g_d4_sq, 6),
            "G_D4_sq_over_G_Z4_sq": fstr(d4_vs_z4_nsm_sq),
            "G_D4_over_G_Z4_dec": exact_sqrt_dec(d4_vs_z4_nsm_sq, 6),
        },
    )

    # E8 fundamental Weyl alcove: |W(E8)| = 696,729,600 congruent copies
    e8_alphas = [
        [F(1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(1, 2)],
        [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(-1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(-1), F(1), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(-1), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(-1), F(1), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(-1), F(1), F(0)],
    ]
    e8_theta = [F(0), F(0), F(0), F(0), F(0), F(0), F(1), F(1)]
    inv_a = mat_inv_q(e8_alphas)
    omegas = [[inv_a[r][c] for r in range(8)] for c in range(8)]
    marks = [sum((e8_theta[k] * omegas[i][k] for k in range(8)), F(0)) for i in range(8)]
    e8_verts = [tuple([F(0)] * 8)] + [tuple(omegas[i][k] / marks[i] for k in range(8)) for i in range(8)]
    e8_vmat = [list(v) for v in e8_verts[1:]]
    e8_vol = (abs(mat_det_q(e8_vmat)) / math.factorial(8)) * 696729600
    e8_sum_v = tuple(sum((v[k] for v in e8_verts), F(0)) for k in range(8))
    e8_avg_r2 = (sum((norm_sq_q(v) for v in e8_verts), F(0)) + norm_sq_q(e8_sum_v)) / (9 * 10)
    e8_r2_max = max(norm_sq_q(v) for v in e8_verts)
    g_e8 = e8_avg_r2 / 8  # V(E8) = 1
    g_z8 = F(1, 12)
    e8_vs_z8_nsm = g_e8 / g_z8

    add_check(
        "e8_voronoi_exact_nsm_derivation",
        e8_vol == F(1) and e8_avg_r2 == F(929, 1620) and e8_r2_max == F(1) and g_e8 == F(929, 12960) and e8_vs_z8_nsm == F(929, 1080),
        {
            "V_E8": fstr(e8_vol),
            "coxeter_marks": [int(m) for m in marks],
            "E_r2_E8": fstr(e8_avg_r2),
            "R2_E8": fstr(e8_r2_max),
            "R2_Z8": "2/1",
            "G_E8": fstr(g_e8),
            "G_E8_dec": fdec(g_e8, 6),
            "G_E8_over_G_Z8": fstr(e8_vs_z8_nsm),
            "G_E8_over_G_Z8_dec": fdec(e8_vs_z8_nsm, 6),
        },
    )

    # 3. Exact-Q spherical quantization distortion comparison on S^3 (4D) & S^7 (8D)
    s3_pts = sorted(
        set(
            build_signed_perms((F(1), F(0), F(0), F(0)))
            + build_signed_perms((F(1, 2), F(1, 2), F(1, 2), F(1, 2)))
            + build_signed_perms((F(3, 5), F(4, 5), F(0), F(0)))
            + build_signed_perms((F(1, 3), F(2, 3), F(2, 3), F(0)))
            + build_signed_perms((F(1, 5), F(2, 5), F(2, 5), F(4, 5)))
            + build_signed_perms((F(1, 7), F(4, 7), F(4, 7), F(4, 7)))
        )
    )
    z4_binary = [tuple(F(s) for s in signs) for signs in itertools.product((-1, 1), repeat=4)]
    z4_ternary_nonzero = [
        tuple(F(t) for t in trits)
        for trits in itertools.product((-1, 0, 1), repeat=4)
        if any(t != 0 for t in trits)
    ]
    d4_union_dual = sorted(set(d4_roots + d4_dual))

    s3_z4_bin = eval_spherical_codebook(s3_pts, z4_binary)
    s3_d4_24 = eval_spherical_codebook(s3_pts, d4_roots)
    s3_d4_48 = eval_spherical_codebook(s3_pts, d4_union_dual)
    s3_z4_tern = eval_spherical_codebook(s3_pts, z4_ternary_nonzero)

    add_check(
        "s3_d4_dominates_binary_and_matches_48_shell",
        F(s3_d4_24["worst_cos2_exact"]) == F(1, 2)
        and F(s3_z4_bin["worst_cos2_exact"]) == F(1, 4)
        and F(s3_d4_24["mean_sin2_exact"]) < F(s3_z4_bin["mean_sin2_exact"])
        and F(s3_d4_48["worst_cos2_exact"]) > F(s3_d4_24["worst_cos2_exact"])
        and F(s3_d4_48["mean_sin2_exact"]) < F(s3_d4_24["mean_sin2_exact"]),
        {
            "s3_test_points": len(s3_pts),
            "z4_binary_16": s3_z4_bin,
            "d4_24_roots": s3_d4_24,
            "d4_48_union_dual": s3_d4_48,
            "z4_ternary_80_nonzero": s3_z4_tern,
        },
    )

    # 8D S^7 exact rational unit-sphere test suite (1.0 bpw head-to-head: E8 vs {+-1}^8)
    s7_pts: list[tuple[Fraction, ...]] = []
    # Exact Pythagorean unit vectors in Q^8 covering axes, pairs, 4-blocks, full 8D
    s7_seeds = [
        (F(1), F(0), F(0), F(0), F(0), F(0), F(0), F(0)),
        (F(3, 5), F(4, 5), F(0), F(0), F(0), F(0), F(0), F(0)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(0), F(0), F(0), F(0)),
        (F(1, 4), F(1, 4), F(1, 4), F(1, 4), F(1, 4), F(1, 4), F(1, 4), F(3, 4)),
        (F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(2, 3), F(0), F(0)),
        (F(1, 5), F(1, 5), F(1, 5), F(1, 5), F(2, 5), F(2, 5), F(2, 5), F(3, 5)),
    ]
    # Take deterministic subset of permutations/signs to stay fast (<0.5s) while covering all octants
    for seed in s7_seeds:
        for shift in range(8):
            rot = seed[shift:] + seed[:shift]
            s7_pts.append(rot)
            # flip alternating signs
            s7_pts.append(tuple((-x if k % 2 == 1 else x) for k, x in enumerate(rot)))
            s7_pts.append(tuple((-x if k in (0, 3, 5) else x) for k, x in enumerate(rot)))
    s7_pts = sorted(set(s7_pts))

    z8_binary = [tuple(F(s) for s in signs) for signs in itertools.product((-1, 1), repeat=8)]
    e8_axis_16 = []
    for i in range(8):
        for s in (-1, 1):
            v = [F(0)] * 8
            v[i] = F(s)
            e8_axis_16.append(tuple(v))
    e8_256 = sorted(set(e8_roots + e8_axis_16))
    require(len(e8_256) == 256 and len(z8_binary) == 256, "8D 1-bpw codebooks must have 256 entries")

    s7_z8_bin = eval_spherical_codebook(s7_pts, z8_binary)
    s7_e8_240 = eval_spherical_codebook(s7_pts, e8_roots)
    s7_e8_256 = eval_spherical_codebook(s7_pts, e8_256)

    add_check(
        "s7_e8_dominates_hypercube_at_equal_1bpw",
        F(s7_e8_240["worst_cos2_exact"]) == F(1, 2)
        and F(s7_z8_bin["worst_cos2_exact"]) == F(1, 8)
        and F(s7_e8_256["mean_sin2_exact"]) < F(s7_e8_240["mean_sin2_exact"])
        and F(s7_e8_240["mean_sin2_exact"]) < F(s7_z8_bin["mean_sin2_exact"]),
        {
            "s7_test_points": len(s7_pts),
            "z8_binary_256": s7_z8_bin,
            "e8_240_roots": s7_e8_240,
            "e8_256_zero_waste": s7_e8_256,
            "worst_cos2_gain_e8_over_z8": fstr(F(s7_e8_240["worst_cos2_exact"]) / F(s7_z8_bin["worst_cos2_exact"])),
        },
    )

    # 4. Packing efficiency & Gaussian rate-distortion MSE reduction vs 5-trit ternary
    # Ternary entropy rate R_3 = log2(3) -> 2^(-2*(2 - log2(3))) = 3^2 / 2^4 = 9/16 EXACT!
    rate_factor_2bpw_vs_trit = F(9, 16)
    e8_2bpw_mse_ratio = rate_factor_2bpw_vs_trit * e8_vs_z8_nsm  # 9/16 * 929/1080 = 929/1920
    d4_2bpw_mse_ratio_sq = (rate_factor_2bpw_vs_trit**2) * d4_vs_z4_nsm_sq  # (81/256) * (169/200) = 13689/51200

    # Exact Hone-0 130.65M weight counts from hone_scale2_167bpw.hsram
    core_w = 122159104
    emb_w = 8388608
    aux_b = 239760
    emb_int8_b = 8421376
    emb_4b_b = (emb_w // 2) + 32768  # 4-bit E8 emb + FP32 row scales
    cur_core_b = 24978368
    cur_scale_overhead_b = cur_core_b - ((core_w + 4) // 5)  # 546,547 B exact row-scale overhead in Hone-0
    l3_24mib = 24 * 1024 * 1024  # 25,165,824 B
    l3_32mib = 32 * 1024 * 1024  # 33,554,432 B
    bf16_total_b = 249 * 1024 * 1024  # 261,095,424 B

    footprints = {}
    for label, bits_per_block, block_dim in [
        ("e8_1p0bpw_256states", 8, 8),
        ("e8_1p5bpw_12b_per_8d", 12, 8),
        ("d4_or_e8_2p0bpw_zero_waste", 16, 8),
    ]:
        require((core_w * bits_per_block) % (8 * block_dim) == 0, "Non-integer byte count")
        payload_b = (core_w * bits_per_block) // (8 * block_dim)
        core_total_b = payload_b + cur_scale_overhead_b
        full_int8emb_b = core_total_b + emb_int8_b + aux_b
        full_4bemb_b = core_total_b + emb_4b_b + aux_b
        footprints[label] = {
            "payload_bpw": fstr(F(bits_per_block, block_dim)),
            "core_payload_bytes": payload_b,
            "core_payload_mib": fdec(F(payload_b, 1024 * 1024), 3),
            "core_with_scales_bytes": core_total_b,
            "core_with_scales_mib": fdec(F(core_total_b, 1024 * 1024), 3),
            "fits_24mib_l3": core_total_b <= l3_24mib,
            "fits_32mib_l3": core_total_b <= l3_32mib,
            "full_int8emb_mib": fdec(F(full_int8emb_b, 1024 * 1024), 3),
            "full_4bemb_mib": fdec(F(full_4bemb_b, 1024 * 1024), 3),
            "compression_vs_bf16_4bemb": fdec(F(bf16_total_b, full_4bemb_b), 2),
        }

    # Quantitative Hone-0 LM PPL gap closure prediction (strictly theoretical rate-distortion,
    # measured_live_experiment=False, exact rational exp/ln!)
    # Measured Scale-2 Hone-0 LM PPLs (exact decimal rationals):
    wt_bf16 = F(240593, 10000)
    wt_hone = F(308725, 10000)
    fw_bf16 = F(342218, 10000)
    fw_hone = F(428301, 10000)
    dce_wt = exact_rational_ln(wt_hone / wt_bf16)
    dce_fw = exact_rational_ln(fw_hone / fw_bf16)
    pred_wt_e8_2bpw = wt_bf16 * exact_rational_exp(dce_wt * e8_2bpw_mse_ratio)
    pred_fw_e8_2bpw = fw_bf16 * exact_rational_exp(dce_fw * e8_2bpw_mse_ratio)
    ppl_gap_closed_wt = (wt_hone - pred_wt_e8_2bpw) / (wt_hone - wt_bf16)
    ppl_gap_closed_fw = (fw_hone - pred_fw_e8_2bpw) / (fw_hone - fw_bf16)

    add_check(
        "hone0_rd_mse_reduction_and_l3_budget",
        e8_2bpw_mse_ratio == F(929, 1920)
        and e8_2bpw_mse_ratio < F(1, 2)
        and d4_2bpw_mse_ratio_sq == F(13689, 51200)
        and footprints["e8_1p5bpw_12b_per_8d"]["fits_24mib_l3"]
        and footprints["d4_or_e8_2p0bpw_zero_waste"]["fits_32mib_l3"]
        and ppl_gap_closed_wt > F(1, 2)
        and ppl_gap_closed_fw > F(1, 2),
        {
            "packing_util_5trit": "243/256",
            "packing_util_d4_e8": "256/256",
            "rate_factor_2bpw_vs_trit": fstr(rate_factor_2bpw_vs_trit),
            "e8_2bpw_mse_ratio_exact": fstr(e8_2bpw_mse_ratio),
            "e8_2bpw_mse_reduction_pct": fdec((1 - e8_2bpw_mse_ratio) * 100, 2),
            "d4_2bpw_mse_ratio_sq_exact": fstr(d4_2bpw_mse_ratio_sq),
            "d4_2bpw_mse_ratio_dec": exact_sqrt_dec(d4_2bpw_mse_ratio_sq, 6),
            "measured_live_experiment": False,
            "pred_wt103_ppl_e8_2bpw": fdec(pred_wt_e8_2bpw, 3),
            "pred_fwedu_ppl_e8_2bpw": fdec(pred_fw_e8_2bpw, 3),
            "pred_wt103_ppl_gap_closed_pct": fdec(ppl_gap_closed_wt * 100, 2),
            "pred_fwedu_ppl_gap_closed_pct": fdec(ppl_gap_closed_fw * 100, 2),
        },
    )

    return {
        "checks_passed": len(checks),
        "checks": checks,
        "hone0_footprints": footprints,
    }


# =============================================================================
# OPPORTUNITY B: P11 Lumpability x H8 Woodbury Certified-Error Context Engine
# =============================================================================


def woodbury_rank1_update(
    S_inv: list[list[Fraction]], k: list[Fraction]
) -> list[list[Fraction]]:
    """Exact-Q Sherman-Morrison rank-1 inverse update: (S + k k^T)^(-1)."""
    d = len(k)
    u = mat_vec_q(S_inv, k)
    denom = F(1, 1) + sum((k[i] * u[i] for i in range(d)), F(0, 1))
    require(denom != 0, "Woodbury denominator zero")
    return [[S_inv[i][j] - (u[i] * u[j]) / denom for j in range(d)] for i in range(d)]


def run_opportunity_b() -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def add_check(name: str, cond: bool, detail: dict[str, object]) -> None:
        require(cond, f"Opportunity B check failed: {name} | {detail}")
        checks.append({"name": name, "passed": True, "detail": detail})

    # Exact rational orthonormal basis Pi (3 x 6) in Q^{3x6}: Pi * Pi^T = I_3
    # Row 0: (3/5, 4/5, 0, 0, 0, 0)
    # Row 1: (0, 0, 5/13, 12/13, 0, 0)
    # Row 2: (0, 0, 0, 0, 1/2, 1/2)? No, norm^2=1/2 -> use (3/5, 4/5) again!
    # Row 2: (0, 0, 0, 0, 4/5, -3/5)
    Pi = [
        [F(3, 5), F(4, 5), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(5, 13), F(12, 13), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(4, 5), F(-3, 5)],
    ]
    Pi_T = [[Pi[r][c] for r in range(3)] for c in range(6)]
    # Orthogonal complement basis Pi_perp (3 x 6): Pi_perp * Pi^T = 0, Pi_perp * Pi_perp^T = I_3
    Pi_perp = [
        [F(-4, 5), F(3, 5), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(-12, 13), F(5, 13), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(3, 5), F(4, 5)],
    ]
    prod_id = mat_mul_q(Pi, Pi_T)
    prod_orth = mat_mul_q(Pi, [[Pi_perp[r][c] for r in range(3)] for c in range(6)])
    add_check(
        "orthonormal_lump_projector",
        prod_id == [[F(1 if i == j else 0) for j in range(3)] for i in range(3)]
        and prod_orth == [[F(0) for _ in range(3)] for _ in range(3)],
        {"D": 6, "d": 3, "Pi_PiT_is_I3": True, "Pi_PiPerpT_is_0": True},
    )

    # Regime 1: Exact lumpability (||R_t|| = 0 for all t) across T = 4, 16, 64, 128
    # Even queries with nonzero ker(Pi) component have EXACT 0/1 recall error!
    a_ridge = F(1, 2)
    q_test = [F(7, 5), F(-2, 5), F(11, 13), F(3, 13), F(-1, 5), F(9, 5)]  # has nonzero ker(Pi)!
    q_proj = mat_vec_q(Pi, q_test)
    q_perp = mat_vec_q(Pi_perp, q_test)
    require(any(x != 0 for x in q_perp), "Test query must have nonzero orthogonal component")

    S_full = [[a_ridge if i == j else F(0) for j in range(6)] for i in range(6)]
    b_full = [F(0)] * 6
    S_lump_inv = [[F(1) / a_ridge if i == j else F(0) for j in range(3)] for i in range(3)]
    b_lump = [F(0)] * 3

    zero_err_records = {}
    for t in range(1, 129):
        # Deterministic lumped coordinates z_t in Q^3 -> k_t = Pi^T z_t has exact ||R_t|| = 0
        z_t = [F((t % 5) - 2, 3), F(((2 * t + 1) % 7) - 3, 4), F(((3 * t) % 5) - 2, 2)]
        k_t = mat_vec_q(Pi_T, z_t)
        v_t = F((t % 11) - 5, 2)
        # Verify residual R_t = k_t - Pi^T (Pi k_t) == 0
        k_bar = mat_vec_q(Pi, k_t)
        r_t = [k_t[i] - mat_vec_q(Pi_T, k_bar)[i] for i in range(6)]
        require(all(x == 0 for x in r_t), "Exact lumped stream must have 0 residual")
        for i in range(6):
            b_full[i] += v_t * k_t[i]
            for j in range(6):
                S_full[i][j] += k_t[i] * k_t[j]
        for i in range(3):
            b_lump[i] += v_t * k_bar[i]
        S_lump_inv = woodbury_rank1_update(S_lump_inv, k_bar)

        if t in (4, 16, 64, 128):
            S_full_inv = mat_inv_q(S_full)
            w_full = mat_vec_q(S_full_inv, b_full)
            w_lump = mat_vec_q(S_lump_inv, b_lump)
            y_full = sum((w_full[i] * q_test[i] for i in range(6)), F(0))
            y_lump = sum((w_lump[i] * q_proj[i] for i in range(3)), F(0))
            err = abs(y_full - y_lump)
            zero_err_records[f"T={t}"] = {
                "y_full": fstr(y_full),
                "y_lump_woodbury": fstr(y_lump),
                "abs_err": fstr(err),
            }
            require(err == F(0), f"Nonzero recall error at T={t}")

    add_check(
        "p11_h8_exact_lumpability_zero_recall_error_all_T",
        all(rec["abs_err"] == "0/1" for rec in zero_err_records.values()),
        zero_err_records,
    )

    # Regime 2: Inhomogeneous P11 x H8 telescope bound + Adaptive Retention Trigger vs FIFO null
    # Construct 40-token stream: 36 tokens purely in lumped subspace (||R_t||_1 = 0),
    # 4 sparse novel tokens at t in {3, 11, 19, 27} with orthogonal component (||R_t||_1 > 0).
    T_stream = 40
    novel_steps = {3, 11, 19, 27}
    stream_kv: list[tuple[int, list[Fraction], Fraction, Fraction]] = []
    for t in range(1, T_stream + 1):
        z_t = [F((t % 3) - 1, 2), F(((t + 1) % 3) - 1, 2), F(((2 * t) % 3) - 1, 2)]
        k_t = mat_vec_q(Pi_T, z_t)
        if t in novel_steps:
            # Add exact orthogonal residual in ker(Pi)
            orth_c = [F(1 if (t == 3 or t == 27) else 0), F(1 if t == 11 else 0), F(1 if t == 19 else 0)]
            r_vec = mat_vec_q([[Pi_perp[r][c] for r in range(3)] for c in range(6)], orth_c)
            k_t = [k_t[i] + r_vec[i] for i in range(6)]
        k_bar = mat_vec_q(Pi, k_t)
        r_t = [k_t[i] - mat_vec_q(Pi_T, k_bar)[i] for i in range(6)]
        r_l1 = sum((abs(x) for x in r_t), F(0))
        v_t = F(t % 7 + 1, 2)
        stream_kv.append((t, k_t, v_t, r_l1))

    # Full exact ridge oracle on all 40 tokens
    S_all = [[a_ridge if i == j else F(0) for j in range(6)] for i in range(6)]
    b_all = [F(0)] * 6
    for _t, k_t, v_t, _rl1 in stream_kv:
        for i in range(6):
            b_all[i] += v_t * k_t[i]
            for j in range(6):
                S_all[i][j] += k_t[i] * k_t[j]
    w_all = mat_vec_q(mat_inv_q(S_all), b_all)

    # Pure lumped Woodbury (0 retained KV)
    S_l0 = [[F(1) / a_ridge if i == j else F(0) for j in range(3)] for i in range(3)]
    b_l0 = [F(0)] * 3
    for _t, k_t, v_t, _rl1 in stream_kv:
        kb = mat_vec_q(Pi, k_t)
        for i in range(3):
            b_l0[i] += v_t * kb[i]
        S_l0 = woodbury_rank1_update(S_l0, kb)
    w_l0 = mat_vec_q(S_l0, b_l0)

    # Adaptive trigger (tau = 0): absorb ||R_t||_1 == 0 into 3x3 Woodbury, retain ||R_t||_1 > 0
    # in sparse residual KV buffer (exact 4/40 tokens = 10% KV budget!).
    # Exact block-Schur hybrid solve: lumped 3x3 Woodbury + 4 exact full-key rank-1 Woodbury updates!
    retained_adaptive = [item for item in stream_kv if item[3] > F(0)]
    absorbed_adaptive = [item for item in stream_kv if item[3] == F(0)]
    # Reconstruct full inverse using ONLY 3x3 Woodbury state for the 36 absorbed tokens
    # lifted via Pi^T S_lump_abs Pi + a I_perp, then 4 rank-1 updates for retained tokens!
    S_abs_3 = [[a_ridge if i == j else F(0) for j in range(3)] for i in range(3)]
    b_abs_3 = [F(0)] * 3
    for _t, k_t, v_t, _rl1 in absorbed_adaptive:
        kb = mat_vec_q(Pi, k_t)
        for i in range(3):
            b_abs_3[i] += v_t * kb[i]
            for j in range(3):
                S_abs_3[i][j] += kb[i] * kb[j]
    # Lift S_abs_3 to full 6D: S_lift = Pi^T S_abs_3 Pi + a * Pi_perp^T Pi_perp
    # Note: this uses ONLY the 3x3 lumped state (zero absorbed KV stored!) + 4 retained tokens!
    Pi_perp_T = [[Pi_perp[r][c] for r in range(3)] for c in range(6)]
    P_perp = mat_mul_q(Pi_perp_T, Pi_perp)
    S_hyb = mat_mul_q(mat_mul_q(Pi_T, S_abs_3), Pi)
    for i in range(6):
        for j in range(6):
            S_hyb[i][j] += a_ridge * P_perp[i][j]
    b_hyb = mat_vec_q(Pi_T, b_abs_3)
    for _t, k_t, v_t, _rl1 in retained_adaptive:
        for i in range(6):
            b_hyb[i] += v_t * k_t[i]
            for j in range(6):
                S_hyb[i][j] += k_t[i] * k_t[j]
    w_hyb = mat_vec_q(mat_inv_q(S_hyb), b_hyb)

    # Matched-budget FIFO eviction null (retains ONLY the last 4 tokens: t=37..40, all lumped!)
    retained_fifo = stream_kv[-len(retained_adaptive) :]
    absorbed_fifo = stream_kv[: -len(retained_adaptive)]
    S_f_3 = [[a_ridge if i == j else F(0) for j in range(3)] for i in range(3)]
    b_f_3 = [F(0)] * 3
    for _t, k_t, v_t, _rl1 in absorbed_fifo:
        kb = mat_vec_q(Pi, k_t)
        for i in range(3):
            b_f_3[i] += v_t * kb[i]
            for j in range(3):
                S_f_3[i][j] += kb[i] * kb[j]
    S_fifo = mat_mul_q(mat_mul_q(Pi_T, S_f_3), Pi)
    for i in range(6):
        for j in range(6):
            S_fifo[i][j] += a_ridge * P_perp[i][j]
    b_fifo = mat_vec_q(Pi_T, b_f_3)
    for _t, k_t, v_t, _rl1 in retained_fifo:
        for i in range(6):
            b_fifo[i] += v_t * k_t[i]
            for j in range(6):
                S_fifo[i][j] += k_t[i] * k_t[j]
    w_fifo = mat_vec_q(mat_inv_q(S_fifo), b_fifo)

    # Evaluate recall error across all 40 stream keys as queries!
    err_l0_max = F(0)
    err_hyb_max = F(0)
    err_fifo_max = F(0)
    err_fifo_sum = F(0)
    for _t, k_t, _v_t, _rl1 in stream_kv:
        y_true = sum((w_all[i] * k_t[i] for i in range(6)), F(0))
        y_l0 = sum((w_l0[i] * mat_vec_q(Pi, k_t)[i] for i in range(3)), F(0))
        y_hyb = sum((w_hyb[i] * k_t[i] for i in range(6)), F(0))
        y_fifo = sum((w_fifo[i] * k_t[i] for i in range(6)), F(0))
        e_l0 = abs(y_true - y_l0)
        e_hyb = abs(y_true - y_hyb)
        e_fifo = abs(y_true - y_fifo)
        if e_l0 > err_l0_max:
            err_l0_max = e_l0
        if e_hyb > err_hyb_max:
            err_hyb_max = e_hyb
        if e_fifo > err_fifo_max:
            err_fifo_max = e_fifo
        err_fifo_sum += e_fifo

    add_check(
        "p11_h8_adaptive_kv_trigger_exact_zero_vs_fifo_null",
        len(retained_adaptive) == 4
        and err_hyb_max == F(0)
        and err_l0_max > F(1, 2)
        and err_fifo_max > F(1, 2),
        {
            "T_stream": T_stream,
            "retained_kv_count": len(retained_adaptive),
            "kv_compression_ratio": fstr(F(T_stream, len(retained_adaptive))),
            "adaptive_trigger_max_err": fstr(err_hyb_max),
            "pure_lumped_max_err": fstr(err_l0_max),
            "pure_lumped_max_err_dec": fdec(err_l0_max, 6),
            "matched_fifo_null_max_err": fstr(err_fifo_max),
            "matched_fifo_null_max_err_dec": fdec(err_fifo_max, 6),
            "matched_fifo_null_sum_err_dec": fdec(err_fifo_sum, 6),
        },
    )

    # Regime 3: Exact inhomogeneous telescope bound ||Pi x_T - x_bar_T||_1 <= sum_{t=1}^T ||R_t||_1
    # Test on contractive 2-block Markov/moment pushforward with time-varying defect deltas
    # x_{t} = (1 - beta) * x_{t-1} + u_t, bar_x_t = (1 - beta) * bar_x_{t-1} + bar_u_t
    # where Pi(u_t) - bar_u_t = r_t (defect at step t) and 0 < 1 - beta <= 1 (non-expansive!).
    beta = F(1, 4)  # contraction factor 3/4 <= 1
    deltas = [F(1, 20), F(1, 40), F(3, 4), F(1, 50), F(1, 20), F(9, 10), F(1, 25), F(1, 40)]
    tau = F(1, 10)

    def simulate_telescope(step_defects: list[Fraction]) -> tuple[Fraction, Fraction]:
        err_vec = F(0)
        for d_t in step_defects:
            err_vec = (F(1) - beta) * err_vec + d_t
        return abs(err_vec), sum((abs(d) for d in step_defects), F(0))

    raw_err, raw_bound = simulate_telescope(deltas)
    # Adaptive filter: retain steps with d_t > tau (zeroing their defect)
    filtered_defects = [F(0) if d > tau else d for d in deltas]
    filt_err, filt_bound = simulate_telescope(filtered_defects)
    absorbed_cnt = sum(1 for d in deltas if d <= tau)
    tau_ceiling = absorbed_cnt * tau

    add_check(
        "p11_inhomogeneous_telescope_and_tau_trigger",
        raw_err <= raw_bound
        and filt_err <= filt_bound
        and filt_bound <= tau_ceiling
        and filt_bound < raw_bound
        and raw_bound == F(93, 50)
        and filt_bound == F(21, 100),
        {
            "T_steps": len(deltas),
            "tau": fstr(tau),
            "raw_final_err": fstr(raw_err),
            "raw_telescope_bound": fstr(raw_bound),
            "adaptive_retained_count": len(deltas) - absorbed_cnt,
            "adaptive_final_err": fstr(filt_err),
            "adaptive_telescope_bound": fstr(filt_bound),
            "adaptive_tau_ceiling": fstr(tau_ceiling),
            "bound_reduction_ratio": fstr(raw_bound / filt_bound),
        },
    )

    return {"checks_passed": len(checks), "checks": checks}


# =============================================================================
# OPPORTUNITY C: Verge M13 x HoneCore x PC-WSC Kill-Gate & Wishart Drift Law
# =============================================================================


def wishart_r_drift_direct_and_closed(a: Fraction, c: Fraction, s: Fraction) -> tuple[Fraction, Fraction]:
    require(a > 0, "a must be > 0 for non-singular Wishart pullback")
    require(c > 0 and s >= 0, "c > 0, s >= 0 required for ratio")
    c2 = c * c
    s2 = s * s
    h2 = c2 + s2
    # Direct from G_a = diag(1 + a, a): w_a = (c/(1+a), s/a)
    w1 = c / (F(1) + a)
    w2 = s / a
    e_anc_a = (w1 * w1) / (w1 * w1 + w2 * w2)
    e_anc_lora = c2 / h2
    direct = e_anc_lora / e_anc_a
    closed = (c2 / h2) + (((F(1) + a) / a) ** 2) * (s2 / h2)
    return direct, closed


def evaluate_pretrain_kill_gate(cfg: dict[str, object]) -> dict[str, object]:
    """Deterministic $0 pre-training formal kill-gate uniting Verge M13, HoneCore, PC-WSC."""
    reasons: list[str] = []
    a = F(str(cfg["a_ridge"]))
    c = F(str(cfg["cos_num"]))
    s = F(str(cfg["sin_num"]))
    core_bytes = int(cfg["core_bytes"])
    l3_cap_bytes = int(cfg["l3_cap_bytes"])
    max_lump_err = F(str(cfg["max_lump_err"]))
    lump_cap = F(str(cfg["lump_cap"]))
    axioms = list(cfg["lean_axioms"])

    if a <= 0:
        reasons.append("REJECT_RIDGE_SINGULARITY_A_LE_0")
        r_val = None
    else:
        direct, closed = wishart_r_drift_direct_and_closed(a, c, s)
        require(direct == closed, "Wishart identity mismatch")
        r_val = direct
        if r_val < F(100, 1):
            reasons.append("REJECT_INSUFFICIENT_WISHART_DRIFT_PROTECTION_LT_100X")
    if core_bytes > l3_cap_bytes:
        reasons.append("REJECT_L3_CACHE_BUDGET_OVERFLOW")
    if max_lump_err > lump_cap:
        reasons.append("REJECT_P11_LUMPABILITY_CEILING_EXCEEDED")
    if len(axioms) > 0:
        reasons.append("REJECT_DI1_NON_EMPTY_LEAN_AXIOMS")

    return {
        "name": cfg["name"],
        "admitted": len(reasons) == 0,
        "verdict": "ADMITTED_FOR_GPU" if len(reasons) == 0 else "REJECTED_AT_ZERO_DOLLARS",
        "r_drift": fstr(r_val) if r_val is not None else "SINGULAR",
        "reasons": reasons,
    }


def run_opportunity_c() -> dict[str, object]:
    checks: list[dict[str, object]] = []

    def add_check(name: str, cond: bool, detail: dict[str, object]) -> None:
        require(cond, f"Opportunity C check failed: {name} | {detail}")
        checks.append({"name": name, "passed": True, "detail": detail})

    # 1. Exact identity across ridge grid & Pythagorean angles
    ridges = [F(1, 250), F(1, 100), F(1, 20), F(1, 5), F(1, 1), F(10000, 1)]
    angles = [
        ("53.1deg_3_4_5", F(3, 5), F(4, 5)),
        ("67.4deg_5_12_13", F(5, 13), F(12, 13)),
        ("73.7deg_7_24_25", F(7, 25), F(24, 25)),
        ("79.6deg_11_60_61", F(11, 61), F(60, 61)),
    ]
    grid: dict[str, dict[str, str]] = {}
    for alabel, c, s in angles:
        require(c * c + s * s == F(1), "Angle not on unit circle")
        grid[alabel] = {}
        prev_r = None
        for a in ridges:
            direct, closed = wishart_r_drift_direct_and_closed(a, c, s)
            require(direct == closed, "Identity mismatch")
            # Excess above 1: ((1+a)^2 - a^2)/a^2 * s^2 = (2a + 1)/a^2 * s^2
            excess = ((2 * a + 1) / (a * a)) * (s * s)
            require(direct == F(1) + excess, "Excess identity mismatch")
            if prev_r is not None:
                require(direct < prev_r, "Strict anti-monotonicity in a violated")
            prev_r = direct
            grid[alabel][fstr(a)] = fstr(direct)

    # Check strict monotonicity in theta at fixed a = 1/100
    r_theta_seq = [F(grid[alabel]["1/100"]) for alabel, _, _ in angles]
    add_check(
        "wishart_exact_identity_and_bimonotonicity",
        all(r_theta_seq[i] < r_theta_seq[i + 1] for i in range(len(r_theta_seq) - 1))
        and grid["79.6deg_11_60_61"]["1/250"] == "226803721/3721"
        and grid["79.6deg_11_60_61"]["1/100"] == "36723721/3721"
        and grid["79.6deg_11_60_61"]["1/20"] == "1587721/3721"
        and F(1) < F(grid["79.6deg_11_60_61"]["10000/1"]) < F(1001, 1000),
        {
            "hone0_h7_lm_a_1_250": grid["79.6deg_11_60_61"]["1/250"],
            "hone0_h7_lm_dec": fdec(F(grid["79.6deg_11_60_61"]["1/250"]), 3),
            "gi4_30b_a_1_100": grid["79.6deg_11_60_61"]["1/100"],
            "gi4_30b_dec": fdec(F(grid["79.6deg_11_60_61"]["1/100"]), 3),
            "gi4_31b_algo_a_1_20": grid["79.6deg_11_60_61"]["1/20"],
            "gi4_31b_algo_dec": fdec(F(grid["79.6deg_11_60_61"]["1/20"]), 3),
            "iso_null_a_10000": grid["79.6deg_11_60_61"]["10000/1"],
            "selectivity_79_vs_53_at_1_100": fstr(
                F(grid["79.6deg_11_60_61"]["1/100"]) / F(grid["53.1deg_3_4_5"]["1/100"])
            ),
        },
    )

    # 2. Scale-invariance across ambient dimension (d=2 vs d=16 zero-padded) & a=0 singularity
    g2 = [F(11, 61), F(60, 61)]
    g16 = [F(11, 61), F(60, 61)] + [F(0)] * 14
    a_test = F(1, 100)
    # diag(1+a, a, ..., a)
    w16 = [g16[0] / (1 + a_test)] + [x / a_test for x in g16[1:]]
    e_anc_16 = (w16[0] * w16[0]) / sum((x * x for x in w16), F(0))
    e_lora_16 = (g16[0] * g16[0]) / sum((x * x for x in g16), F(0))
    r_16 = e_lora_16 / e_anc_16
    det_a0 = mat_det_q([[F(1), F(0)], [F(0), F(0)]])
    add_check(
        "wishart_dimension_invariance_and_a0_singularity",
        r_16 == F(grid["79.6deg_11_60_61"]["1/100"]) and det_a0 == F(0),
        {"r_drift_d2": grid["79.6deg_11_60_61"]["1/100"], "r_drift_d16": fstr(r_16), "det_G0": fstr(det_a0)},
    )

    # 3. $0 Pre-Training Formal Kill-Gate across 6 configs (2 admitted, 4 rejected at $0)
    candidates = [
        {
            "name": "Hone0_E8_1p5bpw_24MiB_L3",
            "a_ridge": "1/250",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 23451379,
            "l3_cap_bytes": 24 * 1024 * 1024,
            "max_lump_err": "0/1",
            "lump_cap": "1/10",
            "lean_axioms": [],
        },
        {
            "name": "Hone0_E8_2p0bpw_32MiB_L3",
            "a_ridge": "1/100",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 31086323,
            "l3_cap_bytes": 32 * 1024 * 1024,
            "max_lump_err": "4/25",
            "lump_cap": "1/5",
            "lean_axioms": [],
        },
        {
            "name": "Bad_A0_RankCollapse",
            "a_ridge": "0/1",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 23451379,
            "l3_cap_bytes": 24 * 1024 * 1024,
            "max_lump_err": "0/1",
            "lump_cap": "1/10",
            "lean_axioms": [],
        },
        {
            "name": "Bad_IsoNull_A10000",
            "a_ridge": "10000/1",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 23451379,
            "l3_cap_bytes": 24 * 1024 * 1024,
            "max_lump_err": "0/1",
            "lump_cap": "1/10",
            "lean_axioms": [],
        },
        {
            "name": "Bad_BF16_L3Overflow",
            "a_ridge": "1/100",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 249 * 1024 * 1024,
            "l3_cap_bytes": 32 * 1024 * 1024,
            "max_lump_err": "0/1",
            "lump_cap": "1/10",
            "lean_axioms": [],
        },
        {
            "name": "Bad_DI1_PropextTainted",
            "a_ridge": "1/100",
            "cos_num": "11/61",
            "sin_num": "60/61",
            "core_bytes": 23451379,
            "l3_cap_bytes": 24 * 1024 * 1024,
            "max_lump_err": "0/1",
            "lump_cap": "1/10",
            "lean_axioms": ["propext"],
        },
    ]
    gate_evals = [evaluate_pretrain_kill_gate(c) for c in candidates]
    admitted = [g["name"] for g in gate_evals if g["admitted"]]
    rejected = [g["name"] for g in gate_evals if not g["admitted"]]
    add_check(
        "pretrain_formal_kill_gate_2_admit_4_reject",
        admitted == ["Hone0_E8_1p5bpw_24MiB_L3", "Hone0_E8_2p0bpw_32MiB_L3"] and len(rejected) == 4,
        {"admitted": admitted, "rejected": rejected, "evaluations": gate_evals},
    )

    return {"checks_passed": len(checks), "checks": checks, "wishart_grid": grid}


def main() -> int:
    opp_a = run_opportunity_a()
    opp_b = run_opportunity_b()
    opp_c = run_opportunity_c()

    payload = {
        "schema_version": "lpi26-triad-portfolio-fusion-s1-v1",
        "zero_float_strict": True,
        "zero_bare_assert": True,
        "measured_live_experiment": False,
        "opportunity_a_lattice_codebook": opp_a,
        "opportunity_b_p11_h8_lumpability": opp_b,
        "opportunity_c_wishart_kill_gate": opp_c,
        "total_checks_passed": int(opp_a["checks_passed"])
        + int(opp_b["checks_passed"])
        + int(opp_c["checks_passed"]),
    }

    out_path = Path(__file__).resolve().parent / "triad_fusion_cert.json"
    serialized = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    out_path.write_text(serialized, encoding="utf-8")
    digest = hashlib.sha256(serialized.encode("utf-8")).hexdigest()
    print(
        f"TRIAD_FUSION_ORACLE PASS | checks={payload['total_checks_passed']}/{payload['total_checks_passed']} "
        f"| cert_sha256={digest}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
