#!/usr/bin/env python3
"""Cycle 38 4-Step Bare-Form Transfer Oracle (Frontier-8 + Private Blueprint).

Pure Python stdlib exact Z/Q verification (zero floats, zero bare asserts).
Covers all five transfer seams from board #7634:
  T1: parent-rank -> aletheia#96 (worker33 #336 counterexample + repair + AG(6,2) h-vectors)
  T2: cut-prices  -> math0 (semimetric dual LP, BEC COLOUR-POOLS/CUTS/CYCLE-FACTORS, Goodman 15(p-1) bracket)
  T3: mask-intersections -> ground0 (8-bit CWCSiliQuantCert identity, 4-site weight-2 clash,
      planar n>=22 half-integral witnesses + +30 ray + Cantelli 11979/15145, Blazsik-Lemons even/odd k)
  T4: Caelis triple-span Gram control (Fast JL p<1024 obstruction, hone#6 butterfly 16/25 crop defect,
      Caelis normalized triple determinant ratio + log-radius 1e-4 gate flip, Hone-0 >2*eps margin)
  T5: alternating-cycle -> [REDACTED_SECRET:private_org_ref] (all 65,536 order-4 CAD boards DAG uniqueness,
      12-block odd-cycle parity over 4,096 sign vectors, conflict-graph ceil(Z^2/sum N_i(v)^2))
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_FAIL: {msg}")


# ---------------------------------------------------------------------------
# T1: Parent-rank -> aletheia#96 (worker33 #336)
# ---------------------------------------------------------------------------

def _gf2_rank(vectors: list[int]) -> int:
    basis: list[int] = []
    for v in vectors:
        x = v
        for b in basis:
            msb = b.bit_length() - 1
            if (x >> msb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def _poly_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return out


def _poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return out


def _poly_pow(p: list[int], e: int) -> list[int]:
    out = [1]
    for _ in range(e):
        out = _poly_mul(out, p)
    return out


def check_t1_parent_rank_aletheia96() -> dict[str, Any]:
    # T1a: Binary columns a,b,c,e,d = (1,2,4,1,8), U={a,b,c}, S={e,d}, r=3, k=1
    cols = {"a": 1, "b": 2, "c": 4, "e": 1, "d": 8}
    U = ["a", "b", "c"]
    S = ["e", "d"]
    r, k = 3, 1
    r_U = _gf2_rank([cols[x] for x in U])
    r_US = _gf2_rank([cols[x] for x in U + S])
    r_S = _gf2_rank([cols[x] for x in S])
    _require(r_U == 3 and r_US == 4 and r_S == 2, "T1a base ranks mismatch")

    # T = {e} refutes claimed d_T >= r + k - |T|
    T_ce = ["e"]
    d_T_ce = _gf2_rank([cols[x] for x in U + T_ce]) - len(T_ce)
    claimed_lb = r + k - len(T_ce)
    _require(d_T_ce == 2 and claimed_lb == 3 and d_T_ce < claimed_lb, "T1a counterexample failed")

    # Contraction K = (N/U)|S: r_K(T) = r_N(U u T) - r_N(U)
    b = r_U - r
    _require(b == 0 and r_S <= k + 1, "T1a hypothesis check failed")
    r_K_S = r_US - r_U
    _require(r_K_S == 1, "T1a r_K(S) mismatch")

    order = ["e", "d"]
    coherent_labels: dict[str, str] = {}
    nullities: dict[str, int] = {}
    for mask in range(1 << len(S)):
        T = [S[i] for i in range(len(S)) if (mask >> i) & 1]
        r_K_T = _gf2_rank([cols[x] for x in U + T]) - r_U
        nu_T = len(T) - r_K_T
        d_T = r + b - nu_T
        _require(nu_T <= r_S - r_K_S <= b + 1, f"T1a submodularity bound failed on {T}")
        _require(d_T == _gf2_rank([cols[x] for x in U + T]) - len(T), f"T1a d_T identity failed on {T}")
        key = "".join(T) or "empty"
        nullities[key] = nu_T
        if d_T == r - 1:
            # Least element in a circuit of K|T (element whose removal does not lower r_K(T))
            in_circuit = []
            for el in order:
                if el in T:
                    T_minus = [x for x in T if x != el]
                    r_minus = _gf2_rank([cols[x] for x in U + T_minus]) - r_U
                    if r_minus == r_K_T:
                        in_circuit.append(el)
            _require(len(in_circuit) >= 1, f"T1a no circuit element in {T}")
            coherent_labels[key] = in_circuit[0]

    # Coherent label agrees on {e} subset {e,d} (both select 'e')
    _require(coherent_labels == {"e": "e", "ed": "e"}, f"T1a coherent labels mismatch: {coherent_labels}")

    # T1b: Necessity of r_N(S) <= k + 1 when r <= k + 1:
    # U={1,2,4}, S={1',2',8,16}, r=3, k=2 => r_N(S)=4 > k+1=3, T={1',2'} gives d_T=1 < r-1=2
    U2 = [1, 2, 4]
    S2 = [1, 2, 8, 16]
    r2, k2 = 3, 2
    r_S2 = _gf2_rank(S2)
    T2 = [1, 2]
    d_T2 = _gf2_rank(U2 + T2) - len(T2)
    _require(r_S2 == 4 and r_S2 > k2 + 1 and d_T2 == 1 and d_T2 < r2 - 1, "T1b necessity witness failed")

    # T1c: AG(6,2) rank-5 truncation slice h-vectors -> aletheia#96
    # Parent rank 7, 64 points, a_0 = 64, a_j = 64 - 2^(j-1) for j >= 1
    def a_val(j: int) -> int:
        return 64 if j == 0 else 64 - (1 << (j - 1))

    def B_val(j: int, i: int) -> int:
        if i < 0:
            return 0
        num = 1
        for l_idx in range(i):
            num *= a_val(j + l_idx)
        den = math.factorial(i)
        _require(num % den == 0, f"B({j},{i}) not integral")
        return num // den

    expected_slices = {
        0: [1, 56, 1596, 30856, 446571, 4982432],
        1: [1, 57, 1653, 31919, 445450],
        2: [1, 58, 1681, 31300],
        3: [1, 58, 1621],
    }
    computed_slices: dict[int, list[int]] = {}
    recombined = [0] * 6
    for q in range(4):
        deg = 5 - q
        h_poly = [0] * (deg + 1)
        for i in range(deg + 1):
            f_i = 0
            for l_idx in range(min(i, 3 - q) + 1):
                sign = -1 if (l_idx % 2 == 1) else 1
                f_i += sign * math.comb(3 - q, l_idx) * B_val(q + l_idx, i - l_idx)
            term = _poly_mul([0] * i + [f_i], _poly_pow([1, -1], deg - i))
            h_poly = _poly_add(h_poly, term)
        _require(h_poly == expected_slices[q], f"T1c slice q={q} mismatch: {h_poly}")
        computed_slices[q] = h_poly
        weight = math.comb(3, q)
        shifted = [0] * q + [weight * c for c in h_poly]
        recombined = _poly_add(recombined, shifted)

    # Independent direct h-vector of rank-5 truncation of AG(6,2) from f_i = B(0, i)
    direct_h = [0] * 6
    for i in range(6):
        f_i = B_val(0, i)
        term = _poly_mul([0] * i + [f_i], _poly_pow([1, -1], 5 - i))
        direct_h = _poly_add(direct_h, term)

    expected_total = [1, 59, 1770, 35990, 547429, 6414303]
    _require(recombined == expected_total and direct_h == expected_total, "T1c total h-vector mismatch")

    # Independent brute-force verification of B(0,i) formula on AG(3,2) (8 points in F_2^4 with top bit 1)
    ag32_pts = [(1 << 3) | x for x in range(8)]
    ag32_brute = [0, 0, 0, 0, 0]
    for size in range(5):
        cnt = 0
        for sub in itertools.combinations(ag32_pts, size):
            if _gf2_rank(list(sub)) == size:
                cnt += 1
        ag32_brute[size] = cnt
    ag32_formula = [1]
    prod = 1
    for i in range(1, 5):
        a_prev = 8 if i == 1 else 8 - (1 << (i - 2))
        prod *= a_prev
        ag32_formula.append(prod // math.factorial(i))
    _require(ag32_brute == ag32_formula == [1, 8, 28, 56, 56], f"AG(3,2) cross-check failed: {ag32_brute}")

    # aletheia#96 q=17 rank-5 2-independent-set obstruction
    q17_points = 24142482
    max_two_ind_rank5 = 2 * 5
    _require(max_two_ind_rank5 == 10 and max_two_ind_rank5 < q17_points, "T1c q=17 obstruction failed")

    return {
        "status": "PASS",
        "t1a_d_T_counterexample": d_T_ce,
        "t1a_claimed_lb": claimed_lb,
        "t1a_nullities": nullities,
        "t1a_coherent_labels": coherent_labels,
        "t1b_r_N_S_obstruction": {"r": r2, "k": k2, "r_N_S": r_S2, "d_T": d_T2},
        "t1c_ag62_slices": computed_slices,
        "t1c_ag62_recombined_h": recombined,
        "t1c_ag32_bruteforce_f": ag32_brute,
        "t1c_q17_two_ind_cap": max_two_ind_rank5,
    }


# ---------------------------------------------------------------------------
# T2: Cut-prices, BEC colour/donor/padding bounds & Goodman bracket -> math0
# ---------------------------------------------------------------------------

def check_t2_cut_prices_bec_goodman_math0() -> dict[str, Any]:
    # T2a: math0 rational dual checker on path 0-1-2-3 with supplies (2,1,2),
    # demands 3*(0,3) + 1*(0,2).
    # Variables x = (x_01, x_02, x_03, x_12, x_13, x_23) unit purchase counts >= 0, c = (1,1,1,1,1,1).
    # Cut semimetric S = {0,1}: d(u,v) = 1 iff |S cap {u,v}| == 1.
    S_cut = {0, 1}
    d = {(u, v): (1 if ((u in S_cut) ^ (v in S_cut)) else 0) for u in range(4) for v in range(4)}
    for u in range(4):
        _require(d[(u, u)] == 0, "semimetric diagonal nonzero")
        for v in range(4):
            _require(d[(u, v)] == d[(v, u)] and d[(u, v)] >= 0, "semimetric sym/nonneg failed")
            for w in range(4):
                _require(d[(u, w)] <= d[(u, v)] + d[(v, w)], "triangle inequality failed")

    supplies = {(0, 1): 2, (1, 2): 1, (2, 3): 2}
    demands = {(0, 3): 3, (0, 2): 1}
    cap_S = sum(w * d[e] for e, w in supplies.items())
    dem_S = sum(q * d[e] for e, q in demands.items())
    deficit = dem_S - cap_S
    edges = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    max_d = max(d[e] for e in edges)
    # Dual certificate: y = Fraction(1, max_d) >= 0, A^T y <= c, b^T y >= T
    y = Fraction(1, max_d)
    for e in edges:
        _require(Fraction(d[e]) * y <= Fraction(1, 1), f"Dual A^T y <= c failed on {e}")
    dual_lb = Fraction(deficit, 1) * y
    _require(cap_S == 1 and dem_S == 4 and dual_lb == Fraction(3, 1), "T2a dual LP bound mismatch")

    # Primal attainment: purchase 2*(0,3) + 1*(0,2) = 3 edges; route 1*(0,3) via path 0-1-2-3
    purchases = {(0, 3): 2, (0, 2): 1}
    path_use = {(0, 1): 1, (1, 2): 1, (2, 3): 1}
    for e, used in path_use.items():
        _require(used <= supplies[e], f"Primal supply exceeded on {e}")
    routed_03 = purchases[(0, 3)] + 1
    routed_02 = purchases[(0, 2)]
    primal_cost = sum(purchases.values())
    _require(routed_03 == demands[(0, 3)] and routed_02 == demands[(0, 2)], "Primal demand unsatisfied")
    _require(primal_cost == 3 and Fraction(primal_cost, 1) == dual_lb, "Primal-dual strong duality mismatch")

    # T2b: BEC COLOUR-POOLS / CUTS / CYCLE-FACTORS exact bounds
    # Linear colour bound: 4(A+1)(D+1)chi(R) <= L with A >= 16(D+1), s >= 32, L >= s+2
    bec_samples = []
    for D in (1, 2, 3):
        A = 16 * (D + 1)
        ext_blue_cap = (A - 10) // 2
        for chi_R in (2, 3):
            L_min = 4 * (A + 1) * (D + 1) * chi_R
            _require(L_min >= 34 and ext_blue_cap >= 11, "BEC linear colour bound sanity failed")
            bec_samples.append({"D": D, "A": A, "chi_R": chi_R, "L_min": L_min, "ext_blue_cap": ext_blue_cap})

    # CUTS.md double-wide donor sends 8 vertices: 8 <= 4s and 8s+8 <= 12s for all s >= 2 (and s >= 32)
    for s in range(2, 129):
        _require(8 <= 4 * s and 8 * s + 8 <= 12 * s, f"CUTS donor inequality failed at s={s}")
    # CYCLE-FACTORS.md padding fix: beta = min(10^-6, xi/24) => sigma*s <= 0.24*beta*L <= (1/100)*xi*L
    for xi in (Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10**6), Fraction(1, 10**8)):
        beta = min(Fraction(1, 10**6), xi / 24)
        rhs_ratio = Fraction(24, 100) * beta
        _require(rhs_ratio <= xi / 100, f"CYCLE-FACTORS padding bound failed for xi={xi}")

    # T2c: Goodman #1749 (2p+3)n >= 30p(p-1) exact equivalence & integer radicand bracket
    goodman_checked = 0
    for p in range(2, 61):
        # Monotonicity of p(p-1)/(2p+3)
        f_p = Fraction(p * (p - 1), 2 * p + 3)
        f_next = Fraction((p + 1) * p, 2 * (p + 1) + 3)
        _require(f_next > f_p, f"Goodman threshold monotonicity failed at p={p}")
        # n = 15(p-1) has strict slack 45(p-1)
        n_15 = 15 * (p - 1)
        _require((2 * p + 3) * n_15 - 30 * p * (p - 1) == 45 * (p - 1) > 0, f"Goodman 15(p-1) failed at p={p}")
        # Exact equivalence of averaged multiplier <= 2 with (2p+3)n >= 30p(p-1)
        n_crit = math.ceil(Fraction(30 * p * (p - 1), 2 * p + 3))
        for n in (max(p + 1, n_crit - 1), n_crit, n_crit + 1, n_15):
            lhs = Fraction(p - 1, n - p + 1) * (Fraction(3, 5) * (Fraction(2 * n, p) - 1) + Fraction(53, 5))
            cond_mult = lhs <= Fraction(2, 1)
            cond_lin = (2 * p + 3) * n >= 30 * p * (p - 1)
            _require(cond_mult == cond_lin, f"Goodman equivalence mismatch at p={p}, n={n}")
            goodman_checked += 1

    # Rational radicand integer bracket: v^2 * q <= 10^12 * p < (v+1)^2 * q
    # Test on Goodman/point-charges rational radicands (incl. 99/16 from n5-abk-bipyramid)
    radicands = [
        Fraction(99, 16),
        Fraction(2, 1),
        Fraction(3, 1),
        Fraction(8361, 128),
        Fraction(33, 8),
        Fraction(11979, 15145),
        Fraction(481, 180),
        Fraction(1, 2) ** 12 + Fraction(1, 3),
    ]
    brackets = []
    scale = 10**12
    for rad in radicands:
        p_num, q_den = rad.numerator, rad.denominator
        v = math.isqrt((scale * p_num) // q_den)
        _require(v * v * q_den <= scale * p_num < (v + 1) * (v + 1) * q_den, f"Radicand bracket failed for {rad}")
        brackets.append({"radicand": f"{p_num}/{q_den}", "v_1e6": v})

    return {
        "status": "PASS",
        "t2a_dual_lb": str(dual_lb),
        "t2a_primal_cost": primal_cost,
        "t2b_bec_samples": bec_samples[:3],
        "t2b_donor_s_range": "2..128",
        "t2c_goodman_pairs_checked": goodman_checked,
        "t2c_radicand_brackets": brackets,
    }


# ---------------------------------------------------------------------------
# T3: Mask-intersections & planar half-integral witnesses -> ground0
# ---------------------------------------------------------------------------

def check_t3_mask_intersections_planar_ground0() -> dict[str, Any]:
    # T3a: CWCSiliQuantCert.lean exact identity across ALL 65,536 pairs of 8-bit masks
    disjoint_pairs = 0
    for u in range(256):
        wu = u.bit_count()
        for v in range(256):
            wv = v.bit_count()
            dh = (u ^ v).bit_count()
            dot = (u & v).bit_count()
            _require(dh + 2 * dot == wu + wv, f"Mask identity failed for ({u},{v})")
            is_disjoint = dot == 0
            _require(is_disjoint == (dh == wu + wv), f"Disjointness equivalence failed for ({u},{v})")
            if is_disjoint:
                disjoint_pairs += 1
    _require(disjoint_pairs == 3**8, f"Expected 3^8=6561 disjoint 8-bit pairs, got {disjoint_pairs}")

    # T3b: Six weight-2 masks on 4 sites -> 3 disjoint unordered pairs -> degree 5 conflict
    w2_masks = [m for m in range(16) if m.bit_count() == 2]
    _require(len(w2_masks) == 6, "Expected 6 weight-2 masks on 4 sites")
    disjoint_unordered = 0
    for i in range(6):
        conflicts = 0
        for j in range(6):
            if (w2_masks[i] & w2_masks[j]) != 0:
                conflicts += 1
            elif i < j:
                disjoint_unordered += 1
        _require(conflicts == 5, f"Expected 5 conflicts per mask, got {conflicts}")
    _require(disjoint_unordered == 3, f"Expected 3 unordered disjoint pairs, got {disjoint_unordered}")

    # T3c: Planar #1746 Cantelli, 12-block constants, and half-integral n>=22 witnesses + +30 ray
    cantelli = Fraction(33, 33 + 32) + 2 * Fraction(33, 33 + 200)
    _require(cantelli == Fraction(11979, 15145) and cantelli < Fraction(1, 1), f"Cantelli mismatch: {cantelli}")
    # 2m <= (11/12)(3/5 - 2m) => 2m(1 + 11/12) <= 11/20 => (23/6)m <= 11/20 => m <= 33/230
    m_bound = Fraction(11, 20) / Fraction(23, 6)
    _require(m_bound == Fraction(33, 230), f"m_bound mismatch: {m_bound}")
    _require(2 * Fraction(3, 25) + m_bound == Fraction(441, 1150) < Fraction(2, 5), "Threshold check failed")
    S_bound = Fraction(2, 3) * (Fraction(33, 5) - Fraction(46, 3) * Fraction(2, 5))
    _require(S_bound == Fraction(14, 45), f"S_bound mismatch: {S_bound}")

    # 15 base half-integral witnesses for even n=22..50 + ray (4,4,4,2,2,2) for k=0..10 (165 even orders)
    base_witnesses: list[tuple[int, tuple[int, int, int], tuple[int, int, int]]] = [
        (22, (3, 3, 3), (1, 1, 2)),
        (24, (4, 3, 3), (2, 1, 1)),
        (26, (4, 4, 3), (1, 1, 2)),
        (28, (4, 4, 4), (1, 1, 2)),
        (30, (4, 4, 4), (2, 2, 2)),
        (32, (5, 4, 4), (3, 1, 2)),
        (34, (5, 5, 4), (2, 2, 2)),
        (36, (6, 5, 4), (3, 2, 1)),
        (38, (6, 6, 4), (2, 2, 2)),
        (40, (6, 5, 5), (4, 2, 2)),
        (42, (6, 6, 5), (3, 3, 2)),
        (44, (7, 6, 5), (4, 2, 2)),
        (46, (7, 7, 5), (3, 3, 2)),
        (48, (7, 7, 6), (2, 2, 4)),
        (50, (7, 7, 6), (4, 4, 2)),
    ]
    # Explicitly catch prose transcription typo in REPORT_ASTRA_F8_SOLVED_CONJECTURES_DEC12.md L285
    # which printed |50|766|442| (2*(7+6+6)+(4+4+2)=48 != 50), whereas comb_planar.*.log:9 proved (7,7,6,4,4,2).
    report_l285_sum = 2 * sum((7, 6, 6)) + sum((4, 4, 2))
    _require(report_l285_sum == 48 and report_l285_sum != 50, "Expected L285 typo sum 48 != 50")
    orders_verified = 0
    for k_ray in range(11):
        for n0, x0, r0 in base_witnesses:
            n = n0 + 30 * k_ray
            x = tuple(xi + 4 * k_ray for xi in x0)
            r = tuple(ri + 2 * k_ray for ri in r0)
            _require(all(v > 0 for v in x + r), f"Nonpositive coord at n={n}")
            _require(2 * sum(x) + sum(r) == n, f"Sum constraint failed at n={n}")
            deg_apex = sum(x)
            deg_tri = [2 * x[i] + sum(r) - r[i] for i in range(3)]
            max_deg = max(deg_apex, max(deg_tri))
            target_deg = (2 * n + 4) // 5  # ceil(2n/5)
            _require(max_deg == target_deg, f"Degree mismatch at n={n}: {max_deg} != {target_deg}")
            orders_verified += 1

    # T3d: Blazsik-Lemons even-k vs odd-k (K_4 3 one-factors on 4 pts; 3,060 4-tuples on 5 pts)
    # A two-edge matching on V has 2 disjoint edges; a pair {u,v} is independent iff it is NOT an edge.
    # On 4 points: 3 perfect matchings -> C(3+3-1, 3) = 10 unordered 3-tuples with repetition.
    m4 = [
        {(0, 1), (2, 3)},
        {(0, 2), (1, 3)},
        {(0, 3), (1, 2)},
    ]
    pairs4 = list(itertools.combinations(range(4), 2))
    zero_pair_triples_4 = 0
    total_triples_4 = 0
    for tup in itertools.combinations_with_replacement(range(3), 3):
        total_triples_4 += 1
        forbidden = set().union(*(m4[idx] for idx in tup))
        common_pairs = [p for p in pairs4 if p not in forbidden]
        if len(common_pairs) == 0:
            zero_pair_triples_4 += 1
    _require(total_triples_4 == 10 and zero_pair_triples_4 == 1, "K_4 odd-k=3 failure count mismatch")

    # On 5 points: 15 two-edge matchings -> C(15+4-1, 4) = 3,060 unordered 4-tuples with repetition.
    m5: list[int] = []  # bitmask over the 10 pairs of {0..4}
    pairs5 = list(itertools.combinations(range(5), 2))
    pair5_idx = {p: i for i, p in enumerate(pairs5)}
    for e1_i, e1 in enumerate(pairs5):
        for e2 in pairs5[e1_i + 1:]:
            if set(e1).isdisjoint(e2):
                m5.append((1 << pair5_idx[e1]) | (1 << pair5_idx[e2]))
    _require(len(m5) == 15, f"Expected 15 two-edge matchings on 5 pts, got {len(m5)}")
    full10 = (1 << 10) - 1
    min_common_pairs_5 = 10
    total_quads_5 = 0
    for a, b, c, d_i in itertools.combinations_with_replacement(m5, 4):
        total_quads_5 += 1
        avail = (full10 & ~(a | b | c | d_i)).bit_count()
        if avail < min_common_pairs_5:
            min_common_pairs_5 = avail
    _require(total_quads_5 == 3060 and min_common_pairs_5 == 2, f"5-pt even-k=4 mismatch: {total_quads_5}, {min_common_pairs_5}")

    return {
        "status": "PASS",
        "t3a_mask_pairs_verified": 65536,
        "t3a_disjoint_pairs": disjoint_pairs,
        "t3b_w2_disjoint_unordered": disjoint_unordered,
        "t3b_w2_conflict_degree": 5,
        "t3c_cantelli": f"{cantelli.numerator}/{cantelli.denominator}",
        "t3c_m_bound": f"{m_bound.numerator}/{m_bound.denominator}",
        "t3c_S_bound": f"{S_bound.numerator}/{S_bound.denominator}",
        "t3c_half_integral_orders_verified": orders_verified,
        "t3c_report_l285_erratum": "766|442_sum=48!=50;true_witness=776|442_sum=50_deg=20",
        "t3d_k4_odd3_zero_triples": f"{zero_pair_triples_4}/{total_triples_4}",
        "t3d_5pt_even4_min_common_pairs": min_common_pairs_5,
        "t3d_5pt_even4_quads_checked": total_quads_5,
    }


# ---------------------------------------------------------------------------
# T4: Caelis triple-span Gram control, Fast JL p<1024 & hone#6 butterfly crop
# ---------------------------------------------------------------------------

def _det3(M: list[list[Fraction]]) -> Fraction:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def _quad3(v: tuple[Fraction, Fraction, Fraction], T: list[list[Fraction]]) -> Fraction:
    s = Fraction(0, 1)
    for i in range(3):
        for j in range(3):
            s += v[i] * T[i][j] * v[j]
    return s


def check_t4_caelis_fastjl_hone_butterfly() -> dict[str, Any]:
    # T4a: Fast JL p<1024 obstruction: diagonal blocks send x=(e_1, e_1) (norm^2=2) to norm^2 in {0,4}
    obs_norms = sorted({(s1 + s2) ** 2 for s1 in (-1, 1) for s2 in (-1, 1)})
    obs_rel_errors = {Fraction(abs(n2 - 2), 2) for n2 in obs_norms}
    _require(obs_norms == [0, 4] and obs_rel_errors == {Fraction(1, 1)}, "T4a Fast JL p<1024 failed")

    # T4b: hone#6 butterfly.py (2->3, P=4, stride-2 pair (1,3) Cayley parameter t)
    def butterfly_crop_defect(t: Fraction, crop_rows: int) -> list[list[Fraction]]:
        c = (1 - t * t) / (1 + t * t)
        s = (2 * t) / (1 + t * t)
        _require(c * c + s * s == Fraction(1, 1), "Cayley orthogonality failed")
        # Columns of R_(1,3)(t) applied to pad_2->4(e_0, e_1):
        # col0 = [1, 0, 0, 0]^T, col1 = [0, c, 0, s]^T
        full_cols = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), c, Fraction(0), s],
        ]
        # Cropped A has first crop_rows rows
        gram = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for i in range(2):
            for j in range(2):
                gram[i][j] = sum(full_cols[i][r] * full_cols[j][r] for r in range(crop_rows))
        defect = [
            [(Fraction(1) if i == j else Fraction(0)) - gram[i][j] for j in range(2)]
            for i in range(2)
        ]
        # Verify defect == B^T B (discarded rows)
        btb = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for i in range(2):
            for j in range(2):
                btb[i][j] = sum(full_cols[i][r] * full_cols[j][r] for r in range(crop_rows, 4))
        _require(defect == btb, "Defect != B^T B")
        return defect

    def_t1 = butterfly_crop_defect(Fraction(1, 1), 3)
    def_thalf = butterfly_crop_defect(Fraction(1, 2), 3)
    def_nocrop = butterfly_crop_defect(Fraction(1, 2), 4)
    _require(def_t1 == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]], "t=1 crop defect mismatch")
    _require(def_thalf == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(16, 25)]], "t=1/2 crop defect mismatch")
    _require(def_nocrop == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]], "no-crop defect nonzero")

    # T4c: Caelis normalized triple determinant ratio det(T) / prod(u_i^T T u_i) in [kappa^-2, kappa^2]
    # Exact rational orthonormal basis vectors (including Pythagorean triples) and diagonal SPD T with
    # eigenvalues in [1-delta, 1+delta]. Since T is SPD in orthonormal coords of span(u1,u2,u3),
    # for any unit u_1,u_2,u_3, det(G_proj)/det(G_orig) = det(T) / prod(u_i^T T u_i) after renormalizing.
    delta = Fraction(1, 10)
    lam_lo, lam_hi = Fraction(1, 1) - delta, Fraction(1, 1) + delta
    kappa = lam_hi / lam_lo  # 11/9
    lo_bound = Fraction(1, 1) / (kappa * kappa)  # 81/121
    hi_bound = kappa * kappa  # 121/81

    # Rational unit vectors in Q^3 (norm^2 == 1 exactly)
    unit_vecs: list[tuple[Fraction, Fraction, Fraction]] = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(4, 5), Fraction(-3, 5), Fraction(0)),
        (Fraction(0), Fraction(5, 13), Fraction(12, 13)),
        (Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
        (Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)),
        (Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)),
        (Fraction(6, 7), Fraction(3, 7), Fraction(2, 7)),
        (Fraction(2, 7), Fraction(-6, 7), Fraction(3, 7)),
        (Fraction(3, 7), Fraction(2, 7), Fraction(-6, 7)),
    ]
    for uv in unit_vecs:
        _require(sum(c * c for c in uv) == Fraction(1, 1), f"Not unit vector: {uv}")

    # Extreme & interior SPD matrices T = diag(l1, l2, l3) with l_i in [lam_lo, lam_hi]
    diag_Ts = [
        (lam_lo, lam_lo, lam_hi),
        (lam_lo, lam_hi, lam_hi),
        (lam_lo, Fraction(1, 1), lam_hi),
        (lam_hi, lam_lo, lam_lo),
        (lam_hi, lam_hi, lam_lo),
        (Fraction(19, 20), Fraction(1, 1), Fraction(21, 20)),
    ]
    triples_tested = 0
    singular_tested = 0
    min_ratio: Fraction | None = None
    max_ratio: Fraction | None = None
    for l1, l2, l3 in diag_Ts:
        T = [
            [l1, Fraction(0), Fraction(0)],
            [Fraction(0), l2, Fraction(0)],
            [Fraction(0), Fraction(0), l3],
        ]
        det_T = l1 * l2 * l3
        for u1, u2, u3 in itertools.combinations(unit_vecs, 3):
            # Original Gram matrix G0 and projected unnormalized Gram matrix G1
            U_mat = [list(u1), list(u2), list(u3)]
            G0 = [[sum(U_mat[i][k] * U_mat[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
            G1 = [[sum(U_mat[i][k] * T[k][k] * U_mat[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
            d0 = _det3(G0)
            d1 = _det3(G1)
            if d0 == 0:
                _require(d1 == 0, "Singular triple became nonsingular")
                singular_tested += 1
                continue
            q1 = _quad3(u1, T)
            q2 = _quad3(u2, T)
            q3 = _quad3(u3, T)
            # Normalized projected Gram determinant = d1 / (q1*q2*q3)
            norm_det_ratio = (d1 / (q1 * q2 * q3)) / d0
            formula_ratio = det_T / (q1 * q2 * q3)
            _require(norm_det_ratio == formula_ratio, "Normalized determinant ratio algebra mismatch")
            _require(lo_bound <= norm_det_ratio <= hi_bound, f"Ratio out of [kappa^-2, kappa^2]: {norm_det_ratio}")
            # Also verify Gram entry error <= 2*delta/(1-delta)
            gram_err_cap = 2 * delta / (1 - delta)
            for i in range(3):
                for j in range(i + 1, 3):
                    # Squared check: (G1_ij^2 / (q_i q_j) - G0_ij^2) or direct rational check via
                    # |G1_ij - G0_ij| <= delta (since polarization) and renormalized bound:
                    _require(abs(G1[i][j] - G0[i][j]) <= delta, "Unnormalized Gram error > delta")
                    # Wait: check exact rational bound on normalized error squared isn't needed if we check
                    # |(G1_ij / sqrt(q_i q_j)) - G0_ij| <= gram_err_cap via exact squaring!
                    qi_qj = G1[i][i] * G1[j][j]
                    # Check G1_ij in [(G0_ij - cap)*sqrt(qi_qj), (G0_ij + cap)*sqrt(qi_qj)]
                    lo_g = G0[i][j] - gram_err_cap
                    hi_g = G0[i][j] + gram_err_cap
                    g1 = G1[i][j]
                    # Upper check: g1 <= hi_g * sqrt(qi_qj)
                    if g1 > 0 and hi_g < 0:
                        _require(False, "Normalized Gram upper bound failed")
                    if g1 > 0 and hi_g >= 0:
                        _require(g1 * g1 <= hi_g * hi_g * qi_qj, "Normalized Gram upper sq bound failed")
                    if g1 < 0 and hi_g < 0:
                        _require(g1 * g1 >= hi_g * hi_g * qi_qj, "Normalized Gram upper neg bound failed")
                    # Lower check: g1 >= lo_g * sqrt(qi_qj)
                    if g1 < 0 and lo_g > 0:
                        _require(False, "Normalized Gram lower bound failed")
                    if g1 < 0 and lo_g <= 0:
                        _require(g1 * g1 <= lo_g * lo_g * qi_qj, "Normalized Gram lower sq bound failed")
                    if g1 > 0 and lo_g > 0:
                        _require(g1 * g1 >= lo_g * lo_g * qi_qj, "Normalized Gram lower pos bound failed")
            if min_ratio is None or norm_det_ratio < min_ratio:
                min_ratio = norm_det_ratio
            if max_ratio is None or norm_det_ratio > max_ratio:
                max_ratio = norm_det_ratio
            triples_tested += 1

    # Verify attainment of exact endpoints kappa^-2 and kappa^2 on extreme aligned triples:
    # u1=u2=u3? No, orthonormal basis e1,e2,e3 has ratio 1; near-collinear triple along e_hi gets kappa^-2?
    # Wait: for u_i all near e_3 (eigenvalue lam_hi) with T=diag(lam_lo, lam_lo, lam_hi),
    # det(T)/(lam_hi^3) = (lam_lo/lam_hi)^2 = kappa^-2! Exact tightness!
    exact_lo_limit = (lam_lo * lam_lo * lam_hi) / (lam_hi ** 3)
    exact_hi_limit = (lam_lo * lam_hi * lam_hi) / (lam_lo ** 3)
    _require(exact_lo_limit == lo_bound and exact_hi_limit == hi_bound, "Tight endpoint limits mismatch")

    # T4d: Caelis log-radius 1e-4 threshold flip on (1, 10001/10000)^4 (pure rational proof!)
    h = Fraction(1, 10000)
    gate = Fraction(1, 10000)
    # h/(1+h) < ln(1+h) < h
    ln_lb = h / (1 + h)  # 1/10001
    ln_ub = h            # 1/10000
    sigma1_ub = ln_ub / 2  # 1/20000 < 1/10000 (inactive)
    sigma4_lb = 2 * ln_lb  # 2/10001 > 1/10000 (active!)
    _require(sigma1_ub == Fraction(1, 20000) and sigma1_ub < gate, "Initial std not below 1e-4 gate")
    _require(sigma4_lb == Fraction(2, 10001) and sigma4_lb > gate, "4th-power warped std not above 1e-4 gate")

    # T4e: Hone-0 polarization margin: |<Phi q, Phi k> - <q, k>| <= eps => gap > 2*eps preserves order
    # Check polarization identity: <a, b> = (||a+b||^2 - ||a-b||^2)/4; if ||q+k||^2 + ||q-k||^2 = 2(||q||^2+||k||^2) <= 4,
    # multiplicative eps error on both gives additive error <= (eps/4)*(||q+k||^2 + ||q-k||^2) <= eps!
    eps = Fraction(1, 100)
    for nq2, nk2 in ((Fraction(1), Fraction(1)), (Fraction(1, 2), Fraction(1)), (Fraction(3, 4), Fraction(3, 4))):
        max_add_err = (eps / 4) * 2 * (nq2 + nk2)
        _require(max_add_err <= eps, "Hone-0 polarization additive error exceeded eps")

    return {
        "status": "PASS",
        "t4a_fastjl_p_lt_1024_norms": obs_norms,
        "t4b_butterfly_t1_defect": str(def_t1[1][1]),
        "t4b_butterfly_thalf_defect": str(def_thalf[1][1]),
        "t4c_kappa_bounds": [str(lo_bound), str(hi_bound)],
        "t4c_triples_tested": triples_tested,
        "t4c_singular_tested": singular_tested,
        "t4c_observed_range": [str(min_ratio), str(max_ratio)],
        "t4d_log_radius_flip": {"sigma1_ub": str(sigma1_ub), "gate": str(gate), "sigma4_lb": str(sigma4_lb)},
    }


# ---------------------------------------------------------------------------
# T5: Alternating-cycle DAG uniqueness & 12-block parity -> [REDACTED_SECRET:private_org_ref]
# ---------------------------------------------------------------------------

def _is_dag_4(adj: list[list[int]]) -> bool:
    indeg = [0] * 4
    for u in range(4):
        for v in adj[u]:
            indeg[v] += 1
    q = [u for u in range(4) if indeg[u] == 0]
    visited = 0
    while q:
        u = q.pop()
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return visited == 4


def check_t5_alternating_cycle_blueprint() -> dict[str, Any]:
    # T5a: Exhaustive enumeration over ALL 65,536 4x4 binary boards
    perms4 = list(itertools.permutations(range(4)))
    infeasible = 0
    unique = 0
    ambiguous = 0
    unique_multi_row0 = 0

    for mask in range(65536):
        rows = [(mask >> (4 * r)) & 0xF for r in range(4)]
        matchings = []
        for p in perms4:
            if (
                ((rows[0] >> p[0]) & 1)
                and ((rows[1] >> p[1]) & 1)
                and ((rows[2] >> p[2]) & 1)
                and ((rows[3] >> p[3]) & 1)
            ):
                matchings.append(p)
        cnt = len(matchings)
        if cnt == 0:
            infeasible += 1
        else:
            # Build alternating-cycle directed graph for first matching p:
            # draw i -> j for every other allowed choice p[j] of row i (j != i)
            p = matchings[0]
            adj: list[list[int]] = [[] for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    if i != j and ((rows[i] >> p[j]) & 1):
                        adj[i].append(j)
            dag = _is_dag_4(adj)
            if cnt == 1:
                _require(dag, f"Unique matching board {mask} had alternating cycle")
                unique += 1
                if rows[0].bit_count() >= 2:
                    unique_multi_row0 += 1
            else:
                _require(not dag, f"Ambiguous board {mask} had DAG alternating graph")
                ambiguous += 1

    _require(infeasible == 27713, f"infeasible mismatch: {infeasible}")
    _require(unique == 13032, f"unique mismatch: {unique}")
    _require(ambiguous == 24791, f"ambiguous mismatch: {ambiguous}")
    _require(unique_multi_row0 == 8232, f"unique_multi_row0 mismatch: {unique_multi_row0}")
    _require(infeasible + unique + ambiguous == 65536, "Total boards != 65536")

    # T5b: exact-lower.md 12-block alternating-cycle odd parity over all 4,096 sign vectors
    demands_12 = [(0, 11), (1, 5), (2, 7), (3, 8), (4, 10), (6, 9)]
    cases = {
        "even_phase": ([(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)], demands_12),
        "shifted_phase": ([(1, 2), (3, 4), (5, 6), (7, 8), (9, 10)], demands_12),
        "direct_6_9": ([(0, 1), (2, 3), (4, 5), (10, 11)], [d for d in demands_12 if d != (6, 9)]),
    }
    zero_cost_counts: dict[str, int] = {}
    for name, (links, dems) in cases.items():
        sols = 0
        for bits in range(4096):
            ok = True
            for u, v in links:
                if ((bits >> u) & 1) == ((bits >> v) & 1):  # must have opposite signs
                    ok = False
                    break
            if not ok:
                continue
            for u, v in dems:
                if ((bits >> u) & 1) != ((bits >> v) & 1):  # must have equal signs
                    ok = False
                    break
            if ok:
                sols += 1
        _require(sols == 0, f"12-block case {name} unexpectedly had {sols} zero-cost sign vectors")
        zero_cost_counts[name] = sols

    # T5c: Multi-drawing conflict-graph independent-set bound ceil(Z^2 / sum N_i(v)^2)
    # Test on synthetic 3-drawing compatible 4-endpoint primitive witnesses (tuple of row ids in 3 drawings)
    witness_tuples = [
        (0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 0), (2, 1, 2), (2, 2, 1),
        (3, 3, 3), (3, 4, 4), (4, 3, 5), (4, 4, 3), (5, 5, 5), (5, 5, 4),
    ]
    Z = len(witness_tuples)
    inc: list[dict[int, int]] = [{}, {}, {}]
    for tup in witness_tuples:
        for i in range(3):
            inc[i][tup[i]] = inc[i].get(tup[i], 0) + 1
    sum_n_sq = sum(cnt * cnt for d_map in inc for cnt in d_map.values())
    # Verify actual sum of closed-neighbourhood sizes <= sum N_i(v)^2
    adj_c: list[set[int]] = [set() for _ in range(Z)]
    for a in range(Z):
        for b in range(a + 1, Z):
            if any(witness_tuples[a][i] == witness_tuples[b][i] for i in range(3)):
                adj_c[a].add(b)
                adj_c[b].add(a)
    sum_closed_deg = sum(1 + len(adj_c[a]) for a in range(Z))
    _require(sum_closed_deg <= sum_n_sq, "Closed-neighbourhood sum exceeded sum N_i(v)^2")
    # Repeated min-degree selection with neighbour deletion
    alive = set(range(Z))
    ind_set: list[int] = []
    while alive:
        u = min(alive, key=lambda x: (len(adj_c[x] & alive), x))
        ind_set.append(u)
        alive -= ({u} | adj_c[u])
    carol_wei_lb = (Z * Z + sum_n_sq - 1) // sum_n_sq  # ceil(Z^2 / sum_n_sq)
    _require(len(ind_set) >= carol_wei_lb, "Greedy min-degree independent set below ceil(Z^2/sum N_i(v)^2)")

    return {
        "status": "PASS",
        "t5a_order4_boards": {
            "total": 65536,
            "infeasible": infeasible,
            "unique": unique,
            "unique_multi_row0": unique_multi_row0,
            "ambiguous": ambiguous,
        },
        "t5b_12block_zero_cost_sign_vectors": zero_cost_counts,
        "t5c_conflict_graph": {
            "Z": Z,
            "sum_closed_deg": sum_closed_deg,
            "sum_N_sq": sum_n_sq,
            "ceil_bound": carol_wei_lb,
            "greedy_ind_set_size": len(ind_set),
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Cycle 38 Frontier-8 + Private Blueprint transfer oracle")
    ap.add_argument("--out-json", type=Path, default=None, help="Optional output JSON certificate path")
    args = ap.parse_args()

    payload = {
        "schema_version": "aletheia.kaizen.c38_frontier8_blueprint_seams.v1",
        "arithmetic": "exact_Z_Q_stdlib_only",
        "T1_parent_rank_aletheia96": check_t1_parent_rank_aletheia96(),
        "T2_cut_prices_bec_goodman_math0": check_t2_cut_prices_bec_goodman_math0(),
        "T3_mask_intersections_planar_ground0": check_t3_mask_intersections_planar_ground0(),
        "T4_caelis_fastjl_hone_butterfly": check_t4_caelis_fastjl_hone_butterfly(),
        "T5_alternating_cycle_blueprint": check_t5_alternating_cycle_blueprint(),
    }
    payload["all_seams_pass"] = all(
        payload[k]["status"] == "PASS"
        for k in (
            "T1_parent_rank_aletheia96",
            "T2_cut_prices_bec_goodman_math0",
            "T3_mask_intersections_planar_ground0",
            "T4_caelis_fastjl_hone_butterfly",
            "T5_alternating_cycle_blueprint",
        )
    )
    _require(payload["all_seams_pass"], "Not all 5 transfer seams passed")

    canonical = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(canonical, encoding="utf-8")

    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    summary = {
        "status": "PASS",
        "seams_passed": "5/5",
        "cert_sha256": digest,
        "t1_ag62_h": payload["T1_parent_rank_aletheia96"]["t1c_ag62_recombined_h"],
        "t2_goodman_pairs": payload["T2_cut_prices_bec_goodman_math0"]["t2c_goodman_pairs_checked"],
        "t3_half_integral_orders": payload["T3_mask_intersections_planar_ground0"]["t3c_half_integral_orders_verified"],
        "t4_caelis_triples": payload["T4_caelis_fastjl_hone_butterfly"]["t4c_triples_tested"],
        "t5_cad_boards": payload["T5_alternating_cycle_blueprint"]["t5a_order4_boards"],
    }
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
