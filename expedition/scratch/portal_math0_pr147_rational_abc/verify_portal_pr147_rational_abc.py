#!/usr/bin/env python3
"""Exact integer and rational checks for a reading of the rational abc library.

Standard library only (fractions.Fraction and int). No floats enter any
decision. Every check is recorded by name; the process exits nonzero if any
check fails or any deliberately broken variant is accepted.

Sections
  A  cutoff exponent chain: 12j+64 (recorded), 12j+63 (same growth exponent),
     12j+62 (growth exponent 759), and 12j+61 unreachable through the height bound
  B  the Frobenius shift D_(i,s)^p = D_(i+1,s) for Witt addition, checked over F_p
  C  weighted simplex counts and the index-versus-dimension balance
  D  the binary-form decomposition and its sharp degree condition
  E  Smith normal form invariant factors and rank modulo a prime
  F  CAT(0) midpoint inequality on a tree and its failure on a 4-cycle
  G  Artin-Hasse integrality and the p-power degrees behind the level weights

Usage: python3 -I -B verify_portal_pr147_rational_abc.py [--cert PATH]
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd

RESULTS: list[tuple[str, bool]] = []
DATA: dict[str, object] = {}


def check(name: str, ok: bool) -> bool:
    RESULTS.append((name, bool(ok)))
    return bool(ok)


# ---------------------------------------------------------------- section A
def q_of(j: int) -> int:
    return j // 11


def h_of(j: int) -> int:
    return 4 * j - j // 11 - 2


def depth_plus_one(j: int) -> int:
    return 2 ** h_of(j) + 1


def poly_factor(j: int) -> int:
    return j * j * (j + 300)


def growth_parameter(n: int) -> int:
    return 84 * n + 94 + max(max(n, 10), 2000)


def exponent_with_K(j: int, K: int) -> int:
    """Exponent E in HeightBound: cutoff <= 2^E with E = 2^28 j^2 (j+300) n^2 K."""
    n = depth_plus_one(j)
    return 2 ** 28 * poly_factor(j) * n * n * K


def K_library(n: int) -> int:
    return 2 ** 26 * n


def K_sharp(n: int) -> int:
    return 530 * 759 * growth_parameter(n)


def section_a(jmax: int) -> None:
    out: dict[str, object] = {}
    # A1: the recorded bookkeeping 54 + 15 + 3q + 1 + 3h equals 12j + 64.
    check("A1_bookkeeping_12j_plus_64",
          all(54 + 15 + 3 * q_of(j) + 1 + 3 * h_of(j) == 12 * j + 64 for j in range(2, jmax + 1)))
    check("A1_floor_terms_cancel_3h_plus_3q",
          all(3 * h_of(j) + 3 * q_of(j) == 12 * j - 6 for j in range(2, jmax + 1)))
    # A2: the library growth exponent is admissible: 801 * 530 * g(n) <= 2^26 n for n >= 65.
    lib_ok = all(801 * 530 * growth_parameter(n) <= K_library(n) for n in range(65, 4001))
    # beyond 2000, g(n) = 85n + 94 and 424530 (85n + 94) <= 2^26 n holds since 2^26 > 424530*85
    lib_ok = lib_ok and 2 ** 26 > 424530 * 85 and 424530 * 94 <= (2 ** 26 - 424530 * 85) * 2000
    check("A2_library_K_admissible_arithmetic", lib_ok)
    # A3: block bound j^2 (j+300) <= 2^(15+3q), tight at j = 10 (31000 <= 32768).
    check("A3_polynomial_factor_bound",
          all(poly_factor(j) <= 2 ** (15 + 3 * q_of(j)) for j in range(0, jmax + 1)))
    out["polynomial_factor_at_10"] = [poly_factor(10), 2 ** 15]
    # A4: with the library K the exponent fits 12j+64 and 12j+63 for every tested j ...
    e64 = all(exponent_with_K(j, K_library(depth_plus_one(j))) <= 2 ** (12 * j + 64) for j in range(2, jmax + 1))
    e63 = all(exponent_with_K(j, K_library(depth_plus_one(j))) <= 2 ** (12 * j + 63) for j in range(2, jmax + 1))
    check("A4_library_K_fits_12j_plus_64", e64)
    check("A4_library_K_fits_12j_plus_63", e63)
    # ... and fails 12j+62 at j = 10.
    j10 = exponent_with_K(10, K_library(depth_plus_one(10)))
    check("A4_library_K_fails_12j_plus_62_at_j10", j10 > 2 ** (12 * 10 + 62))
    # A4 for all j: 65^3 (11q+10)^2 (11q+310) <= 2^(33+3q) at q = 0, ratio of successive
    # block maxima at most 8, and (D+1)^3 64^3 <= 65^3 D^3 for D >= 64.
    f = lambda q: (11 * q + 10) ** 2 * (11 * q + 310)
    base63 = 65 ** 3 * f(0) <= 2 ** 33
    ratio_poly = poly_sub(poly_scale(cubic_block(), 8), cubic_block_shift())
    ratio_ok = all(c >= 0 for c in ratio_poly)
    # ((D+1)/D)^3 decreases in D, so D >= 64 gives (D+1)^3 64^3 <= 65^3 D^3
    cube_ok = all((D + 1) ** 3 * 64 ** 3 <= 65 ** 3 * D ** 3 for D in range(64, 5000))
    check("A4_all_j_proof_12j_plus_63", base63 and ratio_ok and cube_ok)
    out["block_ratio_coefficients_8f_q_minus_f_q_plus_1"] = ratio_poly
    # A5: growth exponent 759 is admissible: 100^200 * 3^(100 N) <= 2^(159 N) for N = n^2 >= 65^2,
    # monotone in N because 3^100 < 2^159.
    n_sq = 65 * 65
    adm = 100 ** 200 * 3 ** (100 * n_sq) <= 2 ** (159 * n_sq) and 3 ** 100 < 2 ** 159
    check("A5_growth_exponent_759_admissible", adm)
    # and 758 is not: at m = 2^(n^2) the base already exceeds m^758 for n = 65.
    check("A5_growth_exponent_758_inadmissible_at_n65",
          100 ** 200 * 3 ** (100 * n_sq) > 2 ** (158 * n_sq))
    # A6: with K = 530 * 759 * g(n), the exponent fits 12j + 62.
    e62 = all(exponent_with_K(j, K_sharp(depth_plus_one(j))) <= 2 ** (12 * j + 62) for j in range(2, jmax + 1))
    check("A6_sharp_K_fits_12j_plus_62", e62)
    # A6 for all j >= 4: n >= 16385, K <= 34195258 n, n^3 <= 2^(3h) (16385/16384)^3, block bound.
    lin = 530 * 759 * 85
    kbound = lin == 34192950 and 530 * 759 * 94 <= (34195258 - lin) * 16385
    base62 = 34195258 * 16385 ** 3 * f(0) <= 2 ** 40 * 16384 ** 3
    small_j = all(exponent_with_K(j, K_sharp(depth_plus_one(j))) <= 2 ** (12 * j + 62) for j in (2, 3))
    check("A6_all_j_proof_12j_plus_62", kbound and base62 and ratio_ok and small_j and h_of(4) == 14)
    # A7: 12j + 61 is out of reach through the height bound at j = 10 for every admissible K.
    # Any admissible K satisfies n^2 K >= 530 g(n) log2(100^200 2^(600 n^2) 3^(100 n^2))
    # > 530 g(n) n^2 (600 + 158496/1000), using 3^100000 > 2^158496.
    log3 = 3 ** 100000 > 2 ** 158496
    n10 = depth_plus_one(10)
    kmin_lower = Fraction(530 * growth_parameter(n10)) * (600 + Fraction(158496, 1000))
    e_lower = Fraction(2 ** 28 * poly_factor(10) * n10 * n10) * kmin_lower
    check("A7_12j_plus_61_unreachable_at_j10", log3 and e_lower > 2 ** (12 * 10 + 61))
    e62_10 = exponent_with_K(10, K_sharp(depth_plus_one(10)))
    out["j10_exponent_bit_lengths"] = {"library_K": j10.bit_length(), "growth_759_K": e62_10.bit_length(),
                                       "budget_12j+62": 183, "budget_12j+63": 184}
    out["j10_margin_ppm"] = {"library_K_vs_12j+63": (2 ** 183 - j10) * 10 ** 6 // 2 ** 183,
                             "growth_759_K_vs_12j+62": (2 ** 182 - e62_10) * 10 ** 6 // 2 ** 182,
                             "any_K_over_12j+61_lower_bound": int((e_lower - 2 ** 181) * 10 ** 6 // 2 ** 181)}
    # A8: consequences through the two reductions (shift A + C + 1 and j = n + 2).
    check("A8_loggap_shift", 12 + 62 + 1 == 75 and 12 + 65 + 1 == 78)
    check("A8_abc_tower_argument", all(12 * (n + 2) + 62 + 1 == 12 * n + 87 for n in range(0, 100)))
    # A9: the small-c regime: T2(x+1) = T2(x)^2 and 4^B <= T3(x+1) for B <= T2(x).
    T = lambda h, x: x if h == 0 else 2 ** T(h - 1, x)
    sq = all(T(2, x + 1) == T(2, x) ** 2 for x in range(0, 5))
    four = all(4 ** T(2, x) <= T(3, x + 1) for x in range(0, 4))
    check("A9_tower_squaring_and_four_power", sq and four)
    # A10: SizeBound instances: instanceSize j <= 2^(48 j (m+1)) for j = 2, 3, with slack bits.
    slack = {}
    for j in (2, 3):
        L = h_of(j)
        m = 2 ** L
        t = 40 * (m + 1) ** 2
        D = 10 * t * (2 * L + 5)
        N = 2 * D + 77 * t
        kappa = (2 * (m + 1) + 2) * N * factorial(2 * m) * (N + 1) ** (2 * m)
        size = (600 * j + 2) ** 3 * (N + 1) + 4 * kappa + 2
        bound_bits = 48 * j * (m + 1)
        slack[str(j)] = bound_bits - size.bit_length()
        check(f"A10_size_bound_j{j}", size <= 2 ** bound_bits)
    out["size_bound_slack_bits"] = slack
    DATA["A_cutoff_chain"] = out


def cubic_block() -> list[int]:
    """Coefficients (ascending) of f(q) = (11q+10)^2 (11q+310)."""
    a = poly_mul([10, 11], [10, 11])
    return poly_mul(a, [310, 11])


def cubic_block_shift() -> list[int]:
    a = poly_mul([21, 11], [21, 11])
    return poly_mul(a, [321, 11])


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for k, y in enumerate(b):
            r[i + k] += x * y
    return r


def poly_scale(a: list[int], c: int) -> list[int]:
    return [c * x for x in a]


def poly_sub(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    a = a + [0] * (n - len(a))
    b = b + [0] * (n - len(b))
    return [x - y for x, y in zip(a, b)]


# ---------------------------------------------------------------- section B
# Multivariate polynomials as dicts {exponent tuple: coefficient}.
def mp_add(a: dict, b: dict) -> dict:
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0:
            del r[k]
    return r


def mp_scale(a: dict, c) -> dict:
    return {k: v * c for k, v in a.items() if v * c != 0}


def mp_mul(a: dict, b: dict) -> dict:
    r: dict = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0) + va * vb
    return {k: v for k, v in r.items() if v != 0}


def mp_pow(a: dict, e: int, nvars: int) -> dict:
    r = {tuple([0] * nvars): 1}
    base = a
    while e:
        if e & 1:
            r = mp_mul(r, base)
        e >>= 1
        if e:
            base = mp_mul(base, base)
    return r


def mp_var(i: int, nvars: int) -> dict:
    e = [0] * nvars
    e[i] = 1
    return {tuple(e): 1}


def witt_addition(p: int, L: int, carries: bool = True) -> list[dict]:
    """Witt addition polynomials S_0..S_{L-1} in x_0..x_{L-1}, e_0..e_{L-1}."""
    nv = 2 * L
    X = [mp_var(i, nv) for i in range(L)]
    Y = [mp_var(L + i, nv) for i in range(L)]
    if not carries:
        return [mp_add(X[i], Y[i]) for i in range(L)]
    S: list[dict] = []
    for n in range(L):
        ghost = {}
        for k in range(n + 1):
            ghost = mp_add(ghost, mp_scale(mp_pow(X[k], p ** (n - k), nv), p ** k))
            ghost = mp_add(ghost, mp_scale(mp_pow(Y[k], p ** (n - k), nv), p ** k))
        for k in range(n):
            ghost = mp_add(ghost, mp_scale(mp_pow(S[k], p ** (n - k), nv), -(p ** k)))
        Sn = {}
        for k, v in ghost.items():
            fv = Fraction(v, p ** n)
            if fv.denominator != 1:
                raise ArithmeticError("Witt addition polynomial not integral")
            Sn[k] = int(fv)
        S.append(Sn)
    return S


class WittCalculus:
    def __init__(self, p: int, L: int, carries: bool = True):
        self.p, self.L = p, L
        self.S = witt_addition(p, L, carries)
        self.cache: dict = {}

    def s_pow(self, k: int, e: int) -> dict:
        key = (k, e)
        if key not in self.cache:
            self.cache[key] = mp_pow(self.S[k], e, 2 * self.L)
        return self.cache[key]

    def expand(self, Q: dict) -> dict:
        nv = 2 * self.L
        total: dict = {}
        for mono, c in Q.items():
            term = {tuple([0] * nv): c}
            for k, e in enumerate(mono):
                if e:
                    term = mp_mul(term, self.s_pow(k, e))
            total = mp_add(total, term)
        return total

    def derivative(self, i: int, s: int, Q: dict) -> dict:
        target = tuple(s if k == i else 0 for k in range(self.L))
        out: dict = {}
        for mono, c in self.expand(Q).items():
            if mono[self.L:] == target:
                key = mono[: self.L]
                out[key] = out.get(key, 0) + c
        return {k: v for k, v in out.items() if v != 0}

    def iterate(self, i: int, s: int, Q: dict, times: int) -> dict:
        for _ in range(times):
            Q = self.derivative(i, s, Q)
        return Q


def monomials(L: int, dmax: int) -> list[dict]:
    out = []
    for e in product(range(dmax + 1), repeat=L):
        if sum(e) <= dmax:
            out.append({tuple(e): 1})
    return out


def mod_p(a: dict, p: int) -> dict:
    return {k: v % p for k, v in a.items() if v % p}


def vp(n: int, p: int) -> int:
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def section_b() -> None:
    cases = [(2, 3, 4, (1, 2)), (3, 2, 4, (1, 2)), (3, 3, 2, (1,)), (5, 2, 3, (1,))]
    out: dict[str, object] = {}
    for p, L, dmax, svals in cases:
        W = WittCalculus(p, L)
        A = WittCalculus(p, L, carries=False)
        tests = monomials(L, dmax)
        shift_ok = True
        z_fails = 0
        hasse_nil = True
        skip_fails = 0
        defect_vals: set = set()
        checked = 0
        for i in range(L - 1):
            for s in svals:
                for Q in tests:
                    lhs = W.iterate(i, s, Q, p)
                    rhs = W.derivative(i + 1, s, Q)
                    checked += 1
                    if mod_p(lhs, p) != mod_p(rhs, p):
                        shift_ok = False
                    diff = mp_add(lhs, mp_scale(rhs, -1))
                    if diff:
                        z_fails += 1
                        defect_vals.add(min(vp(v, p) for v in diff.values()))
                    if mod_p(A.iterate(i, s, Q, p), p):
                        hasse_nil = False
                    if i + 2 < L and mod_p(lhs, p) != mod_p(W.derivative(i + 2, s, Q), p):
                        skip_fails += 1
        tag = f"p{p}_L{L}"
        check(f"B1_frobenius_shift_mod_p_{tag}", shift_ok and checked > 0)
        check(f"B2_shift_fails_over_Z_{tag}", z_fails > 0)
        check(f"B3_additive_pth_power_nilpotent_{tag}", hasse_nil)
        check(f"B4_shift_defect_valuation_one_attained_{tag}", min(defect_vals, default=0) == 1)
        # the additive group has no level shift: D_(1,1) x_1 = 1 but D_(0,1)^p x_1 = 0 there
        lone = {tuple(1 if k == 1 else 0 for k in range(L)): 1}
        check(f"B5_additive_has_no_shift_{tag}",
              not mod_p(A.iterate(0, 1, lone, p), p) and mod_p(A.derivative(1, 1, lone), p) == {tuple([0] * L): 1})
        out[tag] = {"identities_checked": checked, "fails_over_Z": z_fails,
                    "defect_valuations": sorted(defect_vals),
                    "skip_level_mismatches": skip_fails}
        if L >= 3:
            check(f"B6_no_skip_level_shift_{tag}", skip_fails > 0)
    # level weights p^(i+1)/p^m: multiplying by p moves level i to level i+1
    wt = all(p * Fraction(p ** (i + 1), p ** m) == Fraction(p ** (i + 2), p ** m)
             for p in (2, 3, 5, 7) for m in range(1, 6) for i in range(m - 1))
    check("B7_weight_shift_by_p", wt)
    DATA["B_frobenius_shift"] = out


# ---------------------------------------------------------------- section C
def simplex_count(w: tuple, T: int) -> int:
    """#{alpha in N^N : sum w_i alpha_i < T}."""
    if not w:
        return 1 if T > 0 else 0
    total = 0
    a = 0
    while w[0] * a < T:
        total += simplex_count(w[1:], T - w[0] * a)
        a += 1
    return total


def section_c() -> None:
    ok_low = ok_up = True
    rows = 0
    weight_sets = [(1,), (2,), (1, 1), (1, 3), (1, 2, 4), (1, 3, 9), (2, 3, 5), (1, 2, 4, 8)]
    for w in weight_sets:
        N = len(w)
        prodw = 1
        for x in w:
            prodw *= x
        for T in range(1, 41):
            c = simplex_count(w, T)
            low = Fraction(T ** N, factorial(N) * prodw)
            up = Fraction((T + sum(w)) ** N, factorial(N) * prodw)
            ok_low &= low <= c
            ok_up &= c <= up
            rows += 1
    check("C1_weighted_simplex_lower_bound", ok_low)
    check("C1_weighted_simplex_upper_bound", ok_up)
    # unweighted count is the binomial coefficient C(T+N-1, N)
    check("C2_unweighted_count_binomial",
          all(simplex_count((1,) * N, T) == comb(T + N - 1, N) for N in range(1, 5) for T in range(0, 20)))
    # the index-versus-dimension balance in the Dyson block of the Stepanov study:
    # 7 x 3 monomials, 4 conditions per point (u, v) with u + 3v < L
    pts = {L: simplex_count((1, 3), L) for L in (4, 5)}
    check("C3_dyson_block_balance", pts[4] * 4 < 21 < pts[5] * 4)
    check("C3_dyson_volume_and_ceiling",
          4 * Fraction(5, 6) ** 2 / 2 == Fraction(25, 18) and 1 + Fraction(2, 6) == Fraction(4, 3))
    DATA["C_simplex"] = {"rows": rows, "dyson_points": pts, "dyson_constraints": {k: 4 * v for k, v in pts.items()},
                         "dyson_monomials": 21}


# ---------------------------------------------------------------- section D
def rank_q(rows: list[list[Fraction]]) -> int:
    m = [list(r) for r in rows]
    rk = 0
    width = len(m[0]) if m else 0
    for c in range(width):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def binary_mul(a: list, b: list) -> list:
    """Binary forms as coefficient lists indexed by the power of Y."""
    return poly_mul(a, b)


def in_span(target: list, gens: list[list]) -> bool:
    rows = [[Fraction(x) for x in g] for g in gens]
    base = rank_q(rows) if rows else 0
    return rank_q(rows + [[Fraction(x) for x in target]]) == base


def decomposable(h: list, delta: int, G: int, Gp: int) -> bool:
    """Is (Y(X+Y))^G' in h * forms(2G'-delta) + Y^G * forms(2G'-G)?"""
    D = 2 * Gp
    target = [0] * (D + 1)
    for k in range(Gp + 1):  # Y^G' (X+Y)^G' = sum C(G',k) X^k Y^(2G'-k)
        target[D - k] = comb(Gp, k)
    gens = []
    for i in range(D - delta + 1):
        mono = [0] * (D - delta + 1)
        mono[i] = 1
        gens.append(binary_mul(h, mono))
    for i in range(D - G + 1):
        gens.append([0] * (G + i) + [1] + [0] * (D - G - i))
    return in_span(target, gens)


def section_d() -> None:
    family = []
    seeds = [3, 5, 7, 11, 13]
    suff = True
    sharp = True
    lib_holds = True
    tested = 0
    for Gp in range(1, 6):
        for delta in range(0, Gp + 1):
            hs = [[0] * delta + [1], [1] + [0] * delta, [comb(delta, i) for i in range(delta + 1)]]
            hs.append([((seeds[(i + delta) % 5] * (i + 1)) % 7) - 3 or 1 for i in range(delta + 1)])
            for h in hs:
                for G in range(0, 2 * Gp + 1):
                    if delta + G <= 2 * Gp + 1:
                        r = decomposable(h, delta, G, Gp)
                        suff &= r
                        if delta + G <= 2 * Gp:
                            lib_holds &= r
                        tested += 1
            # sharpness: h = X^delta (coefficient list [1, 0, ..., 0]) fails at delta + G = 2G' + 2
            G = 2 * Gp + 2 - delta
            if delta >= 1 and G <= 2 * Gp:
                sharp &= not decomposable([1] + [0] * delta, delta, G, Gp)
                family.append([Gp, delta, G])
    check("D1_library_condition_suffices", lib_holds)
    check("D2_relaxed_condition_suffices", suff)
    check("D3_relaxed_condition_sharp_for_X_power", sharp and len(family) > 0)
    # the involution (X, Y) -> (-X, X + Y) swaps Y and X + Y and squares to the identity
    def apply(v):
        x, y = v
        return (-x, x + y)
    inv = all(apply(apply((x, y))) == (x, y) for x in range(-3, 4) for y in range(-3, 4))
    swap = all(apply((x, y))[1] == x + y and apply((x, y))[0] + apply((x, y))[1] == y
               for x in range(-3, 4) for y in range(-3, 4))
    check("D4_involution_exchanges_linear_forms", inv and swap)
    # in the application G' = 2k+1, G = 3k+2, delta <= k: library slack is exactly one unit
    check("D5_application_slack_one_unit",
          all(2 * (2 * k + 1) + 1 - (k + 3 * k + 2) == 1 for k in range(0, 50)))
    DATA["D_binary_forms"] = {"instances": tested, "sharpness_family_size": len(family)}


# ---------------------------------------------------------------- section E
def det(M: list[list[int]]) -> int:
    n = len(M)
    if n == 1:
        return M[0][0]
    return sum((-1) ** c * M[0][c] * det([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(n))


def minors_gcd(M: list[list[int]], k: int) -> int:
    from itertools import combinations
    n = len(M)
    g = 0
    for rs in combinations(range(n), k):
        for cs in combinations(range(n), k):
            g = gcd(g, det([[M[r][c] for c in cs] for r in rs]))
    return g


def snf(M: list[list[int]]) -> list[int]:
    n = len(M)
    d = [1] + [minors_gcd(M, k) for k in range(1, n + 1)]
    s = []
    for k in range(1, n + 1):
        s.append(0 if d[k] == 0 else d[k] // d[k - 1])
    return s


def rank_mod(M: list[list[int]], q: int) -> int:
    m = [[x % q for x in r] for r in M]
    rk = 0
    n = len(m[0])
    for c in range(n):
        piv = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], -1, q)
        m[rk] = [(x * inv) % q for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(a - f * b) % q for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def section_e() -> None:
    mats = [[[a, b], [c, d]] for a, b, c, d in product(range(-3, 4), repeat=4)]
    seq = [((7 * i * i + 3 * i + 1) % 13) - 6 for i in range(9 * 60)]
    mats += [[seq[9 * t + 3 * r: 9 * t + 3 * r + 3] for r in range(3)] for t in range(60)]
    ok_det = ok_rank = ok_chain = True
    for M in mats:
        s = snf(M)
        prod_s = 1
        for x in s:
            prod_s *= x
        ok_det &= prod_s == abs(det(M))
        ok_chain &= all(s[i + 1] % s[i] == 0 if s[i] else s[i + 1] == 0 for i in range(len(s) - 1))
        for q in (2, 3, 5, 7):
            ok_rank &= rank_mod(M, q) == sum(1 for x in s if x % q)
    check("E1_product_of_invariant_factors_is_abs_det", ok_det)
    check("E2_rank_mod_q_counts_factors_not_divisible", ok_rank)
    check("E3_divisibility_chain", ok_chain)
    # the pair (N, 1) is not an invariant-factor chain for N > 1; a 1 x 1 matrix [N] has s = [N]
    check("E4_one_by_one_example", snf([[6]]) == [6] and 1 % 6 != 0)
    DATA["E_smith"] = {"matrices": len(mats)}


# ---------------------------------------------------------------- section F
def tree_distances(edges: list[tuple[int, int]], nverts: int) -> list[list[Fraction]]:
    """All-pairs distances on a tree with unit edges, subdivided at edge midpoints."""
    adj: dict[int, list[tuple[int, Fraction]]] = {v: [] for v in range(nverts + len(edges))}
    for idx, (a, b) in enumerate(edges):
        mid = nverts + idx
        for v in (a, b):
            adj[v].append((mid, Fraction(1, 2)))
            adj[mid].append((v, Fraction(1, 2)))
    n = len(adj)
    dist = [[Fraction(-1)] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = Fraction(0)
        stack = [s]
        while stack:
            u = stack.pop()
            for v, w in adj[u]:
                if dist[s][v] < 0:
                    dist[s][v] = dist[s][u] + w
                    stack.append(v)
    return dist


def section_f() -> None:
    # Bruhat-Tits tree of PGL2(Q_2), ball of radius 2: root, 3 neighbours, 2 children each
    edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9)]
    nv = 10
    d = tree_distances(edges, nv)
    n = len(d)
    worst = None
    ok = True
    for x in range(n):
        for y in range(n):
            dxy = d[x][y]
            mids = [m for m in range(n) if d[x][m] == dxy / 2 and d[m][y] == dxy / 2]
            if not mids:
                continue
            m = mids[0]
            for z in range(n):
                gap = (d[z][x] ** 2 + d[z][y] ** 2) / 2 - dxy ** 2 / 4 - d[z][m] ** 2
                ok &= gap >= 0
                worst = gap if worst is None or gap < worst else worst
    check("F1_cn_inequality_on_tree", ok)
    # 4-cycle with unit edges: x = 0, y = 2, midpoint m = 1, z = 3 breaks the inequality
    c4 = [[min((i - j) % 4, (j - i) % 4) for j in range(4)] for i in range(4)]
    gap = Fraction(c4[3][0] ** 2 + c4[3][2] ** 2, 2) - Fraction(c4[0][2] ** 2, 4) - c4[3][1] ** 2
    check("F2_cn_fails_on_four_cycle", gap < 0)
    # L2 step functions: (|x|^2 + |y|^2 - |x-y|^2)/2 is the integral of x*y
    pts = [Fraction(k, 7) for k in range(8)]
    vals = [[Fraction((3 * i + 5 * k) % 11 - 5, 3) for i in range(7)] for k in range(4)]
    def ip(a, b):
        return sum((pts[i + 1] - pts[i]) * a[i] * b[i] for i in range(7))
    pol = all((ip(a, a) + ip(b, b) - ip([u - v for u, v in zip(a, b)], [u - v for u, v in zip(a, b)])) / 2 == ip(a, b)
              for a in vals for b in vals)
    check("F3_cone_inner_product_polarization", pol)
    DATA["F_cat0"] = {"tree_points": n, "min_cn_gap": str(worst), "four_cycle_gap": str(gap)}


# ---------------------------------------------------------------- section G
def artin_hasse(p: int, nmax: int) -> list[Fraction]:
    a = [Fraction(1)] + [Fraction(0)] * nmax
    for n in range(1, nmax + 1):
        s = Fraction(0)
        k = 1
        while k <= n:
            s += a[n - k]
            k *= p
        a[n] = s / n
    return a


def section_g() -> None:
    out = {}
    for p, nmax in ((2, 64), (3, 81), (5, 50)):
        a = artin_hasse(p, nmax)
        integral = all(x.denominator % p for x in a)
        plain_exp_fails = any(Fraction(1, factorial(n)).denominator % p == 0 for n in range(1, nmax + 1))
        check(f"G1_artin_hasse_p_integral_p{p}", integral)
        check(f"G2_plain_exponential_not_p_integral_p{p}", plain_exp_fails)
        # log side: the exponent of x^(p^i)/p^i has valuation -i, one step per level
        dips = [-vp(p ** i, p) for i in range(5)]
        check(f"G3_log_dips_one_per_level_p{p}", dips == [-i for i in range(5)])
        out[str(p)] = {"degree": nmax, "first_terms": [str(x) for x in a[:6]]}
    DATA["G_artin_hasse"] = out


# ---------------------------------------------------------------- mutants
def mutants() -> dict[str, bool]:
    """Each broken claim must be rejected (value True means rejected)."""
    r = {}
    r["M1_cutoff_12j_plus_61_with_sharp_K"] = any(
        exponent_with_K(j, K_sharp(depth_plus_one(j))) > 2 ** (12 * j + 61) for j in range(2, 40))
    r["M2_cutoff_12j_plus_62_with_library_K"] = any(
        exponent_with_K(j, K_library(depth_plus_one(j))) > 2 ** (12 * j + 62) for j in range(2, 40))
    r["M3_growth_exponent_758"] = 100 ** 200 * 3 ** (100 * 65 * 65) > 2 ** (158 * 65 * 65)
    r["M4_binary_form_condition_plus_two"] = not decomposable([1, 0, 0], 2, 2 * 3 + 2 - 2, 3)
    W = WittCalculus(2, 3)
    Q = {(0, 0, 1): 1}
    r["M5_skip_level_shift"] = mod_p(W.iterate(0, 1, Q, 2), 2) != mod_p(W.derivative(2, 1, Q), 2)
    Q1 = {(0, 1, 0): 1}
    r["M6_shift_with_power_p_minus_1"] = mod_p(W.iterate(0, 1, Q1, 1), 2) != mod_p(W.derivative(1, 1, Q1), 2)
    # the pair (6, 1) read as s_1 | s_2 breaks the divisibility chain
    r["M7_snf_reversed_chain"] = 1 % 6 != 0 and snf([[6, 0], [0, 1]]) == [1, 6]
    r["M8_polynomial_block_2_pow_14"] = poly_factor(10) > 2 ** 14
    return r


def main(argv: list[str]) -> int:
    cert_path = None
    if "--cert" in argv:
        i = argv.index("--cert")
        if i + 1 >= len(argv):
            print("--cert needs a path", file=sys.stderr)
            return 2
        cert_path = argv[i + 1]
    section_a(jmax=400)
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    section_g()
    mut = mutants()
    for k, v in mut.items():
        check("MUT_" + k + "_rejected", v)
    passed = sum(1 for _, ok in RESULTS if ok)
    failed = [n for n, ok in RESULTS if not ok]
    payload = {
        "schema": "portal_pr147_rational_abc.v1",
        "checks": {n: ok for n, ok in RESULTS},
        "checks_passed": passed,
        "checks_total": len(RESULTS),
        "mutants_rejected": sum(1 for v in mut.values() if v),
        "mutants_total": len(mut),
        "data": DATA,
        "claims": {
            "cutoff_exponent_recorded": "12j+64",
            "cutoff_exponent_same_growth_exponent": "12j+63",
            "cutoff_exponent_growth_exponent_759": "12j+62",
            "cutoff_exponent_unreachable_through_height_bound": "12j+61",
            "loggap": "LogGap 12 75",
            "abc_constant": "tower 3 (12n+87)",
            "binary_form_condition": "delta + G <= 2G' + 1 (sharp)",
        },
        "all_checks_passed": not failed,
    }
    body = json.dumps(payload, sort_keys=True, indent=1, ensure_ascii=True)
    payload_sha = hashlib.sha256(body.encode()).hexdigest()
    text = json.dumps({"payload": payload, "payload_sha256": payload_sha}, sort_keys=True, indent=1, ensure_ascii=True) + "\n"
    if cert_path:
        with open(cert_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
    print(json.dumps({"all_checks_passed": not failed, "checks": f"{passed}/{len(RESULTS)}",
                      "mutants": f"{payload['mutants_rejected']}/{len(mut)}", "failed": failed,
                      "payload_sha256": payload_sha}, sort_keys=True))
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
