#!/usr/bin/env python3
"""Exact-Z/Q Stage-1 verifier for LPI-93: Newton-Polygon Proof of the K = p - 1
Faulhaber Wall, Deep Recursive-Why Dissection, and Nearby Hidden Walls (N1-N6).

Zero floats, zero bare asserts, stdlib-only exact int / fractions.Fraction
arithmetic with zero-shared-code dual cross-checks (Laws 3-5, R4 3x -I parity).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def vp_int(n: int, p: int) -> Optional[int]:
    if n == 0:
        return None
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(q: Fraction, p: int) -> Optional[int]:
    if q == 0:
        return None
    vn = vp_int(q.numerator, p)
    vd = vp_int(q.denominator, p)
    _req(vn is not None and vd is not None, "nonzero Fraction must have int valuations")
    return int(vn) - int(vd)


def bernoulli_table(n_max: int) -> List[Fraction]:
    """Exact Bernoulli numbers B_0..B_{n_max} with B_1 = -1/2."""
    B = [Fraction(0)] * (n_max + 1)
    B[0] = Fraction(1)
    if n_max >= 1:
        B[1] = Fraction(-1, 2)
    for m in range(2, n_max + 1):
        if m % 2 == 1:
            B[m] = Fraction(0)
            continue
        s = Fraction(0)
        for k in range(m):
            if B[k] != 0:
                s += math.comb(m + 1, k) * B[k]
        B[m] = -s / (m + 1)
    return B


def lower_convex_hull(pts: List[Tuple[int, int]]) -> Tuple[List[List[int]], List[str]]:
    """Exact lower convex hull of sorted integer (x, y) pairs."""
    hull: List[Tuple[int, int]] = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (x2 - x1) * (y3 - y2) - (y2 - y1) * (x3 - x2) <= 0:
                hull.pop()
            else:
                break
        hull.append(pt)
    slopes = [
        str(Fraction(hull[i + 1][1] - hull[i][1], hull[i + 1][0] - hull[i][0]))
        for i in range(len(hull) - 1)
    ]
    return [[x, y] for x, y in hull], slopes


def padic_log2(p: int, M: int) -> int:
    """Exact log_p(2) mod p^M via 2^{p-1} = 1 + p*u."""
    extra = 12
    mod_hi = p ** (M + extra)
    x_hi = (pow(2, p - 1, mod_hi) - 1) % mod_hi
    _req(x_hi % p == 0, f"Fermat 2^(p-1) - 1 must be divisible by {p}")
    s = 0
    xk = 1
    for k in range(1, M + extra + 20):
        xk = (xk * x_hi) % mod_hi
        if xk == 0:
            break
        vk = vp_int(k, p)
        _req(vk is not None, "k >= 1 has finite valuation")
        k_unit = k // (p ** int(vk))
        _req(xk % (p ** int(vk)) == 0, f"log_p(2) division integrality at k={k}")
        term = ((xk // (p ** int(vk))) * pow(k_unit, -1, mod_hi)) % mod_hi
        if k % 2 == 1:
            s = (s + term) % mod_hi
        else:
            s = (s - term) % mod_hi
    inv_pm1 = pow(p - 1, -1, mod_hi)
    return (s * inv_pm1) % (p ** M)


def compute_F_and_logT_mod(
    p: int, d_max: int, M: int, B_tab: List[Fraction]
) -> Tuple[List[int], List[int]]:
    """Exact coefficients of F(a) and log T(a) = F(2a) - 2F(a) mod p^M up to a^{d_max}."""
    extra = 14
    mod_hi = p ** (M + extra)
    b_max = M + extra + 8
    _req(b_max < len(B_tab), f"bernoulli table too short: need {b_max}, have {len(B_tab)}")
    invs = [pow(t, -1, mod_hi) for t in range(1, p)]
    pows = [1] * (p - 1)
    F = [0] * (d_max + 1)
    for b in range(1, b_max + 1):
        Hb = 0
        for i in range(p - 1):
            pows[i] = (pows[i] * invs[i]) % mod_hi
            Hb = (Hb + pows[i]) % mod_hi
        vb = vp_int(b, p)
        vbp1 = vp_int(b + 1, p)
        _req(vb is not None and vbp1 is not None, "b >= 1")
        if b - int(vb) - int(vbp1) - 1 >= M + extra:
            continue
        sign = 1 if (b % 2 == 1) else -1
        b_unit = b // (p ** int(vb))
        bp1_unit = (b + 1) // (p ** int(vbp1))
        inv_du = pow((b_unit * bp1_unit) % mod_hi, -1, mod_hi)
        for d in range(1, min(b + 1, d_max) + 1):
            j = b + 1 - d
            Bj = B_tab[j]
            if Bj == 0:
                continue
            vdj = vp_int(Bj.denominator, p)
            _req(vdj is not None, "denominator nonzero")
            tot_e = b - int(vb) - int(vbp1) - int(vdj)
            _req(tot_e >= 0, f"unexpected negative p-exponent at p={p}, b={b}, d={d}")
            if tot_e >= M + extra:
                continue
            den_u = Bj.denominator // (p ** int(vdj))
            term = (pow(p, tot_e, mod_hi) * Hb) % mod_hi
            term = (term * inv_du) % mod_hi
            term = (term * (math.comb(b + 1, j) % mod_hi)) % mod_hi
            term = (term * (Bj.numerator % mod_hi)) % mod_hi
            term = (term * pow(den_u, -1, mod_hi)) % mod_hi
            if sign < 0:
                term = (-term) % mod_hi
            F[d] = (F[d] + term) % mod_hi
    mod = p ** M
    F_out = [c % mod for c in F]
    logT_out = [((pow(2, d, mod) - 2) * F_out[d]) % mod for d in range(d_max + 1)]
    return F_out, logT_out


def exp_series_mod(L_hi: List[int], p: int, M: int, extra: int = 14) -> List[int]:
    """Compute T = exp(L) mod p^M from L given mod p^{M+extra}, L[0] = 0."""
    d_max = len(L_hi) - 1
    mod_hi = p ** (M + extra)
    _req(L_hi[0] % mod_hi == 0, "exp_series_mod requires L[0] = 0")
    T = [0] * (d_max + 1)
    T[0] = 1
    for n in range(1, d_max + 1):
        s = 0
        for k in range(1, n + 1):
            s = (s + k * L_hi[k] * T[n - k]) % mod_hi
        vn = vp_int(n, p)
        _req(vn is not None, "n >= 1")
        _req(s % (p ** int(vn)) == 0, f"non-p-integral exp coeff at p={p}, n={n}")
        n_unit = n // (p ** int(vn))
        T[n] = ((s // (p ** int(vn))) * pow(n_unit, -1, mod_hi)) % mod_hi
    mod = p ** M
    return [c % mod for c in T]


def exp_scalar_mod(x: int, p: int, M: int) -> int:
    """Compute exp(x) mod p^M for x with v_p(x) >= 2."""
    extra = 12
    mod_hi = p ** (M + extra)
    s = 1
    term_num = 1
    fact = 1
    for n in range(1, M + extra + 20):
        term_num = (term_num * x) % mod_hi
        fact *= n
        vf = vp_int(fact, p)
        vt = vp_int(term_num, p)
        _req(vf is not None, "factorial nonzero")
        if vt is None or int(vt) - int(vf) >= M + extra:
            break
        _req(term_num % (p ** int(vf)) == 0, f"exp_scalar integrality at n={n}")
        t = ((term_num // (p ** int(vf))) * pow(fact // (p ** int(vf)), -1, mod_hi)) % mod_hi
        s = (s + t) % mod_hi
    return s % (p ** M)


def T_direct_mod(p: int, a: int, mod: int) -> int:
    """Independent zero-shared-code oracle: T(a) = C(2pa,pa)/C(2a,a) mod mod via unit product."""
    num = 1
    den = 1
    for i in range(a):
        b2 = 2 * p * i
        b1 = p * i
        for t in range(1, p):
            num = (num * (b2 + t)) % mod
            num = (num * (b2 + p + t)) % mod
            d1 = b1 + t
            den = ((den * d1) % mod * d1) % mod
    return (num * pow(den, -1, mod)) % mod


def apply_Dk(seq: Dict[int, int], p: int, k: int) -> Dict[int, int]:
    return {r: seq[r] - (p ** k) * seq[r - 1] for r in seq if (r - 1) in seq}


def run_N1_and_N5(B_tab: List[Fraction]) -> Tuple[dict, dict]:
    """N1: Exact NP(log T) vs NP(T), deficit spectrum, Dwork Frobenius congruence.
    N5: Artin-Hasse cures (Cure 1a, Cure 1b, Cure 2 vs Cure A) & Wave 4 D_K verification.
    """
    n1_primes: Dict[str, dict] = {}
    n5_primes: Dict[str, dict] = {}

    for p, d_max in [(5, 40), (7, 52), (11, 35)]:
        M = d_max + 15
        extra = 14
        M_hi = M + extra
        F_hi, L_hi = compute_F_and_logT_mod(p, d_max, M_hi, B_tab)
        T = exp_series_mod(L_hi, p, M, extra=extra)
        mod = p ** M
        L = [c % mod for c in L_hi]

        # Independent zero-shared-code cross-check against exact math.comb for a in {1, 2, 3}
        m15 = p ** 15
        comb_checks = []
        for a_val in (1, 2, 3):
            ex = Fraction(math.comb(2 * p * a_val, p * a_val), math.comb(2 * a_val, a_val))
            ex_m = (ex.numerator * pow(ex.denominator, -1, m15)) % m15
            ser_m = sum(T[d] * pow(a_val, d, m15) for d in range(d_max + 1)) % m15
            _req((ser_m - ex_m) % m15 == 0, f"T({a_val}) series vs math.comb mismatch at p={p}")
            comb_checks.append({"a": a_val, "mod_p15_match": True})

        # Confirm all even coefficients of F and log T vanish identically mod p^M
        even_F_nonzero = [d for d in range(2, d_max + 1, 2) if F_hi[d] % mod != 0]
        even_L_nonzero = [d for d in range(2, d_max + 1, 2) if L[d] != 0]
        _req(len(even_F_nonzero) == 0 and len(even_L_nonzero) == 0, f"even coeffs nonzero at p={p}")
        _req(L[1] == 0, f"L[1] must vanish at p={p}")

        # Verify exact log T valuation law: v_p(L[d]) == d - v_p(d) for all odd d >= 3
        L_pts = [(d, int(vp_int(L[d], p))) for d in range(3, d_max + 1, 2) if L[d] != 0]
        for d, vd in L_pts:
            v_d = vp_int(d, p)
            _req(v_d is not None and vd == d - int(v_d), f"logT val law failed at p={p}, d={d}")
        L_hull, L_slopes = lower_convex_hull(L_pts)

        # T(a) Newton polygon and deficit spectrum delta_T(d) = d - v_p(T[d])
        T_pts = [(d, int(vp_int(T[d], p))) for d in range(3, d_max + 1) if T[d] != 0]
        T_hull, T_slopes = lower_convex_hull(T_pts)
        deficits = [
            [d, (None if T[d] == 0 else d - int(vp_int(T[d], p)))]
            for d in range(3, min(d_max, 2 * p + 6) + 1)
        ]

        # Check p^2 vertex when p^2 <= d_max
        p2_check = None
        if p * p <= d_max:
            v_Tp2 = vp_int(T[p * p], p)
            v_Lp2 = vp_int(L[p * p], p)
            _req(v_Tp2 == p * p - p - 1, f"T[p^2] expected {p*p-p-1}, got {v_Tp2}")
            _req(v_Lp2 == p * p - 2, f"logT[p^2] expected {p*p-2}, got {v_Lp2}")
            second_slope_T = Fraction(int(v_Tp2) - (p - 1), p * p - p)
            _req(second_slope_T == Fraction(p - 2, p - 1), "second face slope must equal (p-2)/(p-1)")
            p2_check = {
                "p_squared": p * p,
                "v_p_logT_p2": int(v_Lp2),
                "v_p_T_p2": int(v_Tp2),
                "deficit_T_p2": p + 1,
                "chord_p_to_p2_T_slope": str(second_slope_T),
                "expected_asymptotic_slope": str(Fraction(p - 2, p - 1)),
            }

        # Check Dieudonne-Dwork Frobenius congruence on all odd m >= 3 with p*m <= d_max
        dwork_checks = []
        for m in range(3, d_max // p + 1, 2):
            pm = p * m
            vm = int(vp_int(m, p))
            lhs = L[pm] // (p ** (pm - 1 - vm))
            rhs = L[m] // (p ** (m - vm))
            dv = vp_int(lhs - rhs, p)
            req_v = 1 + vm
            ok = dv is None or dv >= req_v
            _req(ok, f"Dwork Frobenius congruence failed at p={p}, m={m}")
            dwork_checks.append(
                {"m": m, "pm": pm, "v_p_scaled_diff": dv, "required_min": req_v, "pass": ok}
            )

        # Spot-check accidental W_2 cancellation at p=11, d=9
        w2_spot = None
        if p == 11:
            v_T9 = int(vp_int(T[9], p))
            v_L9 = int(vp_int(L[9], p))
            _req(v_L9 == 9 and v_T9 == 11, "p=11 d=9 W_2 cancellation check")
            w2_spot = {
                "d": 9,
                "v_11_logT_9": v_L9,
                "v_11_T_9": v_T9,
                "extra_lift": v_T9 - 9,
                "cascades_to_d20_deficit": 20 - int(vp_int(T[20], p)),
            }

        n1_primes[str(p)] = {
            "d_max": d_max,
            "independent_comb_checks": comb_checks,
            "logT_even_coeffs_zero": True,
            "logT_val_law_d_minus_vp_d_exact": True,
            "logT_hull": L_hull,
            "logT_slopes": L_slopes,
            "T_hull": T_hull,
            "T_slopes": T_slopes,
            "p2_vertex_check": p2_check,
            "deficit_spectrum_3_to_2p_plus_6": deficits,
            "dwork_frobenius_congruences": dwork_checks,
            "w2_cancellation_spot_check": w2_spot,
        }

        # N5: Artin-Hasse cures
        l2 = padic_log2(p, M_hi)
        c = (2 * l2) % (p ** M_hi)

        # Cure 1a: <4>^a * T(a) = exp(+2 log_p(2) a) * T(a)
        L_1a = list(L_hi)
        L_1a[1] = (L_1a[1] + c) % (p ** M_hi)
        T_1a = exp_series_mod(L_1a, p, M, extra=extra)
        viol_1a = [
            [d, int(vp_int(T_1a[d], p))]
            for d in range(1, d_max + 1)
            if T_1a[d] != 0 and int(vp_int(T_1a[d], p)) < d
        ]
        h_1a, s_1a = lower_convex_hull(
            [(d, int(vp_int(T_1a[d], p))) for d in range(1, d_max + 1) if T_1a[d] != 0]
        )
        _req(len(viol_1a) == 0, f"Cure 1a violation at p={p}: {viol_1a}")

        # Cure 1b: 4^{-(p-1)a} * T(a) = C(-1/2, pa)/C(-1/2, a)
        L_1b = list(L_hi)
        L_1b[1] = (L_1b[1] - (p - 1) * c) % (p ** M_hi)
        T_1b = exp_series_mod(L_1b, p, M, extra=extra)
        viol_1b = [
            [d, int(vp_int(T_1b[d], p))]
            for d in range(1, d_max + 1)
            if T_1b[d] != 0 and int(vp_int(T_1b[d], p)) < d
        ]
        h_1b, s_1b = lower_convex_hull(
            [(d, int(vp_int(T_1b[d], p))) for d in range(1, d_max + 1) if T_1b[d] != 0]
        )
        _req(len(viol_1b) == 0, f"Cure 1b violation at p={p}: {viol_1b}")

        # Cure 2: Pure Artin-Hasse orphan removal T(a) * exp(sum_{k>=1} (-2 log_p(2) a)^{p^k}/p^k)
        L_2 = list(L_hi)
        pk = p
        k_exp = 1
        while pk <= d_max:
            pw = pow((-c) % (p ** M_hi), pk, p ** M_hi)
            _req(pw % (p ** k_exp) == 0, f"AH term divisibility at p={p}, k={k_exp}")
            L_2[pk] = (L_2[pk] + pw // (p ** k_exp)) % (p ** M_hi)
            pk *= p
            k_exp += 1
        T_2 = exp_series_mod(L_2, p, M, extra=extra)
        viol_2 = [
            [d, int(vp_int(T_2[d], p))]
            for d in range(1, d_max + 1)
            if T_2[d] != 0 and int(vp_int(T_2[d], p)) < d
        ]
        h_2, s_2 = lower_convex_hull(
            [(d, int(vp_int(T_2[d], p))) for d in range(3, d_max + 1) if T_2[d] != 0]
        )
        _req(len(viol_2) == 0, f"Cure 2 violation at p={p}: {viol_2}")

        # Cure A: Single-pole deletion L(a) - L_p a^p (expected to fail at d = p^2 when p^2 <= d_max)
        L_A = list(L_hi)
        L_A[p] = 0
        T_A = exp_series_mod(L_A, p, M, extra=extra)
        viol_A = [
            [d, int(vp_int(T_A[d], p))]
            for d in range(1, d_max + 1)
            if T_A[d] != 0 and int(vp_int(T_A[d], p)) < d
        ]
        if p * p <= d_max:
            _req(viol_A[0] == [p * p, p * p - 2], f"Cure A must first fail at p^2={p*p}")
        else:
            _req(len(viol_A) == 0, f"Cure A must have 0 violations below p^2 at p={p}")

        n5_primes[str(p)] = {
            "d_max": d_max,
            "cure_1a_teichmuller_4_violations": viol_1a,
            "cure_1a_hull": h_1a,
            "cure_1a_slopes": s_1a,
            "cure_1b_rational_4_minus_pm1_violations": viol_1b,
            "cure_1b_hull": h_1b,
            "cure_1b_slopes": s_1b,
            "cure_2_artin_hasse_orphan_removal_violations": viol_2,
            "cure_2_hull": h_2,
            "cure_2_slopes": s_2,
            "cure_A_single_pole_deletion_violations_first5": viol_A[:5],
            "cure_A_violation_count": len(viol_A),
        }

    # Direct Wave 4 D_K ... D_3 and D_K ... D_1 exact-integer cure test at p=5 (r=5) and p=7 (r=5)
    wave4_cure_tests = []
    for p, K_target in [(5, 4), (7, 6)]:
        R_lim = 5
        M = 40
        mod = p ** M
        mod_hi = p ** (M + 10)
        l2 = padic_log2(p, M + 10)
        c = (2 * l2) % mod_hi
        raw_seq: Dict[int, int] = {}
        c2_seq: Dict[int, int] = {}
        c1b_seq: Dict[int, int] = {}
        for r in range(1, R_lim + 1):
            a = p ** (r - 1)
            tr = T_direct_mod(p, a, mod)
            raw_seq[r] = (tr - 1) % mod
            inv4 = pow(pow(4, (p - 1) * a, mod), -1, mod)
            c1b_seq[r] = ((tr * inv4) - 1) % mod
            arg = 0
            pk = p
            k_exp = 1
            ca = ((-c) * a) % mod_hi
            while pk * r - k_exp < M + 10:
                pw = pow(ca, pk, mod_hi)
                arg = (arg + pw // (p ** k_exp)) % mod_hi
                pk *= p
                k_exp += 1
            twist = exp_scalar_mod(arg, p, M)
            c2_seq[r] = ((tr * twist) - 1) % mod
        s_raw = dict(raw_seq)
        s_c2 = dict(c2_seq)
        for j in range(3, K_target + 1):
            s_raw = apply_Dk(s_raw, p, j)
            s_c2 = apply_Dk(s_c2, p, j)
        bnd_3 = (K_target + 1) * R_lim - (K_target - 1) * (K_target - 2) // 2
        v_raw = int(vp_int(s_raw[R_lim] % mod, p))
        v_c2 = int(vp_int(s_c2[R_lim] % mod, p))
        _req(v_raw == bnd_3 - 1, f"raw Wave 4 wall check p={p}, K={K_target}")
        _req(v_c2 == bnd_3, f"Cure 2 Wave 4 restoration check p={p}, K={K_target}")
        entry = {
            "p": p,
            "K": K_target,
            "r": R_lim,
            "naive_D3_to_DK_bound": bnd_3,
            "raw_T_val": v_raw,
            "raw_T_diff": v_raw - bnd_3,
            "cure_2_AH_val": v_c2,
            "cure_2_AH_diff": v_c2 - bnd_3,
        }
        if p == 5:
            s_c1b = dict(c1b_seq)
            for j in range(1, K_target + 1):
                s_c1b = apply_Dk(s_c1b, p, j)
            bnd_1 = (K_target + 1) * R_lim - K_target * (K_target + 1) // 2
            v_c1b = int(vp_int(s_c1b[R_lim] % mod, p))
            _req(v_c1b == bnd_1, "Cure 1b D_1..D_4 bound check at p=5")
            entry["cure_1b_D1_to_DK_bound"] = bnd_1
            entry["cure_1b_D1_to_DK_val"] = v_c1b
        wave4_cure_tests.append(entry)

    return (
        {"primes": n1_primes},
        {"primes": n5_primes, "wave4_direct_operator_cure_tests": wave4_cure_tests},
    )


def _sigma_k(n: int, k: int) -> int:
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def _poly_add(A: dict, B: dict, scale: Fraction = Fraction(1)) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) + v * scale
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _poly_mul(A: dict, B: dict) -> dict:
    out: Dict[Tuple[int, int, int], Fraction] = {}
    for (a1, b1, c1), v1 in A.items():
        for (a2, b2, c2), v2 in B.items():
            k = (a1 + a2, b1 + b2, c1 + c2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def _qser_mul(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    qmax = len(a) - 1
    out = [Fraction(0)] * (qmax + 1)
    for i in range(qmax + 1):
        if a[i] == 0:
            continue
        for j in range(qmax + 1 - i):
            if b[j] != 0:
                out[i + j] += a[i] * b[j]
    return out


def _qser_add(a: List[Fraction], b: List[Fraction], scale: Fraction = Fraction(1)) -> List[Fraction]:
    return [a[i] + scale * b[i] for i in range(len(a))]


def _qser_vp(qs: List[Fraction], p: int) -> Optional[int]:
    vals = [int(vp_frac(c, p)) for c in qs if c != 0]
    return min(vals) if vals else None


def run_N2(B_tab: List[Fraction]) -> dict:
    """N2: Paper #3 (all-r-fcq) Weierstrass-Eisenstein Newton polygons & M2 = p - 1 wall."""
    QMAX = 10
    M_MAX = 15

    # Independent cross-check: Weierstrass recursion in Q[E2,E4,E6] vs B_{2m}/(2m(2m)!) E_{2m}(q) for m=1..6
    def eisenstein_q(k: int) -> List[Fraction]:
        c = Fraction(-2 * k, 1) / B_tab[k]
        return [Fraction(1)] + [c * _sigma_k(n, k - 1) for n in range(1, QMAX + 1)]

    E2q, E4q, E6q = eisenstein_q(2), eisenstein_q(4), eisenstein_q(6)
    d_poly: List[Optional[dict]] = [None] * 7
    d_poly[2] = {(0, 1, 0): Fraction(1, 240)}
    d_poly[3] = {(0, 0, 1): Fraction(-1, 6048)}
    for m in range(4, 7):
        acc: dict = {}
        for i in range(2, m - 1):
            acc = _poly_add(acc, _poly_mul(d_poly[i], d_poly[m - i]))
        d_poly[m] = {k: v * Fraction(3, (2 * m + 1) * (m - 3)) for k, v in acc.items()}

    def eval_poly_q(A: dict) -> List[Fraction]:
        pE2 = [[Fraction(1)] + [Fraction(0)] * QMAX]
        pE4 = [[Fraction(1)] + [Fraction(0)] * QMAX]
        pE6 = [[Fraction(1)] + [Fraction(0)] * QMAX]
        for _ in range(max((k[0] for k in A), default=0)):
            pE2.append(_qser_mul(pE2[-1], E2q))
        for _ in range(max((k[1] for k in A), default=0)):
            pE4.append(_qser_mul(pE4[-1], E4q))
        for _ in range(max((k[2] for k in A), default=0)):
            pE6.append(_qser_mul(pE6[-1], E6q))
        out = [Fraction(0)] * (QMAX + 1)
        for (a, b, c), v in A.items():
            t = _qser_mul(_qser_mul(pE2[a], pE4[b]), pE6[c])
            for idx in range(QMAX + 1):
                out[idx] += v * t[idx]
        return out

    def L_closed_q(m: int) -> List[Fraction]:
        f2m = math.factorial(2 * m)
        c = Fraction(-2, f2m)
        return [B_tab[2 * m] / (2 * m * f2m)] + [c * _sigma_k(n, 2 * m - 1) for n in range(1, QMAX + 1)]

    recursion_matches = []
    for m in range(1, 7):
        Lp = {(1, 0, 0): Fraction(1, 24)} if m == 1 else {
            k: v * Fraction(-1, 2 * m * (2 * m - 1)) for k, v in d_poly[m].items()
        }
        q_rec = eval_poly_q(Lp)
        q_clo = L_closed_q(m)
        _req(q_rec == q_clo, f"Weierstrass recursion vs Eisenstein closed form mismatch at m={m}")
        recursion_matches.append(m)

    L_all = [None] + [L_closed_q(m) for m in range(1, M_MAX + 1)]

    def compute_H_pow_minus_p(p: int, m_lim: int) -> List[List[Fraction]]:
        C = [[Fraction(0)] * (QMAX + 1) for _ in range(m_lim + 1)]
        C[0][0] = Fraction(1)
        for n in range(1, m_lim + 1):
            acc = [Fraction(0)] * (QMAX + 1)
            for k in range(1, n + 1):
                prod = _qser_mul(L_all[k], C[n - k])
                fac = Fraction(-p * k, 1)
                for j in range(QMAX + 1):
                    acc[j] += fac * prod[j]
            C[n] = [x / n for x in acc]
        return C

    primes_out: Dict[str, dict] = {}
    for p, m_lim in [(5, 11), (7, 15), (11, 14), (13, 15)]:
        Psi = compute_H_pow_minus_p(p, m_lim)
        L_pts = [(m, int(_qser_vp(L_all[m], p))) for m in range(1, m_lim + 1)]
        P_pts = [(m, int(_qser_vp(Psi[m], p))) for m in range(1, m_lim + 1)]
        # Verify exact parallel vertical shift v_p(Psi[m]) == v_p(L[m]) + 1 across range
        shift_matches = all(P_pts[i][1] == L_pts[i][1] + 1 for i in range(len(L_pts)))
        L_hull, L_slopes = lower_convex_hull(L_pts)
        P_hull, P_slopes = lower_convex_hull(P_pts)

        M1 = (p - 1) // 2
        M_mid = (p + 1) // 2
        M2 = p - 1

        # M1 = (p-1)/2: Paper #3 theorem Psi_{p,M1} === -p L_{M1} (mod p^2)
        v_diff_M1 = int(_qser_vp(_qser_add(Psi[M1], L_all[M1], Fraction(p)), p))
        _req(v_diff_M1 == 2, f"Paper #3 M1 mod p^2 check failed at p={p}")

        # M_mid = (p+1)/2: drops to mod p only
        v_diff_mid = int(_qser_vp(_qser_add(Psi[M_mid], L_all[M_mid], Fraction(p)), p))
        _req(v_diff_mid == 1, f"M_mid mod p check failed at p={p}")

        # M2 = p - 1: NEW SECOND WALL AND MOD-p QUADRATIC CONGRUENCE
        term_lin = [Fraction(-p) * c for c in L_all[M2]]
        term_quad = [Fraction(p * p, 2) * c for c in _qser_mul(L_all[M1], L_all[M1])]
        sum_2 = _qser_add(term_lin, term_quad)
        v_Psi_M2 = int(_qser_vp(Psi[M2], p))
        v_Psi_M2_q0 = int(vp_frac(Psi[M2][0], p))
        v_Psi_M2_qpos = min(int(vp_frac(c, p)) for c in Psi[M2][1:] if c != 0)
        v_err_lin = int(_qser_vp(_qser_add(Psi[M2], term_lin, Fraction(-1)), p))
        v_err_quad = int(_qser_vp(_qser_add(Psi[M2], sum_2, Fraction(-1)), p))
        _req(v_Psi_M2 == -1 and v_Psi_M2_q0 == -1 and v_Psi_M2_qpos == 0, f"M2 pole anatomy at p={p}")
        _req(v_err_lin == 0 and v_err_quad == 1, f"M2 new mod-p congruence failed at p={p}")

        # m = p: Adams cancellation v_p(B_{2p}/(2p)) == 0 => v_p(L_p) == -2
        v_B2p_over_2p = int(vp_frac(B_tab[2 * p] / (2 * p), p))
        v_Lp = int(_qser_vp(L_all[p], p))
        _req(v_B2p_over_2p == 0 and v_Lp == -2, f"Adams cancellation at m=p={p}")

        primes_out[str(p)] = {
            "m_lim": m_lim,
            "M1": M1,
            "M2": M2,
            "parallel_shift_vp_Psi_eq_vp_L_plus_1": shift_matches,
            "L_hull": L_hull,
            "L_slopes": L_slopes,
            "Psi_hull": P_hull,
            "Psi_slopes": P_slopes,
            "M1_check": {
                "v_p_L_M1": int(_qser_vp(L_all[M1], p)),
                "v_p_Psi_M1": int(_qser_vp(Psi[M1], p)),
                "v_p_Psi_M1_plus_p_L_M1": v_diff_M1,
            },
            "M_mid_check": {
                "m": M_mid,
                "v_p_L_mid": int(_qser_vp(L_all[M_mid], p)),
                "v_p_Psi_mid_plus_p_L_mid": v_diff_mid,
            },
            "M2_new_wall_check": {
                "v_p_L_M2": int(_qser_vp(L_all[M2], p)),
                "v_p_Psi_M2": v_Psi_M2,
                "v_p_Psi_M2_q0": v_Psi_M2_q0,
                "v_p_Psi_M2_q_ge_1": v_Psi_M2_qpos,
                "v_p_err_linear_only": v_err_lin,
                "v_p_err_linear_plus_half_p2_L_M1_sq": v_err_quad,
            },
            "m_eq_p_adams_check": {
                "v_p_B2p_over_2p": v_B2p_over_2p,
                "v_p_L_p": v_Lp,
            },
        }

    # p = 23 Remark 7.1 diagnostic: regular prime (v_23(B_{2k})=0 for 2k<=20)
    b23_nonzero = [[2 * m, int(vp_frac(B_tab[2 * m], 23))] for m in range(1, 13) if vp_frac(B_tab[2 * m], 23) != 0]
    _req(b23_nonzero == [[22, -1]], f"p=23 must be regular up to B_20, got {b23_nonzero}")
    return {
        "weierstrass_vs_eisenstein_exact_match_m": recursion_matches,
        "primes": primes_out,
        "p23_remark71_diagnostic": {
            "nonzero_v23_B2m_for_2m_le_24": b23_nonzero,
            "is_kummer_irregular": False,
            "v23_L11_q0": int(vp_frac(B_tab[22] / (22 * math.factorial(22)), 23)),
            "v23_L11_q1": int(vp_frac(Fraction(-2, math.factorial(22)), 23)),
            "diagnosis": "basis_dependent_W1_depth_projection_lift_not_irregular_prime",
        },
    }


def run_N3(B_tab: List[Fraction]) -> dict:
    """N3: Irregular-prime upward notches (p=37, 59, 67) in Paper #3 & log T(a),
    direct Wave 4 D_4 D_3 (13 vs 12) proof at p=37, and Wolstenholme H_2 law.
    """
    irreg_results = []
    for p, irreg_2k in [(37, 32), (59, 44), (67, 58)]:
        b_anom = [
            [k2, int(vp_frac(B_tab[k2], p))]
            for k2 in range(2, p + 3, 2)
            if vp_frac(B_tab[k2], p) != 0
        ]
        _req(b_anom == [[irreg_2k, 1], [p - 1, -1]], f"irregular Bernoulli check p={p}")

        # Paper #3 L_m constant-term vs q^1 term
        m_ir = irreg_2k // 2
        v_Lm_q0 = int(vp_frac(B_tab[irreg_2k] / (irreg_2k * math.factorial(irreg_2k)), p))
        v_Lm_q1 = int(vp_frac(Fraction(-2, math.factorial(irreg_2k)), p))
        _req(v_Lm_q0 == 1 and v_Lm_q1 == 0, f"Paper #3 q0-only notch check p={p}")

        # H_b anomalies for b = 1..p-1
        mod4 = p ** 4
        invs = [pow(t, -1, mod4) for t in range(1, p)]
        pows = [1] * (p - 1)
        H_notches = []
        for b in range(1, p):
            Hb = 0
            for i in range(p - 1):
                pows[i] = (pows[i] * invs[i]) % mod4
                Hb = (Hb + pows[i]) % mod4
            vH = int(vp_int(Hb, p)) if Hb != 0 else 4
            exp_v = 0 if b == p - 1 else (1 if b % 2 == 0 else (2 if b < p - 2 else 1))
            if vH != exp_v:
                H_notches.append([b, vH, exp_v])
        b_even = p - 1 - irreg_2k
        _req(
            H_notches == [[b_even - 1, 3, 2], [b_even, 2, 1]],
            f"H_b irregular notch mismatch at p={p}: {H_notches}",
        )

        # log T(a) anomalies for odd d <= p
        M = p + 6
        _, logT = compute_F_and_logT_mod(p, p, M, B_tab)
        logT_notches = []
        for d in range(3, p + 1, 2):
            vlt = int(vp_int(logT[d], p))
            if vlt != d:
                logT_notches.append([d, vlt, vlt - d])
        d_notch = p - irreg_2k
        _req(
            logT_notches == [[d_notch, d_notch + 1, 1], [p, p - 1, -1]],
            f"logT irregular notch mismatch at p={p}: {logT_notches}",
        )
        irreg_results.append(
            {
                "p": p,
                "irregular_index_2k": irreg_2k,
                "bernoulli_nonzero_vals_up_to_p_plus_1": b_anom,
                "paper3_Lm_q0_val": v_Lm_q0,
                "paper3_Lm_q1_val": v_Lm_q1,
                "H_b_notches": H_notches,
                "logT_odd_anomalies_up_to_p": logT_notches,
                "predicted_upward_notch_degree": d_notch,
            }
        )

    # Direct exact-integer Wave 4 K=4, r=3 comparison: p=5 (11), p=7,11,13 (12), p=37 (13)!
    k4_r3_spectrum = []
    for p in (5, 7, 11, 13, 37):
        M = 18
        mod = p ** M
        # Cross-check T_direct_mod against exact math.comb at a=1
        ex1 = Fraction(math.comb(2 * p, p), 2)
        _req(
            T_direct_mod(p, 1, mod) == (ex1.numerator * pow(ex1.denominator, -1, mod)) % mod,
            f"T_direct_mod a=1 mismatch p={p}",
        )
        seq = {r: (T_direct_mod(p, p ** (r - 1), mod) - 1) % mod for r in (1, 2, 3)}
        d43 = apply_Dk(apply_Dk(seq, p, 3), p, 4)
        v_r3 = int(vp_int(d43[3] % mod, p))
        exp = 11 if p == 5 else (13 if p == 37 else 12)
        _req(v_r3 == exp, f"K=4, r=3 check failed at p={p}: got {v_r3}, exp {exp}")
        k4_r3_spectrum.append(
            {
                "p": p,
                "v_p_D4_D3_r3": v_r3,
                "naive_bound": 12,
                "delta": v_r3 - 12,
                "regime": (
                    "faulhaber_vSC_pole" if p == 5 else ("kummer_irregular_zero" if p == 37 else "regular")
                ),
            }
        )

    # Wolstenholme congruence: H_2 === +(2/3) p B_{p-3} (mod p^2) across all 17 primes 5..67
    wolst_primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
    for p in wolst_primes:
        mod2 = p * p
        H2 = sum(pow(t, -2, mod2) for t in range(1, p)) % mod2
        rhs = Fraction(2, 3) * p * B_tab[p - 3]
        rhs_m = (rhs.numerator * pow(rhs.denominator, -1, mod2)) % mod2
        _req(H2 == rhs_m, f"Wolstenholme H_2 === +(2/3) p B_(p-3) mod p^2 failed at p={p}")

    return {
        "irregular_primes": irreg_results,
        "direct_wave4_K4_r3_antipode_spectrum": k4_r3_spectrum,
        "wolstenholme_H2_law": {
            "formula": "H_2 === +(2/3) * p * B_{p-3} (mod p^2)",
            "primes_verified_count": len(wolst_primes),
            "primes_verified": wolst_primes,
            "all_exact_match": True,
        },
    }


def run_N4(B_tab: List[Fraction]) -> dict:
    """N4: Complete (b, d) pole map of S_b(a) for b=1..2p (p=5,7,11), F(-a)=-F(a),
    and resolution of the p=5 [a^1]F(a) triple-collision (falsifying Wilson-prime hypothesis via p=13).
    """
    pole_maps: Dict[str, dict] = {}
    for p in (5, 7, 11):
        poles = []
        for b in range(1, 2 * p + 1):
            for d in range(1, b + 2):
                j = b + 1 - d
                c = Fraction(math.comb(b + 1, j), b + 1) * B_tab[j]
                if c == 0:
                    continue
                vc = int(vp_frac(c, p))
                if vc < 0:
                    poles.append(
                        {
                            "b": b,
                            "d": d,
                            "bernoulli_j": j,
                            "v_p": vc,
                            "kind": "LEADING_1_OVER_BP1" if d == b + 1 else "LOWER_VSC_B_J",
                        }
                    )
        expected_coords = [
            (p - 1, 1),
            (p - 1, p),
            (2 * p - 2, 1),
            (2 * p - 2, p),
            (2 * p - 1, 2),
            (2 * p - 1, p + 1),
            (2 * p - 1, 2 * p),
        ]
        got_coords = [(row["b"], row["d"]) for row in poles]
        _req(got_coords == expected_coords, f"7-pole universal pattern mismatch at p={p}")
        _req(all(row["v_p"] == -1 for row in poles), f"all 7 poles must have v_p = -1 at p={p}")
        pole_maps[str(p)] = {"pole_count": len(poles), "poles": poles}

    # Check [a^1]F(a) at p=5, 7, 11, 13 (falsifying Wilson-prime hypothesis via p=13!)
    a1_checks = []
    for p in (5, 7, 11, 13):
        F_mod, _ = compute_F_and_logT_mod(p, 8, 16, B_tab)
        v_F1 = int(vp_int(F_mod[1], p))
        v_even = [d for d in (2, 4, 6, 8) if F_mod[d] != 0]
        _req(len(v_even) == 0, f"F(a) even terms must vanish at p={p}")
        wilson_q = (math.factorial(p - 1) + 1) // p
        v_W = int(vp_int(wilson_q, p))
        exp_F1 = 5 if p == 5 else 3
        _req(v_F1 == exp_F1, f"[a^1]F(a) val check at p={p}: got {v_F1}, exp {exp_F1}")
        a1_checks.append(
            {
                "p": p,
                "is_wilson_prime": (v_W >= 1),
                "v_p_wilson_quotient": v_W,
                "v_p_a1_F": v_F1,
                "v_p_b_eq_pm1_term": p - 2,
                "collides_with_b1_b2_at_val_3": (p - 2 == 3),
            }
        )
    return {
        "universal_7_pole_pattern_b_1_to_2p": pole_maps,
        "a1_F_triple_collision_and_wilson_falsification": a1_checks,
    }


def run_N6() -> dict:
    """N6: Structured Law-5 classification of past expedition tracks and repos."""
    entries = [
        {
            "id": "M02-Paper3-M1-M2",
            "track_or_repo": "Paper #3 (all-r-fcq / Weierstrass-Eisenstein)",
            "law5_class": "EXACT_ISOMORPHISM",
            "shared_invariant": "|F_p^*| = p - 1 via von Staudt-Clausen v_p(B_{p-1}) = -1 and Hasse invariant E_{p-1} === 1 (mod p)",
            "quantitative_anchor": "M1=(p-1)/2 mod p^2; new M2=p-1 double pole v_p(L_{p-1})=-2 & mod-p quadratic law; composite k=15,21 explained as post-wall crossings",
        },
        {
            "id": "M12-Alpoge-Artin-Hasse",
            "track_or_repo": "portal_alpoge_dec14_2026 (alpoge-lean-deobfuscated, P668/P669)",
            "law5_class": "EXACT_ISOMORPHISM",
            "shared_invariant": "Artin-Hasse exponential E_p(x) in Z_p[[x]] and Dieudonne-Dwork integrality criterion f(x)^p/f(x^p) in 1 + p Z_p[[x]]",
            "quantitative_anchor": "Cure 2 in N5 uses the exact same Artin-Hasse twist E_p(-2 log_p(2) a)/exp(-2 log_p(2) a) to restore slope 1 through p^2 and beyond",
        },
        {
            "id": "M01-Bala-FirstWall",
            "track_or_repo": "Bala / CM-ASD / TateLift W4 (M01)",
            "law5_class": "EXACT_ISOMORPHISM",
            "shared_invariant": "p-adic Dwork log H_U = (1/p) log(U^p / sigma U) integrality threshold at degree s >= p (twin of K + 1 >= p)",
            "quantitative_anchor": "Bala.firstWall (5 <= p <= s) and Track 1A K = p - 1 wall (0/1090 drops for K < p - 1 vs 762/1240 at p=5, K=4; 74/102 at p=7, K=6)",
        },
        {
            "id": "M02-Paper3-Remark71-p23",
            "track_or_repo": "Paper #3 Remark 7.1 (p = 23 cusp valuation gap 3 vs 2)",
            "law5_class": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
            "shared_invariant": "Basis-dependent W_1 cancellation lift (depth E_2=0 basis v_23=2 vs derivative theta basis v_23=1)",
            "obstruction": "p = 23 is Kummer-regular (v_23(B_{2k}) = 0 for 2k <= 20); not a Bernoulli pole or irregular-prime zero — analogue of Track 1A Regime A/B split and p=11 d=9 W_2 cancellation",
        },
        {
            "id": "M03-M05-Barba-GF7-Delsarte",
            "track_or_repo": "Barba Dyadic (M03, q=2) & GF(7) Delsarte Wall (M05, [55,10,39]_7)",
            "law5_class": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
            "shared_invariant": "Characteristic-0 LP / Gram relaxation blind to discrete finite-ring characteristic / mod-4 inner-product parity",
            "obstruction": "No p-adic valuation, no Bernoulli denominators, no exp_p radius of convergence; purely discrete parity/alphabet-characteristic blindness of char-0 LP",
        },
        {
            "id": "M11-SiliQuant-Wilkinson-Cone",
            "track_or_repo": "Wilkinson Sign-Flip Cliffs (M11) & SiliQuant FWHT/Logit-Flip Cone (E6-T4)",
            "law5_class": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
            "shared_invariant": "Interior-of-cone mirage (0 failures until crossing a sharp facet/boundary)",
            "obstruction": "Archimedean R / IEEE-754 backward error and real max-plus cones have no ultrametric valuation or Artin-Hasse/von Staudt-Clausen operator",
        },
        {
            "id": "M10-S105-Kuramoto-A517",
            "track_or_repo": "3-Charge / Kuramoto N-node resonance (M10) & A_{5,17} q-incidence matroid (S105)",
            "law5_class": "REJECTED_VOCAB_SMUGGLING",
            "shared_invariant": "None (vocabulary overlap only: 'wall', 'resonance', 'prime q')",
            "obstruction": "Real trigonometric phase-locking Jacobian (M10) and finite projective incidence counting |E|=q^6+q^3 (S105) have zero exact-operator map to |F_p^*| = p - 1 p-adic poles",
        },
    ]
    counts = {
        "EXACT_ISOMORPHISM": sum(1 for e in entries if e["law5_class"] == "EXACT_ISOMORPHISM"),
        "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION": sum(
            1 for e in entries if e["law5_class"] == "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION"
        ),
        "REJECTED_VOCAB_SMUGGLING": sum(
            1 for e in entries if e["law5_class"] == "REJECTED_VOCAB_SMUGGLING"
        ),
    }
    return {"counts": counts, "entries": entries}


def main() -> None:
    parser = argparse.ArgumentParser(description="Exact-Z/Q verifier for LPI-93 (N1-N6).")
    parser.add_argument(
        "--out",
        type=str,
        default=str(Path(__file__).resolve().parent / "FAULHABER_WALL_NEIGHBORS_CERT_DEC15.json"),
        help="Output JSON certificate path.",
    )
    args = parser.parse_args()

    B_tab = bernoulli_table(115)
    n1, n5 = run_N1_and_N5(B_tab)
    n2 = run_N2(B_tab)
    n3 = run_N3(B_tab)
    n4 = run_N4(B_tab)
    n6 = run_N6()

    cert = {
        "schema": "LPI-93_FAULHABER_WALL_NEIGHBORS_CERT_V1",
        "date_utc": "2026-12-15",
        "oracle_type": "exact_Z_Q_stdlib_only_zero_floats",
        "N1_newton_polygon_logT_vs_T": n1,
        "N2_paper3_weierstrass_eisenstein_bridge": n2,
        "N3_irregular_primes_and_wolstenholme": n3,
        "N4_faulhaber_Sb_pole_map_and_a1F_collision": n4,
        "N5_artin_hasse_cure_theorem": n5,
        "N6_law5_cross_track_audit": n6,
        "all_checks_passed": True,
    }
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    out_path = Path(args.out)
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"LPI-93_CERT_PASS sha256={digest} bytes={len(payload)} out={out_path.name}")


if __name__ == "__main__":
    main()
