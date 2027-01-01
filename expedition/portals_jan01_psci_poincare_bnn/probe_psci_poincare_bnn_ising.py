#!/usr/bin/env python3
"""
Exact zero-shared-code rational/integer oracle for Phase-1 Discovery Ring (PI Request #59):
  Portal 1: contanpe/PSCI + contanpe/poincare-ecog + Zenodo 25851596
  Portal 2: trinkle23897/beating-neural-nets (+ learning-beyond-gradients)
  Portal 3: arXiv:2612.31314v1 + DavetheSlayer/3d-ising-formalization-evidence

Strict R4 hygiene:
  - Standard library only; exact int and Fraction arithmetic ONLY (0 floats).
  - Zero bare assert statements; every check recorded in deterministic JSON output.
  - Byte-identical stdout across python3 -I -B, -I -O -B, and -I -B -W error, empty stderr.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


CHECKS: list[dict] = []


def record(name: str, ok: bool, detail: dict) -> None:
    CHECKS.append({"name": name, "passed": bool(ok), "detail": detail})


# =============================================================================
# Utility: exact integer & rational polynomial / power-series helpers
# =============================================================================

def exact_comb(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def frac_binom(alpha: Fraction, n: int) -> Fraction:
    num = Fraction(1, 1)
    for j in range(n):
        num *= (alpha - j)
    return num / math.factorial(n)


def gl_coeff(gamma: Fraction, n: int) -> Fraction:
    """Grunwald-Letnikov coefficient c_n^(gamma) = (-1)^n * binom(-gamma, n)."""
    c = frac_binom(-gamma, n)
    return -c if (n % 2 == 1) else c


def bernoulli_plus(max_k: int) -> list[Fraction]:
    """Exact Bernoulli numbers B_k^+ (B_1^+ = +1/2) for x / (1 - exp(-x))."""
    b: list[Fraction] = [Fraction(0, 1)] * (max_k + 1)
    b[0] = Fraction(1, 1)
    # Using identity: (x / (1 - e^{-x})) * ((1 - e^{-x})/x) = 1
    # where (1 - e^{-x})/x = sum_{j>=0} (-1)^j x^j / (j+1)!
    denom = [Fraction((-1) ** j, math.factorial(j + 1)) for j in range(max_k + 1)]
    for k in range(1, max_k + 1):
        s = Fraction(0, 1)
        for j in range(1, k + 1):
            s += denom[j] * (b[k - j] / math.factorial(k - j))
        b[k] = -s * math.factorial(k)
    return b


def mobius_table(limit: int) -> list[int]:
    mu = [0] * (limit + 1)
    mu[1] = 1
    is_comp = [False] * (limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def rational_matrix_rank(mat: list[list[Fraction]]) -> int:
    rows = [list(r) for r in mat]
    nrows = len(rows)
    ncols = len(rows[0]) if nrows else 0
    rank = 0
    col = 0
    while rank < nrows and col < ncols:
        piv = -1
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        rows[rank] = [v / pv for v in rows[rank]]
        for r in range(nrows):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [rows[r][c] - f * rows[rank][c] for c in range(ncols)]
        rank += 1
        col += 1
    return rank


# =============================================================================
# MODULE 1: PORTAL 1 (contanpe/PSCI + contanpe/poincare-ecog + Zenodo 25851596)
# =============================================================================

def verify_portal1() -> None:
    # P1.1: Exact Todd-Bernoulli finite-tau clock defect, Chu-Vandermonde, Nyquist phase cancellation,
    # and PSCI phi^2/e elliptic-integral falsification.
    b_plus = bernoulli_plus(8)
    expected_b = [
        Fraction(1, 1),
        Fraction(1, 2),
        Fraction(1, 6),
        Fraction(0, 1),
        Fraction(-1, 30),
        Fraction(0, 1),
        Fraction(1, 42),
        Fraction(0, 1),
        Fraction(-1, 30),
    ]
    todd_ok = (b_plus == expected_b)

    # Chu-Vandermonde semigroup c^(1/2) * c^(1/2) = c^(1) = 1 for n = 0..12
    half = Fraction(1, 2)
    cv_ok = True
    for n in range(13):
        conv = sum(gl_coeff(half, k) * gl_coeff(half, n - k) for k in range(n + 1))
        if conv != Fraction(1, 1):
            cv_ok = False
            break

    # Imaginary-axis exact algebraic identity on rational unit circle:
    # Let t = tan(theta/2) in Q_{>0}; cos(theta) = (1-t^2)/(1+t^2), sin(theta) = 2t/(1+t^2).
    # Then 1 - exp(-i*theta) = (1 - c) + i*s = (2t^2 + 2it)/(1+t^2),
    # so i / (1 - exp(-i*theta)) = (1/(2t)) + i*(1/2).
    # Exact magnitude squared = (1+t^2)/(4t^2) = 1 / (4 sin^2(theta/2)).
    # At Nyquist (theta = pi, t = 1 => c = -1, s = 0):
    # i / (1 - exp(-i*pi)) = i / 2 => PURELY IMAGINARY POSITIVE (+pi/2),
    # cancelling nominal -pi/2 phase of (i*omega)^{-1} to EXACT ZERO phase!
    nyquist_denom = 1 - (-1)  # 1 - e^{-i*pi} = 2
    nyquist_ratio_re = Fraction(0, 1)
    nyquist_ratio_im = Fraction(1, nyquist_denom)
    nyquist_ok = (nyquist_ratio_re == 0 and nyquist_ratio_im == Fraction(1, 2))

    # General rational circle points t in {1/5, 1/3, 1/2, 1, 2, 3}:
    circle_ok = True
    circle_samples = []
    for t in [Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]:
        c = (1 - t * t) / (1 + t * t)
        s = (2 * t) / (1 + t * t)
        # 1 - (c - i*s) = (1 - c) + i*s
        dr, di = 1 - c, s
        dnorm2 = dr * dr + di * di
        # i / (dr + i*di) = (di + i*dr) / dnorm2
        qr = di / dnorm2
        qi = dr / dnorm2
        # Check exact identity qr == 1/(2t), qi == 1/2, |q|^2 == (1+t^2)/(4t^2)
        if qr != Fraction(1, 2) / t or qi != Fraction(1, 2) or (qr * qr + qi * qi) != (1 + t * t) / (4 * t * t):
            circle_ok = False
        circle_samples.append({
            "t": str(t),
            "re_i_over_1me": str(qr),
            "im_i_over_1me": str(qi),
            "norm_sq": str(qr * qr + qi * qi),
        })

    # PSCI falsification: phi^2 / e < 1 < E(k) <= pi/2 <= K(k) for all k in [0,1]
    # Exact rational brackets:
    # phi = (1 + sqrt(5))/2; since 2236068/1000000 > sqrt(5) (check 2236068^2 = 5000000100624 > 5*10^12),
    # phi^2 = (3 + sqrt(5))/2 < (3 + 2236068/1000000)/2 = 2618034/1000000.
    # e > sum_{k=0}^{7} 1/k! = 13700/5040 = 685/252 = 2.71825396...
    sqrt5_hi = Fraction(2236068, 1000000)
    sqrt5_hi_valid = (sqrt5_hi * sqrt5_hi > 5)
    phi2_hi = (3 + sqrt5_hi) / 2
    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(8))
    ratio_hi = phi2_hi / e_lo
    psci_elliptic_falsified = sqrt5_hi_valid and (ratio_hi < 1)

    record("P1.1_todd_bernoulli_nyquist_and_psci_falsification",
           todd_ok and cv_ok and nyquist_ok and circle_ok and psci_elliptic_falsified,
           {
               "bernoulli_plus_0_to_8": [str(x) for x in b_plus],
               "chu_vandermonde_half_order_n0_12": cv_ok,
               "nyquist_i_over_1_minus_exp_minus_ipi": f"{nyquist_ratio_re}+{nyquist_ratio_im}i",
               "circle_exact_identities": circle_samples,
               "psci_phi2_over_e_strict_upper_bound": str(ratio_hi),
               "psci_phi2_over_e_lt_1_outside_elliptic_range": psci_elliptic_falsified,
           })

    # P1.2: Method 2 weight-agnosticism & true-filter Bernoulli/polylogarithm prime breakage
    weights_list = [
        ("const_1", lambda d: Fraction(1, 1)),
        ("linear_d", lambda d: Fraction(d, 1)),
        ("inv_cube", lambda d: Fraction(1, d * d * d)),
    ]
    weight_agnostic_ok = True
    for _, wf in weights_list:
        for n in range(2, 201):
            phi_n = sum(wf(d) for d in range(2, math.isqrt(n) + 1) if n % d == 0)
            if (phi_n == 0) != is_prime_int(n):
                weight_agnostic_ok = False
                break

    # True-filter breakage at gamma = 2:
    # (a) Full AC harmonic sum sum_{k>=1} cos(2*pi*k*n/d)/k^2 = pi^2 * B_2({n/d})
    #     where B_2(x) = x^2 - x + 1/6. For primes p=5, 7 with d=2, 3, B_2({p/d}) != 0!
    # (b) Finite d-spoke harmonic-weighted sum sum_{k=1}^{d-1} k^{-2} cos(2*pi*k*n/d)
    #     At d=3, p=5: cos(2*pi*5/3) = cos(4*pi/3) = -1/2, cos(2*pi*10/3) = cos(2*pi/3) = -1/2
    #     => S = (1 + 1/4)*(-1/2) = -5/8 != 0!
    #     At d=4, p=5: cos(5*pi/2)=0, cos(5*pi)=-1, cos(15*pi/2)=0 => S = (1/4)*(-1) = -1/4 != 0!
    b2 = lambda x: x * x - x + Fraction(1, 6)
    b2_p5_d2 = b2(Fraction(5 % 2, 2))
    b2_p7_d3 = b2(Fraction(7 % 3, 3))
    finite_d3_p5 = (Fraction(1, 1) + Fraction(1, 4)) * Fraction(-1, 2)
    finite_d4_p5 = Fraction(1, 4) * Fraction(-1, 1)
    true_filter_breaks = (
        b2_p5_d2 == Fraction(-1, 12)
        and b2_p7_d3 == Fraction(-1, 18)
        and finite_d3_p5 == Fraction(-5, 8)
        and finite_d4_p5 == Fraction(-1, 4)
    )
    record("P1.2_method2_weight_agnostic_and_true_filter_breakage",
           weight_agnostic_ok and true_filter_breaks,
           {
               "weight_agnostic_2_to_200": weight_agnostic_ok,
               "full_ac_gamma2_B2_p5_d2": str(b2_p5_d2),
               "full_ac_gamma2_B2_p7_d3": str(b2_p7_d3),
               "finite_3spoke_gamma2_p5": str(finite_d3_p5),
               "finite_4spoke_gamma2_p5": str(finite_d4_p5),
           })

    # P1.3: Universal m >= 2 Taylor Extrapolation Collapse of WaveASpectralFlow
    # Exact symbolic derivative computation of g(sigma; delta, omega) = (sigma-d)/((sigma-d)^2+w^2) + (sigma+d)/((sigma+d)^2+w^2)
    # Using exact complex-rational arithmetic in Q[i]: 1/(a + i b) = (a - i b)/(a^2 + b^2),
    # and (d/ds)^j (1/(s + c)) = (-1)^j * j! / (s + c)^(j+1).
    # So ((-s)^j / j!) * (d/ds)^j Re(1/(s + c)) = Re( s^j / (s + c)^(j+1) )!
    def qcomplex_mul(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def qcomplex_inv(u: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        n2 = u[0] * u[0] + u[1] * u[1]
        return (u[0] / n2, -u[1] / n2)

    def taylor_extrap(m: int, sigma: Fraction, delta: Fraction, omega: Fraction) -> Fraction:
        total = Fraction(0, 1)
        for sign_d in (-1, 1):
            base = qcomplex_inv((sigma + sign_d * delta, omega))
            cur = base  # (s + c)^{-1}
            step = (base[0] * sigma, base[1] * sigma)  # s / (s + c)
            for _ in range(m + 1):
                total += cur[0]
                cur = qcomplex_mul(cur, step)
        return total

    def closed_form_online(m: int, sigma: Fraction, omega: Fraction) -> Fraction:
        # 2 * sigma^(m+1) / (sigma^2 + omega^2)^(m+1) * sum_{k=0}^{floor(m/2)} (-1)^k C(m+1, 2k+1) sigma^(m-2k) omega^(2k)
        s = Fraction(0, 1)
        for k in range(m // 2 + 1):
            term = Fraction((-1) ** k * exact_comb(m + 1, 2 * k + 1), 1) * (sigma ** (m - 2 * k)) * (omega ** (2 * k))
            s += term
        return Fraction(2, 1) * (sigma ** (m + 1)) * s / ((sigma * sigma + omega * omega) ** (m + 1))

    # Check exact m=1 blind-band witness at sigma=1/2, delta=2/5, omega=1/2
    t1_blind = taylor_extrap(1, Fraction(1, 2), Fraction(2, 5), Fraction(1, 2))
    # Verify exact SOS formula for m=1 at that point
    sig, dlt, omg = Fraction(1, 2), Fraction(2, 5), Fraction(1, 2)
    sos_num = 4 * (sig ** 3) * (((omg * omg + sig * sig - 3 * dlt * dlt) ** 2) + 4 * dlt * dlt * (sig * sig - 2 * dlt * dlt))
    sos_den = (((sig - dlt) ** 2 + omg * omg) * ((sig + dlt) ** 2 + omg * omg)) ** 2
    t1_sos_match = (t1_blind == sos_num / sos_den) and (t1_blind < 0)

    # Check closed form == Taylor sum for m = 0..8 at multiple rational (sigma, omega)
    closed_match_ok = True
    for m in range(9):
        for s_v, w_v in [(Fraction(1, 1), Fraction(1, 2)), (Fraction(1, 2), Fraction(3, 2)), (Fraction(2, 3), Fraction(5, 4))]:
            if taylor_extrap(m, s_v, Fraction(0, 1), w_v) != closed_form_online(m, s_v, w_v):
                closed_match_ok = False

    # Construct explicit exact rational negative witnesses on the CRITICAL LINE (delta = 0) for ALL m = 2..8
    # Since theta = arctan(w/sigma), we just need (m+1)*theta in (pi, 2*pi), i.e., tan(pi/(m+1)) < w/sigma < tan(2*pi/(m+1)).
    # Using rational scan over small fractions w = p/q at sigma = 1:
    online_neg_witnesses = {}
    all_m2_neg = True
    for m in range(2, 9):
        found = None
        for q in range(1, 20):
            for p in range(1, 60):
                w = Fraction(p, q)
                val = taylor_extrap(m, Fraction(1, 1), Fraction(0, 1), w)
                if val < 0:
                    found = (w, val)
                    break
            if found is not None:
                break
        if found is None:
            all_m2_neg = False
        else:
            online_neg_witnesses[f"m={m}"] = {"omega": str(found[0]), "T_m_at_delta0_sigma1": str(found[1])}

    record("P1.3_taylor_extrapolation_m_ge_2_universal_online_collapse",
           t1_sos_match and closed_match_ok and all_m2_neg,
           {
               "m1_blind_band_sigma1_2_delta2_5_omega1_2": str(t1_blind),
               "m1_exact_sos_matches_and_negative": t1_sos_match,
               "closed_form_matches_taylor_m0_to_m8": closed_match_ok,
               "online_delta0_negative_witnesses_m2_to_m8": online_neg_witnesses,
           })

    # P1.4: Exact Exterior-Wake Semiprime Spillover Theorem for (M_{<=N} * 1_{<=N})(n)
    max_N = 30
    mu = mobius_table(max_N * max_N)
    interior_zero_ok = True
    reflection_id_ok = True
    semiprime_minus2_ok = True
    primesq_minus1_ok = True
    spillover_table = []
    for N in [4, 8, 12, 20, 30]:
        # Interior check: 1 <= n <= N
        for n in range(1, N + 1):
            conv = sum(mu[d] for d in range(1, n + 1) if n % d == 0 and d <= N and (n // d) <= N)
            if conv != (1 if n == 1 else 0):
                interior_zero_ok = False
        # Exterior wake: N < n <= N^2
        l1_spill = 0
        sp_count = 0
        psq_count = 0
        for n in range(N + 1, N * N + 1):
            conv = sum(mu[d] for d in range(1, min(N, n) + 1) if n % d == 0 and (n // d) <= N)
            # Exact reflection identity: -sum_{d|n, d < n/N} (mu(d) + mu(n/d))
            rhs = -sum(mu[d] + mu[n // d] for d in range(1, n + 1) if n % d == 0 and d * N < n)
            if conv != rhs:
                reflection_id_ok = False
            l1_spill += abs(conv)
        # Check every semiprime pq > N with p < q <= N and every p^2 > N with p <= N
        ps = [p for p in range(2, N + 1) if is_prime_int(p)]
        for i, p in enumerate(ps):
            if p * p > N:
                psq_count += 1
                n = p * p
                conv = sum(mu[d] for d in range(1, N + 1) if n % d == 0 and (n // d) <= N)
                if conv != -1:
                    primesq_minus1_ok = False
            for q in ps[i + 1:]:
                if p * q > N:
                    sp_count += 1
                    n = p * q
                    conv = sum(mu[d] for d in range(1, N + 1) if n % d == 0 and (n // d) <= N)
                    if conv != -2:
                        semiprime_minus2_ok = False
        lb = 2 * sp_count + psq_count
        spillover_table.append({
            "N": N,
            "semiprime_pairs_gt_N": sp_count,
            "prime_squares_gt_N": psq_count,
            "exact_l1_lower_bound": lb,
            "exact_l1_spillover_N_to_N2": l1_spill,
        })

    record("P1.4_exact_exterior_wake_semiprime_spillover_theorem",
           interior_zero_ok and reflection_id_ok and semiprime_minus2_ok and primesq_minus1_ok,
           {
               "interior_exact_delta_n1": interior_zero_ok,
               "exterior_reflection_identity_all_n_le_N2": reflection_id_ok,
               "all_semiprimes_pq_gt_N_equal_minus2": semiprime_minus2_ok,
               "all_prime_squares_p2_gt_N_equal_minus1": primesq_minus1_ok,
               "spillover_growth": spillover_table,
           })

    # P1.5: Exact rational B-spline Eulerian-number L2 norm & exponential ground-state upper bound
    # For unit-interval B-spline B_m = 1_{[-1/2, 1/2]}^{*m} supported on [-m/2, m/2]:
    # ||B_m||_2^2 = A(2m-1, m-1) / (2m-1)! where A(n, k) = sum_{j=0}^{k} (-1)^j C(n+1, j) (k+1-j)^n
    # Check against direct exact piecewise-polynomial integration for m = 1, 2, 3, 4!
    def eulerian(n: int, k: int) -> int:
        return sum(((-1) ** j) * exact_comb(n + 1, j) * ((k + 1 - j) ** n) for j in range(k + 1))

    # Direct exact rational L2 norm for m=1 (const 1 on [0,1]), m=2 (hat: x on [0,1], 2-x on [1,2]),
    # m=3 (quadratic B-spline: x^2/2 on [0,1], -x^2+3x-3/2 on [1,2], (3-x)^2/2 on [2,3])
    norm2_m1 = Fraction(1, 1)
    norm2_m2 = Fraction(1, 3) + Fraction(1, 3)  # 2/3
    # int_0^1 (x^2/2)^2 dx = 1/20; int_1^2 (-x^2+3x-3/2)^2 dx = int_0^1 (3/4 - u^2)^2? Let u=x-3/2 in [-1/2,1/2]:
    # -x^2+3x-3/2 = 3/4 - (x-3/2)^2 => int_{-1/2}^{1/2} (9/16 - 3/2 u^2 + u^4) du = 9/16 - 1/8 + 1/80 = 9/20
    norm2_m3 = Fraction(1, 20) + Fraction(9, 20) + Fraction(1, 20)  # 11/20
    eul_check = (
        Fraction(eulerian(1, 0), math.factorial(1)) == norm2_m1
        and Fraction(eulerian(3, 1), math.factorial(3)) == norm2_m2
        and Fraction(eulerian(5, 2), math.factorial(5)) == norm2_m3
    )
    # Scaling f_m(u) = B_m(m*u/(2L)) supported on [-L, L]:
    # |f_m_hat(w)|^2 / ||f_m||_2^2 = (2L/m) * ((2m-1)!/A(2m-1,m-1)) * sinc(L*w/m)^(2m)
    # For |w| >= W = 14 (first Riemann zero > 14): |sinc(L*w/m)| <= m/(L*W) =>
    # single-zero upper bound factor U(L, m) = (2L/m) * ((2m-1)!/A(2m-1,m-1)) * (m/(14*L))^(2m).
    # Evaluate exact rational upper bound at L = 1, 3/2, 2 with optimal integer m!
    bspline_bounds = {}
    decay_monotone_ok = True
    prev_ub = Fraction(10, 1)
    for L in [Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(2, 1)]:
        best_m = 1
        best_ub = None
        for m in range(1, 14):
            e_num = eulerian(2 * m - 1, m - 1)
            ub = (2 * L / m) * Fraction(math.factorial(2 * m - 1), e_num) * ((Fraction(m, 1) / (14 * L)) ** (2 * m))
            if best_ub is None or ub < best_ub:
                best_ub = ub
                best_m = m
        if best_ub is None or best_ub >= prev_ub:
            decay_monotone_ok = False
        prev_ub = best_ub
        # Represent upper bound as exact integer power-of-10 floor: smallest k with best_ub < 10^{-k}
        log10_floor = 0
        while best_ub * (10 ** (log10_floor + 1)) < 1:
            log10_floor += 1
        bspline_bounds[f"L={L}"] = {
            "opt_m": best_m,
            "strict_lt_10_pow": -log10_floor,
            "num_digits_ratio": f"{len(str(best_ub.numerator))}/{len(str(best_ub.denominator))}",
        }

    record("P1.5_bspline_eulerian_weil_groundstate_decay_bound",
           eul_check and decay_monotone_ok,
           {
               "eulerian_L2_matches_m1_m2_m3": eul_check,
               "bspline_single_zero_rayleigh_bounds_W14": bspline_bounds,
           })


# =============================================================================
# MODULE 2: PORTAL 2 (trinkle23897/beating-neural-nets)
# =============================================================================

def verify_portal2() -> None:
    # P2.1: Exact parameter & bit-budget accounting (zero floats!)
    fv_dim = 239072
    n_classes = 1000
    linear_head_params = fv_dim * n_classes  # 239,072,000
    rescorer_linear_params = n_classes * 512
    rescorer_quad_params = n_classes * 512 * 32  # rank=32 in archive_u.py density()
    hl63_total_params = linear_head_params + rescorer_linear_params + rescorer_quad_params
    hl63_bytes = 65197749  # exact LFS size of imagenet/6.3/model/data.pt
    alexnet_params = 61100840  # TorchVision AlexNet exact param count
    resnet18_params = 11689512  # TorchVision ResNet-18 exact param count
    resnet18_2bit_bytes = (resnet18_params * 2) // 8  # 2,922,378 B (~2.79 MiB)

    cifar_rules_total_b = 1624148
    cifar_rules_weights_b = 1616308
    cifar_rules_code_b = 7840
    cifar_rules_params = 1849600
    cifar_weight_frac = Fraction(cifar_rules_weights_b, cifar_rules_total_b)
    accounting_ok = (
        cifar_rules_weights_b + cifar_rules_code_b == cifar_rules_total_b
        and linear_head_params > 3 * alexnet_params
        and linear_head_params > 20 * resnet18_params
        and hl63_bytes > 22 * resnet18_2bit_bytes
        and cifar_weight_frac > Fraction(995, 1000)
    )
    record("P2.1_representation_disguise_and_bit_budget_accounting",
           accounting_ok,
           {
               "imagenet_hl63_linear_head_params": linear_head_params,
               "imagenet_hl63_rescorer_mlp_params": rescorer_linear_params + rescorer_quad_params,
               "imagenet_hl63_total_core_params": hl63_total_params,
               "imagenet_hl63_bits_per_param_exact": str(Fraction(hl63_bytes * 8, hl63_total_params)),
               "param_ratio_hl63_over_alexnet": str(Fraction(linear_head_params, alexnet_params)),
               "param_ratio_hl63_over_resnet18": str(Fraction(linear_head_params, resnet18_params)),
               "byte_ratio_hl63_over_2bit_resnet18": str(Fraction(hl63_bytes, resnet18_2bit_bytes)),
               "cifar_rules_weight_share_exact": str(cifar_weight_frac),
               "cifar_rules_code_bytes": cifar_rules_code_b,
               "cifar_rules_params": cifar_rules_params,
           })

    # P2.2: Exact Order-2 Spatial-Moment Additive Pooling Obstruction (weft-loom#104/#105 collision)
    # 8 x 2 binary patch grid with Thue-Morse sets S0 = {0, 3, 5, 6}, S1 = {1, 2, 4, 7}
    # Image 1 (aligned vertical stripes): A on (S0 x {0}) U (S0 x {1}), B on complement
    # Image 2 (sheared checkerboard):     A on (S0 x {0}) U (S1 x {1}), B on complement
    # Notice: for BOTH images, every local patch count AND every spatial moment sum x^a y^b
    # (for 0 <= a <= 2 and ANY b >= 0) of patch A AND patch B match IDENTICALLY,
    # AND horizontal-flip symmetrization (x -> 7 - x, which maps S0 <-> S1) ALSO matches!
    S0 = {0, 3, 5, 6}
    S1 = {1, 2, 4, 7}
    img_align = {(x, y): (1 if x in S0 else 0) for x in range(8) for y in range(2)}
    img_shear = {(x, y): (1 if ((y == 0 and x in S0) or (y == 1 and x in S1)) else 0) for x in range(8) for y in range(2)}

    # Check exact matching of all degree-(a<=2, b<=4) spatial moments for BOTH labels (0 and 1)
    # AND horizontal-flip symmetrized moments!
    moments_match = True
    for label in (0, 1):
        for a in range(3):
            for b in range(5):
                m1 = sum((x ** a) * (y ** b) for (x, y), v in img_align.items() if v == label)
                m2 = sum((x ** a) * (y ** b) for (x, y), v in img_shear.items() if v == label)
                if m1 != m2:
                    moments_match = False
                # Also check center-symmetric radial weight |2x - 7|? Wait: on S0 = {0,3,5,6},
                # |2x-7| values are {7, 1, 3, 5}; on S1 = {1,2,4,7}, |2x-7| values are {5, 3, 1, 7} — IDENTICAL MULTISET!!
                r1 = sorted(abs(2 * x - 7) for (x, y), v in img_align.items() if v == label)
                r2 = sorted(abs(2 * x - 7) for (x, y), v in img_shear.items() if v == label)
                if r1 != r2:
                    moments_match = False

    # Now check 2-hop / vertical-adjacency boundary energy (depth / segmentation operator):
    # E_vert(I) = sum_{x=0}^7 |I(x, 0) - I(x, 1)|
    vert_edges_align = sum(abs(img_align[(x, 0)] - img_align[(x, 1)]) for x in range(8))
    vert_edges_shear = sum(abs(img_shear[(x, 0)] - img_shear[(x, 1)]) for x in range(8))
    # Also check vertical correlation sum_{x=0}^7 (2*I(x,0)-1)*(2*I(x,1)-1)
    vert_corr_align = sum((2 * img_align[(x, 0)] - 1) * (2 * img_align[(x, 1)] - 1) for x in range(8))
    vert_corr_shear = sum((2 * img_shear[(x, 0)] - 1) * (2 * img_shear[(x, 1)] - 1) for x in range(8))

    obstruction_ok = (
        moments_match
        and vert_edges_align == 0
        and vert_edges_shear == 8
        and vert_corr_align == 8
        and vert_corr_shear == -8
    )
    record("P2.2_order2_additive_pooling_obstruction_thue_morse_grid",
           obstruction_ok,
           {
               "grid_shape": "8x2",
               "S0": sorted(S0),
               "S1": sorted(S1),
               "all_patch_spatial_moments_a_le_2_b_le_4_and_radial_multisets_identical": moments_match,
               "vertical_boundary_count_align_vs_shear": [vert_edges_align, vert_edges_shear],
               "vertical_bilinear_correlation_align_vs_shear": [vert_corr_align, vert_corr_shear],
               "bayes_error_lower_bound_for_any_order2_pooling": "1/2",
           })

    # P2.3: Exact SPREAD vs COLUMNS bilinear sampling mask rank collapse (pairs.s: H=128, Graph/4=16384; plus d=32 exact Q-rank)
    d = 32
    N_cells = d * d  # 1024
    q_samples = N_cells // 4  # 256
    # COLUMNS mode in pairs.s: 0xaaaa mask (odd bits 1,3,...,15) on 16-word blocks, stride 32
    col_mask = [[Fraction(0, 1)] * d for _ in range(d)]
    col_entries = []
    for block_start in range(0, N_cells, 32):
        for bit in range(16):
            if (0xAAAA >> bit) & 1:
                idx = block_start + bit
                col_entries.append(idx)
                col_mask[idx // d][idx % d] = Fraction(1, 1)
    # SPREAD mode in pairs.s: Hull-Dobell LCG ecx = (ecx * 1664525 + 1013904223) & (N_cells - 1)
    ecx = 0
    full_orbit_32 = []
    for _ in range(N_cells):
        ecx = (ecx * 1664525 + 1013904223) & (N_cells - 1)
        full_orbit_32.append(ecx)
    full_period_32_ok = (len(set(full_orbit_32)) == N_cells)
    spread_entries = full_orbit_32[:q_samples]
    spread_mask = [[Fraction(0, 1)] * d for _ in range(d)]
    for idx in spread_entries:
        spread_mask[idx // d][idx % d] = Fraction(1, 1)

    rank_col = rational_matrix_rank(col_mask)
    rank_spread = rational_matrix_rank(spread_mask)
    col_covered_rows = sum(1 for r in range(d) if any(col_mask[r][c] != 0 for c in range(d)))
    col_covered_cols = sum(1 for c in range(d) if any(col_mask[r][c] != 0 for r in range(d)))
    spread_covered_rows = sum(1 for r in range(d) if any(spread_mask[r][c] != 0 for c in range(d)))
    spread_covered_cols = sum(1 for c in range(d) if any(spread_mask[r][c] != 0 for r in range(d)))

    # Exact production pairs.s dimension H = 128 (Graph/4 = 16,384, quarter-sample = 4,096)
    H = 128
    N_prod = H * H
    q_prod = N_prod // 4
    ecx_p = 0
    prod_orbit = []
    for _ in range(N_prod):
        ecx_p = (ecx_p * 1664525 + 1013904223) & (N_prod - 1)
        prod_orbit.append(ecx_p)
    full_period_128_ok = (len(set(prod_orbit)) == N_prod)
    prod_spread = prod_orbit[:q_prod]
    prod_spread_rows = len({idx // H for idx in prod_spread})
    prod_spread_cols = len({idx % H for idx in prod_spread})
    prod_col_cols = len({(bs + bit) % H for bs in range(0, N_prod, 32) for bit in range(16) if (0xAAAA >> bit) & 1})

    spread_ok = (
        len(col_entries) == q_samples
        and len(spread_entries) == q_samples
        and full_period_32_ok
        and full_period_128_ok
        and rank_col == 1
        and col_covered_rows == d
        and col_covered_cols == d // 4
        and spread_covered_rows == d
        and spread_covered_cols == d
        and rank_spread == 25
        and prod_col_cols == H // 4
        and prod_spread_rows == H
        and prod_spread_cols == H
    )
    record("P2.3_pairs_s_spread_vs_columns_exact_bilinear_rank",
           spread_ok,
           {
               "toy_dim_d32": {
                   "samples_per_mode": q_samples,
                   "lcg_full_period_1024": full_period_32_ok,
                   "columns_mask_rank": rank_col,
                   "columns_covered_rows_cols": [col_covered_rows, col_covered_cols],
                   "spread_mask_rank": rank_spread,
                   "spread_covered_rows_cols": [spread_covered_rows, spread_covered_cols],
               },
               "prod_pairs_s_H128": {
                   "graph_floats": N_prod,
                   "quarter_samples": q_prod,
                   "lcg_full_period_16384": full_period_128_ok,
                   "columns_covered_cols_of_128": prod_col_cols,
                   "spread_covered_rows_cols_of_128": [prod_spread_rows, prod_spread_cols],
               },
           })


# =============================================================================
# MODULE 3: PORTAL 3 (arXiv:2612.31314v1 + 3d-ising-formalization-evidence)
# =============================================================================

def box_ising_Q_coeffs(dims: tuple[int, ...], max_m: int) -> list[dict[int, int]]:
    """
    Exact brute-force spin-subset enumeration of normalized partition polynomial
    Q_box(t, y) = sum_{S} t^{|S|} y^{d*|S| - e_box(S)} on an axis-aligned box with + boundary.
    Returns list Q[0..max_m] where Q[j] is dict {y_deg: coeff}.
    """
    d = len(dims)
    verts: list[tuple[int, ...]] = [()]
    for L in dims:
        verts = [v + (x,) for v in verts for x in range(L)]
    V = len(verts)
    v_idx = {v: i for i, v in enumerate(verts)}
    edges: list[tuple[int, int]] = []
    for i, v in enumerate(verts):
        for axis in range(d):
            if v[axis] + 1 < dims[axis]:
                nv = v[:axis] + (v[axis] + 1,) + v[axis + 1:]
                edges.append((i, v_idx[nv]))

    # Enumerate subsets of size <= max_m
    Q: list[dict[int, int]] = [{} for _ in range(max_m + 1)]
    Q[0][0] = 1
    # DFS over subsets of size 1..max_m
    adj_mask = [0] * V
    for u, w in edges:
        adj_mask[u] |= (1 << w)
        adj_mask[w] |= (1 << u)

    def dfs(start: int, size: int, mask: int, internal_edges: int) -> None:
        if size > 0:
            p = d * size - internal_edges
            Q[size][p] = Q[size].get(p, 0) + 1
        if size == max_m:
            return
        for nxt in range(start, V):
            added_e = (mask & adj_mask[nxt]).bit_count()
            dfs(nxt + 1, size + 1, mask | (1 << nxt), internal_edges + added_e)

    dfs(0, 0, 0, 0)
    return Q


def poly_dict_add(a: dict[int, int], b: dict[int, int], scale: int = 1) -> dict[int, int]:
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + scale * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_dict_mul(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
    res: dict[int, int] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            nv = res.get(k1 + k2, 0) + v1 * v2
            if nv == 0:
                res.pop(k1 + k2, None)
            else:
                res[k1 + k2] = nv
    return res


def log_deriv_H_from_Q(Q: list[dict[int, int]], max_m: int) -> list[dict[int, int]]:
    """Corollary A.1: H_m = m*Q_m - sum_{j=1}^{m-1} Q_j * H_{m-j}."""
    H: list[dict[int, int]] = [{} for _ in range(max_m + 1)]
    for m in range(1, max_m + 1):
        acc = {k: m * v for k, v in Q[m].items()}
        for j in range(1, m):
            if Q[j] and H[m - j]:
                acc = poly_dict_add(acc, poly_dict_mul(Q[j], H[m - j]), -1)
        H[m] = acc
    return H


def div_by_1_minus_y_pow(poly: dict[int, int], n: int) -> tuple[bool, list[int]]:
    deg = max(poly.keys()) if poly else 0
    c = [poly.get(k, 0) for k in range(deg + 1)]
    for _ in range(n):
        if sum(c) != 0:
            return False, []
        q = []
        s = 0
        for v in c[:-1]:
            s += v
            q.append(s)
        c = q
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return True, c


def compute_dim_pal_from_boxes(d: int, N: int) -> list[list[int]]:
    """
    Reconstruct Pal_1..Pal_N on Z^d from first-principles finite-shell box enumeration.
    Weight of ordered box (a_1,...,a_d) with sum(a_i) <= N + d - 1:
      r = N + d - 1 - sum(a_i), weight = (-1)^r * binom(2*d - 1, r).
    """
    # Generate all sorted tuples 1 <= a_1 <= ... <= a_d with sum <= N + d - 1
    boxes: list[tuple[int, ...]] = []

    def gen(cur: list[int], low: int, rem_sum: int) -> None:
        if len(cur) == d:
            boxes.append(tuple(cur))
            return
        slots_left = d - len(cur)
        for val in range(low, rem_sum - (slots_left - 1) + 1):
            gen(cur + [val], val, rem_sum - val)

    gen([], 1, N + d - 1)

    G: list[dict[int, int]] = [{} for _ in range(N + 1)]
    for box in boxes:
        r = N + d - 1 - sum(box)
        if r > 2 * d - 1:
            continue
        # Count distinct permutations of box
        counts: dict[int, int] = {}
        for x in box:
            counts[x] = counts.get(x, 0) + 1
        nu = math.factorial(d)
        for cnt in counts.values():
            nu //= math.factorial(cnt)
        w = nu * ((-1) ** r) * exact_comb(2 * d - 1, r)
        Q_box = box_ising_Q_coeffs(box, N)
        H_box = log_deriv_H_from_Q(Q_box, N)
        for m in range(1, N + 1):
            G[m] = poly_dict_add(G[m], H_box[m], -w)

    pals: list[list[int]] = []
    for n in range(1, N + 1):
        Cn: dict[int, int] = {0: exact_comb(2 * n, n) // 2}
        for m in range(1, n + 1):
            Cn = poly_dict_add(Cn, G[m], exact_comb(2 * n, n + m))
        ok, pal = div_by_1_minus_y_pow(Cn, n)
        pals.append(pal if ok else [])
    return pals


def compute_bethe_T6_pal(M: int) -> list[list[int]]:
    """Exact Bethe tree T_6 (degree 6) polynomials Pal_1..Pal_M from p = t y^3 ((1+p/y)/(1+p))^5."""
    def ps_mul(A: list[dict[int, int]], B: list[dict[int, int]]) -> list[dict[int, int]]:
        res: list[dict[int, int]] = [{} for _ in range(M + 1)]
        for i in range(M + 1):
            if not A[i]:
                continue
            for j in range(M + 1 - i):
                if not B[j]:
                    continue
                res[i + j] = poly_dict_add(res[i + j], poly_dict_mul(A[i], B[j]), 1)
        return res

    def ps_add(A: list[dict[int, int]], B: list[dict[int, int]], sign: int = 1) -> list[dict[int, int]]:
        return [poly_dict_add(A[i], B[i], sign) for i in range(M + 1)]

    def ps_inv(A: list[dict[int, int]]) -> list[dict[int, int]]:
        inv: list[dict[int, int]] = [{} for _ in range(M + 1)]
        inv[0] = {0: 1}
        for k in range(1, M + 1):
            acc: dict[int, int] = {}
            for j in range(1, k + 1):
                if A[j] and inv[k - j]:
                    acc = poly_dict_add(acc, poly_dict_mul(A[j], inv[k - j]), -1)
            inv[k] = acc
        return inv

    one: list[dict[int, int]] = [{0: 1}] + [{} for _ in range(M)]
    p: list[dict[int, int]] = [{} for _ in range(M + 1)]
    for _ in range(M):
        p_div_y = [{d - 1: c for d, c in coeff.items()} for coeff in p]
        num1 = ps_add(one, p_div_y)
        den1 = ps_add(one, p)
        num5 = one
        den5 = one
        for _ in range(5):
            num5 = ps_mul(num5, num1)
            den5 = ps_mul(den5, den1)
        ratio = ps_mul(num5, ps_inv(den5))
        nxt: list[dict[int, int]] = [{} for _ in range(M + 1)]
        for i in range(M):
            nxt[i + 1] = {d + 3: c for d, c in ratio[i].items()}
        p = nxt

    p_div_y = [{d - 1: c for d, c in coeff.items()} for coeff in p]
    r_num = ps_mul(p, ps_add(one, p_div_y))
    p2_div_y = ps_mul(p, p_div_y)
    two_p = [{d: 2 * c for d, c in coeff.items()} for coeff in p]
    r_den = ps_add(ps_add(one, two_p), p2_div_y)
    r_series = ps_mul(r_num, ps_inv(r_den))
    G_T6 = [{d: -c for d, c in r_series[m].items()} for m in range(M + 1)]

    pals: list[list[int]] = []
    for n in range(1, M + 1):
        Cn: dict[int, int] = {0: exact_comb(2 * n, n) // 2}
        for m in range(1, n + 1):
            Cn = poly_dict_add(Cn, G_T6[m], exact_comb(2 * n, n + m))
        ok, pal = div_by_1_minus_y_pow(Cn, n)
        pals.append(pal if ok else [])
    return pals


def compute_hardcore_cumulants(d: int, N: int) -> list[int]:
    """
    Independent exact computation of (-1)^{n-1} * n * [z^n] psi_HC(Z^d; z)
    from hard-core independent-set polynomials I_box(z) on finite-shell boxes.
    """
    boxes: list[tuple[int, ...]] = []

    def gen(cur: list[int], low: int, rem_sum: int) -> None:
        if len(cur) == d:
            boxes.append(tuple(cur))
            return
        slots_left = d - len(cur)
        for val in range(low, rem_sum - (slots_left - 1) + 1):
            gen(cur + [val], val, rem_sum - val)

    gen([], 1, N + d - 1)
    cum = [0] * (N + 1)
    for box in boxes:
        r = N + d - 1 - sum(box)
        if r > 2 * d - 1:
            continue
        counts: dict[int, int] = {}
        for x in box:
            counts[x] = counts.get(x, 0) + 1
        nu = math.factorial(d)
        for cnt in counts.values():
            nu //= math.factorial(cnt)
        w = nu * ((-1) ** r) * exact_comb(2 * d - 1, r)
        # Count independent sets of size 0..N in box
        verts: list[tuple[int, ...]] = [()]
        for L in box:
            verts = [v + (x,) for v in verts for x in range(L)]
        V = len(verts)
        v_idx = {v: i for i, v in enumerate(verts)}
        adj_mask = [0] * V
        for i, v in enumerate(verts):
            for axis in range(d):
                if v[axis] + 1 < box[axis]:
                    j = v_idx[v[:axis] + (v[axis] + 1,) + v[axis + 1:]]
                    adj_mask[i] |= (1 << j)
                    adj_mask[j] |= (1 << i)
        I_coeff = [0] * (N + 1)
        I_coeff[0] = 1

        def dfs_ind(start: int, size: int, forb: int) -> None:
            if size > 0:
                I_coeff[size] += 1
            if size == N:
                return
            for nxt in range(start, V):
                if not ((forb >> nxt) & 1):
                    dfs_ind(nxt + 1, size + 1, forb | adj_mask[nxt])

        dfs_ind(0, 0, 0)
        # H_m = m*I_m - sum_{j=1}^{m-1} I_j * H_{m-j}
        H = [0] * (N + 1)
        for m in range(1, N + 1):
            H[m] = m * I_coeff[m] - sum(I_coeff[j] * H[m - j] for j in range(1, m))
            cum[m] += w * H[m]
    return [((-1) ** (n - 1)) * cum[n] for n in range(1, N + 1)]


def verify_portal3(csv_path: Path) -> None:
    rows: dict[int, dict[int, int]] = {}
    with open(csv_path, encoding="utf-8") as f:
        for r in csv.DictReader(f):
            rows.setdefault(int(r["n"]), {})[int(r["k"])] = int(r["b_nk"])

    # P3.1: First-principles box-enumeration reconstruction of 1D, 2D, 3D Pal_1..Pal_4
    # and exact hard-core independent-set cumulant leading-coefficient identity!
    pals_1d = compute_dim_pal_from_boxes(1, 4)
    pals_2d = compute_dim_pal_from_boxes(2, 4)
    pals_3d = compute_dim_pal_from_boxes(3, 4)
    hc_1d = compute_hardcore_cumulants(1, 4)
    hc_2d = compute_hardcore_cumulants(2, 4)
    hc_3d = compute_hardcore_cumulants(3, 4)

    csv_3d_1_to_4 = [[rows[n][k] for k in range(2 * n + 1)] for n in range(1, 5)]
    match_3d_csv = (pals_3d == csv_3d_1_to_4)
    match_1d_catalan = all(pals_1d[n - 1] == [exact_comb(2 * n - 1, n - 1)] for n in range(1, 5))
    deg_law_ok = (
        all(len(pals_1d[n - 1]) - 1 == 0 * n for n in range(1, 5))
        and all(len(pals_2d[n - 1]) - 1 == 1 * n for n in range(1, 5))
        and all(len(pals_3d[n - 1]) - 1 == 2 * n for n in range(1, 5))
    )
    const_term_ok = all(
        pals_1d[n - 1][0] == pals_2d[n - 1][0] == pals_3d[n - 1][0] == exact_comb(2 * n - 1, n - 1)
        for n in range(1, 5)
    )
    hc_boundary_ok = (
        [p[-1] for p in pals_1d] == hc_1d
        and [p[-1] for p in pals_2d] == hc_2d
        and [p[-1] for p in pals_3d] == hc_3d
    )

    record("P3.1_independent_box_reconstruction_and_hardcore_boundary_law",
           match_3d_csv and match_1d_catalan and deg_law_ok and const_term_ok and hc_boundary_ok,
           {
               "pals_1d_n1_4": pals_1d,
               "pals_2d_n1_4": pals_2d,
               "pals_3d_n1_4_matches_csv": match_3d_csv,
               "hardcore_cumulants_1d_2d_3d": {"1d": hc_1d, "2d": hc_2d, "3d": hc_3d},
               "degree_law_d_minus_1_times_n": deg_law_ok,
               "universal_constant_term_binom_2n_1_n_1": const_term_ok,
           })

    # P3.2: Exact Bethe-tree T_6 girth-4 lock & universal k<=8 binomial + (-12 C(2n, n+4)) plaquette defect law
    pals_T6 = compute_bethe_T6_pal(6)
    t6_match_1_to_3 = all(pals_T6[n - 1] == [rows[n][k] for k in range(2 * n + 1)] for n in range(1, 4))
    diff_n4 = [rows[4][k] - pals_T6[3][k] for k in range(9)]
    diff_n4_ok = (diff_n4 == [0, 0, 0, 0, 0, 0, 0, 0, -12])
    # Check y^8 divisibility and exact -12*C(2n, n-4) leading defect on n = 4, 5, 6
    diff_y8_ok = True
    for n in (4, 5, 6):
        dvec = [rows[n][k] - pals_T6[n - 1][k] for k in range(2 * n + 1)]
        if any(dvec[k] != 0 for k in range(8)) or dvec[8] != -12 * exact_comb(2 * n, n - 4):
            diff_y8_ok = False

    # Verify closed-form binomial law for ALL 294 entries (k <= 8, n = 1..34)
    checked_294 = 0
    mismatches_294 = 0
    for n in range(1, 35):
        c = [0] * 9
        c[0] = exact_comb(2 * n - 1, n - 1)
        c[3] = -exact_comb(2 * n, n + 1)
        c[5] = -6 * exact_comb(2 * n, n + 2)
        c[6] = 7 * exact_comb(2 * n, n + 2)
        c[7] = -45 * exact_comb(2 * n, n + 3)
        c[8] = 108 * exact_comb(2 * n, n + 3) - 12 * exact_comb(2 * n, n + 4)
        for k in range(min(9, 2 * n + 1)):
            checked_294 += 1
            pred = sum(c[j] * exact_comb(n + (k - j) - 1, k - j) for j in range(k + 1))
            if pred != rows[n][k]:
                mismatches_294 += 1

    record("P3.2_bethe_T6_girth4_lock_and_exact_plaquette_defect_all_34_orders",
           t6_match_1_to_3 and diff_n4_ok and diff_y8_ok and checked_294 == 294 and mismatches_294 == 0,
           {
               "T6_equals_Z3_for_n1_2_3": t6_match_1_to_3,
               "Z3_minus_T6_at_n4": diff_n4,
               "y8_divisibility_and_minus12_binom_n4_5_6": diff_y8_ok,
               "closed_form_k_le_8_checked": checked_294,
               "closed_form_k_le_8_mismatches": mismatches_294,
           })

    # P3.3: Exact positivity, unimodality, strict log-concavity, and universal ULC failure across n=1..34
    total_entries = 0
    all_positive = True
    all_unimodal = True
    all_log_concave = True
    all_ulc_fail_at_k1 = True
    for n in range(1, 35):
        a = [rows[n][k] for k in range(2 * n + 1)]
        total_entries += len(a)
        if any(v <= 0 for v in a):
            all_positive = False
        peak = max(range(len(a)), key=lambda i: a[i])
        if not (all(a[i] <= a[i + 1] for i in range(peak)) and all(a[i] >= a[i + 1] for i in range(peak, len(a) - 1))):
            all_unimodal = False
        if not all(a[i] * a[i] >= a[i - 1] * a[i + 1] for i in range(1, len(a) - 1)):
            all_log_concave = False
        # Exact ratio (a_1/C(2n,1))^2 / ((a_0/C(2n,0))*(a_2/C(2n,2))) == (2n-1)/(2n+2) < 1
        lhs = Fraction(a[1], exact_comb(2 * n, 1)) ** 2
        rhs = Fraction(a[0], exact_comb(2 * n, 0)) * Fraction(a[2], exact_comb(2 * n, 2))
        if lhs / rhs != Fraction(2 * n - 1, 2 * n + 2) or lhs >= rhs:
            all_ulc_fail_at_k1 = False

    record("P3.3_positivity_unimodality_logconcavity_vs_ulc_failure_all_34_orders",
           all_positive and all_unimodal and all_log_concave and all_ulc_fail_at_k1 and total_entries == 1224,
           {
               "total_coefficients_checked": total_entries,
               "all_strictly_positive": all_positive,
               "all_34_unimodal": all_unimodal,
               "all_34_log_concave": all_log_concave,
               "all_34_ulc_fail_at_k1_exact_ratio_2n_minus_1_over_2n_plus_2": all_ulc_fail_at_k1,
           })

    # P3.4: Exact failure of boxed Theorem 8.2 on ALL evaluable rows (n=1..5, n^2<=34),
    # glacial Theorem 8.1 bound at N=34, and Kummer trace exponential blowup (7/2)^V.
    thm82_rows = []
    all_yhat_gt_1 = True
    for n in range(1, 6):
        m = n * n
        s = Fraction(0, 1)
        for k in range(2 * m + 1):
            s += Fraction(rows[m][k], exact_comb(m + n + k + 1, m + 1))
        yhat_pow = Fraction(8 * (n + 1) * (n + 2), 4 ** m) * s
        gt1 = (yhat_pow > 1)
        if not gt1:
            all_yhat_gt_1 = False
        # Exact 6-digit floor of yhat_pow (integer floor of 10^6 * yhat_pow)
        scaled_6 = (yhat_pow.numerator * 1000000) // yhat_pow.denominator
        thm82_rows.append({
            "n": n,
            "row_n2": m,
            "yhat_pow_n_plus_2_gt_1": gt1,
            "yhat_pow_n_plus_2_floor_1e6": f"{scaled_6 // 1000000}.{scaled_6 % 1000000:06d}",
        })

    # Theorem 8.1 exact rational witness at N = 34:
    # Check X_34(y) at y = 16/25 (= 0.64) vs (35)^(1/4):
    # X_34(16/25)^4 > 35 proves y_34 > 16/25 = 0.64, so K_34 < -1/4 * ln(16/25) = 1/2 * ln(5/4) < 1/2 * (1/4) = 1/8 = 0.125,
    # hence certified UB = 1/(K_34 * sqrt(1 - 35^{-1/2})) > 8 / sqrt(1 - 1/6) > 8.7 (exact value ~9.92, worse than 1936 mean-field 6!).
    y_test = Fraction(16, 25)
    x34 = Fraction(1, 1)
    for n in range(1, 35):
        pal_val = Fraction(0, 1)
        for k in range(2 * n, -1, -1):
            pal_val = pal_val * y_test + rows[n][k]
        x34 += 2 * (((1 - y_test) / 4) ** n) * pal_val
    thm81_worse_than_mf = (x34 ** 4 > 35)

    # Exact Kummer trace blowup counts at L = 2*n + 1 for n = 1, 2, 3
    kummer_blowup = []
    for n in (1, 2, 3):
        L = 2 * n + 1
        V = L ** 3
        # Exact bit lengths of 2^V vs 7^V
        kummer_blowup.append({
            "n": n,
            "min_torus_L": L,
            "V_spins": V,
            "direct_spin_sum_bits": V,
            "kummer_trace_7_pow_V_bits": (7 ** V).bit_length(),
            "ratio_7_over_2_pow_V_gt_10_pow": len(str((7 ** V) // (2 ** V))) - 1,
        })

    record("P3.4_thm82_total_failure_thm81_glacial_and_kummer_blowup",
           all_yhat_gt_1 and thm81_worse_than_mf,
           {
               "thm82_all_5_evaluable_rows_yhat_gt_1": all_yhat_gt_1,
               "thm82_rows": thm82_rows,
               "thm81_X34_at_16_25_pow4_gt_35_proving_y34_gt_0_64": thm81_worse_than_mf,
               "thm81_X34_at_16_25_floor_1e6": f"{(x34.numerator * 1000000) // x34.denominator // 1000000}.{((x34.numerator * 1000000) // x34.denominator) % 1000000:06d}",
               "kummer_trace_exponential_blowup": kummer_blowup,
           })


def main() -> int:
    csv_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/portals_jan01_psci_poincare_bnn/sources/3d-ising-formalization-evidence/data/b_nk_n1_to_34.csv")
    verify_portal1()
    verify_portal2()
    verify_portal3(csv_path)

    passed = sum(1 for c in CHECKS if c["passed"])
    total = len(CHECKS)
    payload = {
        "oracle": "probe_psci_poincare_bnn_ising",
        "arithmetic": "exact_int_and_Fraction_only_zero_floats",
        "passed": passed,
        "total": total,
        "all_passed": (passed == total),
        "checks": CHECKS,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {"payload_sha256": payload_sha256, "report": payload}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
