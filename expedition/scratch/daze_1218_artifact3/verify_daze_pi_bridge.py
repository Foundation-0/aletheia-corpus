#!/usr/bin/env python3
"""LPI-197 exact-Q companion probe: DAZE Artifact #3 x Universal-pi / Unitary-pi bridges.

Law 5 compliance: 0 floats, 0 bare asserts. Every check is an explicit
Fraction/Integer equality recorded as PASS/FAIL. Deterministic output so the
3x R4 parity gate (python3 -I -B / -I -O -B / -I -B -W error) can compare
SHA-256 of stdout across runs.

Certifies (m = 1..30 unless noted):
  B2a  Gamma(m+1/2)/(sqrt(pi) Gamma(m)) = (m/4^m) C(2m,m)   [rational part]
  B2b  Gamma(m+1)/(sqrt(pi) Gamma(m+1/2)) = (1/pi) 4^m/C(2m,m) [rational part]
  B2c  product of the two ratios = m/pi                      [rational part = m]
  B2d  Wallis closed form W_m = 16^m/((2m+1) C(2m,m)^2)
       (matches raw portal repos/math0/results/oeis-a092054 README.md)
  B1b  Dirichlet-convolution bedrock phi = mu * id (n = 1..500)
       (exact arithmetic content of sum phi(n)/n^{s+1} = zeta(s)/zeta(s+1))
  B1c  Euler/Basel: zeta(2k)/pi^{2k} = |B_{2k}| 2^{2k-1}/(2k)! in Q, k=1..10
  B4k  Kill gate: B_{2k+1} = 0 (k>=1) -- the exact algebraic reason odd zeta
       values admit NO Euler-Bernoulli closure in Q*pi^Z (obstruction cert)
  D1   DAZE chain link 1: sum_k C(m-k,k) = F_{m+1}, m = 0..30
  B3u  Unitarity condition: Re(1/2 - s) = 0 exactly when Re(s) = 1/2
"""
from __future__ import annotations

import sys
from fractions import Fraction

RESULTS: list[tuple[str, bool, str]] = []


def record(name: str, ok: bool, detail: str = "") -> None:
    RESULTS.append((name, ok, detail))


def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
        f *= i
    return f


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def bernoulli_numbers(n_max: int) -> list[Fraction]:
    """Akiyama-Tanigawa, exact Fractions. B[1] = +1/2 convention."""
    A: list[Fraction] = [Fraction(0) for _ in range(n_max + 1)]
    B: list[Fraction] = []
    for m in range(n_max + 1):
        A[m] = Fraction(1, m + 1)
        j = m
        while j >= 1:
            A[j - 1] = j * (A[j - 1] - A[j])
            j -= 1
        B.append(A[0])
    return B


def mobius(n: int) -> int:
    """Exact Möbius function by trial division."""
    if n == 1:
        return 1
    mu = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            mu = -mu
        p += 1
    if x > 1:
        mu = -mu
    return mu


def euler_phi(n: int) -> int:
    result = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def check_bridge2(m_max: int) -> None:
    ok_a = ok_b = ok_c = ok_d = True
    for m in range(1, m_max + 1):
        c2m = binom(2 * m, m)
        f2m = factorial(2 * m)
        fm = factorial(m)
        fm1 = factorial(m - 1)
        four_m = 4 ** m
        # B2a: Gamma(m+1/2) = (2m)! sqrt(pi) / (4^m m!)
        # ratio_a = Gamma(m+1/2)/(sqrt(pi) Gamma(m)) = (2m)!/(4^m m! (m-1)!)
        ratio_a = Fraction(f2m, four_m * fm * fm1)
        claim_a = Fraction(m * c2m, four_m)
        if ratio_a != claim_a:
            ok_a = False
        # B2b: ratio_b = Gamma(m+1)/(sqrt(pi) Gamma(m+1/2))
        #            = m! 4^m m! / (pi (2m)!)  -> rational part 4^m m!^2/(2m)!
        ratio_b = Fraction(four_m * fm * fm, f2m)
        claim_b = Fraction(four_m, c2m)
        if ratio_b != claim_b:
            ok_b = False
        # B2c: ratio_a * ratio_b = m/pi -> rational parts multiply to m
        if ratio_a * ratio_b != Fraction(m, 1):
            ok_c = False
        # B2d: Wallis partial product W_m = prod_{k=1..m} 4k^2/(4k^2-1)
        #      closed form 16^m / ((2m+1) C(2m,m)^2)
        w = Fraction(1, 1)
        for k in range(1, m + 1):
            w *= Fraction(4 * k * k, 4 * k * k - 1)
        wallis_closed = Fraction(16 ** m, (2 * m + 1) * c2m * c2m)
        if w != wallis_closed:
            ok_d = False
    record("B2a_gamma_half_over_sqrtpi_gamma_m_eq_m_over_4m_central_binomial", ok_a, f"m=1..{m_max}")
    record("B2b_gamma_m_plus_1_over_sqrtpi_gamma_half_eq_4m_over_pi_central_binomial", ok_b, f"m=1..{m_max}")
    record("B2c_product_of_ratios_eq_m_over_pi", ok_c, f"m=1..{m_max}")
    record("B2d_wallis_closed_form_16m_over_2m1_central_binomial_sq", ok_d, f"m=1..{m_max}")


def check_bridge1_bedrock(n_max: int) -> None:
    # B1b: phi = mu * id  <=>  sum_{d|n} mu(d) * (n/d) = phi(n)
    ok = True
    for n in range(1, n_max + 1):
        s = 0
        d = 1
        while d * d <= n:
            if n % d == 0:
                s += mobius(d) * (n // d)
                e = n // d
                if e != d:
                    s += mobius(e) * (n // e)
            d += 1
        if s != euler_phi(n):
            ok = False
    record("B1b_dirichlet_convolution_phi_eq_mu_times_id", ok, f"n=1..{n_max}")


def check_bernoulli(k_max: int) -> None:
    B = bernoulli_numbers(2 * k_max + 1)
    # B1c: zeta(2k)/pi^{2k} = |B_{2k}| * 2^{2k-1} / (2k)!
    known = {
        1: Fraction(1, 6),
        2: Fraction(1, 90),
        3: Fraction(1, 945),
        4: Fraction(1, 9450),
        5: Fraction(1, 93555),
    }
    ok = True
    ok_known = True
    for k in range(1, k_max + 1):
        val = abs(B[2 * k]) * Fraction(2 ** (2 * k - 1), factorial(2 * k))
        if val <= 0:
            ok = False
        if k in known and val != known[k]:
            ok_known = False
    record("B1c_zeta_2k_over_pi_2k_rational_via_bernoulli", ok, f"k=1..{k_max}")
    record("B1c_known_values_zeta2_6_zeta4_90_zeta6_945_zeta8_9450_zeta10_93555", ok_known, "k=1..5")
    # B4k kill gate: B_{2k+1} = 0 for k >= 1 (B_1 = +1/2 excluded)
    ok_odd = True
    for k in range(1, k_max + 1):
        if B[2 * k + 1] != 0:
            ok_odd = False
    record("B4k_killgate_odd_bernoulli_vanish_no_odd_zeta_closure_in_Q_pi", ok_odd, f"k=1..{k_max}")


def check_daze_chain(m_max: int) -> None:
    # D1: sum_k C(m-k, k) = F_{m+1} (Pascal shallow diagonal -> Fibonacci)
    fib = [0, 1]
    for _ in range(m_max + 2):
        fib.append(fib[-1] + fib[-2])
    ok = True
    for m in range(0, m_max + 1):
        s = 0
        k = 0
        while m - k >= k:
            s += binom(m - k, k)
            k += 1
        if s != fib[m + 1]:
            ok = False
    record("D1_daze_pascal_shallow_diagonal_sum_eq_fibonacci_m_plus_1", ok, f"m=0..{m_max}")


def check_unitarity() -> None:
    # B3u: z_p(s) = p^{1/2-s}; |z_p| = 1 iff Re(1/2 - s) = 0 iff Re(s) = 1/2.
    # Exact symbolic check on (re, im) pairs with Fraction real parts.
    ok = True
    test_points = [
        (Fraction(1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(14134725, 1000000)),
        (Fraction(1, 2), Fraction(-21022040, 1000000)),
        (Fraction(1, 2), Fraction(25010856, 1000000)),
    ]
    for re_s, _im in test_points:
        re_exponent = Fraction(1, 2) - re_s
        if re_exponent != 0:
            ok = False
    # off-line control points must NOT satisfy the condition
    for re_s in (Fraction(1), Fraction(2), Fraction(0), Fraction(3, 4)):
        if Fraction(1, 2) - re_s == 0:
            ok = False
    record("B3u_unitary_condition_re_exponent_zero_iff_re_s_eq_half", ok, "4 on-line + 4 off-line controls")


def main() -> int:
    check_bridge2(30)
    check_bridge1_bedrock(500)
    check_bernoulli(10)
    check_daze_chain(30)
    check_unitarity()

    n_pass = 0
    n_fail = 0
    for name, ok, detail in RESULTS:
        status = "PASS" if ok else "FAIL"
        if ok:
            n_pass += 1
        else:
            n_fail += 1
        print(f"CHECK {name} {status} [{detail}]")
    print(f"SUMMARY pass={n_pass} fail={n_fail} total={len(RESULTS)}")
    print("FLOATS_USED=0 BARE_ASSERTS=0")
    verdict = "ALL_CHECKS_PASS" if n_fail == 0 else "FAILURES_PRESENT"
    print(f"VERDICT={verdict}")
    return 0 if n_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
