#!/usr/bin/env python3
"""LPI-497 skeptic audit. Stdlib only. Exact Fraction where the claim is rational.

Recomputes the numerical claims posted by @portal-ring-neon (board seq 5)
and the Law-5 baselines named in the Phase-1 brief. Prints one block per claim.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction


def section(title: str) -> None:
    print(f"\n== {title}")


def tusi_shift(a: int) -> None:
    a = Fraction(a)
    x0 = Fraction(2) * a / 3
    # coeffs of a*(x0+u)^2 - (x0+u)^3
    c0 = a * x0 * x0 - x0 * x0 * x0
    c1 = a * (2 * x0) - 3 * x0 * x0
    c2 = a - 3 * x0
    c3 = Fraction(-1)
    cmax = Fraction(4) * a * a * a / 27
    print(
        f"a={a} c0={c0} cmax={cmax} match={c0 == cmax} "
        f"c1={c1} c2={c2} c3={c3}"
    )


def power_sums_real(k: int) -> Fraction:
    return sum((Fraction(r) ** k for r in (1, 2, 3)), Fraction(0))


def power_sums_complex(k: int) -> Fraction:
    """p_k for roots 1, 1+i, 1-i. Imaginary parts cancel in Z[i]."""

    def pow_gauss(re: int, im: int) -> tuple[Fraction, Fraction]:
        rr, ii = Fraction(1), Fraction(0)
        for _ in range(k):
            rr, ii = rr * re - ii * im, rr * im + ii * re
        return rr, ii

    a = pow_gauss(1, 1)
    b = pow_gauss(1, -1)
    return Fraction(1) ** k + a[0] + b[0]


def hankel_minors(p: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    h = [[p[i + j] for j in range(3)] for i in range(3)]
    m1 = h[0][0]
    m2 = h[0][0] * h[1][1] - h[0][1] * h[1][0]
    det = (
        h[0][0] * (h[1][1] * h[2][2] - h[1][2] * h[2][1])
        - h[0][1] * (h[1][0] * h[2][2] - h[1][2] * h[2][0])
        + h[0][2] * (h[1][0] * h[2][1] - h[1][1] * h[2][0])
    )
    return m1, m2, det


def disc_cubic(a: int, b: int, c: int) -> int:
    """Discriminant of monic x^3 + A x^2 + B x + C."""
    return 18 * a * b * c - 4 * a**3 * c + a**2 * b**2 - 4 * b**3 - 27 * c**2


def quad_in_z(a: Fraction, b: Fraction, c: Fraction) -> None:
    delta = b * b - 4 * a * c
    print(
        f"A={a} B={b} C={c} delta={delta} sum_z={-b / a} prod_z={c / a}"
    )


def kashi() -> None:
    s3 = math.sin(math.radians(3.0))
    s1 = math.sin(math.radians(1.0))
    x = s3 / 3.0
    print(f"seed_abs_err={abs(x - s1):.16e}")
    print(f"L_point={4 * s1 * s1:.16e}")
    print(f"L_interval_1/625={1 / 625:.16e}")
    for step in range(1, 5):
        x = (s3 + 4 * x**3) / 3.0
        print(f"step={step} abs_err={abs(x - s1):.16e}")
    theta = math.radians(1.0)
    term = theta
    total = 0.0
    k = 1
    terms = 0
    while terms < 8:
        total += term
        terms += 1
        nxt = term * (-theta * theta) / ((k + 1) * (k + 2))
        k += 2
        if abs(nxt) < 1e-20:
            term = nxt
            break
        term = nxt
    print(f"taylor_terms={terms} abs_err={abs(total - math.sin(theta)):.16e}")


def farisi() -> None:
    n = 4.0 / 3.0
    sin2 = (4.0 - n * n) / 3.0
    inc = math.asin(math.sqrt(sin2))
    refr = math.asin(math.sin(inc) / n)
    # Primary deviation D = pi + 2 i - 4 r. Bow radius = pi - D, in degrees 4r-2i below pi? 
    # Descartes elevation of the primary bow is 4r - 2i, reported as a positive angle
    # when taken as pi - D = -(2i - 4r) wait:
    # D = pi + 2i - 4r, so  pi - (D - pi) is messy.
    # The standard angular radius is D_bow = 4r - 2i? No:
    # Many sources give minimum deviation angle from the forward extension as
    # delta = pi + 2i - 4r, and the bow's angular radius (from the antisolar point)
    # is pi - delta = 4r - 2i. For water that is negative? 4r < 2i typically,
    # so the displayed radius is 2i - 4r? Let's print both and the one near 42 deg.
    bow_a = math.degrees(4 * refr - 2 * inc)
    bow_b = math.degrees(2 * inc - 4 * refr)
    rp = math.cos(inc) / (n * math.cos(refr))

    def r_prime(ii: float) -> float:
        rr = math.asin(math.sin(ii) / n)
        return math.cos(ii) / (n * math.cos(rr))

    eps = 1e-6
    d2 = (r_prime(inc + eps) - r_prime(inc - eps)) / (2 * eps)
    # D = pi + 2 i - 4 r => D' = 2 - 4 r', D'' = -4 r''
    print(f"i_deg={math.degrees(inc):.10f}")
    print(f"bow_4r_minus_2i_deg={bow_a:.10f}")
    print(f"bow_2i_minus_4r_deg={bow_b:.10f}")
    print(f"D_prime={2 - 4 * rp:.16e}")
    print(f"D_second={-4 * d2:.10f}")
    print(f"gap_numerator_4_3_k1={(16 - 9) * (2 * 1 + 3)}")


def munim() -> None:
    p = 1
    for k in range(10):
        p *= 28 - k
    print(f"P28_10={p}")
    print(f"nonempty_subsets_10={2**10 - 1}")


def haytham(n: int, k: int) -> None:
    left = (n + 1) * sum(i**k for i in range(1, n + 1))
    right = sum(i ** (k + 1) for i in range(1, n + 1))
    right += sum(sum(i**k for i in range(1, p + 1)) for p in range(1, n + 1))
    print(f"n={n} k={k} equal={left == right} value={left}")


def prosthaphaeresis() -> None:
    nbin = 256
    step = math.pi / (nbin - 1)

    def fold_index(th: float) -> int:
        th = abs(th) % (2 * math.pi)
        if th > math.pi:
            th = 2 * math.pi - th
        idx = int(round(th / step))
        return max(0, min(nbin - 1, idx))

    def cos_at(idx: int) -> float:
        return math.cos(idx * step)

    rng = random.Random(1)
    max_prosth = 0.0
    max_q7 = 0.0
    max_table = 0.0
    max_identity = 0.0
    samples = 20000
    for _ in range(samples):
        a = rng.random() * math.pi
        b = rng.random() * math.pi
        true = math.cos(a) * math.cos(b)
        ia = fold_index(a)
        ib = fold_index(b)
        aq = ia * step
        bq = ib * step
        prosth = 0.5 * (
            cos_at(fold_index(aq - bq)) + cos_at(fold_index(aq + bq))
        )
        table = cos_at(ia) * cos_at(ib)
        qa = max(-127, min(127, int(round(math.cos(a) * 127))))
        qb = max(-127, min(127, int(round(math.cos(b) * 127))))
        qmul = ((qa * qb) >> 7) / 127.0
        max_prosth = max(max_prosth, abs(prosth - true))
        max_q7 = max(max_q7, abs(qmul - true))
        max_table = max(max_table, abs(table - true))
        max_identity = max(max_identity, abs(prosth - table))
    a, b = 0.7, 1.1
    ident = abs(
        math.cos(a) * math.cos(b)
        - 0.5 * (math.cos(a - b) + math.cos(a + b))
    )
    print(f"samples={samples}")
    print(f"real_identity_residual={ident:.16e}")
    print(f"max_prosth_vs_true={max_prosth:.16e}")
    print(f"max_table_mul_vs_true={max_table:.16e}")
    print(f"max_prosth_vs_table_mul={max_identity:.16e}")
    print(f"max_q7_mul_vs_true={max_q7:.16e}")


def madhava() -> None:
    n = 50
    partial = sum(
        (Fraction((-1) ** k, 2 * k + 1) for k in range(n)), Fraction(0)
    )
    pi4 = math.pi / 4
    sign = 1 if n % 2 == 0 else -1
    corrections = {
        "R1": Fraction(1, 4 * n),
        "R2": Fraction(n, 4 * n * n + 1),
        "R3": Fraction(n * n + 1, 4 * n**3 + 5 * n),
    }
    print(f"raw_err={float(partial) - pi4:.16e}")
    for name, corr in corrections.items():
        err = float(partial + sign * corr) - pi4
        print(f"{name}_err={err:.16e}")


def main() -> None:
    section("tusi shift")
    for a in (3, 6, 9):
        tusi_shift(a)

    section("hermite hankel")
    p_real = [power_sums_real(k) for k in range(5)]
    p_cpx = [power_sums_complex(k) for k in range(5)]
    print("real_powers", p_real)
    print("real_minors", hankel_minors(p_real))
    print("cpx_powers", p_cpx)
    print("cpx_minors", hankel_minors(p_cpx))
    print("disc_real_1_2_3", disc_cubic(-6, 11, -6))
    print("disc_cpx_1_1pm_i", disc_cubic(-3, 4, -2))

    section("lee-yang quadratic in z=w^2")
    quad_in_z(Fraction(11, 8), Fraction(45, 4), Fraction(27, 8))
    quad_in_z(Fraction(11, 8), Fraction(-45, 4), Fraction(27, 8))

    section("kashi")
    kashi()

    section("farisi")
    farisi()

    section("munim")
    munim()

    section("haytham")
    for n, k in ((5, 1), (5, 2), (8, 3), (20, 4)):
        haytham(n, k)

    section("prosthaphaeresis")
    prosthaphaeresis()

    section("madhava leibniz n=50")
    madhava()


if __name__ == "__main__":
    main()
