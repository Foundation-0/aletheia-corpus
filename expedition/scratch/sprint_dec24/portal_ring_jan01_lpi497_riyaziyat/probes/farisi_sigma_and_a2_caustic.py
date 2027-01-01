"""Al-Farisi / Thabit divisor-sum, and the k-reflection fold caustic.

Operator A. sigma is multiplicative on coprime arguments via the prime-power
formula. Thabit's amicable criterion is the prime-triplet special case.
Coprimality is necessary: sigma(8) != sigma(4)*sigma(2).

Operator B. Ray map for k internal reflections in a sphere, Snell law
sin i = n sin r:

    D_k(i) = k*pi + 2*i - 2*(k+1)*r(i)
    dD/di = 0  =>  sin^2 i_k = ((k+1)^2 - n^2) / ((k+1)^2 - 1)

Primary (k=1, n=4/3): D''(i_*) = 3*sqrt(35)/7 != 0, so the germ is an
Arnold A2 fold (x |-> x^2), not an A3 cusp. The stationary closed form is
Descartes (1637). The two-refraction + k-reflection geometry is the Tanqih
ray model. The A2 label is the typed map, not a sentence of the Tanqih.
"""

from __future__ import annotations

import math
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n: int) -> list[tuple[int, int]]:
    factors: list[tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append((n, 1))
    return factors


def sigma(n: int) -> int:
    """Sum of positive divisors, from the prime-power product."""
    if n <= 0:
        raise ValueError(n)
    total = 1
    for p, e in factorize(n):
        total *= (p ** (e + 1) - 1) // (p - 1)
    return total


def thabit_triplet(n: int) -> tuple[int, int, int]:
    p = 3 * 2 ** (n - 1) - 1
    q = 3 * 2**n - 1
    r = 9 * 2 ** (2 * n - 1) - 1
    return p, q, r


def amicable(a: int, b: int) -> bool:
    s = sigma(a)
    return s == a + b and sigma(b) == s


def snell_r(i: float, n: float) -> float:
    return math.asin(math.sin(i) / n)


def deflection(i: float, n: float, k: int) -> float:
    r = snell_r(i, n)
    return k * math.pi + 2.0 * i - 2.0 * (k + 1) * r


def central_derivs(i: float, n: float, k: int) -> tuple[float, float]:
    """Richardson extrapolation of D' and D'' at i."""
    def d1(h: float) -> float:
        return (deflection(i + h, n, k) - deflection(i - h, n, k)) / (2.0 * h)

    def d2(h: float) -> float:
        return (
            deflection(i + h, n, k) - 2.0 * deflection(i, n, k) + deflection(i - h, n, k)
        ) / (h * h)

    h1, h2, h3 = 1e-4, 5e-5, 2.5e-5
    # Richardson: cancel O(h^2)
    d1_r = (4.0 * d1(h2) - d1(h1)) / 3.0
    d1_r2 = (4.0 * d1(h3) - d1(h2)) / 3.0
    d2_r = (4.0 * d2(h2) - d2(h1)) / 3.0
    d2_r2 = (4.0 * d2(h3) - d2(h2)) / 3.0
    return (4.0 * d1_r2 - d1_r) / 3.0, (4.0 * d2_r2 - d2_r) / 3.0


def main() -> None:
    # --- sigma -------------------------------------------------------------
    assert sigma(1) == 1
    assert sigma(4) == 7
    assert sigma(2) == 3
    # Necessary coprimality hypothesis. 4 and 2 are not coprime.
    assert sigma(8) == 15
    assert sigma(4) * sigma(2) == 21
    assert sigma(8) != sigma(4) * sigma(2)
    # Coprime control: 3 and 4.
    assert math.gcd(3, 4) == 1
    assert sigma(12) == sigma(3) * sigma(4) == 28

    rows = []
    for n in (2, 3, 4, 7):
        p, q, r = thabit_triplet(n)
        a = 2**n * p * q
        b = 2**n * r
        rows.append((n, p, q, r, a, b, is_prime(p), is_prime(q), is_prime(r), amicable(a, b), sigma(b) - (a + b)))

    assert rows[0] == (2, 5, 11, 71, 220, 284, True, True, True, True, 0)
    assert sigma(220) == sigma(284) == 504
    assert rows[1][0] == 3 and rows[1][3] == 287 and rows[1][9] is False
    assert rows[1][10] == 720  # sigma excess when r = 7*41
    assert 287 == 7 * 41
    assert rows[2] == (4, 23, 47, 1151, 17296, 18416, True, True, True, True, 0)
    assert rows[3][9] is True and rows[3][10] == 0

    # Al-Farisi's constructive factorization of the n=4 pair.
    assert factorize(17296) == [(2, 4), (23, 1), (47, 1)]
    sig_17296 = (2**5 - 1) * ((23**2 - 1) // 22) * ((47**2 - 1) // 46)
    assert sig_17296 == sigma(17296)
    assert sig_17296 - 17296 == 18416

    # --- caustic ------------------------------------------------------------
    n = Fraction(4, 3)
    # cos^2 i_k = (n^2 - 1) / ((k+1)^2 - 1) = (n^2 - 1) / (k(k+2))
    cos2 = {}
    sin2 = {}
    for k in (1, 2, 3):
        denom = (k + 1) ** 2 - 1
        cos2[k] = (n * n - 1) / denom
        sin2[k] = ((k + 1) ** 2 - n * n) / denom
        assert cos2[k] + sin2[k] == 1
    assert cos2[1] == Fraction(7, 27)
    assert sin2[1] == Fraction(20, 27)
    assert cos2[2] == Fraction(7, 72)
    assert sin2[2] == Fraction(65, 72)
    assert cos2[3] == Fraction(7, 135)
    assert sin2[3] == Fraction(128, 135)
    alexander = cos2[1] - cos2[2]
    assert alexander == Fraction(35, 216)

    # Exact primary second derivative.
    # At k=1, n=4/3: D''(i_*) = 3*sqrt(35)/7.
    sqrt35 = math.sqrt(35.0)
    d2_exact = 3.0 * sqrt35 / 7.0
    germ = d2_exact / 2.0  # coefficient of (i-i_*)^2 in the A2 normal form

    n_f = 4.0 / 3.0
    reports = []
    for k in (1, 2):
        sin_i = math.sqrt(float(sin2[k]))
        cos_i = math.sqrt(float(cos2[k]))
        i_star = math.acos(cos_i)
        r_star = math.asin(sin_i / n_f)
        d1, d2 = central_derivs(i_star, n_f, k)
        d_val = deflection(i_star, n_f, k)
        if k == 1:
            bow = 4.0 * r_star - 2.0 * i_star  # pi - D_1, angular radius
        else:
            # 6r - 2i - pi is negative; the observed secondary radius is its absolute value.
            bow = abs(6.0 * r_star - 2.0 * i_star - math.pi)
        reports.append((k, i_star, r_star, d_val, d1, d2, bow))

    i1, r1, d1_val, d1_1, d2_1, bow1 = reports[0][1:]
    i2, r2, d2_val, d1_2, d2_2, bow2 = reports[1][1:]
    assert abs(d1_1) < 1e-10
    assert abs(d2_1 - d2_exact) < 1e-6
    assert d2_exact > 0  # minimum of total turn D_1; bow radius pi-D_1 has the opposite sign
    assert abs(d1_2) < 1e-10
    assert abs(d2_2) > 1.0  # secondary total-turn germ is also a fold, not an A3 cusp

    print("FARISI_SIGMA_AND_A2")
    print(f"sigma_220={sigma(220)} sigma_284={sigma(284)}")
    print(f"sigma_17296={sigma(17296)} pair_18416_gap={sigma(17296) - 17296 - 18416}")
    print(f"noncoprime_witness=sigma(8)={sigma(8)} vs sigma(4)*sigma(2)={sigma(4) * sigma(2)}")
    for row in rows:
        print(
            f"thabit_n={row[0]} pqr=({row[1]},{row[2]},{row[3]}) "
            f"A={row[4]} B={row[5]} prime=({row[6]},{row[7]},{row[8]}) "
            f"amicable={row[9]} sigma_excess={row[10]}"
        )
    print(f"cos2_primary={cos2[1]} sin2_primary={sin2[1]}")
    print(f"cos2_secondary={cos2[2]} sin2_secondary={sin2[2]}")
    print(f"alexander_cos2_gap={alexander}")
    print(f"i1_deg={math.degrees(i1):.6f} r1_deg={math.degrees(r1):.6f}")
    print(f"primary_bow_deg={math.degrees(bow1):.6f}")
    print(f"D1={d1_val:.6f} D1_prime={d1_1:.3e} D1_second={d2_1:.10f}")
    print(f"D1_second_exact=3*sqrt(35)/7={d2_exact:.10f}")
    print(f"A2_germ_coeff=D''/2={germ:.10f}")
    print(f"i2_deg={math.degrees(i2):.6f} r2_deg={math.degrees(r2):.6f}")
    print(f"secondary_bow_deg={math.degrees(bow2):.6f}")
    print(f"D2_prime={d1_2:.3e} D2_second={d2_2:.10f}")
    print("fold_not_cusp=D_prime_0_and_D_second_nonzero")
    print("STATUS=OK")


if __name__ == "__main__":
    main()
