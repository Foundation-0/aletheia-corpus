#!/usr/bin/env python3
"""
Exact-Q independent verification oracle for lpi173 neon-parametric-abc.
Strict R4 compliance: zero floats, zero bare asserts, deterministic stdout.
"""
from fractions import Fraction
import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"ORACLE_FAIL: {msg}")


def log2_nat(n: int) -> int:
    return n.bit_length() - 1 if n > 0 else 0


def exp_poly_lower(x: Fraction, deg: int = 5) -> Fraction:
    s = Fraction(0)
    term = Fraction(1)
    for k in range(deg + 1):
        s += term
        term = term * x / (k + 1)
    return s


def main() -> None:
    # 1. ParametricRationalAbc exact checks
    def depth_1437(n: int) -> int:
        return (2874 * (n + 2) + 511) // 512 - 3

    def sub_exp_1437(n: int) -> int:
        l = depth_1437(n)
        return 2 * l + log2_nat((l + 18) * (l + 3)) + 55

    def step_slope_num(k: int) -> int:
        return 2 * ((2874 * k + 511) // 512) + 2

    def step_offset(k: int) -> int:
        return 2 * ((2874 * (k + 2) + 511) // 512) + 2 * log2_nat(6 * k + 30) + 57

    check(Fraction(step_slope_num(16), 16) == Fraction(91, 8), "k=16 slope != 91/8")
    check(Fraction(step_slope_num(32), 32) == Fraction(181, 16), "k=32 slope != 181/16")
    check(Fraction(step_slope_num(64), 64) == Fraction(361, 32), "k=64 slope != 361/32")
    check(Fraction(step_slope_num(128), 128) == Fraction(45, 4), "k=128 slope != 45/4")

    infimum_1437 = Fraction(1437, 128)
    for k in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
        sl = Fraction(step_slope_num(k), k)
        check(sl > infimum_1437, f"k={k} slope not strictly above 1437/128")
        check(sl <= infimum_1437 + Fraction(4, k), f"k={k} slope exceeds 1437/128 + 4/k")
        for n in [0, 1, 7, 35, 100, 500]:
            check(
                sub_exp_1437(n) <= (step_slope_num(k) * n) // k + step_offset(k),
                f"sublinear > stepExponent at k={k}, n={n}",
            )

    for n in range(35, 250):
        se = sub_exp_1437(n)
        s1 = min((23 * n) // 2 + 82, (91 * n) // 8 + 84)
        s6 = min((23 * n) // 2 + 82, (181 * n) // 16 + 362)
        check(se < s1 and se < s6, f"sublinear failed to beat S1/S6 at n={n}")

    # 2. GibbsBreakthroughAbc exact certificate (< 42/5 = 8.4)
    ln2_lo = Fraction(6931471803, 10**10)
    ln2_hi = Fraction(6931471808, 10**10)
    H32 = sum((Fraction(1, k) for k in range(1, 33)), Fraction(0))
    check(Fraction(40584951, 10**7) < H32, "H32 lower bound failed")

    q1 = Fraction(87813, 100000)
    q2 = Fraction(197, 250)
    qs = Fraction(426, 3125)
    U1 = Fraction(21049, 10000)
    U2 = Fraction(1939, 1250)

    check((2**3) * (q1**16) >= 1, "q1 power certificate failed")
    check((2**11) * (q2**32) >= 1, "q2 power certificate failed")
    check((2**23) * (qs**8) >= 1, "qs power certificate failed")
    check(Fraction(1, 1) / (1 - q1) <= exp_poly_lower(U1 / 8, 5) ** 8, "U1 log certificate failed")
    check(Fraction(1, 1) / (1 - q2) <= exp_poly_lower(U2 / 8, 5) ** 8, "U2 log certificate failed")

    b = 6400
    i1 = 1200
    i2 = 2200
    s0 = 18400
    u = 24677
    j = 26878
    j_eff = 26879
    check(u + i2 < j, "degree margin failed")
    check(j + 1 == j_eff, "chart error mismatch")

    c_H32_lo = (Fraction(40584951, 10**7) - 5 * ln2_hi - Fraction(1, 64)) / ln2_hi
    lhs_coeff = 2 * (s0 + i1) + Fraction(2, 1000) + (Fraction(2) / ln2_lo) * qs * (U1 + U2) * b
    rhs_coeff = s0 + u + c_H32_lo * b - 1
    check(lhs_coeff < rhs_coeff, "Gibbs count strict inequality failed")

    new_slope = Fraction(2 * j_eff, b)
    check(new_slope == Fraction(26879, 3200), "new_slope != 26879/3200")
    check(new_slope < Fraction(42, 5), "new_slope not < 42/5")
    check(Fraction(42, 5) < infimum_1437, "42/5 not < 1437/128")
    check(139 * (2**35) * 25 * 160 * 614400 <= 64 * (2**68), "threshold constant bound failed")

    def depth_new(n: int) -> int:
        return (26879 * (n + 2) - 18400 + 6399) // 6400

    def exp_new(n: int) -> int:
        l = depth_new(n)
        return 2 * l + log2_nat((l + 23) * (l + 3)) + 69

    check(exp_new(42) == 448, f"exp_new(42) = {exp_new(42)} != 448")
    for n in range(4, 250):
        en = exp_new(n)
        s1 = min((23 * n) // 2 + 82, (91 * n) // 8 + 84)
        s6 = min((23 * n) // 2 + 82, (181 * n) // 16 + 362)
        up = 12 * n + 89
        check(en < s1 and en < s6 and en < up, f"exp_new failed to beat S1/S6/upstream at n={n}")
        check(en <= (42 * n) // 5 + 3100, f"exp_new > 42n/5 + 3100 at n={n}")
    for n in range(40, 250):
        check(128 * exp_new(n) < 1437 * n, f"exp_new >= (1437/128)*n at n={n}")

    # 3. MultiTermFermatCatalan exact checks
    def egyptian_denom(k: int, den: int) -> int:
        if k == 0:
            return den
        return max(den * ((k) * den + 1), egyptian_denom(k - 1, k * den * den))

    check(egyptian_denom(0, 1) == 1, "egyptian_denom(0, 1) != 1")
    check(egyptian_denom(1, 1) == 2, "egyptian_denom(1, 1) != 2")
    check(egyptian_denom(2, 1) == 6, "egyptian_denom(2, 1) != 6")
    check(egyptian_denom(3, 1) == 342, "egyptian_denom(3, 1) != 342")

    margin_56789 = Fraction(1) - Fraction(1, 5) - (
        Fraction(1, 5) + Fraction(1, 6) + Fraction(1, 7) + Fraction(1, 8) + Fraction(1, 9)
    )
    check(margin_56789 == Fraction(137, 2520), "56789 margin != 137/2520")
    margin_beal5 = Fraction(1) - Fraction(1, 7) - Fraction(5, 6)
    check(margin_beal5 == Fraction(1, 42), "5-term Beal margin != 1/42")

    # Non-primitive 56789 infinite family exponent certificate
    check(504 * 5 == 420 * 6 == 360 * 7 == 315 * 8 == 280 * 9 == 2520, "t-exponents mismatch")
    check(336 * 5 == 280 * 6 == 240 * 7 == 210 * 8 == 1680 and 187 * 9 == 1683, "2-exponents mismatch")
    check(144 * 5 == 120 * 6 == 90 * 8 == 80 * 9 == 720 and 103 * 7 == 721, "5-exponents mismatch")
    check(1 + 1 + 5 + 1 == 2**3, "56789 identity sum mismatch")

    # 4. EffectiveSuperellipticPillai exact checks
    st_margin = Fraction(1) - Fraction(9, 8) * Fraction(3, 4)
    check(st_margin == Fraction(5, 32), "Schinzel-Tijdeman margin != 5/32")
    fc_margin = Fraction(1) - Fraction(44, 43) * Fraction(41, 42)
    check(fc_margin == Fraction(1, 903), "Fermat-Catalan n=42 margin != 1/903")
    check(903 * Fraction(87, 43) == Fraction(1827, 1), "903 * 87/43 != 1827")

    print("ORACLE_VERDICT: ALL_EXACT_Q_CHECKS_PASS")
    print(f"PARAMETRIC_INFIMUM: {infimum_1437} (k=16:{Fraction(step_slope_num(16),16)}, k=32:{Fraction(step_slope_num(32),32)}, k=64:{Fraction(step_slope_num(64),64)}, k=128:{Fraction(step_slope_num(128),128)})")
    print(f"GIBBS_BREAKTHROUGH_SLOPE: {new_slope} (< 42/5 < 1437/128), exponent(42)={exp_new(42)} (vs S1=561, upstream=593)")
    print(f"GIBBS_SLACK_EXACT_NUMERATOR_GT_0: {(rhs_coeff - lhs_coeff).numerator > 0}")
    print(f"MULTITERM_MARGINS: 56789={margin_56789}, 5term_Beal={margin_beal5}, egyptianDenom(0..3)=[1,2,6,342]")
    print(f"SUPERELLIPTIC_PILLAI: ST_margin={st_margin}, FC_margin={fc_margin}, D_exp=1827")


if __name__ == "__main__":
    main()
