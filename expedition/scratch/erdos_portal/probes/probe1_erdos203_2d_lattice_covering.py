#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage-1 Exact-Q Probe 1: Erdos #203 (2^k 3^l m + 1 composite) 2D Multiplicative Lattice Coset Covering.

Zero floats, zero bare asserts. Exact integer arithmetic and fractions.Fraction only.
Compares 2D multiplicative subgroup density Sigma_{2,3}(D) = sum_{p: lcm(ord_p(2),ord_p(3)) | D} 1/d_p
against the 1D Sierpinski matched null Sigma_{2}(D) = sum_{p: ord_p(2) | D} 1/ord_p(2).
"""

from fractions import Fraction
import json
import math
from pathlib import Path


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def factor_int(n: int, primes: list[int]) -> list[tuple[int, int]]:
    out = []
    x = n
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            out.append((p, e))
    if x > 1:
        out.append((x, 1))
    return out


def mult_order(a: int, p: int, pf_pm1: list[tuple[int, int]]) -> int:
    ord_val = p - 1
    for q, e in pf_pm1:
        for _ in range(e):
            if pow(a, ord_val // q, p) == 1:
                ord_val //= q
            else:
                break
    return ord_val


def main() -> None:
    LIMIT = 500_000
    primes = sieve_primes(LIMIT)
    small_p = sieve_primes(math.isqrt(LIMIT) + 10)

    # Smooth target moduli D to evaluate 2D vs 1D density
    smooth_Ds = [24, 60, 120, 360, 720, 2520, 5040, 10080, 25200, 55440, 110880, 720720]
    sigma_23 = {D: Fraction(0) for D in smooth_Ds}
    sigma_2 = {D: Fraction(0) for D in smooth_Ds}
    count_23 = {D: 0 for D in smooth_Ds}
    count_2 = {D: 0 for D in smooth_Ds}

    # Also track total sum over ALL primes p <= LIMIT
    total_23 = Fraction(0)
    total_2 = Fraction(0)
    small_dp_primes = []  # (d_p, p, o2, o3)

    for p in primes:
        if p in (2, 3):
            continue
        pf = factor_int(p - 1, small_p)
        o2 = mult_order(2, p, pf)
        o3 = mult_order(3, p, pf)
        dp = math.lcm(o2, o3)
        total_2 += Fraction(1, o2)
        total_23 += Fraction(1, dp)
        if dp <= 240:
            small_dp_primes.append((dp, p, o2, o3))
        for D in smooth_Ds:
            if D % o2 == 0:
                sigma_2[D] += Fraction(1, o2)
                count_2[D] += 1
            if D % dp == 0:
                sigma_23[D] += Fraction(1, dp)
                count_23[D] += 1

    # Also factor exact gcd(2^D - 1, 3^D - 1) for small D <= 120 to confirm no missed huge primes
    exact_gcd_check = {}
    for D in [4, 6, 12, 24, 36, 48, 60, 72, 120]:
        g = math.gcd(pow(2, D) - 1, pow(3, D) - 1)
        exact_gcd_check[D] = {"gcd_bits": g.bit_length(), "gcd_val_if_small": str(g) if g.bit_length() <= 120 else f"<{g.bit_length()} bits>"}

    # Check exact 2D hyperplane slopes for d_p | 60 (all primes dividing gcd(2^60-1, 3^60-1))
    g60 = math.gcd(pow(2, 60) - 1, pow(3, 60) - 1)
    # Factor g60 cleanly (it's small!)
    g60_factors = []
    tmp = g60
    for p in primes:
        if p * p > tmp:
            break
        if tmp % p == 0:
            while tmp % p == 0:
                tmp //= p
            g60_factors.append(p)
    if tmp > 1:
        g60_factors.append(tmp)

    small_dp_primes.sort()
    summary = {
        "probe": "probe1_erdos203_2d_lattice_covering",
        "prime_limit": LIMIT,
        "exact_totals_le_limit": {
            "sigma_2_gt_1": total_2 > 1,
            "sigma_23_gt_1": total_23 > 1,
            "sigma_23_floor_1e6": (total_23.numerator * 1_000_000) // total_23.denominator,
            "sigma_2_floor_1e6": (total_2.numerator * 1_000_000) // total_2.denominator,
            "sigma_23_bitlen_den": total_23.denominator.bit_length(),
        },
        "smooth_D_comparison": [
            {
                "D": D,
                "count_23": count_23[D],
                "sigma_23_exact": f"{sigma_23[D].numerator}/{sigma_23[D].denominator}",
                "sigma_23_pct_x100": (sigma_23[D].numerator * 10000) // sigma_23[D].denominator,
                "count_2_null": count_2[D],
                "sigma_2_null_pct_x100": (sigma_2[D].numerator * 10000) // sigma_2[D].denominator,
            }
            for D in smooth_Ds
        ],
        "g60_exact_gcd": str(g60),
        "g60_prime_factors": g60_factors,
        "smallest_20_dp_primes": small_dp_primes[:20],
        "exact_gcd_bits": exact_gcd_check,
    }
    outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/probes/probe1_erdos203_result.json")
    outp.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
