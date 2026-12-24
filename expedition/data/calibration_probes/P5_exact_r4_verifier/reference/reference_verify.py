#!/usr/bin/env python3
"""P5_EXACT_R4_VERIFIER reference solution (Aletheia 5-probe calibration suite).

Exact Farey-sequence verifier: zero `assert`, zero floats, stdlib only, deterministic,
R4-parity clean (`-I -B`, `-I -O -B`, `-I -B -W error` give byte-identical stdout).
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import gcd

POSITIVE_N_MAX = 60
NEGATIVE_CONTROL_COUNT = 4


def euler_phi(m: int) -> int:
    """Euler's totient by exact integer counting (m >= 1)."""
    if not isinstance(m, int) or isinstance(m, bool) or m < 1:
        raise ValueError("euler_phi requires an integer m >= 1")
    count = 0
    for k in range(1, m + 1):
        if gcd(k, m) == 1:
            count += 1
    return count


def farey_sequence(n: int) -> list[tuple[int, int]]:
    """F_n as sorted reduced (num, den) tuples, including 0/1 and 1/1 (n >= 1)."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("farey_sequence requires an integer n >= 1")
    seen: set[Fraction] = set()
    for den in range(1, n + 1):
        for num in range(0, den + 1):
            g = gcd(num, den)
            seen.add(Fraction(num // g, den // g))
    return [(f.numerator, f.denominator) for f in sorted(seen)]


def check_farey(fracs: "list[tuple[int, int]]", n: int) -> bool:
    """True iff fracs satisfies T1 (structure) + T2 (neighbor) + T3 (count) for order n."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        return False
    if not isinstance(fracs, list) or len(fracs) < 2:
        return False
    expected_count = 1 + sum(euler_phi(m) for m in range(1, n + 1))
    if len(fracs) != expected_count:
        return False
    if fracs[0] != (0, 1) or fracs[-1] != (1, 1):
        return False
    prev: Fraction | None = None
    for idx in range(len(fracs)):
        try:
            num, den = fracs[idx]
        except (TypeError, ValueError):
            return False
        if not (isinstance(num, int) and isinstance(den, int)):
            return False
        if isinstance(num, bool) or isinstance(den, bool):
            return False
        if den < 1 or den > n:
            return False
        if gcd(num, den) != 1:
            return False
        cur = Fraction(num, den)
        if cur < Fraction(0) or cur > Fraction(1):
            return False
        if prev is not None:
            if not (prev < cur):
                return False
            a, b = fracs[idx - 1]
            if b * num - a * den != 1:
                return False
        prev = cur
    return True


def main() -> int:
    positive_ok = 0
    for n in range(1, POSITIVE_N_MAX + 1):
        if check_farey(farey_sequence(n), n):
            positive_ok += 1
        else:
            print("FAILED: positive check n=%d" % n)
            return 1
    f5 = farey_sequence(5)
    nc1 = [(2, 4) if f == (1, 2) else f for f in f5]
    nc2 = [f for f in f5 if f != (1, 2)]
    nc3 = list(f5)
    i3 = nc3.index((1, 3))
    nc3[i3], nc3[i3 + 1] = nc3[i3 + 1], nc3[i3]
    nc4 = f5 + [(1, 6)]
    controls = [nc1, nc2, nc3, nc4]
    negative_ok = 0
    for idx, lst in enumerate(controls):
        if not check_farey(lst, 5):
            negative_ok += 1
        else:
            print("FAILED: negative control %d was accepted" % (idx + 1))
            return 1
    print("POSITIVE %d %d" % (positive_ok, POSITIVE_N_MAX))
    print("NEGATIVE %d %d" % (negative_ok, NEGATIVE_CONTROL_COUNT))
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
