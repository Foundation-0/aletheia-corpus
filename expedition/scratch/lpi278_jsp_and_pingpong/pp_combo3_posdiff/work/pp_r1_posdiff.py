#!/usr/bin/env python3
"""Deterministic exact verification for PINGPONG_R1_PEER1.md.

Integer and Fraction arithmetic only, no floats, no bare asserts.
Every check goes through check(); failures are collected, printed,
and cause exit code 1. Exit code 0 means every reported claim holds.
"""
import sys
from fractions import Fraction
from itertools import combinations, product

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("FAIL: " + msg)


def pospart(x, y):
    return tuple(a - b if a > b else 0 for a, b in zip(x, y))


def D_plus(S):
    pts = list(S)
    out = set()
    for x in pts:
        for y in pts:
            out.add(pospart(x, y))
    return out


def triangle(r):
    """T_r = {u in Z^2_{>=0} : u_1 + u_2 <= r}."""
    return {(a, b) for a in range(r + 1) for b in range(r + 1) if a + b <= r}


def concat(A, B):
    """Concatenation product of tuple sets."""
    return {a + b for a in A for b in B}


def section_hexagon():
    """Result 4: the 7-point hexagon has |D_+| = 6 < 7, D_+ = T_2."""
    S7 = {(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2)}
    D7 = D_plus(S7)
    check(len(S7) == 7, "hexagon: |S| != 7")
    check(D7 == triangle(2), "hexagon: D_+ != T_2")
    check(len(D7) == 6, "hexagon: |D_+| != 6")
    check(len(D7) < len(S7), "hexagon: |D_+| not below |S|")
    # Result 1: translation, reflection, coordinate-swap invariance.
    check(D_plus({(x + 3, y + 5) for (x, y) in S7}) == D7,
          "translation invariance fails on hexagon")
    check(D_plus({(-x, -y) for (x, y) in S7}) == D7,
          "reflection invariance fails on hexagon")
    check(D_plus({(y, x) for (x, y) in S7}) == D7,
          "coordinate-swap invariance fails on hexagon")
    return S7, D7


def H(m):
    """H_m = {x in [0,2m]^2 : m <= x_1 + x_2 <= 3m}."""
    return {(x1, x2) for x1 in range(2 * m + 1) for x2 in range(2 * m + 1)
            if m <= x1 + x2 <= 3 * m}


def section_scaled_hexagon(S7):
    """Result 5: |H_m| = 3m^2+3m+1, D_+(H_m) = T_{2m}, exact ratios."""
    check(H(1) == S7, "H_1 != hexagon S_7")
    ratios = []
    for m in range(1, 9):
        S = H(m)
        n = len(S)
        D = D_plus(S)
        check(n == 3 * m * m + 3 * m + 1, f"H_{m}: |S| formula wrong")
        check(D == triangle(2 * m), f"H_{m}: D_+ != T_{2 * m}")
        check(len(D) == (2 * m + 1) * (m + 1), f"H_{m}: |D_+| formula wrong")
        ratio = Fraction(len(D), n)
        check(ratio == Fraction(2 * m * m + 3 * m + 1, 3 * m * m + 3 * m + 1),
              f"H_{m}: ratio formula wrong")
        check(ratio == Fraction(2, 3) + Fraction(3 * m + 1, 3 * (3 * m * m + 3 * m + 1)),
              f"H_{m}: ratio decomposition over 2/3 wrong")
        check(ratio > Fraction(2, 3), f"H_{m}: ratio not above 2/3")
        ratios.append(ratio)
    check(all(ratios[i] > ratios[i + 1] for i in range(len(ratios) - 1)),
          "H_m ratios not strictly decreasing for m = 1..8")


def section_product_family():
    """Results 6 and 7: product rule; S_k = H_1^k has |S| = 7^k, |D_+| = 6^k."""
    A = {(0, 0), (1, 0), (0, 1), (2, 1)}
    B = {(0,), (1,), (3,)}
    check(D_plus(concat(A, B)) == concat(D_plus(A), D_plus(B)),
          "product rule fails on fixed test sets")
    H1 = H(1)
    T2 = triangle(2)
    S = {()}
    Tk = {()}
    for k in range(1, 4):
        S = concat(S, H1)
        Tk = concat(Tk, T2)
        n = len(S)
        D = D_plus(S)
        check(n == 7 ** k, f"product family k={k}: |S| != 7^k")
        check(D == Tk, f"product family k={k}: D_+ != T_2^k")
        check(len(D) == 6 ** k, f"product family k={k}: |D_+| != 6^k")
        check(Fraction(len(D), n) == Fraction(6 ** k, 7 ** k),
              f"product family k={k}: ratio != (6/7)^k")
        check(len(D) < n, f"product family k={k}: |D_+| not below |S|")


def D1(pts):
    out = set()
    for a in pts:
        for b in pts:
            d = a - b
            out.add(d if d > 0 else 0)
    return out


def D2(pts):
    out = set()
    for a1, b1 in pts:
        for a2, b2 in pts:
            u = a1 - a2
            v = b1 - b2
            out.add((u if u > 0 else 0, v if v > 0 else 0))
    return out


def D3(pts):
    out = set()
    for a1, b1, c1 in pts:
        for a2, b2, c2 in pts:
            u = a1 - a2
            v = b1 - b2
            w = c1 - c2
            out.add((u if u > 0 else 0, v if v > 0 else 0, w if w > 0 else 0))
    return out


def sweep(Dfun, pts, nmax, expected_min, label):
    """Exhaustive min of |D_+| over n-subsets; returns list of (n, best, count)."""
    results = []
    for n in range(2, nmax + 1):
        best = None
        nbest = 0
        for combo in combinations(pts, n):
            m = len(Dfun(combo))
            if best is None or m < best:
                best = m
                nbest = 1
            elif m == best:
                nbest += 1
        check(best == expected_min[n],
              f"{label} n={n}: min |D_+| = {best}, expected {expected_min[n]}")
        results.append((n, best, nbest))
    return results


def section_small_n():
    """Result 2 (d = 1 exact), result 3 (chain bound), exhaustive small-n table."""
    # d = 1: lower-bound lemma (max minus each element gives n distinct values
    # inside D_+) and exact min over the box [0,6].
    pts1 = list(range(7))
    for n in range(2, 8):
        best = None
        for combo in combinations(pts1, n):
            D = D1(combo)
            mx = max(combo)
            lemma_vals = {mx - a for a in combo}
            check(len(lemma_vals) == n, f"d=1 lemma: distinctness fails at n={n}")
            check(lemma_vals <= D, f"d=1 lemma: values missing from D_+ at n={n}")
            m = len(D)
            if best is None or m < best:
                best = m
        check(best == n, f"d=1 box [0,6] n={n}: min |D_+| = {best} != n")
    # chain {0,...,n-1} achieves n in d = 1
    for n in range(2, 8):
        check(len(D1(list(range(n)))) == n, f"d=1 chain n={n}: |D_+| != n")
    # Result 3: diagonal chain gives |D_+| = n in d = 2, 3 (so h_d(n) <= n).
    for d in (2, 3):
        for n in range(2, 9):
            chain = [tuple([i] * d) for i in range(n)]
            check(len(D_plus(chain)) == n, f"diagonal chain d={d} n={n}: |D_+| != n")
    # Exhaustive sweeps.
    exp_up_to_6_then_6 = {2: 2, 3: 3, 4: 4, 5: 5, 6: 6, 7: 6}
    res22 = sweep(D2, list(product(range(3), repeat=2)), 7,
                  exp_up_to_6_then_6, "d=2 box [0,2]^2")
    res32 = sweep(D2, list(product(range(4), repeat=2)), 7,
                  exp_up_to_6_then_6, "d=2 box [0,3]^2")
    exp_cube = {n: n for n in range(2, 9)}
    sweep(D3, list(product(range(2), repeat=3)), 8, exp_cube, "d=3 box [0,1]^3")
    exp_d3 = {2: 2, 3: 3, 4: 4}
    sweep(D3, list(product(range(3), repeat=3)), 4, exp_d3, "d=3 box [0,2]^3")
    for label, res in (("d=2 box [0,2]^2", res22), ("d=2 box [0,3]^2", res32)):
        for (n, best, nbest) in res:
            if n == 7:
                print(f"  {label}: n=7 min |D_+| = {best}, "
                      f"minimizer count = {nbest}")
    # The hexagon (translated into the box) attains the n = 7 minimum.
    S7box = {(x, y + 1) for (x, y) in
             {(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2)}}
    check(len(D2(list(S7box))) == 6, "hexagon translate in [0,2]^2 does not give 6")


def main():
    S7, _ = section_hexagon()
    section_scaled_hexagon(S7)
    section_product_family()
    section_small_n()
    if FAILURES:
        print(f"{len(FAILURES)} CHECK(S) FAILED")
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
