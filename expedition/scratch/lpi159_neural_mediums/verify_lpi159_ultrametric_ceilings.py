#!/usr/bin/env python3
"""Exact decision tables and ridge witnesses for LPI-159. No learned weights."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, prod


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def bayes(p, cap, lo, hi):
    """Optimal micro accuracy from the two depths, counting an inclusive box."""
    m = p**cap
    count = [(hi-i)//m - (lo-1-i)//m for i in range(m)]
    depth = [sum(i % p**k == 0 for k in range(1, cap+1)) for i in range(m)]
    cells = defaultdict(Counter)
    for a, na in enumerate(count):
        for b, nb in enumerate(count):
            cells[depth[a], depth[b]][depth[(a+b) % m]] += na*nb
    return Q(sum(max(row.values()) for row in cells.values()), (hi-lo+1)**2)


def carry():
    for p in (2, 3, 5, 7):
        tie = Q(p-1, p)**2 / (1-Q(1, p*p))
        # Given equal depths, excess 0 has mass (p-2)/(p-1), excess j>=1 has p^-j.
        mode = max(Q(p-2, p-1), Q(1, p))
        best = 1-tie+tie*mode
        check(tie == Q(p-1, p+1), "tie")
        check(best == (Q(5, 6) if p == 2 else Q(p, p+1)), "uncapped")
        print(f"p={p} tie={tie} mode_mass={mode} uncapped={best}")
        for c in (1, 2, 3):
            # For p=2 the last pre-cap tie forces the capped label.
            clipped = best + (1-best)*Q(1, p**(2*(c-int(p == 2))))
            check(bayes(p, c, 0, p**c-1) == clipped, "clipped decision table")
    exact = bayes(3, 3, 0, 26)
    check(exact == Q(547, 729) and exact != Q(5, 8), "ternary")
    print("p=3 cap=3 uniform:", exact, "OOD box:", bayes(3, 3, 10000, 1000000))


def divisors():
    for m, primes in ((30, (2, 3, 5)), (105, (3, 5, 7))):
        cells = defaultdict(Counter)
        # A complete joint period for parity and divisibility.
        for a in range(2*m):
            for b in range(2*m):
                d = prod(p for p in primes if a % p == b % p == 0)
                check(d == gcd(a, b, m), "squarefree gcd")
                cells[a & 1, b & 1][d > 1] += 1
        acc = Q(sum(max(row.values()) for row in cells.values()), (2*m)**2)
        check(acc == (Q(89, 100) if m == 30 else Q(1024, 1225)), "parity")
        if m == 105:
            check(len({tuple(sorted(row.items())) for row in cells.values()}) == 1, "CRT")
        print(f"gcd{m} parity Bayes={acc}")


def ridge():
    for lam in (Q(1, 10), Q(1, 1000)):
        for r in (1, 4, 16):
            # Unit scalar row, target 1. Prediction drift is first order.
            change = r/(r+lam)-1/(1+lam)
            check(change**2 == lam**2*(r-1)**2/((r+lam)*(1+lam))**2, "scalar")
            # X rows (1,0),(1,1), v=(2,1), weights (1/4,3/4). Repeat first only.
            det = (r+1+lam)*(1+lam)-1
            u = ((1+lam)*(2*r+1)-1)/det
            v = (r+1+lam-(2*r+1))/det
            prediction = u+Q(3, 4)*v
            # Independently solve (G + lambda D^-1) z = values.
            det_g = (1+lam/r)*(2+lam)-1
            z1, z2 = (3+2*lam)/det_g, (lam/r-1)/det_g
            loss = (prediction-Q(5, 4))**2
            check(loss == lam**2*((z1/r+3*z2)/4)**2, "dual squared error")
            if r == 1:
                base = loss
            if r == 16:
                check(loss > base, "nonorthogonal ratio witness")
                print(f"lambda={lam} two-row loss16/loss1={loss/base}")
    print("PASS")


if __name__ == "__main__":
    carry()
    divisors()
    ridge()
