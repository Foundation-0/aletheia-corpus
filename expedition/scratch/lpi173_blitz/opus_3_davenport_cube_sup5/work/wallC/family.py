#!/usr/bin/env python3
"""Parametric witness family for D5(m,n) >= D3(m,n) - 3, with an exact minimality test.

For (i,j) attaining delta(m,n):
  u = (-m,-n), v = (i-m, n), w = (m, j-n)       (optimal 3-circuit, coefficients A,B,C)
  A = m*j + n*i - i*j,  B = 2mn - m*j,  C = 2mn - n*i,   A+B+C = 4mn - ij = D3
  p = u+v+w = (i-m, j-n),  q = v+w = (i, j)
  S = u^(A-1) v^(B-2) w^(C-2) p^1 q^1,   length D3 - 3.

is_minimal(): exact integer test.  b ranges over 0<=b<=a; three 'free' coordinates (the ones with
the smallest box product whose complementary pair is linearly independent) are looped over, the
remaining two are solved by Cramer's rule with exact divisibility checks.
"""
import sys
from math import gcd
from itertools import combinations
from arith import delta


def is_zero_sum(V, a):
    return sum(ai * v[0] for ai, v in zip(a, V)) == 0 and sum(ai * v[1] for ai, v in zip(a, V)) == 0


def is_minimal(V, a):
    """True iff sum a_i V_i = 0 and there is no b with 0<=b<=a, b!=0, b!=a, sum b_i V_i = 0."""
    k = len(V)
    assert is_zero_sum(V, a)
    best = None
    for p, q in combinations(range(k), 2):
        D = V[p][0] * V[q][1] - V[p][1] * V[q][0]
        if D == 0:
            continue
        free = [t for t in range(k) if t not in (p, q)]
        cost = 1
        for t in free:
            cost *= a[t] + 1
        if best is None or cost < best[0]:
            best = (cost, p, q, free, D)
    _, p, q, free, D = best

    def rec(idx, b, wx, wy):
        if idx == len(free):
            # solve bp*Vp + bq*Vq = -(wx,wy)
            tx, ty = -wx, -wy
            npn = tx * V[q][1] - ty * V[q][0]
            nqn = V[p][0] * ty - V[p][1] * tx
            if npn % D or nqn % D:
                return False
            bp, bq = npn // D, nqn // D
            if not (0 <= bp <= a[p] and 0 <= bq <= a[q]):
                return False
            bb = dict(b); bb[p] = bp; bb[q] = bq
            full = [bb[t] for t in range(k)]
            if all(x == 0 for x in full) or full == list(a):
                return False
            return True  # proper nonempty zero-sum subsequence
        t = free[idx]
        for bt in range(a[t] + 1):
            b[t] = bt
            if rec(idx + 1, b, wx + bt * V[t][0], wy + bt * V[t][1]):
                return True
        return False

    return not rec(0, {}, 0, 0)


def family(m, n, i, j):
    u, v, w = (-m, -n), (i - m, n), (m, j - n)
    A, B, C = m * j + n * i - i * j, 2 * m * n - m * j, 2 * m * n - n * i
    p, q = (i - m, j - n), (i, j)
    return [u, v, w, p, q], [A - 1, B - 2, C - 2, 1, 1], (A, B, C)


def check(m, n, i, j):
    V, a, (A, B, C) = family(m, n, i, j)
    inbox = all(abs(x) <= m and abs(y) <= n and (x, y) != (0, 0) for x, y in V)
    distinct = len(set(V)) == 5
    if not (inbox and distinct and min(a) >= 1):
        return V, a, "not-admissible"
    circ_ok = (A * V[0][0] + B * V[1][0] + C * V[2][0] == 0 and A * V[0][1] + B * V[1][1] + C * V[2][1] == 0
               and gcd(gcd(A, B), C) == 1)
    if not circ_ok:
        return V, a, "circuit-not-primitive"
    return V, a, ("minimal" if is_minimal(V, a) else "NOT-minimal")


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    bad = 0
    for m in range(2, N + 1):
        for n in range(m, N + 1):
            d, _, _ = delta(m, n)
            # all (i,j) attaining delta
            opts = [(i, j) for i in range(1, 2 * m) for j in range(1, 2 * n)
                    if i * j == d and gcd(i, m) == 1 and gcd(j, n) == 1 and gcd(2 * m - i, 2 * n - j) == 1]
            res = [(ij, check(m, n, *ij)) for ij in opts]
            okk = [r for r in res if r[1][2] == "minimal"]
            line = f"m={m} n={n} delta={d} D3={4*m*n-d} family_len={4*m*n-d-3} " + \
                   " ".join(f"(i,j)={ij}:{r[2]}" for ij, r in res)
            if not okk:
                bad += 1
                line += "  <-- NO minimal family member"
            print(line)
    print("pairs without a verified family witness:", bad)
