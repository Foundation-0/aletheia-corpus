"""Compares the C++ inertia counts (stdin) with exact root counts of the characteristic polynomial of R."""
import sys
from fractions import Fraction as Q
bad = tot = sing = zdiag = 0
for line in sys.stdin:
    v = list(map(int, line.split()))
    c = v[0]
    m, a = v[1:2 * c + 1:2], v[2:2 * c + 2:2]
    p, r, neg, zero = v[2 * c + 1:]
    A = [[a[i] >> j & 1 for j in range(c)] for i in range(c)]
    d = [sum(m[j] for j in range(c) if A[i][j]) for i in range(c)]
    R = [[d[i] if i == j else -m[j] * A[i][j] for j in range(c)] for i in range(c)]
    f, M = [1], [[0] * c for _ in range(c)]
    for k in range(1, c + 1):
        for i in range(c):
            M[i][i] += f[-1]
        M = [[sum(R[i][t] * M[t][j] for t in range(c)) for j in range(c)] for i in range(c)]
        f.append(-sum(M[i][i] for i in range(c)) // k)
    x = Q(p, r)
    f = [Q(z) for z in f]
    for i in range(1, c + 1):
        for j in range(1, c + 2 - i):
            f[j] += x * f[j - 1]
    z = 0
    while f[-1 - z] == 0:
        z += 1
    s = [y > 0 for y in f if y]
    n = sum(s[i] != s[i + 1] for i in range(len(s) - 1))
    tot += 1
    bad += (n, z) != (neg, zero)
    sing += z > 0
    zdiag += any(p == r * y for y in d)
print("inertia samples", tot, "singular", sing, "with a zero diagonal", zdiag, "mismatches", bad)
sys.exit(bad != 0)
