#!/usr/bin/env python3
"""Probe 1: Signed Tropical Flow T_{A,B}(x)_i = max_j(A_ij+x_j) - max_k(B_ik+x_k).
Verifies d=2->d=3 cliff: universal finite-time period<=2 on R^2 vs Pell/Euclidean escape on d=3."""
import random

def gt(x, y):  # Exact Z[sqrt(2)] order: (a,b) = a + b*sqrt(2)
    da, db = x[0] - y[0], x[1] - y[1]
    if da == 0 and db == 0: return False
    if da >= 0 and db >= 0: return True
    if da <= 0 and db <= 0: return False
    return (da * da > 2 * db * db) if da > 0 else (2 * db * db > da * da)

def mx(xs):
    m = xs[0]
    for v in xs[1:]:
        if gt(v, m): m = v
    return m

def step_q2(A, B, x):
    d = len(A)
    return tuple(
        (ma[0] - mb[0], ma[1] - mb[1])
        for i in range(d)
        for ma in (mx([(A[i][j] + x[j][0], x[j][1]) for j in range(d)]),)
        for mb in (mx([(B[i][k] + x[k][0], x[k][1]) for k in range(d)]),)
    )

rng = random.Random(2027)
p2_z, p2_irr = {}, {}
for _ in range(10000):
    p1, q1, p2, q2, C = [rng.randint(-20, 20) for _ in range(5)]
    u, seen, t = rng.randint(-30, 30), {}, 0
    while u not in seen:
        seen[u] = t; u = (max(u, p1) - max(u, q1)) - (max(u, p2) - max(u, q2)) + C; t += 1
    p = t - seen[u]; p2_z[p] = p2_z.get(p, 0) + 1
for _ in range(2000):
    A = [[rng.randint(-8, 8) for _ in range(2)] for _ in range(2)]
    B = [[rng.randint(-8, 8) for _ in range(2)] for _ in range(2)]
    x, seen, t = ((rng.randint(-5, 5), rng.randint(1, 4)), (0, 0)), {}, 0
    while x not in seen and t < 400:
        seen[x] = t; x = step_q2(A, B, x); t += 1
    p = (t - seen[x]) if x in seen else -1; p2_irr[p] = p2_irr.get(p, 0) + 1
assert max(p2_z) <= 2 and max(p2_irr) <= 2 and -1 not in p2_irr
print(f"[d=2 Z^2 10000] periods={sorted(p2_z.items())} | [Z[sqrt2]^2 2000] periods={sorted(p2_irr.items())}")

# d=3 Pell/Euclidean escape (Trial387): exact 6-step scaling by (sqrt(2)-1)^2 = 3 - 2*sqrt(2)
A387, B387 = [[1, 1, 1], [2, 1, 3], [1, 1, 1]], [[0, 3, 0], [2, 3, 3], [3, 1, 0]]
x1 = step_q2(A387, B387, ((0, 0), (0, 1), (1, 0)))
assert x1 == ((-2, 0), (1, -1), (-2, 1))
cur = x1
for _ in range(6):
    for _ in range(6): cur = step_q2(A387, B387, cur)
    exp = ((-2, 0), (3*x1[1][0]-4*x1[1][1], -2*x1[1][0]+3*x1[1][1]),
                    (3*x1[2][0]-4*x1[2][1], -2*x1[2][0]+3*x1[2][1]))
    assert cur == exp; x1 = cur
print(f"[d=3 Pell/Euclidean escape] T^37(0,sqrt2,1)={cur} (6/6 exact Pell scalings)")

# d=3 Bounded non-converging escape (Trial339) + unbounded rational denominator periods
A339, B339 = [[1, 3, 0], [3, 2, 3], [2, 2, 0]], [[2, 2, 0], [3, 2, 1], [1, 2, 3]]
x, seen = ((0, 0), (0, 1), (1, 0)), set()
for _ in range(500): seen.add(x); x = step_q2(A339, B339, x)
assert len(seen) == 500
pers = []
for D in [1, 3, 5, 7, 11, 13, 17, 29, 53, 97]:
    AD, BD = [[D*v for v in r] for r in A339], [[D*v for v in r] for r in B339]
    xv, mp, t = (0, int(round(D * 1.4142135623730951)), D), {}, 0
    while xv not in mp:
        mp[xv] = t
        xv = tuple(max(AD[i][j]+xv[j] for j in range(3)) - max(BD[i][k]+xv[k] for k in range(3)) for i in range(3))
        t += 1
    pers.append((D, t - mp[xv]))
print(f"[d=3 Bounded escape] 500/500 distinct Z[sqrt2]^3 states; (D,period)={pers}")
