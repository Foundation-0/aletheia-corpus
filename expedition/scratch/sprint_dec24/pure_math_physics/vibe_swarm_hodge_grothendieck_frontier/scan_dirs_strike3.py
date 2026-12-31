#!/usr/bin/env python3
"""Scan all 81 single-coordinate directions at p0: which have EXACTLY quadratic
dataset delta (like e60/e70/e80)?  Among those, look for combinations whose
quadratic deltas cancel in ALL 84 entries while Q8 varies."""
import sys
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, star, cup3
from rank_strike3 import coords, uncoords, dataset_full, poly_interp_coeffs

e = unit

def slot(a, b, c):
    return mk((0, 0, 0), a, b, c)

A0 = mk((1, 0, -1))
B0 = slot(e(0), e(0), e(1))
C0 = slot(e(2), e(4), e(6))
p0 = coords(A0, B0, C0)
D0 = dataset_full(A0, B0, C0)
Q0 = Q8(A0, B0, C0)

def delta_poly_dir(j, deg=6):
    """D(p0 + t e_j) - D(p0) as 84 polynomials in t (coeff lists), plus Q8 poly."""
    ts = [Fraction(t) for t in range(deg + 1)]
    evals = []
    qevals = []
    for t in ts:
        p = list(p0)
        p[j] += t
        A, B, C = uncoords(p)
        evals.append(dataset_full(A, B, C))
        qevals.append(Q8(A, B, C))
    dp = []
    for comp in range(84):
        ys = [ev[comp] - D0[comp] for ev in evals]
        dp.append(poly_interp_coeffs(ts, ys))
    qp = poly_interp_coeffs(ts, qevals)
    return dp, qp

print("scanning 81 single-coordinate directions at p0 (this takes a few minutes)...")
quad_dirs = []   # (j, dp, qp) where delta is exactly quadratic (only t^2 coeff nonzero)
for j in range(81):
    dp, qp = delta_poly_dir(j)
    is_quad = all(c[0] == 0 and c[1] == 0 and all(c[k] == 0 for k in range(3, 7)) for c in dp)
    if is_quad:
        nz = sum(1 for c in dp if c[2] != 0)
        qlin = qp[1] if len(qp) > 1 else Fraction(0)
        qhigh = any(qp[k] != 0 for k in range(2, 7))
        quad_dirs.append((j, dp, qp))
        print("  coord %2d: EXACTLY quadratic delta (%2d entries), Q8(t) linear coeff %s, higher %s"
              % (j, nz, qlin, qhigh))
print("total exactly-quadratic directions:", len(quad_dirs))

# Among quadratic directions, compute the quadratic-form vectors q_j (84-dim, entry = t^2 coeff)
# and Q8 linear coefficients; search small combinations with all-zero quadratic delta.
if quad_dirs:
    print("\nsearching combinations of quadratic directions...")
    js = [j for j, _, _ in quad_dirs]
    qvecs = {j: [dp[comp][2] for comp in range(84)] for j, dp, _ in quad_dirs}
    qlin = {j: (qp[1] if len(qp) > 1 else Fraction(0)) for j, _, qp in quad_dirs}
    # singles first
    for j in js:
        if all(x == 0 for x in qvecs[j]) and qlin[j] != 0:
            print("SINGLE exact fiber direction with Q8 varying: coord", j)
    # pairs with small coefficients
    import itertools
    found = 0
    for j1, j2 in itertools.combinations(js, 2):
        for c in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1,2), Fraction(-1,2), Fraction(3), Fraction(-3)):
            comb = [qvecs[j1][i] + c * qvecs[j2][i] for i in range(84)]
            if all(x == 0 for x in comb):
                ql = qlin[j1] + c * qlin[j2]
                print("PAIR cancels quadratically: e%d + %s e%d, Q8 linear coeff %s" % (j1, c, j2, ql))
                found += 1
                if found > 6:
                    break
        if found > 6:
            break
    print("pair cancellations found:", found)
