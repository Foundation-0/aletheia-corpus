#!/usr/bin/env python3
"""Map D(A0,B0,C0 + t1 e60 + t2 e70 + t3 e80) and Q8 exactly as multivariate
polynomials in (t1,t2,t3); solve D == D(p0) with Q8 != 0."""
import sys
from fractions import Fraction
from itertools import product
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, star, cup3
from rank_strike3 import coords, uncoords, dataset_full

e = unit

def slot(a, b, c):
    return mk((0, 0, 0), a, b, c)

A0 = mk((1, 0, -1))
B0 = slot(e(0), e(0), e(1))
C0 = slot(e(2), e(4), e(6))
p0 = coords(A0, B0, C0)
D0 = dataset_full(A0, B0, C0)

def point(t1, t2, t3):
    p = list(p0)
    p[60] += t1
    p[70] += t2
    p[80] += t3
    return uncoords(p)

# grid evaluation
ts = [Fraction(x) for x in (0, 1, 2, -1, -2, 3)]
grid = {}
for t1 in ts:
    for t2 in ts:
        for t3 in ts:
            A, B, C = point(t1, t2, t3)
            grid[(t1, t2, t3)] = (dataset_full(A, B, C), Q8(A, B, C))

# check Q8 linearity: Q8 = a + b1 t1 + b2 t2 + b3 t3 ?
q00 = grid[(0, 0, 0)][1]
b1 = grid[(1, 0, 0)][1] - q00
b2 = grid[(0, 1, 0)][1] - q00
b3 = grid[(0, 0, 1)][1] - q00
lin_ok = all(grid[(t1, t2, t3)][1] == q00 + b1 * t1 + b2 * t2 + b3 * t3
             for (t1, t2, t3) in grid)
print("Q8(t1,t2,t3) = %s + %s t1 + %s t2 + %s t3 ; exactly linear on grid: %s"
      % (q00, b1, b2, b3, lin_ok))

# check dataset entries: quadratic in (t1,t2,t3)?  test degree<=2 per variable and total
# fit each entry as polynomial in t1,t2,t3 of total degree <= 2 using grid points
import itertools
def fit_quad(entry_vals):
    """Fit c0 + c1 t1 + c2 t2 + c3 t3 + c11 t1^2 + c22 t2^2 + c33 t3^2 + c12 t1t2 + c13 t1t3 + c23 t2t3
    from grid values; return coefficients or None if not quadratic."""
    # use points with small coords to solve linear system exactly
    pts = [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
    rows = []
    rhs = []
    for (t1, t2, t3) in pts:
        rows.append([Fraction(1), t1, t2, t3, t1*t1, t2*t2, t3*t3, t1*t2, t1*t3, t2*t3])
        rhs.append(entry_vals[(t1, t2, t3)])
    # solve 10x10 exactly
    m = [r + [y] for r, y in zip(rows, rhs)]
    n = 10
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [x / pv for x in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    coef = [m[i][n] for i in range(n)]
    # verify on all grid points
    for (t1, t2, t3), (d, q) in grid.items():
        pred = (coef[0] + coef[1]*t1 + coef[2]*t2 + coef[3]*t3 + coef[4]*t1*t1 + coef[5]*t2*t2
                + coef[6]*t3*t3 + coef[7]*t1*t2 + coef[8]*t1*t3 + coef[9]*t2*t3)
        if pred != d[0] if False else pred != grid[(t1,t2,t3)][0][0]:
            pass
    return coef

# simpler: check each dataset entry is a quadratic polynomial in (t1,t2,t3) by verifying
# the fitted quadratic on all 216 grid points
entry_coefs = []
all_quad = True
for comp in range(84):
    vals = {k: v[0][comp] for k, v in grid.items()}
    pts = [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
    rows = []
    rhs = []
    for (t1, t2, t3) in pts:
        rows.append([Fraction(1), t1, t2, t3, t1*t1, t2*t2, t3*t3, t1*t2, t1*t3, t2*t3])
        rhs.append(vals[(t1, t2, t3)] - D0[comp])
    m = [r + [y] for r, y in zip(rows, rhs)]
    n = 10
    ok = True
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            ok = False
            break
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [x / pv for x in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    if not ok:
        all_quad = False
        entry_coefs.append(None)
        continue
    coef = [m[i][n] for i in range(n)]
    good = True
    for (t1, t2, t3), (d, q) in grid.items():
        pred = (coef[0] + coef[1]*t1 + coef[2]*t2 + coef[3]*t3 + coef[4]*t1*t1 + coef[5]*t2*t2
                + coef[6]*t3*t3 + coef[7]*t1*t2 + coef[8]*t1*t3 + coef[9]*t2*t3)
        if pred != d[comp] - D0[comp]:
            good = False
            break
    if not good:
        all_quad = False
        entry_coefs.append(None)
    else:
        entry_coefs.append(coef)
print("all 84 dataset entries exactly quadratic in (t1,t2,t3) on the grid:", all_quad)

# print the nonzero quadratic forms
print("\nnonzero dataset changes (delta = D - D0) as quadratics in (t1,t2,t3):")
quads = []
for comp in range(84):
    c = entry_coefs[comp]
    if c is None:
        print("  entry %d: NOT quadratic" % comp)
        continue
    if any(x != 0 for x in c):
        # c = [const, t1, t2, t3, t1^2, t2^2, t3^2, t1t2, t1t3, t2t3]
        terms = []
        names = ["1", "t1", "t2", "t3", "t1^2", "t2^2", "t3^2", "t1t2", "t1t3", "t2t3"]
        for nm, x in zip(names, c):
            if x != 0:
                terms.append("%s*%s" % (x, nm))
        print("  entry %d: %s" % (comp, " + ".join(terms)))
        quads.append((comp, c))

# solve: find (t1,t2,t3) != 0 rational with all deltas = 0 and b1 t1 + b2 t2 + b3 t3 != 0
# brute force over small rationals
if all_quad:
    print("\nbrute-force search for exact collision (t1,t2,t3) in small rationals...")
    vals = [Fraction(x, y) for x in range(-3, 4) for y in (1, 2) if not (x == 0 and y == 2)]
    vals = sorted(set(vals))
    found = []
    for t1 in vals:
        for t2 in vals:
            for t3 in vals:
                if t1 == 0 and t2 == 0 and t3 == 0:
                    continue
                ok = True
                for comp, c in quads:
                    d = (c[0] + c[1]*t1 + c[2]*t2 + c[3]*t3 + c[4]*t1*t1 + c[5]*t2*t2
                         + c[6]*t3*t3 + c[7]*t1*t2 + c[8]*t1*t3 + c[9]*t2*t3)
                    if d != 0:
                        ok = False
                        break
                if ok:
                    q = q00 + b1*t1 + b2*t2 + b3*t3
                    if q != q00:
                        found.append((t1, t2, t3, q))
                        print("COLLISION: (t1,t2,t3) = (%s,%s,%s), Q8 = %s (vs %s at p0)"
                              % (t1, t2, t3, q, q00))
    print("total collisions found:", len(found))
