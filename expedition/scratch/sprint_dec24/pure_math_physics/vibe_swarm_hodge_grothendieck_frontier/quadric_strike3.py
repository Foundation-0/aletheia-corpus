#!/usr/bin/env python3
"""Test: is D(p0 + t v) - D(p0) exactly QUADRATIC in t for v in ker J_D (53-dim)?
And is Q8(p0 + t v) exactly LINEAR in t?  If yes, the fiber through p0 within
p0 + ker J is exactly a quadric intersection -> hunt rational points on it."""
import sys, random
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, star, cup3
from rank_strike3 import coords, uncoords, jacobian, dataset_full, poly_interp_coeffs

e = unit

def slot(a, b, c):
    return mk((0, 0, 0), a, b, c)

A0 = mk((1, 0, -1))
B0 = slot(e(0), e(0), e(1))
C0 = slot(e(2), e(4), e(6))
p0 = coords(A0, B0, C0)
D0 = dataset_full(A0, B0, C0)

J = jacobian(p0, dataset_full, 6)
# kernel basis
m = [list(row) for row in J]
ncols = 81
piv = []
rr = 0
for c in range(ncols):
    pp = next((i for i in range(rr, len(m)) if m[i][c] != 0), None)
    if pp is None:
        continue
    m[rr], m[pp] = m[pp], m[rr]
    pv = m[rr][c]
    m[rr] = [x / pv for x in m[rr]]
    for i in range(len(m)):
        if i != rr and m[i][c] != 0:
            f = m[i][c]
            m[i] = [x - f * y for x, y in zip(m[i], m[rr])]
    piv.append(c)
    rr += 1
free = [c for c in range(ncols) if c not in piv]
kbasis = []
for fc in free:
    x = [Fraction(0)] * ncols
    x[fc] = Fraction(1)
    for i, pc in enumerate(piv):
        x[pc] = -m[i][fc]
    kbasis.append(x)
print("kernel dim:", len(kbasis))

rng = random.Random(42)
print("\ntesting exact quadraticity of D and linearity of Q8 along random kernel vectors:")
allquad = True
alllin = True
for trial in range(6):
    v = [sum(rng.randint(-2, 2) * b[i] for b in kbasis) for i in range(81)]
    if all(x == 0 for x in v):
        continue
    # D(p0 + t v) for t = 0..6, interpolate degree <= 6
    ts = [Fraction(t) for t in range(7)]
    evals = []
    for t in ts:
        p = [p0[i] + t * v[i] for i in range(81)]
        A, B, C = uncoords(p)
        evals.append(dataset_full(A, B, C))
    quad_ok = True
    for comp in range(84):
        ys = [ev[comp] - D0[comp] for ev in evals]
        std = poly_interp_coeffs(ts, ys)
        # check coefficients of t^0, t^1, t^3..t^6 vanish
        if std[0] != 0 or std[1] != 0 or any(std[k] != 0 for k in range(3, 7)):
            quad_ok = False
            break
    # Q8 linear?
    qevals = []
    for t in ts:
        p = [p0[i] + t * v[i] for i in range(81)]
        A, B, C = uncoords(p)
        qevals.append(Q8(A, B, C))
    qstd = poly_interp_coeffs(ts, qevals)
    lin_ok = qstd[0] == Q8(A0, B0, C0) and all(qstd[k] == 0 for k in range(2, 7))
    print("  trial %d: D exactly quadratic: %s ; Q8 exactly linear: %s (Q8 coeffs %s)"
          % (trial, quad_ok, lin_ok, qstd[:4]))
    allquad = allquad and quad_ok
    alllin = alllin and lin_ok
print("\nALL kernel directions exactly quadratic for D:", allquad)
print("ALL kernel directions exactly linear for Q8:", alllin)
