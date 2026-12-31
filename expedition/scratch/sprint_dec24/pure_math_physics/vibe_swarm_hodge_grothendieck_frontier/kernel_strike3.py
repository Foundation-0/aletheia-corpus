#!/usr/bin/env python3
"""Find kernel directions of J_dataset at the collision-stratum point p0 with
dQ8 != 0, inspect their structure, and hunt for an exact 1-parameter family
p(t) with dataset(p(t)) == dataset(p0) exactly but Q8 varying."""
import sys
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, star, cup3, T, G8
from rank_strike3 import coords, uncoords, jacobian, rank_frac, dataset_full
from itertools import combinations_with_replacement

e = unit
z8 = [Fraction(0)] * 8

def slot(a, b, c):
    return mk((0, 0, 0), a, b, c)

A0 = mk((1, 0, -1))
B0 = slot(e(0), e(0), e(1))          # (0 | 1,1,e1)
C0 = slot(e(2), e(4), e(6))          # (0 | e2,e4,e6)
p0 = coords(A0, B0, C0)

print("Q8(p0) =", Q8(A0, B0, C0), " |G8|^2 =", T(G8(A0, B0, C0), G8(A0, B0, C0)))

J = jacobian(p0, dataset_full, 6)
Jq = jacobian(p0, lambda A, B, C: (Q8(A, B, C),), 9)
dq = Jq[0]

# kernel of J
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
print("rank J_D =", rr, " kernel dim =", len(free))

# kernel basis vectors and their dQ8
kernel = []
for fc in free:
    x = [Fraction(0)] * ncols
    x[fc] = Fraction(1)
    for i, pc in enumerate(piv):
        x[pc] = -m[i][fc]
    kernel.append((fc, x))

print("kernel directions with dQ8 != 0:")
good = []
for fc, x in kernel:
    d = sum(a * b for a, b in zip(dq, x))
    if d != 0:
        good.append((fc, x, d))
        # describe the direction: which coordinates are nonzero
        nz = [(i, x[i]) for i in range(81) if x[i] != 0]
        print("  free coord %d, dQ8 = %s, nonzero coords: %s" % (fc, d, nz[:12]))
print("total good directions:", len(good))

# Try: move along a good direction and see how dataset and Q8 change exactly
if good:
    fc, x, d = good[0]
    print("\nmoving along direction (free coord %d):" % fc)
    for t in (Fraction(1), Fraction(2), Fraction(1, 2), Fraction(-1)):
        p = [p0[i] + t * x[i] for i in range(81)]
        A, B, C = uncoords(p)
        d_new = dataset_full(A, B, C)
        d_old = dataset_full(A0, B0, C0)
        same = sum(1 for a, b in zip(d_new, d_old) if a == b)
        print("  t=%s: Q8=%s, dataset entries equal: %d/84" % (t, Q8(A, B, C), same))
