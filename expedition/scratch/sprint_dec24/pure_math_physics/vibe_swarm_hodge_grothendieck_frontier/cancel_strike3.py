#!/usr/bin/env python3
"""Analyze dataset changes along the good kernel directions and search for exact
all-orders cancelling combinations v with D(p0 + t v) == D(p0) for all t but Q8 varying."""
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

def delta_poly(v, deg=6):
    """D(p0 + t v) - D(p0) as polynomials in t (list of 84 coefficient lists)."""
    ts = [Fraction(t) for t in range(deg + 1)]
    evals = []
    for t in ts:
        p = [p0[i] + t * v[i] for i in range(81)]
        A, B, C = uncoords(p)
        evals.append(dataset_full(A, B, C))
    out = []
    for comp in range(84):
        ys = [ev[comp] - D0[comp] for ev in evals]
        out.append(poly_interp_coeffs(ts, ys))
    return out

def q8_poly(v, deg=9):
    ts = [Fraction(t) for t in range(deg + 1)]
    ys = []
    for t in ts:
        p = [p0[i] + t * v[i] for i in range(81)]
        A, B, C = uncoords(p)
        ys.append(Q8(A, B, C))
    return poly_interp_coeffs(ts, ys)

def unit_vec(j):
    v = [Fraction(0)] * 81
    v[j] = Fraction(1)
    return v

# 1. dataset change along e60, e70, e80 as polynomials
for j in (60, 70, 80):
    v = unit_vec(j)
    dp = delta_poly(v)
    nz = [(i, c) for i, c in enumerate(dp) if any(x != 0 for x in c)]
    qp = q8_poly(v)
    print("direction e%d: Q8(t) = %s ; changing dataset entries: %d" % (j, qp, len(nz)))
    for i, c in nz[:6]:
        print("    entry %d: %s" % (i, c))

# 2. search combinations v = e60 + a*e70 + b*e80 and v = e60 + c*e_j
print("\nsearching exact cancelling combinations...")
def is_exact_zero(dp):
    return all(all(x == 0 for x in c) for c in dp)

found = []
# pairs among {60,70,80} plus single-coordinate partners
cands = []
for a in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1, 2), Fraction(-1, 2)):
    for b in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1, 2), Fraction(-1, 2)):
        v = [Fraction(0)] * 81
        v[60] = Fraction(1); v[70] = a; v[80] = b
        cands.append(("e60+%s e70+%s e80" % (a, b), v))
for j in range(81):
    if j in (60, 70, 80):
        continue
    for c in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2)):
        v = [Fraction(0)] * 81
        v[60] = Fraction(1); v[j] = c
        cands.append(("e60+%s e%d" % (c, j), v))

print("testing %d candidate directions..." % len(cands))
for name, v in cands:
    dp = delta_poly(v)
    if is_exact_zero(dp):
        qp = q8_poly(v)
        if any(x != 0 for x in qp[1:]):
            print("EXACT FIBER DIRECTION: %s with Q8(t) = %s" % (name, qp))
            found.append((name, v, qp))
print("found:", len(found))
