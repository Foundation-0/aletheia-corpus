#!/usr/bin/env python3
"""Rank analysis at SPECIAL triples (positive-dim stabilizer): does dQ8 escape the
row span of J_dataset there?  If yes -> local counterexample -> construct explicitly."""
import sys, random
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, A1, B1, C1, A2, B2
from rank_strike3 import coords, jacobian, rank_frac, dataset_full

e = unit
z8 = [Fraction(0)] * 8

def slot(a, b, c):
    return mk((0, 0, 0), a, b, c)

points = {
    "T1 exceptional": (A1, B1, C1),
    "T2 special": (A2, B2, C1),
    "A=B": (A1, A1, C1),
    "C=0": (A1, B1, mk((0, 0, 0))),
    "A=0": (mk((0, 0, 0)), B1, C1),
    "all diagonal": (mk((1, 2, 3)), mk((0, 1, -1)), mk((2, 0, 1))),
    "A=B=C": (A1, A1, A1),
    "opus69 collision stratum": (mk((1, 0, -1)), slot(e(0), e(0), e(1)), slot(e(2), e(4), e(6))),
    "A diag, B,C slots": (mk((1, 0, -1)), B1, slot(e(0), e(0), e(3))),
    "two equal slots": (slot(e(0), e(0), e(1)), slot(e(0), e(0), e(1)), C1),
}

for name, (A, B, C) in points.items():
    p = coords(A, B, C)
    q = Q8(A, B, C)
    J = jacobian(p, dataset_full, 6)
    r = rank_frac(J)
    Jq = jacobian(p, lambda A, B, C: (Q8(A, B, C),), 9)
    r2 = rank_frac(J + [Jq[0]])
    status = "ESCAPES (local counterexample!)" if r2 > r else "in span"
    print("%-28s Q8=%-6s rank J_D=%-3d rank+dQ8=%-3d  dQ8 %s" % (name, q, r, r2, status))
