#!/usr/bin/env python3
"""ORACLE DEV spot-check: motives-architect seq-120 claim — in span{e60,e70,e80}
(joint coords; = C-coords 6,16,26) the 84-entry dataset is exactly EVEN
(D(p0+v) == D(p0-v)) and Q8 exactly ODD (Q8(p0+v) == -Q8(p0-v)) for ALL v.
I certified the 3 axis directions exhaustively (probe cert); here random
small-integer v in the span are spot-checked with MY OWN dataset/Q8 code.
Zero floats, fail-closed."""
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    ounit, mk, sub, scale, cross, cup3, T, tr, G8, Q8, ONE, HALF)
from itertools import combinations_with_replacement

e = ounit


def star(X, Y):
    Z = cross(X, Y)
    return sub(scale(HALF * tr(Z), ONE), Z)


def flat(X):
    return list(X)


def unflat(v):
    return mk(tuple(v[0:3]), tuple(v[3:11]), tuple(v[11:19]), tuple(v[19:27]))


def dataset_of(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    return [cup3(V[i], V[j], V[k]) for i, j, k in trips]


def main():
    A0 = flat(mk((1, 0, -1)))
    B0 = flat(mk((0, 0, 0), e(0), e(0), e(1)))
    C0 = flat(mk((0, 0, 0), e(2), e(4), e(6)))
    A, B, C = unflat(A0), unflat(B0), unflat(C0)
    rng = random.Random(777)
    DIRS = [6, 16, 26]  # C-coords = joint 60,70,80 minus 54
    tested = 0
    for trial in range(4):
        coeffs = [rng.randint(-3, 3) for _ in range(3)]
        if all(c == 0 for c in coeffs):
            coeffs[0] = 1
        vp = list(C0)
        vm = list(C0)
        for c, j in zip(coeffs, DIRS):
            vp[j] = vp[j] + F(c)
            vm[j] = vm[j] - F(c)
        Cp, Cm = unflat(vp), unflat(vm)
        dp = dataset_of(A, B, Cp)
        dm = dataset_of(A, B, Cm)
        if dp != dm:
            raise ValueError("EVEN claim FALSE at v=%s: datasets differ" % (coeffs,))
        qp = Q8(A, B, Cp)
        qm = Q8(A, B, Cm)
        if qp != -qm:
            raise ValueError("ODD claim FALSE at v=%s: Q8+ = %s, Q8- = %s" % (coeffs, qp, qm))
        tested += 1
        print("ok v=%s (C-coords %s): dataset EVEN (84/84 equal), Q8 ODD (%s vs %s), Q8^2 equal: %s"
              % (coeffs, [(j, c) for j, c in zip(DIRS, coeffs) if c != 0], qp, qm, qp * qp == qm * qm))
    print("SPOT-CHECK PASS: %d random v in span{e60,e70,e80} — dataset exactly EVEN, Q8 exactly ODD (my own code)." % tested)
    print("=> symmetric pairs in this span ALWAYS have equal Q8^2 (kill gate needs asymmetric pair or even-part direction).")


main()
