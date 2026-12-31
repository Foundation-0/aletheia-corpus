#!/usr/bin/env python3
"""ORACLE DEV probe 2 (exact-Q): along joint coords 60/70/80 (= C-coords 6/16/26),
is the 84-entry dataset EVEN in t (dataset(t) == dataset(-t))? If yes, the pair
p0 +/- t*dir shares ALL 84 cubic+IL numbers exactly while Q8 = +/- slope*t differs.
Also: axis-direction scan for Q8==0 points to probe |G8|^2 maximality at p0 (=24)."""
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
    d0 = dataset_of(A, B, C)
    q0 = Q8(A, B, C)
    nG0 = T(G8(A, B, C), G8(A, B, C))
    print("p0: Q8=%s |G8|^2=%s" % (q0, nG0))

    # ---- evenness of dataset along the three linear directions
    for j in (6, 16, 26):
        ts = [-2, -1, 0, 1, 2]
        ds = {}
        qs = {}
        for t in ts:
            Cn = list(C0)
            Cn[j] = Cn[j] + F(t)
            Ct = unflat(Cn)
            ds[t] = dataset_of(A, B, Ct)
            qs[t] = Q8(A, B, Ct)
        even = all(ds[t] == ds[-t] for t in (1, 2))
        qodd = all(qs[t] == -qs[-t] for t in (1, 2)) and qs[0] == 0
        ndiff = sum(1 for i in range(84) if ds[1][i] != d0[i])
        print("dir C-coord %d (joint %d): dataset even in t: %s | Q8 odd: %s (Q8(+-1)=%s,%s Q8(+-2)=%s,%s) | entries differing at t=1: %d"
              % (j, 54 + j, even, qodd, qs[1], qs[-1], qs[2], qs[-2], ndiff))
        if even and qodd and qs[1] != 0:
            print("  *** EXACT COLLISION PAIR: p0+t*dir vs p0-t*dir share all 84 dataset entries,")
            print("      Q8 = %s vs %s (distinct), Q8^2 = %s both" % (qs[1], qs[-1], qs[1] ** 2))
            # verify at t=2 as well and check |G8|^2 of the pair
            for t in (1, 2):
                Cp = list(C0); Cp[j] = Cp[j] + F(t)
                Cm = list(C0); Cm[j] = Cm[j] - F(t)
                Ap, Bp = A, B
                Gp = G8(Ap, Bp, unflat(Cp)); Gm = G8(Ap, Bp, unflat(Cm))
                print("      t=%d: |G8|^2(+)=%s |G8|^2(-)=%s  dataset equal: %s"
                      % (t, T(Gp, Gp), T(Gm, Gm), ds[t] == ds[-t]))

    # ---- axis scan: single-coordinate perturbations of A, B, C; collect Q8==0 points
    print("axis scan for Q8==0 points (probing |G8|^2 maximality at p0=24):")
    best = nG0
    best_desc = "p0"
    count_q0 = 0
    bases = [("A", A0), ("B", B0), ("C", C0)]
    for nm, base in bases:
        for j in range(27):
            for t in (1, -1, 2, -2, 3, -3):
                v = list(base)
                v[j] = v[j] + F(t)
                if nm == "A":
                    A2, B2, C2 = unflat(v), B, C
                elif nm == "B":
                    A2, B2, C2 = A, unflat(v), C
                else:
                    A2, B2, C2 = A, B, unflat(v)
                q = Q8(A2, B2, C2)
                if q == 0:
                    count_q0 += 1
                    nG = T(G8(A2, B2, C2), G8(A2, B2, C2))
                    if nG > best:
                        best = nG
                        best_desc = "%s coord %d t=%d" % (nm, j, t)
                        print("  NEW MAX |G8|^2=%s at %s coord %d t=%d (Q8=0)" % (nG, nm, j, t))
    print("axis scan: %d Q8==0 points found; max |G8|^2 among them + p0: %s (at %s); p0 value 24"
          % (count_q0, best, best_desc))
    print("PROBE2 DONE")


main()
