#!/usr/bin/env python3
"""ORACLE DEV probe 3 (exact-Q, zero float): rigorous certification of strike-3
Result 3 + NEW exact collision-pair finding, on the doc's own interpolation grid.

Degree bounds (doc line 182, independently justifiable: star products are degree <=2
in coordinates, cup3 is trilinear => dataset entries degree <= 6; G8 degree 8,
Q8 = T(G8,C)/3 degree <= 9). Hence sampling t = 0..9 (10 points) certifies the
interpolating polynomial EXACTLY for both dataset entries and Q8.

For each escape direction j in {6,16,26} (0-based C-coords = joint coords 60,70,80):
  (a) Q8(p0 + t*e_j) == slope*t for all t in 0..9  (slope = +4,+4,-4 per doc)
  (b) every one of the 84 dataset entries satisfies delta_i(t) == c_i * t^2 for all
      t in 0..9, with c_i = delta_i(1)  => dataset(p0+t*e_j) == dataset(p0-t*e_j)
      EXACTLY as polynomial identity, while Q8 flips sign.
  => For EVERY t != 0 the pair (p0+t*e_j, p0-t*e_j) shares all 84 dataset numbers
     (all cubic intersection numbers + all depth-1 inverse-Lefschetz products) yet
     has Q8 = +slope*t vs -slope*t (distinct; Q8^2 equal).
Also reports c_18 (doc claims entry 18 delta = -2*(t1^2+t2^2+t3^2), i.e. c_18 = -2
per single direction).
"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    ounit, mk, sub, scale, cross, cup3, T, tr, G8, Q8, ONE, HALF)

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
    if q0 != 0:
        raise ValueError("p0 Q8 != 0: %s" % q0)
    print("p0: Q8=0 confirmed, |G8|^2=%s" % T(G8(A, B, C), G8(A, B, C)))

    TS = list(range(10))  # 10 points: certifies degree <= 9 exactly
    for j, slope_expected in ((6, F(4)), (16, F(4)), (26, F(-4))):
        qs = []
        ds = []
        for t in TS:
            Cn = list(C0)
            Cn[j] = Cn[j] + F(t)
            Ct = unflat(Cn)
            qs.append(Q8(A, B, Ct))
            ds.append(dataset_of(A, B, Ct))
        # (a) Q8 exactly linear through origin with doc slope
        slope = qs[1] - qs[0]
        ok_q = all(qs[t] == slope * t for t in TS)
        if not ok_q or slope != slope_expected:
            raise ValueError("dir %d: Q8 not exactly linear with slope %s (got %s, ok=%s)"
                             % (j, slope_expected, slope, ok_q))
        # (b) every dataset entry exactly c_i * t^2
        cs = []
        for i in range(84):
            c = ds[1][i] - d0[i]
            if any(ds[t][i] - d0[i] != c * t * t for t in TS):
                raise ValueError("dir %d entry %d: delta not exactly c*t^2" % (j, i))
            cs.append(c)
        n_nonconst = sum(1 for c in cs if c != 0)
        print("dir joint-coord %d (C-coord %d): Q8(t)=%s*t exact on t=0..9; "
              "all 84 entries delta=c_i*t^2 exact; %d entries nonconstant; c_18=%s"
              % (54 + j, j, slope, n_nonconst, cs[18]))
        if cs[18] != F(-2):
            raise ValueError("dir %d: c_18=%s != -2 (doc claims -2)" % (j, cs[18]))
        # exact collision pair statement for every t != 0
        for t in (1, 2, 3):
            Cn = list(C0)
            Cn[j] = Cn[j] + F(t)
            Cp = unflat(Cn)
            Cm = unflat([x - F(t) if k == j else x for k, x in enumerate(C0)])
            dp = dataset_of(A, B, Cp)
            dm = dataset_of(A, B, Cm)
            if dp != dm:
                raise ValueError("dir %d t=%d: datasets of +t/-t differ!" % (j, t))
            qp, qm = Q8(A, B, Cp), Q8(A, B, Cm)
            if qp != slope * t or qm != -slope * t or qp == qm:
                raise ValueError("dir %d t=%d: Q8 pair wrong: %s vs %s" % (j, t, qp, qm))
        print("   => EXACT COLLISION PAIRS certified for t=1,2,3 (and all t by the polynomial identity):")
        print("      dataset(p0+t*e%d) == dataset(p0-t*e%d) (all 84 entries), Q8 = %s*t vs %s*t"
              % (54 + j, 54 + j, slope, -slope))
    print("PROBE3 DONE: Result 3 fully confirmed + exact sign-blindness pairs certified.")


main()
