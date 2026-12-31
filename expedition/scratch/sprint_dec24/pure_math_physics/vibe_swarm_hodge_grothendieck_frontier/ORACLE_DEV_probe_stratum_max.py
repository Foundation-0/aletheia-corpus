#!/usr/bin/env python3
"""ORACLE DEV probe (exact-Q, zero float): strike-3 Result 3 follow-ups.

1) Empirical maximality probe for the doc claim "Q8=0 with |G8|^2 maximal at p0":
   random small-integer perturbations of (A,B,C) around p0; among sampled points with
   Q8 == 0 track max |G8|^2; also track global max |G8|^2 seen. Honest empirical
   statement only -- NOT a proof.
2) FULL 84-entry dataset degree scan along the 3 single-coordinate directions where
   Q8 is exactly linear in t (found at 0-based C-coords j in {6,16,26}, slopes +4,+4,-4):
   for every one of the 84 entries compute the degree in t of (entry(t) - entry(0)).
   Question for B5(b): do any directions keep ALL 84 entries constant (degree 0)?
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    ounit, mk, sub, scale, cross, cup3, T, tr, lefschetz_inverse, G8, Q8, ONE, HALF)

F_ = F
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
    return [cup3(V[i], V[j], V[k]) for i, j, k in trips], trips


def deg_in_t(vals):
    """exact degree in t of the polynomial through vals (t = 0..len-1), or -1 if all zero."""
    dd = list(vals)
    if all(x == 0 for x in dd):
        return -1
    deg = 0
    for k in range(1, len(dd)):
        dd = [dd[i + 1] - dd[i] for i in range(len(dd) - 1)]
        if any(x != 0 for x in dd):
            deg = k
    return deg


def main():
    A0 = flat(mk((1, 0, -1)))
    B0 = flat(mk((0, 0, 0), e(0), e(0), e(1)))
    C0 = flat(mk((0, 0, 0), e(2), e(4), e(6)))
    A, B, C = unflat(A0), unflat(B0), unflat(C0)
    q0 = Q8(A, B, C)
    nG0 = T(G8(A, B, C), G8(A, B, C))
    print("p0: Q8=%s |G8|^2=%s" % (q0, nG0))
    if q0 != 0:
        raise ValueError("p0 Q8 != 0")

    # ---- 1) empirical maximality probe
    rng = random.Random(20261231)
    best_q0 = None          # max |G8|^2 among sampled Q8==0 points
    best_q0_pt = None
    global_max = None       # max |G8|^2 among ALL sampled points
    n_q0 = 0
    N = 300
    for _ in range(N):
        def pert(base):
            return [x + rng.randint(-2, 2) for x in base]
        A2, B2, C2 = unflat(pert(A0)), unflat(pert(B0)), unflat(pert(C0))
        q = Q8(A2, B2, C2)
        nG = T(G8(A2, B2, C2), G8(A2, B2, C2))
        if global_max is None or nG > global_max:
            global_max = nG
        if q == 0:
            n_q0 += 1
            if best_q0 is None or nG > best_q0:
                best_q0 = nG
                best_q0_pt = (A2, B2, C2)
    print("empirical probe: %d samples, %d with Q8==0" % (N, n_q0))
    print("  max |G8|^2 among Q8==0 samples: %s (p0 has %s)" % (best_q0, nG0))
    print("  max |G8|^2 among ALL samples:   %s" % global_max)
    if best_q0 is not None and best_q0 > nG0:
        print("  => p0 |G8|^2 NOT maximal even empirically; counterexample point found")
        A2, B2, C2 = best_q0_pt
        print("     counterexample Q8=%s |G8|^2=%s" % (Q8(A2, B2, C2), T(G8(A2, B2, C2), G8(A2, B2, C2))))
        print("     A=%s" % (flat(A2),))
        print("     B=%s" % (flat(B2),))
        print("     C=%s" % (flat(C2),))
    else:
        print("  => empirically consistent with maximality at p0 (NOT a proof)")

    # ---- 2) full 84-entry dataset degree scan along linear-Q8 directions
    d0, trips = dataset_of(A, B, C)
    for j in (6, 16, 26):
        # confirm Q8 linear with expected slope
        qs = []
        dts = []
        for t in range(5):
            Cn = list(C0)
            Cn[j] = Cn[j] + F_(t)
            Ct = unflat(Cn)
            qs.append(Q8(A, B, Ct))
            dt, _ = dataset_of(A, B, Ct)
            dts.append(dt)
        slope = qs[1] - qs[0]
        lin = all(qs[t] == qs[0] + slope * t for t in range(5))
        degs = {}
        const_entries = 0
        for idx in range(84):
            vals = [dts[t][idx] - d0[idx] for t in range(5)]
            dg = deg_in_t(vals)
            degs[idx] = dg
            if dg == -1:
                const_entries += 1
        maxdeg = max(degs.values())
        nonconst = sorted(i for i, d in degs.items() if d != -1)
        print("dir j=%d: Q8 linear=%s slope=%s | dataset: %d/84 entries constant, max degree=%d, nonconstant idx=%s"
              % (j, lin, slope, const_entries, maxdeg, nonconst[:20]))
    print("PROBE DONE")


main()
