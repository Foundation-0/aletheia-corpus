#!/usr/bin/env python3
"""Diagnostic: why is dataset84 even along j=6,16,26 for the frontier p0?
Test the reflection-involution hypothesis and interpolate entry polynomials.
"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement

sys.path.insert(0, ".")
from explore_3b import (mk, slots, phi, im, ounit, ONE, cross, star, T_direct,
                        odot, omul, oconj)
from search_3b import dataset84_fast, perturb, cup3_fast


def reflect_slot(X, slot, coord):
    """Reflect coordinate `coord` of slot `slot` of point X (sign flip)."""
    Y = list(X)
    base = 3 + 8 * slot
    Y[base + coord] = -Y[base + coord]
    return tuple(Y)


def main():
    e = ounit
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))

    # --- hypothesis: sigma = reflect coord 3 of slot 0 (the perturbed coord)
    # maps C(t) -> C(-t), fixes A0, B0. Does sigma preserve dataset84?
    j = 6
    slot, coord = 0, 3
    print("sigma = reflect slot %d coord %d" % (slot, coord))
    print("  sigma(C0 + t e_j) == C0 - t e_j :",
          all(reflect_slot(perturb(C0, j, t), slot, coord) == perturb(C0, j, -t)
              for t in (1, 2, 3)))
    print("  sigma(A0) == A0:", reflect_slot(A0, slot, coord) == A0)
    print("  sigma(B0) == B0:", reflect_slot(B0, slot, coord) == B0)
    # does sigma preserve dataset84 on these points?
    for t in (1, 2):
        Ct = perturb(C0, j, t)
        d1 = dataset84_fast(A0, B0, Ct)
        d2 = dataset84_fast(reflect_slot(A0, slot, coord),
                            reflect_slot(B0, slot, coord),
                            reflect_slot(Ct, slot, coord))
        print("  t=%d: dataset(sigma) == dataset: %s" % (t, d1 == d2))
    # global test on random points
    import random
    rng = random.Random(5)
    same = 0
    tot = 0
    for _ in range(6):
        def rp():
            d = tuple(F(rng.randint(-1, 1)) for _ in range(3))
            xs = [tuple(F(rng.randint(-1, 1)) for _ in range(8)) for _ in range(3)]
            return mk(d, xs[0], xs[1], xs[2])
        A, B, C = rp(), rp(), rp()
        tot += 1
        if dataset84_fast(A, B, C) == dataset84_fast(reflect_slot(A, slot, coord),
                                                     reflect_slot(B, slot, coord),
                                                     reflect_slot(C, slot, coord)):
            same += 1
    print("  global dataset preservation under sigma: %d/%d random triples" % (same, tot))

    # --- interpolate entry polynomials in t for j=6 (degree <= 6)
    print("\nentry polynomials in t (j=6), coefficients low->high:")
    ts = list(range(7))
    data = [dataset84_fast(A0, B0, perturb(C0, j, t)) for t in ts]
    shown = 0
    for idx in range(84):
        ys = [data[t][idx] for t in ts]
        # interpolate degree <= 6 polynomial through (t, y)
        # solve Vandermonde exactly
        n = 7
        M = [[F(t) ** k for k in range(n)] + [ys[t]] for t in ts]
        for col in range(n):
            piv = None
            for r in range(col, n):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    f = M[r][col] / pv
                    M[r] = [a - f * b for a, b in zip(M[r], M[col])]
        coeffs = [M[i][n] / M[i][i] for i in range(n)]
        odd = [coeffs[k] for k in (1, 3, 5)]
        if any(c != 0 for c in odd):
            print("  entry %d HAS odd part: %s" % (idx, coeffs))
            shown += 1
        elif shown < 6 and any(c != 0 for c in coeffs):
            print("  entry %d (even): %s" % (idx, coeffs))
            shown += 1
    print("  entries with nonzero odd part: %d (expect 0)" % shown)

    # --- exact symbolic slope of phi for each blind direction
    print("\nexact phi slopes (symbolic):")
    x = slots(C0)[1]
    for (j, slot, coord) in ((6, 0, 3), (16, 1, 5), (26, 2, 7)):
        # direction unit in slot `slot`: e_{coord}
        dirunit = [F(0)] * 8
        dirunit[coord] = F(1)
        dirunit = tuple(dirunit)
        others = [im(x[k]) for k in range(3) if k != slot]
        # slope = phi with perturbed slot's arg replaced by Im(dirunit)
        args = []
        for k in range(3):
            if k == slot:
                args.append(im(dirunit))
            else:
                args.append(im(x[k]))
        slope = phi(args[0], args[1], args[2])
        # also via cross product: <dir, xa x xb>
        c = omul((F(0),) + tuple(others[0]), (F(0),) + tuple(others[1]))
        slope2 = odot((F(0),) + tuple(im(dirunit)), c)
        print("  j=%d slot=%d coord=%d: slope=phi(...)=%s ; <dir, xa*xb>=%s"
              % (j, slot, coord, slope, slope2))


if __name__ == "__main__":
    main()
