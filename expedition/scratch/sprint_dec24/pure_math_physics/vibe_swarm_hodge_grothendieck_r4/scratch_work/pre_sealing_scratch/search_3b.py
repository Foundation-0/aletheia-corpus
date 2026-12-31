#!/usr/bin/env python3
"""Broad search (optimized): sign-blindness pairs and phi separation.

Uses T_direct (validated equal to matrix-route T) inside cup3 for speed.
Early-exit evenness: compare t=+1 vs t=-1 first; only if equal check t=2,3
(polynomial evenness proof: entries have degree <= 6 in t, odd part is
t*(a + b t^2 + c t^4), vanishing at t=1,2,3 forces a=b=c=0).
"""
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, ".")
from explore_3b import (mk, slots, phi, im, ounit, ONE, norm, cross, sharp,
                        star, add, sub, scale, tr, T_direct, odot, omul, oconj)


def cup3_fast(X, Y, Z):
    return T_direct(cross(X, Y), Z)


def dataset84_fast(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    # cache crosses
    cr = {}
    for i in range(7):
        for j in range(i, 7):
            cr[(i, j)] = cross(V[i], V[j])
    out = []
    from itertools import combinations_with_replacement
    for i, j, k in combinations_with_replacement(range(7), 3):
        out.append(T_direct(cr[(min(i, j), max(i, j))], V[k]))
    return tuple(out)


def perturb(X, j, t):
    Y = list(X)
    Y[j] = Y[j] + F(t)
    return tuple(Y)


def dataset_even(A, B, C, j):
    if dataset84_fast(A, B, perturb(C, j, 1)) != dataset84_fast(A, B, perturb(C, j, -1)):
        return False
    for t in (2, 3):
        if dataset84_fast(A, B, perturb(C, j, t)) != dataset84_fast(A, B, perturb(C, j, -t)):
            return False
    return True


def phi_slope(C, j):
    x0 = slots(C)[1]
    p0 = phi(im(x0[0]), im(x0[1]), im(x0[2]))
    Cp = perturb(C, j, 1)
    Cm = perturb(C, j, -1)
    xp = slots(Cp)[1]
    xm = slots(Cm)[1]
    p1 = phi(im(xp[0]), im(xp[1]), im(xp[2]))
    pm1 = phi(im(xm[0]), im(xm[1]), im(xm[2]))
    lin = (p1 + pm1 == 2 * p0)
    slope = (p1 - pm1) / 2
    return p0, slope, lin, p1, pm1


def main():
    rng = random.Random(20261231)
    e = ounit
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))
    trials = [(A0, B0, C0, "frontier")]
    for _ in range(10):
        def rnd_point():
            d = tuple(F(rng.randint(-1, 1)) for _ in range(3))
            xs = [tuple(F(rng.randint(-1, 1)) for _ in range(8)) for _ in range(3)]
            return mk(d, xs[0], xs[1], xs[2])
        trials.append((rnd_point(), rnd_point(), rnd_point(), "random"))
    total_even = 0
    total_sep = 0
    examples = []
    for ti, (A, B, C, tag) in enumerate(trials):
        for j in range(27):
            if not dataset_even(A, B, C, j):
                continue
            total_even += 1
            p0, slope, lin, p1, pm1 = phi_slope(C, j)
            sep = (slope != 0)
            if sep:
                total_sep += 1
            examples.append((tag, j, p0, slope, lin, p1, pm1))
        print("trial %d/%d done: even so far=%d sep so far=%d" % (ti + 1, len(trials), total_even, total_sep))
        sys.stdout.flush()
    print("\nTOTAL sign-blindness pairs (poly-proven even): %d" % total_even)
    print("of those, phi separates: %d" % total_sep)
    print("\nexamples (tag, j, phi0, slope, linear, phi(+1), phi(-1)):")
    for ex in examples[:20]:
        print("  %s j=%d phi0=%s slope=%s lin=%s phi(+1)=%s phi(-1)=%s" % ex)


if __name__ == "__main__":
    main()
