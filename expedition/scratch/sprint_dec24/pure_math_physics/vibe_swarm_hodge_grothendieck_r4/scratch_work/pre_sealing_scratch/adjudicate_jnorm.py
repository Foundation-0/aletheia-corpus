#!/usr/bin/env python3
"""Adjudicate the adversary seq-87 finding on jnorm vs the true Albert det.

All tests exact, matrix-level (no hand-derived slot permutations):
1. Build M = jmat(slots(X)); permute rows/cols by pi; re-extract slots.
   Jordan automorphisms must leave the true norm invariant.
2. jnorm vs characteristic-equation determinant via matrix-route jordan powers.
3. jnorm vs candidate triple terms.
4. Associative-subalgebra ground truth: points with all off-diagonal
   entries in span{1,e1,e2,e3} (a quaternion-like subalgebra, Fano line
   (1,2,3)); there the naive cofactor determinant is valid and independent.
"""
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vector3_coxeter_g2 as V

Z8 = (F(0),) * 8


def oadd(x, y):
    return tuple(a + b for a, b in zip(x, y))


def osub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mat_of(X):
    d, x = V.slots(X)
    return V.jmat(d, x)


def x_of_mat(M):
    d = tuple(M[i][i][0] for i in range(3))
    x0 = M[1][2]
    x1 = M[0][2]
    x2 = M[0][1]
    return V.mk(d, x0, x1, x2)


def permute_mat(M, pi):
    return [[M[pi[i]][pi[j]] for j in range(3)] for i in range(3)]


def slot_perm(X, pi):
    return x_of_mat(permute_mat(mat_of(X), pi))


def det_via_charpoly(X):
    """True generic norm via Jordan characteristic equation (matrix route)."""
    J2 = V.jordan(X, X)
    J3 = V.jordan(X, J2)
    t1 = V.jtr(X)
    t2 = V.jtr(J2)
    t3 = V.jtr(J3)
    S = (t1 * t1 - t2) * F(1, 2)
    return (t3 - t1 * t2 + S * t1) * F(1, 3)


def det_naive_assoc(X):
    """Naive cofactor determinant; valid only when all entries associate."""
    M = mat_of(X)

    def det2(A, B, C, D):
        return osub(V.omul(A, D), V.omul(B, C))

    def det3(M):
        a = V.omul(M[0][0], det2(M[1][1], M[1][2], M[2][1], M[2][2]))
        b = V.omul(M[0][1], det2(M[1][0], M[1][2], M[2][0], M[2][2]))
        c = V.omul(M[0][2], det2(M[1][0], M[1][1], M[2][0], M[2][1]))
        return oadd(osub(a, b), c)

    return det3(M)[0]


def trip_module(X):
    d, x = V.slots(X)
    return 2 * V.omul(V.omul(x[0], x[1]), x[2])[0]


def trip_adv(X):
    d, x = V.slots(X)
    return 2 * V.omul(V.omul(x[2], x[0]), V.oconj(x[1]))[0]


def diag_part(X):
    d, x = V.slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * V.odot(x[i], x[i])
    return n


def main():
    rng = random.Random(20261231)
    n_tests = 40
    res = {
        "perm_cycle": 0,
        "perm_swap": 0,
        "charpoly": 0,
        "adv_formula": 0,
        "charpoly_perm": 0,
        "adv_perm": 0,
        "charpoly_vs_adv": 0,
    }
    example = None
    for _ in range(n_tests):
        X = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        n0 = V.jnorm(X)
        if n0 != V.jnorm(slot_perm(X, (1, 2, 0))):
            res["perm_cycle"] += 1
            if example is None:
                example = (X, n0, V.jnorm(slot_perm(X, (1, 2, 0))))
        if n0 != V.jnorm(slot_perm(X, (0, 2, 1))):
            res["perm_swap"] += 1
        nc = det_via_charpoly(X)
        if n0 != nc:
            res["charpoly"] += 1
        na = diag_part(X) + trip_adv(X)
        if n0 != na:
            res["adv_formula"] += 1
        if nc != det_via_charpoly(slot_perm(X, (1, 2, 0))):
            res["charpoly_perm"] += 1
        if na != diag_part(slot_perm(X, (1, 2, 0))) + trip_adv(slot_perm(X, (1, 2, 0))):
            res["adv_perm"] += 1
        if nc != na:
            res["charpoly_vs_adv"] += 1
    print("random 27-dim points, %d tests:" % n_tests)
    print("  jnorm cycle-invariance failures: %d" % res["perm_cycle"])
    print("  jnorm swap-invariance failures: %d" % res["perm_swap"])
    print("  jnorm vs charpoly-det mismatches: %d" % res["charpoly"])
    print("  jnorm vs adversary-formula mismatches: %d" % res["adv_formula"])
    print("  charpoly-det cycle-invariance failures: %d" % res["charpoly_perm"])
    print("  adversary-formula cycle-invariance failures: %d" % res["adv_perm"])
    print("  charpoly-det vs adversary-formula mismatches: %d" % res["charpoly_vs_adv"])
    if example is not None:
        print("  example jnorm(X)=%s jnorm(cycle X)=%s" % (example[1], example[2]))

    # associative subalgebra ground truth: off-diagonals in span{1,e1,e2,e3}
    print("associative-subalgebra points (naive det is ground truth):")
    bad_jn = 0
    bad_ch = 0
    bad_adv = 0
    n_assoc = 30
    for _ in range(n_assoc):
        d = tuple(F(rng.randint(-2, 2)) for _ in range(3))
        xs = []
        for _s in range(3):
            v = [F(0)] * 8
            for k in range(4):
                v[k] = F(rng.randint(-2, 2))
            xs.append(tuple(v))
        X = V.mk(d, xs[0], xs[1], xs[2])
        nd = det_naive_assoc(X)
        if V.jnorm(X) != nd:
            bad_jn += 1
        if det_via_charpoly(X) != nd:
            bad_ch += 1
        if diag_part(X) + trip_adv(X) != nd:
            bad_adv += 1
    print("  jnorm vs naive-det mismatches: %d/%d" % (bad_jn, n_assoc))
    print("  charpoly-det vs naive-det mismatches: %d/%d" % (bad_ch, n_assoc))
    print("  adversary-formula vs naive-det mismatches: %d/%d" % (bad_adv, n_assoc))

    # concrete witness point: d=0, x0=e1, x1=e2, x2=e3 (quaternion units)
    e = V.ounit
    X = V.mk((F(0), F(0), F(0)), e(1), e(2), e(3))
    print("witness d=0, x0=e1, x1=e2, x2=e3:")
    print("  jnorm = %s" % V.jnorm(X))
    print("  charpoly-det = %s" % det_via_charpoly(X))
    print("  naive-det = %s" % det_naive_assoc(X))
    print("  adversary-formula = %s" % (diag_part(X) + trip_adv(X)))
    print("  module triple term = %s" % trip_module(X))
    print("  adversary triple term = %s" % trip_adv(X))


if __name__ == "__main__":
    main()
