#!/usr/bin/env python3
"""Impact verification of the seq-87 jnorm finding under the TRUE norm.

Part A: reconstruct the module's table machinery from the norm alone
(polarization tau, adjoint extraction via T_direct) and check it
reproduces the module's deviant-machinery outputs exactly.
Part B: swap in the true norm N_true = diag + 2Re((x0*conj(x1))*x2)
(verified = charpoly det, satisfies Cayley-Hamilton) and re-check:
  - 84-entry table evenness on collision dirs j = 6, 16, 26 (t = 1..7)
  - moved entry counts at t = 1
  - reflection invariance at t = 1, 2
  - Hessian ranks of N_true at rank-1/2/3 points
"""
import os
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vector3_coxeter_g2 as V

ONE = V.mk((F(1), F(1), F(1)))


def diag_part(X):
    d, x = V.slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * V.odot(x[i], x[i])
    return n


def make_norm(kind):
    if kind == "dev":
        return V.jnorm

    def ntrue(X):
        d, x = V.slots(X)
        return diag_part(X) + 2 * V.omul(V.omul(x[0], V.oconj(x[1])), x[2])[0]
    return ntrue


def make_tau(N):
    def tau(A, B, C):
        return (N(V.jadd(A, V.jadd(B, C)))
                - N(V.jadd(A, B)) - N(V.jadd(A, C)) - N(V.jadd(B, C))
                + N(A) + N(B) + N(C))
    return tau


def make_jsharp(N, tau):
    """Extract X# from T_direct(X#, e_k) = tau(X, X, e_k)/2."""
    def jsharp(X):
        out = [F(0)] * 27
        for k in range(27):
            e = [F(0)] * 27
            e[k] = F(1)
            val = tau(X, X, tuple(e)) * F(1, 2)
            out[k] = val if k < 3 else val * F(1, 2)
        return tuple(out)
    return jsharp


def make_machinery(kind):
    N = make_norm(kind)
    tau = make_tau(N)
    jsharp = make_jsharp(N, tau)

    def jcross(X, Y):
        return V.jsub(V.jsub(jsharp(V.jadd(X, Y)), jsharp(X)), jsharp(Y))

    def jstar(X, Y):
        Z = jcross(X, Y)
        return V.jsub(V.jscale(F(1, 2) * V.jtr(Z), ONE), Z)

    def chart(A, B, C):
        return [ONE, A, B, C, jstar(A, B), jstar(B, C), jstar(C, A)]

    def dataset84(pts):
        return tuple(tau(pts[i], pts[j], pts[k])
                     for i, j, k in combinations_with_replacement(range(7), 3))

    return N, tau, jsharp, jcross, jstar, chart, dataset84


def hessian_rank(N, X):
    H = [[F(0)] * 27 for _ in range(27)]
    quarter = F(1, 4)
    for i in range(27):
        ei = [F(0)] * 27
        ei[i] = F(1)
        for j in range(27):
            ej = [F(0)] * 27
            ej[j] = F(1)
            fpp = N(V.jadd(X, V.jadd(tuple(ei), tuple(ej))))
            fpm = N(V.jadd(X, V.jsub(tuple(ei), tuple(ej))))
            fmp = N(V.jadd(X, V.jsub(tuple(ej), tuple(ei))))
            fmm = N(V.jsub(X, V.jadd(tuple(ei), tuple(ej))))
            H[i][j] = (fpp - fpm - fmp + fmm) * quarter
    return V.rank_frac(H)


def main():
    e = V.ounit
    A0 = V.mk((F(1), F(0), F(-1)))
    B0 = V.mk((F(0), F(0), F(0)), e(0), e(0), e(1))
    C0 = V.mk((F(0), F(0), F(0)), e(2), e(4), e(6))

    print("== Part A: reconstruction validated on DEVIANT machinery ==")
    N, tau, jsharp, jcross, jstar, chart, dataset84 = make_machinery("dev")
    import random
    rng = random.Random(4242)
    bad_tau = 0
    bad_sharp = 0
    bad_T = 0
    for _ in range(15):
        X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        Z = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        if tau(X, Y, Z) != V.cup3(X, Y, Z):
            bad_tau += 1
        if jsharp(X) != V.jsharp(X):
            bad_sharp += 1
        if V.T_direct(jsharp(X), Y) * 2 != tau(X, X, Y):
            bad_T += 1
    print("  tau vs module cup3 mismatches: %d/15" % bad_tau)
    print("  extracted jsharp vs module jsharp mismatches: %d/15" % bad_sharp)
    print("  2*T(jsharp,X..Y) vs tau(X,X,Y) mismatches: %d/15" % bad_T)
    d_module = V.dataset84(V.chart(A0, B0, C0))
    d_recon = dataset84(chart(A0, B0, C0))
    print("  reconstructed table == module table: %s" % (d_recon == d_module))

    print("== Part B: TRUE norm machinery ==")
    Nt, taut, jsharpt, jcross, jstart, chartt, dataset84t = make_machinery("true")
    # sanity: true adjoint identities
    bad_id = 0
    for _ in range(10):
        X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        if taut(X, X, X) != 6 * Nt(X):
            bad_id += 1
        if V.T_direct(jsharpt(X), X) != 3 * Nt(X):
            bad_id += 1
        if V.T_direct(jsharpt(X), Y) * 2 != taut(X, X, Y):
            bad_id += 1
    print("  true-machinery identity failures: %d/30" % bad_id)

    d0t = dataset84t(chartt(A0, B0, C0))
    d0d = dataset84(chart(A0, B0, C0))
    print("  true table != deviant table (values differ): %s" % (d0t != d0d))

    for j in (6, 16, 26):
        even = True
        for t in range(1, 8):
            dp = dataset84t(chartt(A0, B0, V.perturb(C0, j, t)))
            dm = dataset84t(chartt(A0, B0, V.perturb(C0, j, -t)))
            if dp != dm:
                even = False
        d1 = dataset84t(chartt(A0, B0, V.perturb(C0, j, 1)))
        moved = sum(1 for i in range(84) if d1[i] != d0t[i])
        print("  dir j=%d: even in t (t=1..7): %s, moved at t=1: %d" % (j, even, moved))

    bad_refl = 0
    for j in (6, 16, 26):
        for t in (1, 2):
            def refl(X, j=j):
                Y = list(X)
                Y[j] = -Y[j]
                return tuple(Y)
            d1 = dataset84t(chartt(A0, B0, V.perturb(C0, j, t)))
            d2 = dataset84t(chartt(refl(A0), refl(B0), refl(V.perturb(C0, j, t))))
            if d1 != d2:
                bad_refl += 1
    print("  reflection invariance failures (true): %d/6" % bad_refl)

    print("== Hessian ranks ==")
    for name, X in (("rank1 E1", V.mk((F(1), F(0), F(0)))),
                    ("rank2", V.mk((F(1), F(1), F(0)))),
                    ("rank3 ONE", ONE)):
        rd = hessian_rank(V.jnorm, X)
        rt = hessian_rank(Nt, X)
        print("  %s: deviant norm rank %d, true norm rank %d" % (name, rd, rt))


if __name__ == "__main__":
    main()
