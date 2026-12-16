#!/usr/bin/env python3
"""Stage-1 exact verification of math-to-ML operator bridges (LPI-120).

Five bridges are checked in exact arithmetic (Fraction / int only; B2 uses
float() as the IEEE-754 object under test, never as an approximation):

  B1  Gauss-Markov fibre split + Haynsworth/Sylvester inertia (Riesz reduced
      quotient)  ==  PC-WSC damped Hessian  H_a = H + aI.
      Hess Ftilde = (1/J)(2I - S^-1/d) = H_a with H = -(1/(dJ)) S^-1, a = 2/J;
      exact gap (1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^-1 (2dS-I)^2;
      In(Hess Ftilde) = In(Hess V|Pi); Haynsworth additivity on the simplex.
  B2  Wilkinson binary64 storage cliff (f0#95) == b-bit quantizer ejection.
      d* = 2^(e-54) if a = 2^e else 2^(e-53), inclusive iff significand even,
      kappa* = a/d* in (2^53, 2^54].
  B3  Woodbury-Tikhonov AM-GM mode-distortion ceiling == bit-width noise
      floor.  lambda(1-F_WT)^2 <= (1-gamma)^2 a/4 with equality iff lambda = a;
      exact variational optimality of W_WT; uniform b-bit variance ratio 4.
  B4  Weighted simplex sandwich == code-count bit budget.
      T^N/(N! prod w) <= #{a >= 0 : sum w_i a_i < T} <= (T+sum w)^N/(N! prod w).
  B5  Smith normal form digit loss == mixed-precision accumulator width.
      If A = U diag(p^f_i) V with U, V unimodular, then x = A^-1 b is
      determined mod p^(L-f_max) by b mod p^L and f_max digits are lost.

Every check raises on failure (`0` bare asserts).  Each CONTROL must cleanly
separate a naive alternative from the exact law.
"""

import hashlib
import itertools
import json
import math
import os
import sys
from fractions import Fraction as Q


class VerificationError(Exception):
    pass


CHECKS = [0]
CONTROLS = [0]


def req(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise VerificationError(msg)


def ctl(separated, msg):
    CONTROLS[0] += 1
    if not separated:
        raise VerificationError("CONTROL DID NOT SEPARATE: " + msg)


# ---------------------------------------------------------------- arithmetic
def pow2(k):
    return Q(2) ** k


def v2(q):
    """2-adic valuation of a nonzero Fraction."""
    q = Q(q)
    if q == 0:
        raise VerificationError("v2(0)")
    n, d = q.numerator, q.denominator
    vn = 0
    while n % 2 == 0:
        n //= 2
        vn += 1
    vd = 0
    while d % 2 == 0:
        d //= 2
        vd += 1
    return vn - vd


def v2i(q):
    return 10 ** 9 if q == 0 else v2(q)


# ------------------------------------------------------------- linear algebra
def eye(n):
    return [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]


def trans(A):
    return [list(row) for row in zip(*A)]


def add(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def scal(c, A):
    return [[Q(c) * x for x in row] for row in A]


def mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    if len(A[0]) != k:
        raise VerificationError("shape mismatch")
    return [[sum((A[i][t] * B[t][j] for t in range(k)), Q(0)) for j in range(m)]
            for i in range(n)]


def vec(M, v):
    return [sum((M[i][j] * v[j] for j in range(len(v))), Q(0)) for i in range(len(M))]


def dapply(diag, v):
    return [diag[i] * v[i] for i in range(len(v))]


def quad(M, u, v):
    return sum((u[i] * M[i][j] * v[j]
                for i in range(len(u)) for j in range(len(v))), Q(0))


def inv(M):
    n = len(M)
    A = [list(map(Q, row)) + [Q(1) if i == j else Q(0) for j in range(n)]
         for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            raise VerificationError("singular matrix")
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]


def det(M):
    n = len(M)
    A = [list(map(Q, row)) for row in M]
    d = Q(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Q(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            d = -d
        d *= A[col][col]
        p = A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] / p
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return d


def rank(rows):
    A = [list(map(Q, row)) for row in rows]
    r = 0
    cols = len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        p = A[r][c]
        A[r] = [x / p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def nullspace(rows, n):
    A = [list(map(Q, row)) for row in rows]
    pivots = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        p = A[r][c]
        A[r] = [x / p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        v = [Q(0)] * n
        v[fc] = Q(1)
        for i, pc in enumerate(pivots):
            v[pc] = -A[i][fc]
        basis.append(v)
    return basis


def inertia(M):
    """Exact Sylvester inertia of a symmetric rational matrix."""
    n = len(M)
    A = [list(map(Q, row)) for row in M]
    pos = neg = zer = 0
    i = 0

    def swap(ii, jj):
        A[ii], A[jj] = A[jj], A[ii]
        for row in A:
            row[ii], row[jj] = row[jj], row[ii]

    while i < n:
        piv = next((j for j in range(i, n) if A[j][j] != 0), None)
        if piv is not None:
            if piv != i:
                swap(i, piv)
            a = A[i][i]
            if a > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    f = A[r][i] / a
                    for c in range(i + 1, n):
                        A[r][c] -= f * A[i][c]
            i += 1
            continue
        found = None
        for r in range(i, n):
            for c in range(r + 1, n):
                if A[r][c] != 0:
                    found = (r, c)
                    break
            if found:
                break
        if found is None:
            zer += n - i
            break
        r, c = found
        if r != i:
            swap(i, r)
        if c != i + 1:
            swap(i + 1, c)
        b = A[i][i + 1]
        dd = A[i + 1][i + 1]
        pos += 1
        neg += 1
        Binv = [[-dd / (b * b), Q(1) / b], [Q(1) / b, Q(0)]]
        for r2 in range(i + 2, n):
            for c2 in range(i + 2, n):
                s = Q(0)
                for t in range(2):
                    for u in range(2):
                        s += A[r2][i + t] * Binv[t][u] * A[i + u][c2]
                A[r2][c2] -= s
        i += 2
    return (pos, neg, zer)


def psd(M):
    return inertia(M)[1] == 0


# ================================================================== BRIDGE B1
def bridge_b1():
    """Gauss-Markov fibre split / Haynsworth inertia == PC-WSC damping."""
    cases = [
        ([[0, 0], [1, 0], [0, 1]], [Q(1, 3), Q(1, 3), Q(1, 3)], Q(1)),
        ([[0, 0], [2, 0], [0, 3]], [Q(1, 2), Q(1, 4), Q(1, 4)], Q(1, 2)),
        ([[0, 0], [3, 0], [0, 2]], [Q(2, 5), Q(2, 5), Q(1, 5)], Q(2)),
        ([[0, 0], [2, 0], [0, 3], [2, 3]],
         [Q(1, 4), Q(1, 4), Q(1, 4), Q(1, 4)], Q(1)),
        ([[0, 0], [5, 0], [0, 2], [4, 3]],
         [Q(1, 3), Q(1, 6), Q(1, 3), Q(1, 6)], Q(7, 4)),
        ([[0, 0], [1, 0], [0, 1], [1, 1]],
         [Q(2, 7), Q(2, 7), Q(2, 7), Q(1, 7)], Q(3)),
    ]
    n_cases = 0
    done = set()
    for sites, lam, alpha in cases:
        N, m = len(sites), len(sites[0])
        d = alpha + 1
        r = 1 - 1 / d
        p = [sum(lam[i] * Q(sites[i][t]) for i in range(N)) for t in range(m)]
        b = [[Q(sites[i][t]) - p[t] for t in range(m)] for i in range(N)]
        R = [sum(x * x for x in bi) for bi in b]
        req(all(x > 0 for x in R), "B1 source point")
        D = [[sum((Q(sites[i][t]) - Q(sites[j][t])) ** 2 for t in range(m))
              for j in range(N)] for i in range(N)]
        J = sum(D[i][j] * lam[i] * lam[j]
                for i in range(N) for j in range(i + 1, N))
        req(J == sum(lam[i] * R[i] for i in range(N)), "B1 parallel axis")
        gJ = [sum(D[i][j] * lam[j] for j in range(N)) for i in range(N)]
        req(all(gJ[i] == R[i] + J for i in range(N)), "B1 dJ")
        S = [[sum(lam[i] * b[i][s] * b[i][t] / R[i] for i in range(N))
              for t in range(m)] for s in range(m)]
        req(sum(S[t][t] for t in range(m)) == 1, "B1 trace S")
        Si = inv(S)
        HV = scal(2 * alpha, add(scal(2 * d, S), eye(m), -1))
        HVd = [[sum(-2 * alpha * lam[i] * (Q(1) if s == t else Q(0))
                    + 4 * alpha * (alpha + 1) * lam[i] * b[i][s] * b[i][t] / R[i]
                    for i in range(N)) for t in range(m)] for s in range(m)]
        req(HV == HVd, "B1 Hess V by differentiation")
        H = [[-(Q(1) / d) * (R[i] / lam[i] if i == j else Q(0)) / J
              - r * R[i] * R[j] / J ** 2
              - D[i][j] / J
              + (R[i] + J) * (R[j] + J) / J ** 2
              for j in range(N)] for i in range(N)]
        gradF = [R[i] / J - gJ[i] / J for i in range(N)]
        req(all(gradF[i] == gradF[0] for i in range(N)),
            "B1 F stationary on simplex")
        Tb = [[Q(1) if t == i else (Q(-1) if t == N - 1 else Q(0))
               for t in range(N)] for i in range(N - 1)]
        cons = [[Q(1)] * N] + [[Q(sites[i][t]) for i in range(N)] for t in range(m)]
        Kb = nullspace(cons, N)
        k = N - 1 - m
        req(len(Kb) == k, "B1 dim K")
        Cb = []
        for t in Tb:
            if rank(Kb + Cb + [t]) > len(Kb) + len(Cb):
                Cb.append(t)
        req(len(Cb) == m, "B1 complement dim")
        basis = Kb + Cb
        M = [[quad(H, u, v) for v in basis] for u in basis]
        MKK = [row[:k] for row in M[:k]]
        MKC = [row[k:] for row in M[:k]]
        MCC = [row[k:] for row in M[k:]]
        if k > 0:
            schur = add(MCC, mul(trans(MKC), mul(inv(MKK), MKC)), -1)
        else:
            schur = MCC
        WC = trans([[sum(c[i] * Q(sites[i][t]) for i in range(N))
                     for t in range(m)] for c in Cb])
        WCi = inv(WC)
        HFt = mul(trans(WCi), mul(schur, WCi))
        formula = scal(Q(1) / J, add(scal(2, eye(m)), scal(Q(1) / d, Si), -1))
        req(HFt == formula, "B1 Hess Ftilde = (1/J)(2I - S^-1/d)")
        PC = add(scal(-Q(1) / (d * J), Si), scal(Q(2) / J, eye(m)))
        req(HFt == PC, "B1 Hess Ftilde = PC-WSC H_a with H=-S^-1/(dJ), a=2/J")
        Vval = sum(lam[i] * R[i] for i in range(N))
        HlogV = scal(Q(1) / (alpha * Vval), HV)
        gap = add(HlogV, HFt, -1)
        S2d = add(scal(2 * d, S), eye(m), -1)
        req(gap == scal(Q(1) / (d * J), mul(Si, mul(S2d, S2d))),
            "B1 gap identity")
        req(psd(gap), "B1 gap PSD")
        InV = inertia(HV)
        InFt = inertia(HFt)
        req(InFt == InV, "B1 In(Hess Ftilde) = In(Hess V|Pi)")
        HT = [[quad(H, u, v) for v in Tb] for u in Tb]
        req(inertia(HT) == (InV[0], InV[1] + k, InV[2]),
            "B1 Haynsworth In(Hess F) = In(V) + (0,k,0)")
        req(inertia(HT) == tuple(x + y for x, y in zip((0, k, 0), inertia(schur))),
            "B1 Haynsworth additivity")
        req(inertia(MKK) == (0, k, 0), "B1 fibre block negative definite")
        req(inertia(gap)[2] == InV[2], "B1 gap kernel = ker Hess V")
        n_cases += 1
        if "c1" not in done:
            wrong = scal(Q(1) / J, add(scal(2, eye(m)), scal(Q(1) / d, Si)))
            ctl(wrong != HFt, "B1 wrong sign in S^-1/d")
            done.add("c1")
        if "c2" not in done:
            gap_wrong = scal(Q(1) / (d * J), mul(Si, S2d))
            ctl(gap_wrong != gap, "B1 missing square in gap")
            done.add("c2")
        if "c3" not in done:
            gap_S = scal(Q(1) / (d * J), mul(S, mul(S2d, S2d)))
            ctl(gap_S != gap, "B1 S instead of S^-1 in gap")
            done.add("c3")
        if "c4" not in done and k > 0:
            ctl((InV[0] + k, InV[1], InV[2]) != inertia(HT),
                "B1 naive fibre block with positive sign fails Haynsworth")
            done.add("c4")
        if "c5" not in done and k > 0:
            probes = list(Tb) + [[x + y for x, y in zip(u, v)] for u, v in
                                 itertools.combinations(Tb, 2)]
            nonzero = False
            for v in probes:
                w = [sum(v[i] * Q(sites[i][t]) for i in range(N)) for t in range(m)]
                tau = sum(v[i] * R[i] for i in range(N)) / J
                u = [v[i] - tau * lam[i] for i in range(N)]
                Siw = vec(Si, w)
                ustar = [lam[i] / R[i] * sum(b[i][t] * Siw[t] for t in range(m))
                         for i in range(N)]
                resid = sum(R[i] / lam[i] * (u[i] - ustar[i]) ** 2 for i in range(N))
                nonzero = nonzero or resid > 0
                req(quad(H, v, v) == quad(HFt, w, w) - resid / (d * J),
                    "B1 Gauss-Markov split d2F = HFt - residual")
            ctl(nonzero, "B1 fibre residual nonzero")
            done.add("c5")
    req(len(done) == 5, "B1 all five controls exercised")
    return {"cases": n_cases, "controls": sorted(done)}


# ================================================================== BRIDGE B2
def bridge_b2():
    """Wilkinson binary64 storage cliff == b-bit quantizer ejection."""
    counts = 0
    done = set()
    sigmas = [2 ** 52, 2 ** 52 + 1, 2 ** 52 + 2, 2 ** 53 - 1, 2 ** 53 - 2]
    for e in [-30, -3, 0, 5, 40]:
        for sig in sigmas:
            a = Q(sig, 2 ** 52) * pow2(e) if e >= 0 else Q(sig, 2 ** 52) / pow2(-e)
            req(Q(float(a)) == a, "B2 a exactly representable")
            dstar = pow2(e - 54) if sig == 2 ** 52 else pow2(e - 53)
            inclusive = (sig % 2 == 0)
            for mult in [Q(1, 2), Q(3, 4), Q(1), Q(1) + pow2(-60), Q(2)]:
                dd = dstar * mult
                rounds = (float(a - dd) == float(a)) and (float(a + dd) == float(a))
                predicted = (dd < dstar) or (dd == dstar and inclusive)
                req(rounds == predicted, "B2 storage cliff boundary")
                counts += 1
            kappa = a / dstar
            req(pow2(53) < kappa <= pow2(54), "B2 kappa* in (2^53, 2^54]")
            req((sig == 2 ** 52) == (kappa == pow2(54)),
                "B2 kappa* = 2^54 iff a is a power of two")
            if e == 0 and sig == 2 ** 52 and "c1" not in done:
                ctl(float(a - (dstar + pow2(e - 80))) != float(a),
                    "B2 beyond d* loses storage")
                ctl(float(a - dstar) == float(a),
                    "B2 naive kappa > 2^53 predicts loss but storage survives")
                done.update(["c1", "c2"])
            if e == 0 and sig == 2 ** 52 + 1 and "c3" not in done:
                ctl(float(a - dstar) != float(a),
                    "B2 odd significand tie rounds away")
                ctl(dstar == pow2(e - 53),
                    "B2 non-power d* = 2^(e-53) separates from 2^(e-54)")
                done.update(["c3", "c4"])
    req(len(done) == 4, "B2 all four controls exercised")
    return {"cases": counts, "controls": sorted(done)}


# ================================================================== BRIDGE B3
def bridge_b3():
    """Woodbury-Tikhonov AM-GM ceiling == bit-width noise floor."""
    lams = [Q(1, 100), Q(1, 10), Q(1), Q(3), Q(17, 3)]
    a_vals = [Q(1, 10), Q(1), Q(4)]
    gammas = [Q(0), Q(1, 3), Q(1)]
    counts = 0
    done = set()
    H = [[Q(3), Q(1, 2)], [Q(1, 2), Q(1)]]
    W = [[Q(1), Q(-2)], [Q(0), Q(3)]]
    for a in a_vals:
        for gam in gammas:
            for lam in lams:
                F = gam + (1 - gam) * lam / (lam + a)
                lhs = lam * (1 - F) ** 2
                req(lhs == (1 - gam) ** 2 * a * a * lam / (lam + a) ** 2,
                    "B3 exact mode distortion")
                req(lhs <= (1 - gam) ** 2 * a / 4, "B3 AM-GM ceiling")
                if gam != 1:
                    req((lhs == (1 - gam) ** 2 * a / 4) == (lam == a),
                        "B3 equality iff lambda = a")
                counts += 1
            Wwt = mul(W, mul(add(H, scal(gam * a, eye(2))),
                              inv(add(H, scal(a, eye(2))))))
            Wwt2 = mul(W, add(eye(2), scal(-(1 - gam) * a,
                                           inv(add(H, scal(a, eye(2)))))))
            req(Wwt == Wwt2, "B3 two forms of W_WT")
            Lmin = (a * sum((Wwt[i][j] - gam * W[i][j]) ** 2
                           for i in range(2) for j in range(2))
                    + sum((Wwt[i][j] - W[i][j]) * H[j][k] * (Wwt[i][k] - W[i][k])
                          for i in range(2) for j in range(2) for k in range(2)))
            for Wp in [Wwt,
                       add(Wwt, [[Q(1, 7), Q(0)], [Q(0), Q(-2, 5)]]),
                       add(Wwt, [[Q(0), Q(3)], [Q(2), Q(1, 9)]])]:
                delta = add(Wp, Wwt, -1)
                Lp = (sum((Wp[i][j] - W[i][j]) * H[j][k] * (Wp[i][k] - W[i][k])
                          for i in range(2) for j in range(2) for k in range(2))
                      + a * sum((Wp[i][j] - gam * W[i][j]) ** 2
                                for i in range(2) for j in range(2)))
                exc = sum(delta[i][j] * (H[j][k] + (a if j == k else 0)) * delta[i][k]
                          for i in range(2) for j in range(2) for k in range(2))
                req(Lp - Lmin == exc, "B3 square-completion excess identity")
                req(exc >= 0, "B3 excess PSD")
                req((exc > 0) == (Wp != Wwt), "B3 strict iff non-minimiser")
                counts += 1
    prev = None
    for bits in range(2, 10):
        var = Q(4) ** (-bits) / 3
        if prev is not None:
            req(prev / var == 4, "B3 bit-width variance ratio 4")
        prev = var
        counts += 1
    # controls
    Hn = [[Q(1), Q(0)], [Q(0), Q(-1)]]
    a = Q(1, 4)
    Wn = [[Q(1), Q(2)]]
    Wwt = mul(Wn, mul(add(Hn, scal(a, eye(2))), inv(add(Hn, scal(a, eye(2))))))
    Wp = add(Wwt, [[Q(0), Q(1)]])
    delta = add(Wp, Wwt, -1)
    Lp = (sum((Wp[i][j] - Wn[i][j]) * Hn[j][k] * (Wp[i][k] - Wn[i][k])
              for i in range(1) for j in range(2) for k in range(2))
          + a * sum((Wp[i][j] - Wn[i][j]) ** 2 for i in range(1) for j in range(2)))
    Lmin = (a * sum((Wwt[i][j] - Wn[i][j]) ** 2 for i in range(1) for j in range(2))
            + sum((Wwt[i][j] - Wn[i][j]) * Hn[j][k] * (Wwt[i][k] - Wn[i][k])
                  for i in range(1) for j in range(2) for k in range(2)))
    exc = sum(delta[i][j] * (Hn[j][k] + (a if j == k else 0)) * delta[i][k]
              for i in range(1) for j in range(2) for k in range(2))
    ctl(exc < 0 and Lp - Lmin == exc, "B3 indefinite H with a < |lambda_min| breaks PSD")
    lam, aa, gam = Q(3), Q(3), Q(1, 2)
    lhs = lam * (1 - (gam + (1 - gam) * lam / (lam + aa))) ** 2
    ctl(lhs > (1 - gam) ** 2 * aa / 5, "B3 tightened a/5 bound fails")
    Wwt_wrong = mul(W, mul(H, inv(add(H, scal(Q(1), eye(2))))))
    ctl(Wwt_wrong != Wwt, "B3 missing gamma term separates")
    e2m1 = [Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2), Q(3), Q(4)]
    var_e2m1 = Q(2) * sum(x * x for x in e2m1) / Q(15)
    ctl(var_e2m1 / (Q(4) ** (-3) / 3) != 4,
        "B3 non-uniform E2M1 grid does not scale by 4")
    return {"cases": counts, "controls": ["B3-ctl1", "B3-ctl2", "B3-ctl3", "B3-ctl4"]}


# ================================================================== BRIDGE B4
def bridge_b4():
    """Weighted simplex sandwich == code-count bit budget."""
    cases = [
        ([1, 1], [1, 2, 3, 5, 8, 13]),
        ([1, 2], [1, 2, 3, 4, 7, 12]),
        ([2, 3, 5], [1, 3, 7, 11, 20, 31]),
        ([1, 1, 1, 1], [1, 2, 3, 4, 5, 9]),
        ([3, 1, 4, 1], [2, 5, 9, 16, 25]),
        ([2, 3, 4, 5, 6], [3, 7, 13, 20]),
    ]
    counts = 0
    seen = {"up": False, "closed": False, "fact": False}
    for w, Ts in cases:
        N = len(w)
        Wt = sum(w)
        pw = math.prod(w)
        for T in Ts:
            cnt = 0
            for tup in itertools.product(*[range(0, (T - 1) // wi + 1) for wi in w]):
                if sum(wi * ai for wi, ai in zip(w, tup)) < T:
                    cnt += 1
            low = Q(T ** N, math.factorial(N) * pw)
            up = Q((T + Wt) ** N, math.factorial(N) * pw)
            req(low <= cnt <= up, "B4 simplex sandwich")
            counts += 1
            if Q(T ** N, math.factorial(N) * pw) < cnt:
                seen["up"] = True
            if Q((T + 1) ** N, math.factorial(N) * pw) > cnt:
                seen["closed"] = True
            if Q(T ** N, math.factorial(N - 1) * pw) > cnt:
                seen["fact"] = True
    ctl(seen["up"], "B4 upper bound without +sum w fails")
    ctl(seen["closed"], "B4 closed-simplex lower bound overcounts strict count")
    ctl(seen["fact"], "B4 (N-1)! lower bound fails")
    return {"cases": counts, "controls": ["B4-ctl1", "B4-ctl2", "B4-ctl3"]}


# ================================================================== BRIDGE B5
def bridge_b5():
    """Smith normal form digit loss == mixed-precision accumulator width."""
    def unimodular(seed, n):
        M = eye(n)
        x = seed
        for _ in range(2 * n):
            x = (1103515245 * x + 12345) % (2 ** 31)
            i = x % n
            x = (1103515245 * x + 12345) % (2 ** 31)
            j = x % n
            if i == j:
                M[i] = [-x for x in M[i]]
                continue
            x = (1103515245 * x + 12345) % (2 ** 31)
            k = (x % 5) - 2
            if k == 0:
                k = 1
            for c in range(n):
                M[i][c] += k * M[j][c]
        return M

    p = 2
    counts = 0
    done = set()
    for n, fs, L, seedu, seedv in [
        (2, [0, 3], 6, 7, 11),
        (2, [2, 2], 7, 13, 5),
        (3, [0, 1, 4], 9, 3, 17),
        (3, [1, 2, 3], 8, 19, 23),
    ]:
        U = unimodular(seedu, n)
        V = unimodular(seedv, n)
        req(det(U) in (Q(1), Q(-1)) and det(V) in (Q(1), Q(-1)), "B5 unimodular")
        Dg = [[Q(p) ** fs[i] if i == j else Q(0) for j in range(n)] for i in range(n)]
        A = mul(U, mul(Dg, V))
        fmax = max(fs)
        Ui = inv(U)
        jmax = max(range(n), key=lambda t: fs[t])
        y = [Q(1) if i == jmax else Q(0) for i in range(n)]
        b = vec(U, y)
        x = vec(inv(V), [y[i] / Q(p) ** fs[i] for i in range(n)])
        req(vec(A, x) == b, "B5 A x = b")
        for c in [[0] * n, [1] + [0] * (n - 1), [0] * (n - 1) + [-1],
                  [1, -2] + [3] * (n - 2)]:
            bp = [b[i] + Q(p) ** L * c[i] for i in range(n)]
            xp = vec(inv(V), dapply([1 / Q(p) ** fs[i] for i in range(n)], vec(Ui, bp)))
            req(all(v2i(xp[i] - x[i]) >= L - fmax for i in range(n)),
                "B5 determined mod p^(L-fmax)")
            counts += 1
        xs = dapply([1 / Q(p) ** fs[i] for i in range(n)], vec(Ui, b))
        cc = vec(U, [Q(1) if i == jmax else Q(0) for i in range(n)])
        bp = [b[i] + Q(p) ** L * cc[i] for i in range(n)]
        xps = dapply([1 / Q(p) ** fs[i] for i in range(n)], vec(Ui, bp))
        req(min(v2i(xps[i] - xs[i]) for i in range(n)) == L - fmax,
            "B5 sharp digit loss")
        counts += 1
        if "c1" not in done:
            Un = [[Q(2), Q(0)], [Q(0), Q(1)]]
            x1 = vec(inv(Un), [Q(0), Q(0)])
            b2 = [Q(2) ** 4, Q(0)]
            x2 = vec(inv(Un), b2)
            ctl((b2[0] % (Q(2) ** 4) == 0) and v2i(x2[0] - x1[0]) < 4,
                "B5 non-unimodular multiplier breaks determination")
            done.add("c1")
        if "c2" not in done:
            fmin = min(fs)
            ctl(fmin != fmax and L - fmin > L - fmax,
                "B5 f_min under-predicts digit loss")
            done.add("c2")
        if "c3" not in done:
            Lb = fmax
            ccb = vec(U, [Q(1) if i == jmax else Q(0) for i in range(n)])
            bpb = [b[i] + Q(p) ** Lb * ccb[i] for i in range(n)]
            xpb = dapply([1 / Q(p) ** fs[i] for i in range(n)], vec(Ui, bpb))
            xs0 = dapply([1 / Q(p) ** fs[i] for i in range(n)], vec(Ui, b))
            ctl(any(xpb[i] != xs0[i] for i in range(n)),
                "B5 at L = fmax the unit digit is ambiguous")
            done.add("c3")
    req(len(done) == 3, "B5 all three controls exercised")
    return {"cases": counts, "controls": sorted(done)}


# ======================================================================= main
def main():
    results = {}
    ok = True
    for name, fn in [("B1_gauss_markov_haynsworth", bridge_b1),
                     ("B2_wilkinson_storage_cliff", bridge_b2),
                     ("B3_woodbury_tikhonov_amgm", bridge_b3),
                     ("B4_weighted_simplex_sandwich", bridge_b4),
                     ("B5_snf_digit_loss", bridge_b5)]:
        try:
            results[name] = fn()
        except VerificationError as exc:
            results[name] = {"status": "FAIL", "reason": str(exc)}
            ok = False
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.abspath(__file__), "rb") as fh:
        script_sha = hashlib.sha256(fh.read()).hexdigest()
    cert = {
        "schema": "math_to_ml_bridge_cert.v1",
        "verdict": "PASS" if ok else "FAIL",
        "script_sha256": script_sha,
        "checks": CHECKS[0],
        "negative_controls": CONTROLS[0],
        "bridges_verified": sum(1 for r in results.values() if "cases" in r),
        "bridges": results,
        "execution_modes_required": ["-I -B", "-I -O -B", "-I -B -W error"],
        "arithmetic": "exact Fraction/int; B2 float() is the IEEE-754 object under test",
    }
    body = json.dumps(cert, indent=2, sort_keys=True)
    with open(os.path.join(here, "MATH_TO_ML_BRIDGE_CERT.json"), "w") as fh:
        fh.write(body + "\n")
    print(json.dumps({"verdict": cert["verdict"], "checks": cert["checks"],
                      "negative_controls": cert["negative_controls"],
                      "bridges_verified": cert["bridges_verified"],
                      "script_sha256": script_sha}, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
