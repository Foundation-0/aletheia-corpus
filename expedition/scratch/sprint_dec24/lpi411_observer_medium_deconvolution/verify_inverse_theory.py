#!/usr/bin/env python3
"""Exact-rational verification for OPUS56_LPI411_INVERSE_THEORY.md.

Stdlib only.  Every number is an int or fractions.Fraction (or a pair of them,
for Gaussian rationals).  No floats, no assert statements (checks survive -O).
Checks tagged NEG are negative controls: they certify that an over-strong
version of a claim is false.  Exit status 0 iff every check passes.
"""
import ast
import sys
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

RESULTS = []


def no_float(v):
    if isinstance(v, (float, complex)):
        raise TypeError("inexact number reached a check")
    if isinstance(v, (list, tuple)):
        for w in v:
            no_float(w)


def check(tag, ok, detail="", vals=()):
    no_float(vals)
    if not isinstance(ok, bool):
        raise TypeError("check needs a bool: " + tag)
    RESULTS.append((tag, ok))
    print(("PASS " if ok else "FAIL ") + tag + ((" | " + detail) if detail else ""))


# ---------------------------------------------------------------- linear algebra
def M(rows):
    return [[Q(x) for x in r] for r in rows]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def T(A):
    return [list(c) for c in zip(*A)]


def mul(*Ms):
    out = Ms[0]
    for B in Ms[1:]:
        Bt = list(zip(*B))
        out = [[sum((a * b for a, b in zip(r, c)), Q(0)) for c in Bt] for r in out]
    return out


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(r, t)] for r, t in zip(A, B)]


def scal(c, A):
    return [[Q(c) * a for a in r] for r in A]


def tr(A):
    return sum((A[i][i] for i in range(len(A))), Q(0))


def rref(A):
    A = [r[:] for r in A]
    piv, r = [], 0
    ncol = len(A[0])
    for c in range(ncol):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = 1 / Q(A[r][c])
        A[r] = [x * iv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == len(A):
            break
    return A, piv


def rank(A):
    return len(rref(A)[1])


def null(A):
    R, piv = rref(A)
    n = len(A[0])
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Q(0)] * n
        v[f] = Q(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def inv(A):
    n = len(A)
    R, piv = rref([list(r) + e for r, e in zip(A, eye(n))])
    if piv != list(range(n)):
        raise ZeroDivisionError("singular matrix")
    return [r[n:] for r in R]


def det(A):
    A = [r[:] for r in A]
    n, d = len(A), Q(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return Q(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def psd(A):
    """Exact PSD test: every principal minor is non-negative."""
    n = len(A)
    return all(det([[A[i][j] for j in S] for i in S]) >= 0
               for k in range(1, n + 1) for S in combinations(range(n), k))


def pd(A):
    return all(det([r[:k] for r in A[:k]]) > 0 for k in range(1, len(A) + 1))


def col(v):
    return [[Q(x)] for x in v]


def quad(u, A, v):
    return mul([list(map(Q, u))], A, col(v))[0][0]


def dot(u, v):
    return sum((Q(a) * b for a, b in zip(u, v)), Q(0))


class LCG:
    """Deterministic integer generator (no dependence on random's internals)."""

    def __init__(self, seed):
        self.s = seed

    def i(self, lo, hi):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return lo + (self.s >> 33) % (hi - lo + 1)

    def q(self, lo=-9, hi=9, d=7):
        return Q(self.i(lo, hi), self.i(1, d))

    def mat(self, m, n):
        return [[self.q() for _ in range(n)] for _ in range(m)]


# Gaussian rationals as pairs (re, im)
def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gc(a):
    return (a[0], -a[1])


def gn(a):
    return a[0] * a[0] + a[1] * a[1]


def ga(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gmat(A, B):
    out = []
    for r in A:
        row = []
        for j in range(len(B[0])):
            s = (Q(0), Q(0))
            for k in range(len(B)):
                s = ga(s, gm(r[k], B[k][j]))
            row.append(s)
        out.append(row)
    return out


def conv(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


# ---------------------------------------------------------------- M1
def wiener(H, Sx, Se):
    S = add(mul(H, Sx, T(H)), Se)
    W = mul(Sx, T(H), inv(S))
    return W, S


def mse(G, H, Sx, Se):
    B = add(mul(G, H), eye(len(Sx)), -1)
    return tr(mul(B, Sx, T(B))) + tr(mul(G, Se, T(G)))


def m1():
    print("== M1 regularized deconvolution")
    I2 = eye(2)
    for k in (1, 2, 3):
        e = Q(1, 10 ** k)
        H, Sx, Se = M([[1, 1], [1, 1 + e]]), I2, scal(Q(1, 100), I2)
        W, _ = wiener(H, Sx, Se)
        w, raw, nai = mse(W, H, Sx, Se), mse(I2, H, Sx, Se), mse(inv(H), H, Sx, Se)
        nai_cf = Q(1, 100) * (2 + 1 + (1 + e) ** 2) / e ** 2
        check("M1.1[eps=1/%d]" % 10 ** k, w < raw and w < nai and nai == nai_cf,
              "wiener=%s < raw=%s ; naive=%s" % (w, raw, nai), (w, raw, nai))
        if k == 1:
            check("M1.1b wiener beats prior-only estimate 0", w < tr(Sx), "%s < %s" % (w, tr(Sx)))
    g = LCG(411)
    ok = ok2 = True
    for _ in range(40):
        H, A, B = g.mat(3, 3), g.mat(3, 3), g.mat(3, 3)
        Sx, Se = add(mul(A, T(A)), eye(3)), add(mul(B, T(B)), eye(3))
        W, S = wiener(H, Sx, Se)
        G = g.mat(3, 3)
        D = add(G, W, -1)
        ok = ok and mse(G, H, Sx, Se) - mse(W, H, Sx, Se) == tr(mul(D, S, T(D)))
        post = inv(add(inv(Sx), mul(T(H), inv(Se), H)))
        ok2 = ok2 and add(Sx, mul(W, H, Sx), -1) == post
    check("M1.2 excess-risk identity MSE(G)-MSE(W)=tr((G-W)S(G-W)^T)", ok, "40 random 3x3 triples")
    check("M1.3 Sx-W H Sx = (Sx^-1+H^T Se^-1 H)^-1", ok2, "40 random 3x3 triples")
    h, sx, se = M([[Q(1, 2)]]), M([[1]]), M([[Q(1, 4)]])
    W, _ = wiener(h, sx, se)
    check("M1.4 NEG raw y can already be Wiener-optimal", W == M([[1]]) and mse(W, h, sx, se) == mse(eye(1), h, sx, se),
          "h=1/2, sx2=1, se2=1/4: W=1, MSE=%s" % mse(W, h, sx, se))
    H0 = M([[2, 1], [1, 1]])
    check("M1.5 NEG with zero noise naive inverse = Wiener", wiener(H0, eye(2), scal(0, eye(2)))[0] == inv(H0))
    ok = True
    sn = Q(1, 100)
    prev = Q(0)
    for k in range(0, 8):
        hh = Q(1, 10 ** k)
        ww, nn = sn / (hh * hh + sn), sn / (hh * hh)
        ok = ok and ww < 1 and ww > prev and nn == sn * 100 ** k and ww < nn
        prev = ww
    check("M1.6 per-mode: |H|->0 gives naive 10^(2k) Sn, Wiener up to Sx", ok, "k=0..7")
    ok = True
    for _ in range(60):
        s, x, v = Q(g.i(1, 9), 5), Q(g.i(1, 30), 3), Q(g.i(1, 9), 4)
        f = lambda a: (a * a * x * x + v * s * s) / (s * s + a) ** 2
        best = v / (x * x)
        ok = ok and all(f(best) < f(best * t) for t in (Q(0), Q(1, 2), Q(9, 10), Q(11, 10), Q(2)))
        d = x * x * s * s - v
        if d > 0:
            am = 2 * v * s * s / d
            ok = ok and f(am) == f(Q(0)) and f(am * Q(99, 100)) < f(Q(0)) < f(am * Q(101, 100))
        else:
            ok = ok and all(f(Q(t)) < f(Q(0)) for t in (1, 10, 10 ** 6))
    check("M1.7 Tikhonov: alpha*=sigma^2/x^2, beats alpha=0 exactly on (0,alpha_max)", ok, "60 modes")
    H = M([[Q(1, 2), Q(1, 4), 0], [Q(1, 2), Q(1, 2), Q(1, 2)], [0, Q(1, 4), Q(1, 2)]])
    y = [3, 5, 1]
    x = [Q(3)] * 3

    def lik(x):
        z = [r[0] for r in mul(H, col(x))]
        out = Q(1)
        for a, b in zip(z, y):
            out *= a ** b
        return out, sum(z)
    seq, flux = [], True
    for _ in range(4):
        z = [r[0] for r in mul(H, col(x))]
        x = [x[j] * sum(H[i][j] * y[i] / z[i] for i in range(3)) for j in range(3)]
        L, tot = lik(x)
        flux = flux and sum(x) == 9 and tot == 9 and min(x) > 0
        seq.append(L)
    L0, t0 = lik([Q(3)] * 3)
    check("M1.8 Richardson-Lucy: flux conserved, positive, Poisson likelihood increases",
          flux and t0 == 9 and L0 < seq[0] < seq[1] < seq[2] < seq[3], "4 iterations, column sums 1")
    a, b, c = [Q(1), Q(2)], [Q(1), Q(3)], [Q(1), Q(5)]
    check("M1.9 NEG 1-D blind deconvolution not unique", conv(conv(a, b), c) == conv(a, conv(b, c)) and conv(a, b) != a,
          "y=%s splits as (deg2*deg1) in 3 ways" % [str(v) for v in conv(conv(a, b), c)])


# ---------------------------------------------------------------- M2
def m2():
    print("== M2 beacons, phase conjugation, anisoplanatism")
    g = LCG(2)
    H, P = g.mat(3, 2), M([[1, 1, 2], [0, 1, 1]])
    Y = mul(H, P)
    Pp = mul(T(P), inv(mul(P, T(P))))
    check("M2.1 full-row-rank pilots recover H exactly (noise-free)", mul(Y, Pp) == H)
    p = M([[1], [2]])
    H2 = add(H, mul(col([1, 1, 1]), M([[2, -1]])))
    check("M2.2 NEG single beacon fixes H only on span(p)", mul(H, p) == mul(H2, p) and H != H2)
    ok = True
    for _ in range(50):
        P = g.mat(3, 4)
        G = mul(P, T(P))
        if det(G) != 0:
            ok = ok and tr(inv(G)) >= Q(9) / tr(G)
    P = M([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1]])
    G = mul(P, T(P))
    check("M2.3 pilot error tr((PP^T)^-1) >= n^2/E, equality for orthogonal pilots",
          ok and tr(inv(G)) == Q(9) / tr(G), "n=3: %s" % tr(inv(G)))
    ok = True
    for num in range(-10, 11):
        for nu in (Q(0), Q(1, 5), Q(3)):
            r, s2 = Q(num, 10), Q(2)
            full = 2 * s2 * (1 - r) + nu
            c = r * s2 / (s2 + nu)
            opt = s2 - 2 * c * r * s2 + c * c * (s2 + nu)
            ok = ok and opt == s2 * (1 - r * r * s2 / (s2 + nu)) and opt <= full and opt <= s2
            ok = ok and ((full < s2) == (r > Q(1, 2) + nu / (2 * s2)))
    check("M2.4 beacon correction helps iff rho > 1/2 + nu/(2 s^2); shrunk version never hurts", ok, "63 cases")
    U = [[(Q(3, 5), Q(0)), (Q(0), Q(4, 5))], [(Q(0), Q(4, 5)), (Q(3, 5), Q(0))]]
    Uh = [[gc(U[j][i]) for j in range(2)] for i in range(2)]
    I = [[(Q(1), Q(0)), (Q(0), Q(0))], [(Q(0), Q(0)), (Q(1), Q(0))]]
    check("M2.5 phase conjugation inverts a unitary medium", gmat(Uh, U) == I)
    A = [[(Q(1), Q(1)), (Q(2), Q(0))], [(Q(0), Q(1)), (Q(1), Q(-1))]]
    Ah = [[gc(A[j][i]) for j in range(2)] for i in range(2)]
    R = gmat(Ah, A)
    check("M2.6 NEG lossy/non-unitary medium: H*H != c I (focus with sidelobes)",
          R[0][1] != (0, 0) and R[0][0][1] == 0 and gn(R[0][1]) < R[0][0][0] * R[1][1][0],
          "H*H off-diagonal=(%s,%s)" % R[0][1])
    n = 4
    rows, two = [], []
    ix = lambda i, j: n * i + j
    for i in range(n - 1):
        for j in range(n - 1):
            for sg in ((1, 1, -1, -1), (1, -1, 1, -1)):
                r = [Q(0)] * (n * n)
                for s, (a, b) in zip(sg, ((i + 1, j), (i + 1, j + 1), (i, j), (i, j + 1))):
                    r[ix(a, b)] = Q(s if sg == (1, 1, -1, -1) else -s, 2)
                rows.append(r)
    for i in range(n):
        for j in range(n):
            for a, b in ((i + 1, j), (i, j + 1)):
                if a < n and b < n:
                    r = [Q(0)] * (n * n)
                    r[ix(a, b)], r[ix(i, j)] = Q(1), Q(-1)
                    two.append(r)
    waffle = [(-1) ** (i + j) for i in range(n) for j in range(n)]
    check("M2.7 wavefront slope sensor kernel: Fried = {piston, waffle}, edge differences = {piston}",
          rank(rows) == 14 and rank(two) == 15 and all(dot(r, waffle) == 0 for r in rows)
          and all(sum(r) == 0 for r in rows), "4x4 phase grid: ranks 14, 15 of 16")


# ---------------------------------------------------------------- M3
def gain(s, S):
    return quad(s, inv(S), s) * quad(s, S, s) / dot(s, s) ** 2


def m3():
    print("== M3 whitening and matched filtering")
    ok, out = True, []
    for k in (1, 2, 4, 10, 100, 10 ** 4, 10 ** 8):
        G = gain([1, 1], M([[1, 0], [0, k]]))
        ok = ok and G == Q((k + 1) ** 2, 4 * k) and G >= Q(k, 4) and (G > 1) == (k > 1)
        out.append("k=%d:%s" % (k, G))
    check("M3.1 SNR gain = (k+1)^2/(4k), unbounded", ok, "; ".join(out))
    check("M3.2 NEG Sigma != c I but template is an eigenvector: gain exactly 1",
          gain([0, 1], M([[1, 0], [0, 100]])) == 1)
    g = LCG(3)
    ok = True
    for _ in range(80):
        A = g.mat(3, 3)
        S = add(mul(A, T(A)), eye(3))
        s = [g.q() for _ in range(3)]
        if all(x == 0 for x in s):
            continue
        Ss = [r[0] for r in mul(S, col(s))]
        eig = rank([s, Ss]) == 1
        G = gain(s, S)
        ok = ok and G >= 1 and ((G == 1) == eig)
        u = [g.q() for _ in range(3)]
        if any(x != 0 for x in u):
            ok = ok and dot(u, s) ** 2 / quad(u, S, u) <= quad(s, inv(S), s)
    check("M3.3 gain>=1, =1 iff eigenvector; no linear filter beats s^T S^-1 s", ok, "80 random 3x3")
    R = mul(M([[Q(3, 5), Q(-4, 5), 0], [Q(4, 5), Q(3, 5), 0], [0, 0, 1]]),
            M([[1, 0, 0], [0, Q(5, 13), Q(-12, 13)], [0, Q(12, 13), Q(5, 13)]]))
    ok = mul(R, T(R)) == eye(3)
    for k in (3, 50, 10 ** 5):
        S = mul(R, M([[1, 0, 0], [0, Q(k + 1, 2), 0], [0, 0, k]]), T(R))
        b = Q((k + 1) ** 2, 4 * k)
        for _ in range(30):
            s = [g.i(-9, 9) for _ in range(3)]
            if any(s):
                ok = ok and gain(s, S) <= b
        worst = [R[i][0] + R[i][2] for i in range(3)]
        ok = ok and gain(worst, S) == b
    check("M3.4 Kantorovich ceiling (k+1)^2/(4k) holds and is attained at e_min+e_max", ok, "rotated 3x3, k=3,50,10^5")
    S = M([[2, 1, 0], [1, 3, 1], [0, 1, 5]])
    s, a = [1, 2, -1], Q(7)
    C = add(S, scal(a, mul(col(s), [list(map(Q, s))])))
    u, v = [r[0] for r in mul(inv(C), col(s))], [r[0] for r in mul(inv(S), col(s))]
    q = quad(s, inv(S), s)
    check("M3.5 signal leaking into covariance rescales the exact-template filter only",
          u == [x / (1 + a * q) for x in v], "factor 1/(1+a q)=%s" % (1 / (1 + a * q)))
    t = [1, 2, 0]
    prev, ok = None, True
    for a in (0, 1, 10, 100, 1000):
        C = add(S, scal(a, mul(col(s), [list(map(Q, s))])))
        w = [r[0] for r in mul(inv(C), col(t))]
        snr = dot(w, s) ** 2 / quad(w, S, w)
        ok = ok and (prev is None or snr < prev)
        prev = snr
    check("M3.6 NEG mismatched template + contaminated covariance self-nulls the signal", ok,
          "true SNR falls to %s of optimum %s" % (prev, q))
    Se, Sx = M([[2, 1], [1, 2]]), M([[5, 4], [4, 5]])
    V = M([[1, 1], [1, -1]])
    dn, dx = mul(T(V), Se, V), mul(T(V), Sx, V)
    lam = [dx[i][i] / dn[i][i] for i in range(2)]
    W = mul(Sx, inv(add(Sx, Se)))
    Wm = mul(T(inv(V)), M([[lam[0] / (1 + lam[0]), 0], [0, lam[1] / (1 + lam[1])]]), T(V))
    check("M3.7 Wiener = lambda/(1+lambda) in the generalized eigenbasis",
          dn[0][1] == 0 == dx[0][1] and W == Wm, "lambda=%s" % [str(x) for x in lam])


# ---------------------------------------------------------------- M4
def m4():
    print("== M4 invariant cancellation")
    ok = True
    for N in range(3, 8):
        for i, j, k in combinations(range(N), 3):
            e = {}
            for a, b in ((i, j), (j, k), (k, i)):
                e[(a, "g")] = e.get((a, "g"), 0) + 1
                e[(b, "gbar")] = e.get((b, "gbar"), 0) + 1
            ok = ok and all(e.get((a, "g"), 0) == e.get((a, "gbar"), 0) == 1 for a in (i, j, k))
    check("M4.1 SYMBOLIC bispectrum gain = |g_i g_j g_k|^2 > 0 for every gain", ok, "all triples, N=3..7")
    ok = True
    for N in range(4, 9):
        for i, j, k, l in combinations(range(N), 4):
            e = [0] * N
            for (a, b), s in (((i, j), 1), ((k, l), 1), ((i, k), -1), ((j, l), -1)):
                e[a] += s
                e[b] += s
            ok = ok and not any(e)
    check("M4.2 SYMBOLIC closure-amplitude gain exponent = 0", ok, "all quadruples, N=4..8")
    g = LCG(4)

    def z():
        while True:
            c = (g.q(), g.q())
            if gn(c) != 0:
                return c
    ok = ok2 = ok3 = True
    trials = 0
    for _ in range(60):
        N = 5
        V = {(i, j): z() for i, j in combinations(range(N), 2)}
        gg = [z() for _ in range(N)]
        W = {(i, j): gm(gm(gg[i], gc(gg[j])), v) for (i, j), v in V.items()}
        f = lambda D, i, j: D[(i, j)] if i < j else gc(D[(j, i)])
        for i, j, k in combinations(range(N), 3):
            B = [gm(gm(f(D, i, j), f(D, j, k)), f(D, k, i)) for D in (V, W)]
            r = gm(B[1], gc(B[0]))
            ok = ok and r[1] == 0 and r[0] == gn(B[0]) * gn(gg[i]) * gn(gg[j]) * gn(gg[k])
            trials += 1
        for i, j, k, l in combinations(range(N), 4):
            A = [gn(f(D, i, j)) * gn(f(D, k, l)) / (gn(f(D, i, k)) * gn(f(D, j, l))) for D in (V, W)]
            ok2 = ok2 and A[0] - A[1] == 0
        rho = {e: gm(W[e], (gc(V[e])[0] / gn(V[e]), gc(V[e])[1] / gn(V[e]))) for e in V}
        u = [(Q(1), Q(0))] + [gc(rho[(0, j)]) for j in range(1, N)]
        for (i, j), r in rho.items():
            c = gm(r, gc(gm(u[i], gc(u[j]))))
            ok3 = ok3 and c[1] == 0 and c[0] > 0
        m1sq = {e: gn(r) for e, r in rho.items()}
        ok3 = ok3 and m1sq[(0, 1)] * m1sq[(0, 2)] / m1sq[(1, 2)] == gn(gg[0]) ** 2
    check("M4.3 closure phase residual 0 under random gains", ok, "%d Gaussian-rational triangles" % trials)
    check("M4.4 closure amplitude residual 0 under random gains", ok2, "300 quadrangles")
    check("M4.5 completeness: equal closures => gains reconstructed up to global phase", ok3)
    ok, det_ = True, []
    for N in range(4, 9):
        E = list(combinations(range(N), 2))
        d0 = [[Q((v == i) - (v == j)) for v in range(N)] for i, j in E]
        d1 = [[Q((e == (i, j)) + (e == (j, k)) - (e == (i, k))) for e in E] for i, j, k in combinations(range(N), 3)]
        un = [[Q(int(v in e)) for v in range(N)] for e in E]
        ok = ok and all(x == 0 for r in mul(d1, d0) for x in r)
        ok = ok and rank(d0) == N - 1 and rank(d1) == comb(N - 1, 2) == len(E) - rank(d0)
        ok = ok and rank(un) == N and len(E) - N == N * (N - 3) // 2
        det_.append("N=%d:%d/%d" % (N, comb(N - 1, 2), N * (N - 3) // 2))
    check("M4.6 d1 d0=0, H^1=0, independent closure phases/amplitudes", ok, " ".join(det_))
    V = {(0, 1): (Q(1), Q(0)), (1, 2): (Q(1), Q(0)), (0, 2): (Q(1), Q(0))}
    b = (Q(3, 5), Q(4, 5))
    B = gm(gm(gm(V[(0, 1)], b), V[(1, 2)]), gc(V[(0, 2)]))
    check("M4.7 NEG baseline-dependent (non-coboundary) error survives closure", B == b, "residual phasor (3/5,4/5)")
    ok, bad = True, True
    for _ in range(200):
        x, q, d, c = Q(g.i(0, 50), 7), Q(g.i(1, 30), 11), g.q(), Q(g.i(1, 9), 2)
        y, F, D = q * x + d, q * c + d, d
        ok = ok and (y - D) / (F - D) == x / c
        d2 = d + 1
        if x != c and F != d2:
            bad = bad and (y - d2) / (F - d2) != x / c
    check("M4.8 dark/flat calibration returns x/c exactly for every pixel gain+offset", ok, "200 pixels")
    check("M4.9 NEG stale dark frame (D off by 1) leaves a residual whenever x != c", bad)
    seq = lambda s, dr: sum((Q(a) * dr(t) for t, a in enumerate(s)), Q(0))
    AB, ABBA, TM = [1, -1], [1, -1, -1, 1], [1, -1, -1, 1, -1, 1, 1, -1]
    ok = seq(AB, lambda t: 1) == 0 != seq(AB, lambda t: t)
    ok = ok and seq(ABBA, lambda t: t) == 0 != seq(ABBA, lambda t: t * t)
    ok = ok and seq(TM, lambda t: t * t) == 0 != seq(TM, lambda t: t ** 3)
    check("M4.10 lock-in: AB kills offset, ABBA kills linear, 8-term kills quadratic drift, no further", ok)
    ok = True
    for _ in range(40):
        a, b, c, V0 = (Q(g.i(1, 20)) for _ in range(4))
        d = b * c / a
        ok = ok and V0 * (b / (a + b) - d / (c + d)) == 0 and V0 * (b / (a + b) - (d + 1) / (c + d + 1)) != 0
    check("M4.11 Wheatstone null R1 R4=R2 R3 independent of source voltage", ok, "40 bridges")
    ok = True
    for r in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
        var = 2 * (1 - r)
        ok = ok and ((var < 1) == (r > Q(1, 2)))
    check("M4.12 price of differencing: var 2(1-r) s^2, pays only if r>1/2", ok)
    ok = True
    for _ in range(40):
        tau, k, f1, f2 = Q(g.i(1, 99)), Q(g.i(1, 99)), Q(g.i(20, 90)), Q(g.i(1, 19))
        c1, c2 = f1 ** 2 / (f1 ** 2 - f2 ** 2), -f2 ** 2 / (f1 ** 2 - f2 ** 2)
        ok = ok and c1 * (tau + k / f1 ** 2) + c2 * (tau + k / f2 ** 2) == tau and c1 + c2 == 1
        ok = ok and c1 ** 2 + c2 ** 2 > 1
    check("M4.13 two-frequency combination removes a k/f^2 delay exactly, noise factor c1^2+c2^2 > 1", ok, "40 cases")


# ---------------------------------------------------------------- M5
def m5():
    print("== M5 state-space filtering")
    step = lambda p, q, r: p * r / (p + r) + q
    p = Q(50)
    ok = step(Q(2), 1, 2) == 2
    p0 = p
    for t in range(1, 13):
        p1 = step(p, Q(1), Q(2))
        ok = ok and (p1 - 2) / (p1 + 1) == (p - 2) / (p + 1) / 4 and 2 < p1 < p
        p = p1
        ok = ok and (p - 2) / (p + 1) == (p0 - 2) / (p0 + 1) / 4 ** t
    check("M5.1 scalar Riccati q=1,r=2: P-=2, K=1/2, P+=1; Mobius contraction 1/4 per step", ok, "12 steps from P0=50")
    p, ok = Q(0), True
    for _ in range(8):
        p1 = step(p, Q(1), Q(2))
        ok = ok and p < p1 < 2
        p = p1
    check("M5.2 NEG covariance need not fall: P0=0 rises monotonically to 2", ok)
    F, C = M([[1, 1], [0, 1]]), M([[1, 0]])
    Qn, Rn = M([[Q(1, 4), Q(1, 2)], [Q(1, 2), 1]]), M([[1]])

    def upd(P):
        S = add(mul(C, P, T(C)), Rn)
        K = mul(P, T(C), inv(S))
        return add(P, mul(K, S, T(K)), -1), K
    Pm = M([[3, 2], [2, 2]])
    Pp, K = upd(Pm)
    check("M5.3 constant-velocity DARE fixed point P-=[[3,2],[2,2]], K=(3/4,1/2)",
          add(mul(F, Pp, T(F)), Qn) == Pm and K == M([[Q(3, 4)], [Q(1, 2)]]) and Pp == M([[Q(3, 4), Q(1, 2)], [Q(1, 2), 1]]))
    P, ok = M([[100, 0], [0, 100]]), True
    last = None
    for _ in range(12):
        ok = ok and psd(add(P, Pm, -1))
        P = add(mul(F, upd(P)[0], T(F)), Qn)
        e = tr(add(P, Pm, -1))
        ok = ok and (last is None or e < last)
        last = e
    check("M5.4 iterates from 100 I stay above and approach the fixed point", ok and last < Q(1, 1000), "trace gap < 1/1000 after 12")
    Acl = mul(F, add(eye(2), mul(K, C), -1))
    check("M5.5 closed loop F(I-KC) is stable (exact Jury test)",
          det(Acl) == Q(1, 4) and abs(tr(Acl)) < 1 + det(Acl) and det(Acl) < 1, "trace=%s det=%s" % (tr(Acl), det(Acl)))
    g = LCG(5)
    ok = True
    for _ in range(40):
        A = g.mat(2, 2)
        P = add(mul(A, T(A)), eye(2))
        Pp, K = upd(P)
        G = add(K, g.mat(2, 1))
        J = add(eye(2), mul(G, C), -1)
        jos = add(mul(J, P, T(J)), mul(G, Rn, T(G)))
        ok = ok and psd(add(jos, Pp, -1))
    check("M5.6 K minimizes posterior covariance in Loewner order (Joseph form)", ok, "40 random gains")
    ok = True
    for _ in range(60):
        p, r = Q(g.i(1, 60), g.i(1, 9)), Q(g.i(1, 9), g.i(1, 9))
        s = p / r
        d = p - p * r / (p + r)
        ok = ok and d == r * s * s / (1 + s) and d / p == s / (1 + s) and ((d < r) == (s * s < 1 + s))
    ok = ok and (Q(8, 5) ** 2 < 1 + Q(8, 5)) and (Q(13, 8) ** 2 > 1 + Q(13, 8))
    check("M5.7 one-step drop = R s^2/(1+s); below R iff s^2<1+s (golden ratio)", ok, "brackets 8/5 < phi < 13/8")
    P0, R = Q(7), Q(3)
    P = [P0 * R / (R + t * P0) for t in range(40)]
    d = [a - b for a, b in zip(P, P[1:])]
    ok = all(a > b > 0 for a, b in zip(d, d[1:]))
    ok = ok and all(d[t] == P0 ** 2 * R / ((R + t * P0) * (R + (t + 1) * P0)) for t in range(39))
    for c in (Q(1), Q(1, 10), Q(1, 50)):
        J = [P[n] + c * n for n in range(40)]
        first = next(n for n in range(39) if d[n] <= c)
        ok = ok and J[first] == min(J)
    check("M5.8 static target: Delta P_t strictly decreasing from t=1; first-drop<=cost rule is optimal", ok, "3 costs, 39 looks")
    A, ok = M([[2, 1], [1, 3]]), True
    B = M([[1, Q(1, 2)], [Q(1, 2), 1]])
    X = [inv(add(A, scal(t, B))) for t in range(8)]
    for t in range(6):
        ok = ok and pd(add(add(X[t], X[t + 2]), scal(2, X[t + 1]), -1))
    check("M5.9 matrix version: Delta P_{t+1} < Delta P_t in Loewner order", ok, "6 steps")
    Fs, qs, rs, P0 = Q(1), Q(1), Q(2), Q(3)
    ys = [Q(2), Q(-1), Q(5), Q(4)]
    mf, pf, mp, pp = [], [], [], []
    m, p = Q(0), P0
    for t, y in enumerate(ys):
        if t:
            m, p = Fs * m, Fs * p * Fs + qs
        mp.append(m)
        pp.append(p)
        k = p / (p + rs)
        m, p = m + k * (y - m), (1 - k) * p
        mf.append(m)
        pf.append(p)
    ms, ps = mf[:], pf[:]
    for t in range(2, -1, -1):
        G = pf[t] * Fs / pp[t + 1]
        ms[t] = mf[t] + G * (ms[t + 1] - mp[t + 1])
        ps[t] = pf[t] + G * G * (ps[t + 1] - pp[t + 1])
    Sx = [[P0 + min(i, j) * qs for j in range(4)] for i in range(4)]
    W, _ = wiener(eye(4), Sx, scal(rs, eye(4)))
    post = add(Sx, mul(W, Sx), -1)
    check("M5.10 RTS smoother = batch Gaussian posterior", [r[0] for r in mul(W, col(ys))] == ms
          and [post[i][i] for i in range(4)] == ps and all(a < b for a, b in zip(ps[:3], pf[:3])) and ps[3] == pf[3],
          "means=%s" % [str(x) for x in ms])


# ---------------------------------------------------------------- M6
def autoc(h):
    n = len(h)
    return [sum((h[i] * h[i + k] for i in range(n - k)), Q(0)) for k in range(n)]


def m6():
    print("== M6 causality and phase")
    pw = [(Q(1), Q(0)), (Q(0), Q(-1)), (Q(-1), Q(0)), (Q(0), Q(1))]

    def dft(h):
        out = []
        for k in range(4):
            s = (Q(0), Q(0))
            for n in range(4):
                s = ga(s, gm((h[n], Q(0)), pw[k * n % 4]))
            out.append(s)
        return out
    h = [Q(5), Q(-3, 2), Q(0), Q(0)]
    X = dft(h)
    ev = [sum((X[k][0] * pw[k * n % 4][0] for k in range(4)), Q(0)) / 4 for n in range(4)]
    rec = [ev[0], 2 * ev[1], Q(0), Q(0)]
    hn = [Q(5), Q(-3, 4), Q(0), Q(-3, 4)]
    Y = dft(hn)
    check("M6.1 discrete Kramers-Kronig: Re H alone returns causal h and Im H", rec == h and dft(rec) == X)
    check("M6.2 NEG drop causality: same Re H, different Im H", [a[0] for a in X] == [a[0] for a in Y] and X != Y)
    zs = [Q(1, 2), Q(-1, 3), Q(2, 5)]
    fam = {}
    for flip in product((0, 1), repeat=3):
        p = [Q(1)]
        for f, a in zip(flip, zs):
            p = conv(p, [-a, Q(1)] if f else [Q(1), -a])
        fam[flip] = p
    ac = {tuple(autoc(p)) for p in fam.values()}
    mn = fam[(0, 0, 0)]
    check("M6.3 Blaschke obstruction: 2^3 distinct causal filters share one |H|^2",
          len(ac) == 1 and len({tuple(p) for p in fam.values()}) == 8, "autocorrelation=%s" % [str(x) for x in autoc(mn)])
    en = lambda p: [sum((x * x for x in p[:k + 1]), Q(0)) for k in range(4)]
    check("M6.4 minimum phase has the earliest energy", all(all(a >= b for a, b in zip(en(mn), en(p))) for p in fam.values())
          and all(en(p)[0] < en(mn)[0] for k, p in fam.items() if any(k)))
    N = 12
    cep = [Q(0)] + [-sum(a ** k for a in zs) / k for k in range(1, N)]
    hh = [Q(1)] + [Q(0)] * (N - 1)
    for n in range(1, N):
        hh[n] = sum((k * cep[k] * hh[n - k] for k in range(1, n + 1)), Q(0)) / n
    check("M6.5 folding the log|H|^2 cepstrum returns the minimum-phase factor for all 8 filters",
          hh[:4] == mn and not any(hh[4:]), "12 cepstral terms, exact")
    check("M6.6 NEG pure delay is invisible in |H|", autoc([Q(0)] + mn)[:4] == autoc(mn) and autoc([Q(0)] + mn)[4] == 0)


# ---------------------------------------------------------------- M7
def m7():
    print("== M7 multi-view and sparse recovery")
    H1, H2 = M([[1, 1, 0], [0, 0, 1]]), M([[1, 0, 1], [0, 1, 0]])
    check("M7.1 two singular views stack to an injective operator; repeating one view does not",
          rank(H1) == rank(H2) == 2 and rank(H1 + H2) == 3 and rank(H1 + H1) == 2)
    vals = list(range(1, 9))
    V = [[Q(v) ** i for v in vals] for i in range(4)]
    ok = all(det([[V[i][c] for c in S] for i in range(4)]) != 0 for S in combinations(range(8), 4))
    check("M7.2 Vandermonde m=4,n=8 has spark 5: every 2-sparse x is unique", ok, "70 minors nonzero")
    V3 = V[:3]
    z = null([[V3[i][c] for c in range(4)] for i in range(3)])[0] + [Q(0)] * 4
    x1 = [z[0], z[1]] + [Q(0)] * 6
    x2 = [Q(0), Q(0), -z[2], -z[3]] + [Q(0)] * 4
    check("M7.3 NEG m=3=2k-1: two distinct 2-sparse signals, same data", mul(V3, col(x1)) == mul(V3, col(x2)) and x1 != x2,
          "x1=%s x2=%s" % ([str(a) for a in x1[:4]], [str(a) for a in x2[:4]]))
    l1 = lambda v: sum((abs(a) for a in v), Q(0))

    def bp(x, k):
        br = [-a / b for a, b in zip(x, k) if b != 0]
        best = min(l1([a + t * b for a, b in zip(x, k)]) for t in br)
        return best, {t for t in br if l1([a + t * b for a, b in zip(x, k)]) == best}
    k5 = [Q(1), Q(-1), Q(1), Q(1), Q(-1)]
    ok = True
    for S in combinations(range(5), 2):
        for a, b in product((-3, -1, 2, 5), repeat=2):
            x = [Q(0)] * 5
            x[S[0]], x[S[1]] = Q(a), Q(b)
            ok = ok and bp(x, k5)[1] == {0}
    check("M7.4 nullspace property 2<3 on ker=span(+-1)^5: l1 recovers all 2-sparse", ok, "160 signals")
    k3 = [Q(3), Q(1), Q(1)]
    x = [Q(3), Q(0), Q(0)]
    b, ts = bp(x, k3)
    H = M([[1, -3, 0], [0, 1, -1]])
    check("M7.5 NEG spark allows 1-sparse uniqueness but l1 fails when 3>=1+1",
          mul(H, col(k3)) == M([[0], [0]]) and b == 2 < l1(x) and 0 not in ts, "l1 picks norm 2 < 3")
    dirs = [(1, 0), (0, 1), (1, 1), (1, -1)]

    def ghost(ds):
        g = {(0, 0): 1}
        for p, q in ds:
            n = {}
            for (a, b), c in g.items():
                n[(a, b)] = n.get((a, b), 0) + c
                n[(a + p, b + q)] = n.get((a + p, b + q), 0) - c
            g = {k: v for k, v in n.items() if v}
        return g

    def proj(g, d):
        out = {}
        for (a, b), c in g.items():
            k = a * d[1] - b * d[0]
            out[k] = out.get(k, 0) + c
        return out
    ok = True
    for m in range(1, 5):
        gh = ghost(dirs[:m])
        ok = ok and len(gh) > 0 and all(not any(proj(gh, d).values()) for d in dirs[:m])
    check("M7.6 NEG for any finite view set a nonzero ghost image has zero projections", ok, "1..4 directions; support %d" % len(gh))

    def rk(n, ds):
        rows = {}
        for t, (p, q) in enumerate(ds):
            for i in range(n):
                for j in range(n):
                    rows.setdefault((t, i * q - j * p), [Q(0)] * (n * n))[n * i + j] = Q(1)
        return rank(list(rows.values()))
    ok, out = True, []
    for n in (2, 3, 4):
        for m in range(1, 5):
            ds = dirs[:m]
            katz = sum(abs(d[0]) for d in ds) >= n or sum(abs(d[1]) for d in ds) >= n
            r = rk(n, ds)
            ok = ok and ((r == n * n) == katz)
            out.append("%d^2/%dv:%d" % (n, m, r))
    for n in (3, 4):
        for ds in ([(1, 0), (2, 1)], [(0, 1), (1, 2)], [(1, 1), (2, 1)], [(1, 1), (1, 2)], [(3, 1)], [(1, 3)],
                   [(1, 0), (3, 1)], [(0, 1), (1, -3)], [(1, 0), (0, 1), (1, 2)]):
            katz = sum(abs(d[0]) for d in ds) >= n or sum(abs(d[1]) for d in ds) >= n
            ok = ok and ((rk(n, ds) == n * n) == katz)
    check("M7.7 Katz criterion decides injectivity on n x n grids (30 view sets)", ok, " ".join(out))


# ---------------------------------------------------------------- M8
def m8():
    print("== M8 historical geometry (modern algebra, own quantities)")
    g = LCG(8)
    ok = True
    for _ in range(40):
        phi, eps, p, b, rf = (Q(g.i(1, 60), 3) for _ in range(5))
        hs, hw = 90 - phi + eps + b, 90 - phi - eps + b
        up, lo = phi + p + b, phi - p + b
        ok = ok and (hs - hw) / 2 == eps and (hs + hw) / 2 == 90 - phi + b
        ok = ok and (up + lo) / 2 == phi + b
        r1, r2 = p + rf + b, -(p + rf) + b
        ok = ok and (r1 - r2) / 2 == p + rf and (r1 + r2) / 2 == b
    check("M8.1 half-difference kills zero-point b; half-sum keeps it; reversal cannot remove even bias (refraction)", ok, "40 cases")
    ok = True
    for a, b, c in ((3, 4, 5), (99, 4900, 4901), (199, 19800, 19801)):
        cosd, R = Q(b, c), Q(c - 0)
        h = R * (1 - cosd) / cosd
        ok = ok and h * cosd / (1 - cosd) == R
    check("M8.2 dip formula R = h cos d/(1-cos d) inverts the geometry", ok, "3 Pythagorean dips")
    for k in (Q(1, 7), Q(1, 6)):
        check("M8.3 NEG uncorrected refraction k inflates small-dip R by 1/(1-k) [k=%s]" % k, 1 / (1 - k) - 1 == k / (1 - k), "bias=+%s" % (k / (1 - k)))
    ok = True
    for _ in range(40):
        s, L, f, a = Q(g.i(20, 90)), Q(g.i(200, 900)), Q(g.i(1, 30)), Q(g.i(1, 9), 7)
        img, blur = s * f / L, a * (L + f) / L
        y1 = lambda ys, u: u + (u - ys) * f / L
        ok = ok and y1(Q(0), a / 2) - y1(Q(0), -a / 2) == blur and y1(Q(0), Q(0)) - y1(s, Q(0)) == img
        ok = ok and ((blur == img) == (a / s == f / (L + f)))
    check("M8.4 pinhole: blur a(L+f)/L, image s f/L; equal iff a/s = f/(L+f)", ok, "40 geometries")
    ok = True
    for c in (Q(4), Q(9, 25)):
        r = {Q(4): Q(2), Q(9, 25): Q(3, 5)}[c]
        f = lambda a: a * a + c * c / (a * a)
        ok = ok and f(r) == 2 * c and all(f(r * t) > f(r) for t in (Q(1, 2), Q(9, 10), Q(11, 10), Q(3)))
    check("M8.5 modern addition: with diffraction blur c/a the optimum is a^2=c", ok)
    ok = True
    for _ in range(40):
        c, w, b, e = Q(g.i(50, 90)), Q(g.i(1, 6)), Q(g.i(-9, 9), 5), Q(g.i(1, 9), 4)
        rd = lambda t: c - t * t + b
        rd2 = lambda t: c - t * t + e * t + b
        ok = ok and rd(-w) == rd(w) and rd2(e / 2 - w) == rd2(e / 2 + w)
        ok = ok and rd2(-w) != rd2(w)
    check("M8.6 equal-altitude pair: midpoint free of altitude bias b; declination drift e shifts it by e/2", ok, "40 cases")
    ok = True
    for _ in range(40):
        phi, eps, b1, b2 = (Q(g.i(1, 60), 3) for _ in range(4))
        ok = ok and ((90 - phi + eps + b1) - (90 - phi - eps + b2)) / 2 - eps == (b1 - b2) / 2
    check("M8.7 NEG instrument settling between solstices leaves (b1-b2)/2 in the obliquity", ok, "40 cases")
    h = 652 + Q(55, 1000)
    sx = sum((Q(d, 60 ** (i + 1)) for i, d in enumerate((59, 59, 49, 2, 28))), Q(0))
    Rb = h * sx / (1 - sx)
    lo, hi = Q(3141592653589793, 10 ** 15), Q(3141592653589794, 10 ** 15)

    def cosb(k):
        """Rational enclosure of cos(k arcminutes) from rational bounds on pi."""
        a, b = lo * k / 10800, hi * k / 10800
        return 1 - b * b / 2 + a ** 4 / 24 - b ** 6 / 720, 1 - a * a / 2 + b ** 4 / 24
    Rr = [[h * c / (1 - c) for c in cosb(k)] for k in (33, 34, 35)]
    check("M8.8 the sexagesimal sine 0;59,59,49,2,28 reproduces the stated radius 12851369.8 cubits",
          abs(Rb - Q(12851369845, 1000)) < 1, "integer part %d" % (Rb.numerator // Rb.denominator))
    check("M8.9 the correct cos 34' gives 13331728 cubits (rational enclosure)",
          all(r.numerator // r.denominator == 13331728 for r in Rr[1]), "both ends agree to the cubit")
    dn, up = Rr[2][1] / Rr[1][0] - 1, Rr[0][0] / Rr[1][1] - 1
    check("M8.10 conditioning: +1 arcmin of dip moves R by about -5.6%, -1 arcmin by about +6.2%",
          Q(-57, 1000) < dn < Q(-56, 1000) and Q(61, 1000) < up < Q(62, 1000))


# ---------------------------------------------------------------- classification
def blue(H, S, c):
    """min a^T S a s.t. H^T a = c (S PSD, maybe singular); None if infeasible."""
    m, n = len(H), len(H[0])
    if rank(T(H)) != rank([r + [Q(x)] for r, x in zip(T(H), c)]):
        return None
    K = [S[i] + H[i] for i in range(m)] + [T(H)[j] + [Q(0)] * n for j in range(n)]
    rhs = [Q(0)] * m + [Q(x) for x in c]
    R, piv = rref([r + [b] for r, b in zip(K, rhs)])
    if m + n in piv:
        raise ArithmeticError("KKT inconsistent")
    sol = [Q(0)] * (m + n)
    for i, p in enumerate(piv):
        sol[p] = R[i][-1]
    a = sol[:m]
    return quad(a, S, a)


def mi_pow(J, D):
    """D-th power of exp(I(X;Y)) as an exact rational; D*p must be integral."""
    px = [sum(r, Q(0)) for r in J]
    py = [sum(c, Q(0)) for c in zip(*J)]
    out = Q(1)
    for i, r in enumerate(J):
        for j, p in enumerate(r):
            if p:
                e = p * D
                if e.denominator != 1:
                    raise ValueError("denominator")
                out *= (p / (px[i] * py[j])) ** e.numerator
    return out


def cls():
    print("== C classification: recoverable vs irreversible")
    H = M([[1, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 0]])
    v = [0, 1, -1, 0]
    S = M([[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 1]])
    r = [blue(H, S, c) for c in ([1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1])]
    check("C.1 trichotomy: exact / finite-variance / unidentifiable functionals", r == [0, Q(2, 3), None, None],
          "x1:0, x2:2/3, x3:infeasible, x1+x3:infeasible")
    H = M([[1, 1], [0, 0], [1, -1]])
    vv = [1, 2, 1]
    S = mul(col(vv), [list(map(Q, vv))])
    check("C.2 rank-one structured noise of any size is removed exactly", blue(H, scal(10 ** 9, S), [1, 0]) == 0
          and blue(H, scal(10 ** 9, S), [0, 1]) == 0, "m=3 sensors, n=2, noise power 10^9")
    H = M([[1, 0], [0, 1]])
    S = scal(10 ** 6, M([[1, 1], [1, 1]]))
    check("C.3 common mode: difference exact, individual values stay at noise level", blue(H, S, [1, -1]) == 0
          and blue(H, S, [1, 0]) == 10 ** 6)
    H = M([[1, 2, 3], [2, 4, 6], [1, 0, 1]])
    k = null(H)[0]
    x1 = [Q(2), Q(-1), Q(5)]
    x2 = [a + 7 * b for a, b in zip(x1, k)]
    check("C.4 kernel witness: H x1 = H x2, x1 != x2", mul(H, col(x1)) == mul(H, col(x2)) and x1 != x2,
          "x1=%s x2=%s" % ([str(a) for a in x1], [str(a) for a in x2]))
    inS = [x for x in ([x1[i] + t * k[i] for i in range(3)] for t in (-x1[j] / k[j] for j in range(3)))]
    check("C.5 the fibre meets each coordinate plane: support prior must be stated to choose", len({tuple(x) for x in inS}) == 3)
    H1, Se = M([[1, 0]]), M([[Q(1, 4)]])
    un, co = M([[1, 0], [0, 1]]), M([[1, Q(4, 5)], [Q(4, 5), 1]])
    v = []
    for Sx in (un, co):
        W, _ = wiener(H1, Sx, Se)
        v.append(add(Sx, mul(W, H1, Sx), -1)[1][1])
    check("C.6 kernel coordinate: independent prior leaves var 1; correlated prior fills it in", v == [1, Q(61, 125)],
          "posterior var(x2)=%s, %s" % (v[0], v[1]))
    J = M([[Q(4, 12), Q(1, 12), Q(1, 12)], [Q(1, 12), Q(1, 12), Q(4, 12)]])
    full = mi_pow(J, 12)
    ok = full > 1
    for part in (((0,), (1, 2)), ((0, 1), (2,)), ((0, 2), (1,)), ((0, 1, 2),)):
        G = [[sum((r[j] for j in b), Q(0)) for b in part] for r in J]
        ok = ok and mi_pow(G, 12) < full
    J2 = M([[Q(4, 12), Q(2, 12), Q(1, 12), Q(0)], [Q(2, 12), Q(1, 12), Q(2, 12), Q(0)]])
    G2 = [[r[0] + r[1], r[2]] for r in J2]
    check("C.7 DPI strict for every lossy merge, equality for a sufficient statistic", ok and mi_pow(J2, 12) == mi_pow(G2, 12),
          "exp(12 I)=%s" % full)
    # X,N fair bits; Y=X^N; Z=N
    XY = M([[Q(1, 4), Q(1, 4)], [Q(1, 4), Q(1, 4)]])
    XZ = XY
    XYZ = [[Q(int((x ^ n) == y), 4) for y in (0, 1) for n in (0, 1)] for x in (0, 1)]
    check("C.8 dark-frame synergy: I(X;Y)=I(X;Z)=0 but I(X;Y,Z)=1 bit",
          mi_pow(XY, 4) == mi_pow(XZ, 4) == 1 and mi_pow(XYZ, 4) == 2 ** 4)
    ok, out = True, []
    for e in (Q(1), Q(1, 10), Q(1, 1000)):
        s2, n2 = Q(1), Q(100)
        a = s2 * n2 / (s2 + n2)
        S = M([[s2 + n2, n2], [n2, n2 + e]])
        b = s2 - quad([s2, 0], inv(S), [s2, 0])
        neff = n2 * e / (n2 + e)
        ok = ok and b == s2 * neff / (s2 + neff) and b < a
        out.append("eps=%s:%s" % (e, b))
    check("C.9 Gaussian dark frame: residual noise = harmonic combination n2*eps/(n2+eps)", ok, "no dark:%s ; " % a + "; ".join(out))

    def cheb(c, N):
        t = [Q(1), c]
        while len(t) < N:
            t.append(2 * c * t[-1] - t[-2])
        return t
    a, b = cheb(Q(3, 5), 24), cheb(Q(-3, 5), 24)
    check("C.10 aliasing: cos(n th) and cos(n(pi-th)) agree on every even sample, differ on odd",
          a[::2] == b[::2] and all(x == -y and x != 0 for x, y in zip(a[1::2], b[1::2])), "cos th=3/5, 24 samples")
    s2, sg = Q(3), Q(12)
    ok = all(1 / (1 / s2 + n / sg) == s2 * sg / (sg + n * s2) for n in range(1, 30))
    b2 = Q(2)
    fl = [1 / (1 / s2 + 1 / (b2 + sg / n)) for n in (1, 10, 100, 10 ** 4)]
    lim = s2 * b2 / (s2 + b2)
    check("C.11 white noise averages down as 1/n; a common bias b leaves an exact floor", ok
          and all(x > y > lim for x, y in zip(fl, fl[1:])), "floor=%s" % lim)
    g = LCG(12)
    ok = True
    for _ in range(60):
        nu = [Q(g.i(1, 40), 3) for _ in range(4)]
        av, sx = sum(nu) / 4, Q(g.i(1, 9))
        pr = Q(1)
        for v in nu:
            pr *= 1 + sx / v
        iso = (1 + sx / av) ** 4
        ok = ok and pr >= iso and ((pr == iso) == (len(set(nu)) == 1))
    check("C.12 at fixed noise power, isotropic noise minimizes prod(1+s^2/nu_i)=exp(2I)", ok, "60 spectra, isotropic signal")


def audit():
    print("== SELF-AUDIT of this source")
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    nodes = list(ast.walk(tree))
    asserts = sum(isinstance(n, ast.Assert) for n in nodes)
    floats = sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes)
    calls = sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float" for n in nodes)
    check("A.1 no assert statements, no float literals, no float() calls", asserts == floats == calls == 0,
          "asserts=%d floats=%d calls=%d" % (asserts, floats, calls))


def main():
    for f in (m1, m2, m3, m4, m5, m6, m7, m8, cls, audit):
        f()
    bad = [t for t, ok in RESULTS if not ok]
    neg = sum(" NEG " in t for t, _ in RESULTS)
    print("TOTAL %d checks (%d negative controls), %d failed" % (len(RESULTS), neg, len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
