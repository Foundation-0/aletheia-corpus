#!/usr/bin/env python3
"""Exact-integer verifier: lower bound on the two-qubit Werner visibility v_c = 1/K_G(3).

Standard library only.  Every number is an int or a Fraction.  The lemma
numbers (L1..L9) refer to OPUS23_KG3_WERNER_REPORT.md.
"""
import ast
import gzip
import hashlib
import json
import multiprocessing
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path

RECORD_V = Q(69198527604950, 10**14)
RECORD_K = Q(1445117453523, 10**12)
KRIVINE = Q(17823, 10000)      # >= pi/(2 log(1+sqrt 2)), checked in check_krivine
PI_HI = Q(3141592653589793238462643383280, 10**30)
PI_LO = Q(3141592653589793238462643383279, 10**30)
QF, QC = 4, 24                 # fine and coarse Taylor orders
UNIT = 60                      # accumulated weights are integers in units 2^-60
CB, WB = 44, 40                # curve coefficients /2^44, mixture weights /2^40
TB = 64                        # trigonometric table scale
F, SL = 80, 180                # fixed point and slot width of the Chebyshev recurrence
T_ERR = Q(1, 2**47)            # total error of a tabulated inner product (L6)
# level: (bin width exponent, first bin, last bin) in the variable u = 1 - |t|
STDLIB = {"ast", "gzip", "hashlib", "json", "multiprocessing", "fractions", "math", "pathlib"}
LEVELS = ((20, 32769, 1048576), (24, 4096, 524304), (28, 0, 65536))
HIGH = (1 << 21) - 32768       # level 0 covers 32768 < bin < HIGH before folding
S1, S2, S3 = 100, 230, 390     # slots of the exact packed moments d, d e, d e^2, d e^3
NB = 80                        # bytes per packed bin



def need(ok, msg):
    if not ok:
        raise ValueError(msg)


# ---------- rational elementary bounds ----------
def up(x, bits=80):
    return Q(-((-x.numerator << bits) // x.denominator), 1 << bits)


def sqrt_up(x):
    return Q(isqrt((x.numerator << 160) // x.denominator) + 1, 1 << 80)


def sqrt_lo(x):
    return Q(isqrt((x.numerator << 160) // x.denominator), 1 << 80)


def exp_up(x):
    """Upper bound of e^x, x >= 0."""
    need(x >= 0, "exp_up domain")
    k = 0
    while x > Q(1, 2):
        x, k = x / 2, k + 1
    x = up(x, 200)
    s = t = Q(1)
    for j in range(1, 24):
        t = up(t * x / j, 200)
        s += t
    s += 2 * t
    for _ in range(k):
        s = up(s * s, 200)
    return s


def exp_lo(x):
    """Lower bound of e^x, x >= 0."""
    need(x >= 0, "exp_lo domain")
    k = 0
    while x > Q(1, 2):
        x, k = x / 2, k + 1
    s = t = Q(1)
    for j in range(1, 16):
        t = t * x / j
        s += t
    s = Q((s.numerator << 200) // s.denominator, 1 << 200)
    for _ in range(k):
        s = s * s
        s = Q((s.numerator << 200) // s.denominator, 1 << 200)
    return s


def check_krivine():
    """sinh(pi/(2 KRIVINE)) <= 1, hence KRIVINE >= pi/(2 asinh 1) >= K_G."""
    a = PI_HI / (2 * KRIVINE)
    e = exp_up(a)
    need((e - 1 / e) / 2 <= 1, "Krivine constant")


def check_pi():
    def atan_inv(n):
        s, j = Q(0), 0
        while j < 60:
            s += Q((-1)**j, (2 * j + 1) * n**(2 * j + 1))
            j += 1
        return s, Q(1, 121 * n**121)
    a, ea = atan_inv(5)
    b, eb = atan_inv(239)
    p, e = 16 * a - 4 * b, 16 * ea + 4 * eb
    need(PI_LO < p - e and p + e < PI_HI, "pi enclosure")


def taylor_rem(u, h, R, order, N):
    """L5: bound of the Taylor remainder at distance <= h from the real centre
    1-u for every polynomial bounded by e^{N eta} on Bernstein ellipses."""
    need(0 < h < R, "Taylor radius")
    if u > 0 and 2 * R <= min(u, 2 - u):
        eta = sqrt_up(2 * R * R / (u * (2 - u)))
    else:
        eta = sqrt_up(2 * R)
    x = h / R
    return up(exp_up(up(N * eta)) * up(x**order, 600) / (1 - x), 200)


# ---------- Legendre root ----------
def check_root(m, q):
    """P_m(q) <= 0 with 0 < q < 1, hence q <= r_m (L3). Exact integers."""
    need(0 < q < 1, "root range")
    X, D2 = q.numerator, q.denominator**2
    a, b = 1, X
    for k in range(2, m + 1):
        a, b = b, (2 * k - 1) * X * b - (k - 1)**2 * D2 * a
    need(b <= 0, "Legendre sign")


# ---------- curves ----------
def trig_table(M):
    """floor-type table of cos(pi r/M), 0<=r<2M, scale 2^TB, error < 2^-TB."""
    P = 160
    one = 1 << P
    x = ((PI_LO.numerator << P) // PI_LO.denominator) // M   # error < 2^-90
    c, s, t, j = 0, 0, one, 0
    while t:
        if j % 2 == 0:
            c += t if j % 4 == 0 else -t
        else:
            s += t if j % 4 == 1 else -t
        j += 1
        t = (t * x >> P) // j
    a, b, out = one, 0, []
    for _ in range(2 * M):
        out.append(a >> (P - TB))
        a, b = (a * c - b * s) >> P, (a * s + b * c) >> P
    need(abs(a - one) < 1 << (P - 74) and abs(b) < 1 << (P - 74), "trig closure")
    return out


def pack(vals, bits=128):
    n = bits // 8
    off = 1 << (bits - 1)
    raw = b"".join([(v + off).to_bytes(n, "little") for v in vals])
    return int.from_bytes(raw, "little") - off * ones(len(vals), bits)


ONES = {}


def ones(n, bits=128):
    if (n, bits) not in ONES:
        ONES[n, bits] = ((1 << (n * bits)) - 1) // ((1 << bits) - 1)
    return ONES[n, bits]


def unpack(v, n):
    off = 1 << 127
    w = memoryview((v + off * ones(n)).to_bytes(16 * n, "little")).cast("Q").tolist()
    return [(h << 64 | lo) - off for lo, h in zip(w[0::2], w[1::2])]


ROWS = {}


def near(x):
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def rows(M, K):
    if (M, K) not in ROWS:
        T = trig_table(M)
        L = 2 * M
        half = M // 2
        need(M % 2 == 0, "even M")
        out = []
        for i in range(K):
            k = 2 * i + 1
            c = [T[r % L] for r in range(0, k * M, k)]
            s = [T[(r - half) % L] for r in range(0, k * M, k)]
            out.append((k, pack(c), pack(s)))
        ROWS[M, K] = out
    return ROWS[M, K]


def curve_nodes(coef, M, eta, N):
    """Nodes of one curve and the constants of L4 (validity) and L7 (aliasing)."""
    K = len(coef[0]) // 2
    need(len(coef) == 3 and all(len(c) == 2 * K for c in coef), "curve shape")
    need(0 < eta < Q(1, 10), "strip")
    hyp, load = [], Q(0)
    for i in range(K):
        z = (2 * i + 1) * eta
        e, f = exp_up(z), exp_lo(z)
        hyp.append(((e + 1 / f) / 2, (e - 1 / e) / 2))
        load += (2 * i + 1) * e * sum(abs(c[2 * i]) + abs(c[2 * i + 1]) + 2 for c in coef)
    need(load < 1 << (126 - TB), "slot capacity of the packed nodes")
    R = rows(M, K)
    X, D = [], []
    for c in coef:
        x = d = 0
        for i, (k, rc, rs) in enumerate(R):
            a, b = c[2 * i], c[2 * i + 1]
            x += a * rc + b * rs
            d += (k * b) * rc - (k * a) * rs
        X.append([v >> (CB + TB - 70) for v in unpack(x, M)])
        D.append([v >> (CB + TB - 70) for v in unpack(d, M)])
    # real and imaginary part of the curve on the line Im s = eta (L7)
    U, V = [], []
    for c in coef:
        x = d = 0
        for i, (k, rc, rs) in enumerate(R):
            a, b = c[2 * i], c[2 * i + 1]
            ch, sh = hyp[i]
            x += near(a * ch) * rc + near(b * ch) * rs
            d += near(b * sh) * rc - near(a * sh) * rs
        U.append([v >> (CB + TB - 70) for v in unpack(x, M)])
        V.append([v >> (CB + TB - 70) for v in unpack(d, M)])
    # majorants of |coefficients| per frequency (Euclidean norm of l1 components)
    amp = []
    for i in range(K):
        s2 = sum(c[2 * i]**2 + c[2 * i + 1]**2 for c in coef)
        amp.append(Q(isqrt(s2) + 1, 1 << CB))
    S0 = sum(amp)
    S1 = sum((2 * i + 1) * a for i, a in enumerate(amp))
    S2 = sum((2 * i + 1)**2 * a for i, a in enumerate(amp))
    r1 = r2 = rp = Q(0)
    for i, a in enumerate(amp):
        z = (2 * i + 1) * eta
        e = exp_up(z)
        r1 += a * (hyp[i][0] - 1)                    # cosh - 1
        r2 += a * hyp[i][1]                          # sinh
        rp += a * (2 * i + 1) * e
        r1, r2, rp = up(r1), up(r2), up(rp)
    hs = up(PI_HI / (2 * M))                         # half of a node step
    tiny = Q(1, 2**50)
    dd = (4 * K - 2) * hs / 2                         # degree * step / 4
    need(dd <= Q(1, 2), "Riesz step")
    tan2 = up((dd / (1 - dd * dd / 2))**2)
    err = Q(8 * K, 1 << CB)                          # rounding of U, V at the nodes
    dJ = up(S0 * S2 * hs) + tiny                     # variation of X x X' to nearest node
    dX, dD = up(S1 * hs) + tiny, up(S2 * hs) + tiny
    s70 = 1 << 70
    pts, dpt = [], []
    crn, crd, crmax = 0, 1, 0
    lowest = n2min = 1 << 200
    n2max = d2max = 0
    flips = 0
    for i in range(M):
        x, y, z = X[0][i], X[1][i], X[2][i]
        a, b, c = D[0][i], D[1][i], D[2][i]
        n2 = x * x + y * y + z * z
        xd = x * a + y * b + z * c
        d2 = a * a + b * b + c * c
        r = isqrt(n2)
        # L4: longitude strictly increasing, step below a right angle
        need(Q(x * b - y * a, 1 << 140) > dJ, "curve is not a graph over longitude")
        need(Q(isqrt(x * x + y * y), s70) > 2 * dX, "curve meets the polar axis")
        x1, y1 = (X[0][i + 1], X[1][i + 1]) if i + 1 < M else (-X[0][0], -X[1][0])
        flips += (x > 0) != (x1 > 0)
        # L7: |U x V| <= tau0 (|U|^2-|V|^2) at the nodes of the line Im s = eta
        p0, p1, p2, q0, q1, q2 = U[0][i], U[1][i], U[2][i], V[0][i], V[1][i], V[2][i]
        uu, vv, uv = p0 * p0 + p1 * p1 + p2 * p2, q0 * q0 + q1 * q1 + q2 * q2, p0 * q0 + p1 * q1 + p2 * q2
        cr = isqrt(uu * vv - uv * uv) + 1
        if cr * crd > crn * (uu - vv):
            crn, crd = cr, uu - vv
            need(crd > 0, "strip too wide")
        lowest, crmax = min(lowest, uu - vv), max(crmax, cr)
        n2max, n2min, d2max = max(n2max, n2), min(n2min, n2), max(d2max, d2)
        nr = n2 * r
        pts.append(((x << 60) // r, (y << 60) // r, (z << 60) // r))
        dpt.append((((a * n2 - x * xd) << 56) // nr, ((b * n2 - y * xd) << 56) // nr, ((c * n2 - z * xd) << 56) // nr))
    need(flips == 1, "winding number")
    xmax, xmin = Q(isqrt(n2max) + 1, s70) + dX, Q(isqrt(n2min), s70) - dX
    speed = up((Q(isqrt(d2max) + 1, s70) + dD) / xmin)                 # |x'| <= |X'|/|X|
    need(speed < 4, "speed")
    need(xmin - r1 > r2, "square root is not analytic in the strip")
    s140 = 1 << 140
    slack = 4 * err * (xmax + r1 + r2 + 1)
    denlo = Q(lowest, s140) - slack - 2 * hs * (xmax + r1 + r2) * rp
    need(denlo > 0, "strip too wide")
    tau0 = up((Q(crn, crd) * Q(lowest, s140) + slack) / (Q(lowest, s140) - slack))
    B = (Q(crmax, s140) + slack) / (1 - 2 * dd * dd) + tau0 * (xmax + r1)**2
    tau = up(tau0 + up(B * tan2) / denlo)                              # L7, Riesz
    # |x'| <= |X'|(1+cosh 2tau)/sqrt(den);  cosh 2tau <= 1+4 tau^2 for 2tau<=1
    need(tau <= Q(1, 2), "tau range")
    sup = exp_up(up(N * tau)) * rp * (2 + 4 * tau * tau) / sqrt_lo(denlo)
    alias = up(2 * sup / (exp_lo(2 * M * eta) - 1), 120)
    mean = Q(sum(isqrt(a * a + b * b + c * c) + 1 for a, b, c in dpt), M << 56)
    return pts, dpt, speed, alias, mean


# ---------- binning ----------
def power_table():
    """(1, e0, ec^2, ec^3) for e0 = 2^16 h, ec = e0 + 2^15, indexed by the signed 16-bit h."""
    out = []
    for h in range(1 << 16):
        e = (h - (1 << 16) if h >> 15 else h) << 16
        c = e + (1 << 15)
        out.append(1 + (e << S1) + (c * c << S2) + (c**3 << S3))
    return out


def deposit(A, P1, D1, P2, D2, w):
    """L6: add w/(M1 M2) sum_ij d_ij (1, e, e^2, e^3) to the bin of u_ij = 1 - x_i.y_j.
    In e^2 and e^3 the low 16 bits of e are replaced by 2^15 (level 0 only)."""
    M1, M2 = len(P1), len(P2)
    MM = M1 * M2
    X = [pack([p[e] >> 4 for p in P1]) for e in range(3)]            # scale 2^56
    W = [pack([(d[e] * w >> 28) // MM for d in D1]) for e in range(3)]
    one = ones(M1)
    c0 = ((1 << 116) + (1 << 66)) * one                              # u = 1 - t + 2^-50
    hf = (1 << 95) * one
    nb = 16 * M1
    c, L1, L2 = A
    X0, X1, X2 = X
    W0, W1, W2 = W
    mass1 = mass2 = 0
    G = power_table()
    for (y0, y1, y2), (e0, e1, e2) in zip(P2, D2):
        U = c0 - (X0 * y0 + X1 * y1 + X2 * y2)
        bl = memoryview((U + hf).to_bytes(nb, "little")).cast("I")[3::4].tolist()
        mv = memoryview(U.to_bytes(nb, "little")).cast("H")
        ll = mv[4::8].tolist()
        el = mv[5::8].tolist()
        dl = memoryview((W0 * e0 + W1 * e1 + W2 * e2).to_bytes(nb, "little", signed=True)).cast("q")[1::2].tolist()
        for b, h, k, d in zip(bl, el, ll, dl):
            if 32768 < b < 2064384:
                c[b] += d * (G[h] + (k << 100))
            else:
                v = (b << 32) + ((h - 65536 if h >> 15 else h) << 16) + k
                if b > 1048576:
                    v = (1 << 53) - v
                    d = -d
                if v >= 1 << 40:
                    i = (v + (1 << 27)) >> 28
                    e = (v - (i << 28)) << 4
                    f = e * e
                    L1[i] += d * (1 + (e << 100) + (f << 230) + (f * e << 390))
                    mass1 += abs(d)
                else:
                    i = (v + (1 << 23)) >> 24
                    e = (v - (i << 24)) << 8
                    f = e * e
                    L2[i] += d * (1 + (e << 100) + (f << 230) + (f * e << 390))
                    mass2 += abs(d)
    return mass1, mass2


def pair_job(job):
    N, pairs = job
    A = [[0] * HIGH, [0] * (LEVELS[1][2] + 1), [0] * (LEVELS[2][2] + 1)]
    alias = mass = Q(0)
    m1 = m2 = cnt = 0
    for w, C in pairs:
        n = [curve_nodes(c["coef"], c["M"], Q(c["eta"][0], c["eta"][1]), N) for c in C]
        (P1, D1, s1, al1, g1), (P2, D2, s2, al2, g2) = n
        a, b = deposit(A, P1, D1, P2, D2, w)
        m1 += a
        m2 += b
        cnt += len(P1) * len(P2)
        alias += Q(w, 1 << WB) * (al1 * s2 + al2 * s1)
        mass += Q(w, 1 << WB) * g1 * g2
    raw = []
    for a in A:
        for i in range(0, len(a), 65536):      # offset keeps the packed sum nonnegative
            a[i:i + 65536] = [(x + BIAS).to_bytes(NB, "little") for x in a[i:i + 65536]]
        raw.append(b"".join(a))
    return raw, up(alias, 120), up(mass), m1, m2, cnt


BIAS = (1 << 96) + (1 << (S1 + 126)) + (1 << (S2 + 156)) + (1 << (S3 + 236))


def moments(raw):
    """Moments (sum d, d e, d e^2, d e^3) of consecutive bins; raw sums 4 biased workers."""
    o0, o1, o2, o3 = 1 << 98, 1 << 128, 1 << 158, 1 << 238
    k0, k1, k2 = (1 << S1) - 1, (1 << (S2 - S1)) - 1, (1 << (S3 - S2)) - 1
    m = ([], [], [], [])
    p0, p1, p2, p3 = [a.append for a in m]
    for i in range(0, len(raw), NB):
        x = int.from_bytes(raw[i:i + NB], "little")
        p0((x & k0) - o0)
        p1(((x >> S1) & k1) - o1)
        p2(((x >> S2) & k2) - o2)
        p3((x >> S3) - o3)
    return m


def cell_moments(lo, hi, raw, mirror):
    m = moments(raw)
    if mirror is not None:                     # odd degree: P(1-(2-u)) = -P(1-u)
        r = moments(mirror)
        for q in range(QF):
            r[q].reverse()
            sg = 1 if q % 2 else -1
            for i, x in enumerate(r[q]):
                if lo + i != 1048576:
                    m[q][i] += sg * x
    return m


# ---------- coarse cells and Chebyshev moments ----------
def cell_job(job):
    """L8: moments  sum_b Lambda_b(T_k), k odd <= N, for a list of cells."""
    N, cells = job
    J = (N + 1) // 2
    mu = [0] * J
    err = Q(0)
    off = ones(QC, SL) << (SL - 1)
    mask = ones(QC, SL) * ((1 << (SL - F)) - 1)
    offs = ones(QC, SL) << (SL - 1 - F)
    top = SL * (QC - 1)
    half = 1 << (SL - 1)
    smask = (1 << SL) - 1
    lowoff = ones(2 * QC, SL) << (SL - 1)
    for ex, lo, hi, raw, mirror in cells:
        m = cell_moments(lo, hi, raw, mirror)
        L = hi - lo + 4
        B = [2 * b - lo - hi for b in range(lo, hi + 1)]
        S = []
        for q in range(QF):
            v = m[q]
            s = [sum(v)]
            for _ in range(QC - 1 - q):
                v = [x * y for x, y in zip(v, B)]
                s.append(sum(v))
            S.append(s)
        mom = [sum(comb(j, q) * S[q][j - q] << (q + 32 * (QF - 1 - q)) for q in range(min(QF, j + 1))) // (L**j << 32 * (QF - 1)) for j in range(QC)]
        need(all(abs(x) < 1 << 72 for x in mom), "moment size")
        rev = sum(x << (SL * (QC - 1 - j)) for j, x in enumerate(mom))
        W = 1 << (ex + 1)                       # t = tn/W - (L/W) z
        tn = W - (lo + hi)
        sh = F - 2 * (ex + 1)
        a0 = (4 * tn * tn - 2 * W * W) << sh    # 4 t^2 - 2, exact in 2^-F
        a1 = (-8 * tn * L) << sh
        a2 = (4 * L * L) << sh
        cur = ((tn << F) >> (ex + 1)) - (((L << F) >> (ex + 1)) << SL)
        prv = cur
        for k in range(J):
            mu[k] += (((cur * rev + lowoff) >> top) & smask) - half
            y = a0 * cur + ((a1 * cur) << SL) + ((a2 * cur) << (2 * SL))
            cur, prv = (((y + off) >> F) & mask) - offs - prv, cur
    return mu


def cell_bounds(cells, N):
    """Coverage of every bin and the coarse remainder of L5/L8."""
    worst = [Q(0)] * 3
    rnd = Q(0)
    nxt = [lo for _, lo, _ in LEVELS]
    for l, lo, hi, rn, rd in cells:
        ex = LEVELS[l][0]
        need(lo == nxt[l] and lo <= hi, "cell coverage")
        nxt[l] = hi + 1
        L = hi - lo + 4
        u = Q(lo + hi, 1 << (ex + 1))
        h = Q(L, 1 << (ex + 1))
        worst[l] = max(worst[l], taylor_rem(u, h, h * Q(rn, rd), QC, N))
        if u > 0 and 2 * h <= min(u, 2 - u):
            eta = sqrt_up(2 * h * h / (u * (2 - u)))
        else:
            eta = sqrt_up(2 * h)
        rnd = max(rnd, exp_up(up(N * eta)))
    need(nxt == [hi + 1 for _, _, hi in LEVELS], "cell coverage end")
    need(rnd < 2**(SL - 2 * F - 6), "slot capacity")
    return worst, rnd


def legendre_from_chebyshev(mu, N):
    """L9: P_n = sum_j g_j g_{n-j} T_{|n-2j|}, g_j = C(2j,j)/4^j."""
    G = 90
    g = [1 << G]
    for j in range(1, N + 1):
        g.append(g[-1] * (2 * j - 1) // (2 * j))
    out = []
    for n in range(1, N + 1, 2):
        h = (n - 1) // 2
        s = 0
        for j in range(h + 1):
            s += g[j] * g[n - j] * mu[h - j]
        out.append(s >> (2 * G - 1))
    return out


def purity(path):
    """Every '/' in this file acts on Fractions; no float literal, no float(), no assert."""
    tree = ast.parse(path.read_text())
    div = 0
    for x in ast.walk(tree):
        need(not isinstance(x, ast.Assert), "assert statement")
        need(not (isinstance(x, ast.Constant) and type(x.value).__name__ in ("float", "complex")), "float literal")
        need(not (isinstance(x, ast.Name) and x.id in ("float", "complex")), "float name")
        if isinstance(x, (ast.Import, ast.ImportFrom)):
            names = [x.module] if isinstance(x, ast.ImportFrom) else [a.name for a in x.names]
            need(set(names) <= STDLIB, "import")
        div += isinstance(x, (ast.BinOp, ast.AugAssign)) and isinstance(x.op, ast.Div)
    return div


def exact(*xs):
    for x in xs:
        need(type(x) in (int, Q), "inexact number")


def conclude(cert, lam, alias, mass, m1, m2, cnt, worst, rnd):
    """Final inequality.  lam[k] = Lambda(P_{2k+1}) in units 2^-(UNIT+F)."""
    N, m = cert["N"], cert["m"]
    need(N == 2 * m - 3 and len(lam) == (N + 1) // 2, "degree")
    q = Q(*cert["root"])
    check_root(m, q)
    rad = [Q(*r) for r in cert["radii"]]
    ulp = Q(1, 1 << UNIT)
    M1, M2 = m1 * ulp + cnt * ulp, m2 * ulp + cnt * ulp
    need(mass + 4 * cnt * ulp < 2, "slot capacity of the packed moments")
    fine = [taylor_rem(Q(lo, 1 << ex) if l < 2 else Q(0), Q(1, 1 << (ex + 1)), rad[l], QF, N) for l, (ex, lo, _) in enumerate(LEVELS)]
    e = mass * fine[0] + M1 * fine[1] + M2 * fine[2]                     # fine Taylor
    e += Q(3, 2) * (mass * worst[0] + M1 * worst[1] + M2 * worst[2])    # coarse Taylor
    e += 4 * cnt * ulp                                                  # integer weights
    u0, u1 = Q(1, 1 << 5), Q(1, 1 << 12)
    s0, s1 = sqrt_lo(u0 * (2 - u0)) / 2, sqrt_lo(u1 * (2 - u1)) / 2
    e += T_ERR * (N * mass / s0 + N * M1 / s1 + N * N * M2)              # inner products
    # L6: |e^2 - ec^2| <= 2^-16 and |e^3 - ec^3| <= 2^-16 in bin widths, |e| <= 1/2
    x = N * Q(1, 1 << 20) / (2 * s0)
    e += mass * Q(1, 1 << 16) * (x * x + x**3)
    e += Q(1, 1 << 45) * mass                                           # node derivatives
    J = (N + 1) // 2
    ell = QC * rnd
    e += (mass + 4 * cnt * ulp) * ell * (J + 1)**2 * (QC + 4 * ell) * Q(1, 1 << F)   # recurrence
    e += len(cert["cells"]) * ell * ulp + Q(1, 1 << 40) * mass           # moments, g_j
    e = up(e) + up(alias)
    c = [Q(2 * n + 1, n * (n + 1)) * Q(lam[n // 2], 1 << (UNIT + F)) for n in range(1, N + 1, 2)]
    d = [Q(2 * n + 1, n * (n + 1)) * e for n in range(1, N + 1, 2)]
    c1 = c[0] - d[0]
    tail = up(sum(up(abs(x) + y) for x, y in zip(c[1:], d[1:])))
    exact(e, c1, tail, q)
    need(c1 > 0, "first coefficient")
    v = q * c1 / (1 + KRIVINE * tail)
    claim = Q(*cert["v_cert"])
    need(v >= claim, "claimed bound exceeds the certified one")
    need(claim > RECORD_V, "record in v")
    need(1 / claim < RECORD_K, "record in K")
    return v, c1, tail, e, q, claim


def load(path):
    raw = gzip.decompress(path.read_bytes())
    return json.loads(raw), hashlib.sha256(raw).hexdigest()


def structure(cert):
    need(set(cert) == {"N", "m", "root", "radii", "cells", "pairs", "v_cert"}, "keys")
    need(sum(p[0] for p in cert["pairs"]) == 1 << WB and all(type(p[0]) is int and p[0] > 0 for p in cert["pairs"]), "weights")
    need(all(len(p[1]) == 2 for p in cert["pairs"]), "pair")
    for p in cert["pairs"]:
        for c in p[1]:
            need(set(c) == {"coef", "M", "eta"} and all(type(x) is int for r in c["coef"] for x in r), "curve data")


def dec(x, n):
    s = (abs(x.numerator) * 10**n) // x.denominator
    return ("-" if x < 0 else "") + str(s // 10**n) + "." + str(s % 10**n).zfill(n)


def split(pairs, k):
    """Balanced deterministic split; pairs with equal node counts stay together."""
    bins = [[0, []] for _ in range(k)]
    for p in sorted(pairs, key=lambda p: (-p[1][0]["M"] * p[1][1]["M"], p[0])):
        b = min(bins, key=lambda b: b[0])
        b[0] += p[1][0]["M"] * p[1][1]["M"]
        b[1].append(p)
    return [b[1] for b in bins]


def tick(name):
    """Hook for external timing; does nothing here."""


def analyse(cert, workers=4):
    N = cert["N"]
    tick("start")
    with multiprocessing.get_context("fork").Pool(workers) as pool:
        worst, rnd = cell_bounds(cert["cells"], N)
        res = pool.map(pair_job, [(N, p) for p in split(cert["pairs"], 4)], 1)
        tick("binned")
        lev = []
        for l in range(3):
            n = len(res[0][0][l])
            need(all(len(r[0][l]) == n for r in res), "bin arrays")
            lev.append(sum(int.from_bytes(r[0][l], "little") for r in res).to_bytes(n, "little"))
        cells = []
        for l, lo, hi, _, _ in cert["cells"]:
            mir = lev[0][((1 << 21) - hi) * NB:((1 << 21) - lo + 1) * NB] if l == 0 else None
            cells.append((LEVELS[l][0], lo, hi, lev[l][lo * NB:(hi + 1) * NB], mir))
        tick("merged")
        parts = pool.map(cell_job, [(N, cells[i::16]) for i in range(16)], 1)
    tick("cells")
    mu = [sum(x) for x in zip(*parts)]
    lam = legendre_from_chebyshev(mu, N)
    return (lam, sum(r[1] for r in res), sum(r[2] for r in res), sum(r[3] for r in res), sum(r[4] for r in res), sum(r[5] for r in res), worst, rnd)


def main():
    here = Path(__file__).resolve()
    div = purity(here)
    check_pi()
    check_krivine()
    cert, digest = load(here.parent / "kg3_certificate.json.gz")
    structure(cert)
    data = analyse(cert)
    v, c1, tail, e, q, claim = conclude(cert, *data)
    exact(*data[0], *data[1:6], *data[6], data[7])
    print("certificate sha256      ", digest)
    print("exact division sites    ", div)
    print("pairs, N, m             ", len(cert["pairs"]), cert["N"], cert["m"])
    print("node products           ", data[5])
    print("Legendre root bound q   ", dec(q, 15))
    print("c_1 lower bound         ", dec(c1, 15))
    print("sum |c_n| upper bound   ", dec(tail, 15))
    print("uniform functional error", dec(e, 15))
    print("aliasing part           ", dec(data[1], 18))
    print("v_c lower bound         ", dec(v, 15))
    print("claimed v_cert          ", claim)
    print("K_G(3) <= 1/v_cert      ", 1 / claim, "<", dec(1 / claim + Q(1, 10**15), 15))
    print("margin over v record    ", dec(claim - RECORD_V, 15))
    print("margin under K record   ", dec(RECORD_K - 1 / claim, 15))
    print("VERIFIED")


if __name__ == "__main__":
    main()
