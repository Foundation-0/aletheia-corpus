#!/usr/bin/env python3
"""Zero-shared-code independent recheck of the blinded spherical-code package.

Imports NOTHING from the candidate. Pure standard library, exact int/Fraction
arithmetic only (no float anywhere in the proof path).

Independent design choices (deliberately different from the candidate):
  * polynomials are expanded in the ORDINARY MONOMIAL basis u^a v^b t^c
    (candidate: Chebyshev tensor basis with product-linearisation);
  * Gegenbauer polynomials come from the explicit closed-form
    Pochhammer sum  C_k^lam(x)/C_k^lam(1)  (candidate: 3-term recurrence);
  * Q_k = sum_m c_{k-2m} X^{k-2m} Y^m  built directly from the explicit
    coefficients (candidate: homogenised recurrence);
  * the permutation average R is applied ONCE at the very end by checking that
    every S3-orbit of monomial exponents has zero coefficient sum;
  * 3H(x,x,1) and H(1,1,1) are obtained by SUBSTITUTING into the full
    trivariate H (candidate: closed-form diagonal formula);
  * PSD is checked by rational (Fraction) LDL^T with Schur complements
    (candidate: fraction-free integer Bareiss);
  * the LP tail uses an exact rational upper bound r >= sqrt(E) (r^2 >= E is
    checked exactly) and is attempted at every degree (candidate: isqrt every 8).
"""
import hashlib
import json
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from itertools import combinations, permutations

SNAP = os.path.join(os.path.expanduser("~"), ".cache", "aletheia-snaps",
                    "spherical_codes_blinded_r1")


class Bad(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Bad(msg)


# ---------------------------------------------------------------- JSON / parsing
def strict_load(path):
    with open(path, "rb") as fh:
        raw = fh.read()

    def hook(pairs):
        out = {}
        for k, v in pairs:
            need(k not in out, "duplicate key " + k)
            out[k] = v
        return out

    def nofloat(tok):
        raise Bad("non-integer numeric token " + tok)

    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=hook,
                     parse_float=nofloat, parse_constant=nofloat)
    return obj, raw


def rat(x):
    need(type(x) is str, "rational must be a JSON string")
    q = Fr(x)
    need(str(q) == x, "noncanonical rational " + x)
    return q


def sym_lower(rows, n):
    need(type(rows) is list and len(rows) == n, "matrix row count")
    M = [[None] * n for _ in range(n)]
    for i, row in enumerate(rows):
        need(type(row) is list and len(row) == i + 1, "lower-triangle row length")
        for j, x in enumerate(row):
            M[i][j] = M[j][i] = rat(x)
    return M


# ---------------------------------------------------------------- exact PSD (rational LDL^T)
def psd(M):
    n = len(M)
    A = [list(r) for r in M]
    for k in range(n):
        p = A[k][k]
        if p < 0:
            return False
        if p == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        rk = A[k]
        for i in range(k + 1, n):
            f = A[i][k] / p
            if f:
                Ai = A[i]
                for j in range(k + 1, n):
                    Ai[j] -= f * rk[j]
    return True


# ---------------------------------------------------------------- univariate pieces
def cheb_list(N):
    T = [[1], [0, 1]]
    for _ in range(2, N + 1):
        a = [0] + [2 * c for c in T[-1]]
        b = T[-2] + [0] * (len(a) - len(T[-2]))
        T.append([x - y for x, y in zip(a, b)])
    return T


CH = cheb_list(80)


def poch(a, n):
    r = Fr(1)
    for i in range(n):
        r *= a + i
    return r


def gegen_explicit(n, k):
    """Coefficient list of P_k^{(n)}(x) normalised to P_k(1)=1 (explicit sum)."""
    if n == 2:
        return [Fr(c) for c in CH[k]]
    lam = Fr(n - 2, 2)
    co = [Fr(0)] * (k + 1)
    for m in range(k // 2 + 1):
        co[k - 2 * m] = (-1) ** m * poch(lam, k - m) / (math.factorial(m) * math.factorial(k - 2 * m)) * 2 ** (k - 2 * m)
    one = sum(co)
    need(one == poch(2 * lam, k) / math.factorial(k), "C_k(1) closed form")
    return [c / one for c in co]


def uni_eval(co, x):
    r = 0
    for c in reversed(co):
        r = r * x + c
    return r


def uadd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def umul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def utrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


# ---------------------------------------------------------------- trivariate monomial polys
def tadd(acc, p, c=1):
    for k, v in p.items():
        acc[k] = acc.get(k, 0) + c * v


def tmul(p, q):
    out = {}
    for (a, b, c), x in p.items():
        for (d, e, f), y in q.items():
            k = (a + d, b + e, c + f)
            out[k] = out.get(k, 0) + x * y
    return out


def tclean(p):
    return {k: v for k, v in p.items() if v}


_TT = {}


def tensor(a, b, c):
    """Monomial expansion of T_a(u) T_b(v) T_c(t)."""
    key = (a, b, c)
    if key not in _TT:
        out = {}
        for i, x in enumerate(CH[a]):
            if x:
                for j, y in enumerate(CH[b]):
                    if y:
                        for k, z in enumerate(CH[c]):
                            if z:
                                out[(i, j, k)] = x * y * z
        _TT[key] = out
    return _TT[key]


_EVC = {}


def teval(p, pt):
    """Exact evaluation of a trivariate monomial dict at a rational point,
    done in integers: clear the point's common denominator q and the
    polynomial's coefficient denominator, then divide once."""
    key = id(p)
    ent = _EVC.get(key)
    if ent is None or ent[0] is not p:
        den = 1
        for c in p.values():
            den = math.lcm(den, Fr(c).denominator)
        items = [(a, b, e, int(Fr(c) * den)) for (a, b, e), c in p.items()]
        deg = max((a + b + e for a, b, e, _ in items), default=0)
        ent = (p, den, items, deg)
        _EVC[key] = ent
    _, den, items, deg = ent
    u, v, t = (Fr(x) for x in pt)
    q = math.lcm(u.denominator, v.denominator, t.denominator)
    A, B, C = int(u * q), int(v * q), int(t * q)
    pa, pb, pc, pq = [1], [1], [1], [1]
    for _ in range(deg):
        pa.append(pa[-1] * A)
        pb.append(pb[-1] * B)
        pc.append(pc[-1] * C)
        pq.append(pq[-1] * q)
    tot = 0
    for a, b, e, c in items:
        tot += c * pa[a] * pb[b] * pc[e] * pq[deg - a - b - e]
    return Fr(tot, den * pq[deg])


def orbit_sums(p):
    s = {}
    for k, v in p.items():
        kk = tuple(sorted(k))
        s[kk] = s.get(kk, 0) + v
    return {k: v for k, v in s.items() if v}


def symmetrize(p):
    out = {}
    for k, v in p.items():
        for perm in permutations(range(3)):
            kk = (k[perm[0]], k[perm[1]], k[perm[2]])
            out[kk] = out.get(kk, 0) + Fr(v) / 6
    return tclean(out)


def int_scale(values):
    den = 1
    for v in values:
        den = math.lcm(den, Fr(v).denominator)
    return den


def quad_form(G, Z):
    """z^T G z in monomials, G Fraction matrix, Z list of monomial dicts."""
    n = len(Z)
    gden = int_scale(x for r in G for x in r)
    zden = int_scale(v for z in Z for v in z.values())
    Gi = [[int(x * gden) for x in r] for r in G]
    Zi = [{k: int(v * zden) for k, v in z.items()} for z in Z]
    q = {}
    for i in range(n):
        w = {}
        row = Gi[i]
        for j in range(n):
            g = row[j]
            if g:
                for k, v in Zi[j].items():
                    w[k] = w.get(k, 0) + g * v
        for (a, b, c), x in Zi[i].items():
            for (d, e, f), y in w.items():
                if y:
                    kk = (a + d, b + e, c + f)
                    q[kk] = q.get(kk, 0) + x * y
    div = gden * zden * zden
    return {k: Fr(v, div) for k, v in q.items() if v}


# ---------------------------------------------------------------- certificate semantics (from REPORT text)
def sorted_triples(r):
    for a in range(r + 1):
        for b in range(a, r + 1):
            for c in range(b, r + 1):
                if a + b + c <= r:
                    yield a, b, c


def swap(p):
    return (p[1], p[0], p[2])


def basis_tensor(r, mode):
    """REPORT 'precise basis rules'. Returns list of {tensor index: coeff}."""
    out = []
    for a, b, c in sorted_triples(r):
        p = [(a, b, c), (b, c, a), (c, a, b)]
        if mode == 0:
            el = {}
            for q in p + [swap(x) for x in p]:
                el[q] = 1
            out.append(el)
        elif a < b < c:
            d = []
            for x in p:
                d.append({x: 1, swap(x): -1})
            if mode == 1:
                el = {}
                for e in d:
                    tadd(el, e)
                out.append(tclean(el))
            else:
                for e in d[1:]:
                    el = dict(d[0])
                    tadd(el, e, -1)
                    out.append(tclean(el))
        elif mode == 2 and len({a, b, c}) == 2:
            out.append({(a, c, b): 1, (c, a, b): -1})
    return out


def tensor_to_mono(el):
    out = {}
    for (a, b, c), w in el.items():
        tadd(out, tensor(a, b, c), w)
    return tclean(out)


DEPTH = [0, 1, 2, 3, 2]


def blocks(D, style, s):
    res = []
    for l, dep in enumerate(DEPTH):
        r = D - dep
        if r < 0:
            continue
        for m in range(3):
            els = [tensor_to_mono(e) for e in basis_tensor(r, m)]
            if style == "contact" and m == 0 and l in (0, 4):
                els = els[1:]
                shifted = []
                for e in els:
                    val = teval(e, (s, s, s))
                    e2 = dict(e)
                    e2[(0, 0, 0)] = e2.get((0, 0, 0), 0) - val
                    shifted.append(tclean(e2))
                els = shifted
            if els:
                res.append(("G%d%d" % (l, m), l, els))
    return res


def localizers(s):
    def h(idx):
        e = [0, 0, 0]
        e[idx] = 1
        x = tuple(e)
        e2 = tuple(2 * i for i in e)
        return tclean({(0, 0, 0): s, x: s - 1, e2: -1})  # (s-x)(1+x)
    hs = [h(0), h(1), h(2)]
    one = {(0, 0, 0): 1}
    L1 = {}
    for x in hs:
        tadd(L1, x)
    L2 = {}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        tadd(L2, tmul(hs[i], hs[j]))
    L3 = tmul(tmul(hs[0], hs[1]), hs[2])
    g = {(0, 0, 0): 1, (1, 1, 1): 2, (2, 0, 0): -1, (0, 2, 0): -1, (0, 0, 2): -1}
    return [one, tclean(L1), tclean(L2), tclean(L3), g]


def build_Q(n, D):
    """Q_k(u,v,t) = sum_m c_{k-2m} X^{k-2m} Y^m with explicit Gegenbauer of dim n."""
    X = {(0, 0, 1): 1, (1, 1, 0): -1}
    Y = {(0, 0, 0): 1, (2, 0, 0): -1, (0, 2, 0): -1, (2, 2, 0): 1}
    Xp = [{(0, 0, 0): 1}]
    Yp = [{(0, 0, 0): 1}]
    for _ in range(D):
        Xp.append(tmul(Xp[-1], X))
        Yp.append(tmul(Yp[-1], Y))
    Qs = []
    for k in range(D + 1):
        co = gegen_explicit(n, k)
        q = {}
        for m in range(k // 2 + 1):
            c = co[k - 2 * m]
            if c:
                tadd(q, tmul(Xp[k - 2 * m], Yp[m]), c)
        Qs.append(tclean(q))
    return Qs


def build_Hraw(d, D, F):
    Qs = build_Q(d - 1, D)
    H = {}
    for k in range(D + 1):
        Fk = F[k]
        n = len(Fk)
        A = {}
        for i in range(n):
            ri = [0]
            for j in range(n):
                if Fk[i][j]:
                    ri = uadd(ri, [Fk[i][j] * c for c in CH[j]])
            for p, x in enumerate(CH[i]):
                if x:
                    for q, y in enumerate(ri):
                        if y:
                            A[(p, q, 0)] = A.get((p, q, 0), 0) + x * y
        A = tclean(A)
        if A:
            tadd(H, tmul(A, Qs[k]))
    return tclean(H)


def subst_uni(p, which):
    """Substitute a pattern like ('x','x',1) into trivariate p -> univariate coeff list."""
    out = {}
    for (a, b, c), v in p.items():
        e = 0
        for exp, w in zip((a, b, c), which):
            if w == "x":
                e += exp
        out[e] = out.get(e, 0) + v
    n = max(out) + 1 if out else 1
    return [out.get(i, 0) for i in range(n)]


# ---------------------------------------------------------------- exact code helpers
def stereo_points(chart, d):
    R = 10 ** 14
    pts = []
    for row in chart:
        need(type(row) is list and len(row) == d and row[0] in (1, -1), "chart row")
        eps, p = row[0], row[1:]
        need(all(type(x) is int for x in p), "chart ints")
        pp = sum(x * x for x in p)
        den = R * R + pp
        v = [Fr(2 * R * x, den) for x in p] + [Fr(eps * (R * R - pp), den)]
        need(sum(x * x for x in v) == 1, "stereographic point not unit")
        pts.append(v)
    return pts


def gram(pts):
    return [[sum(a * b for a, b in zip(x, y)) for y in pts] for x in pts]


def cell24():
    V = []
    for i, j in combinations(range(4), 2):
        for a in (1, -1):
            for b in (1, -1):
                x = [0] * 4
                x[i], x[j] = a, b
                V.append(x)
    return [[Fr(c) for c in x] for x in V], 2  # squared norm 2


def e8():
    V = []
    for i, j in combinations(range(8), 2):
        for a in (2, -2):
            for b in (2, -2):
                x = [0] * 8
                x[i], x[j] = a, b
                V.append(x)
    for m in range(256):
        x = [1 - 2 * ((m >> i) & 1) for i in range(8)]
        if x.count(-1) % 2 == 0:
            V.append(x)
    need(len(V) == 240 and len(set(map(tuple, V))) == 240, "E8 count")
    return V, 8


def cross_polytope(d):
    pts = []
    for i in range(d):
        for sg in (1, -1):
            x = [Fr(0)] * d
            x[i] = Fr(sg)
            pts.append(x)
    return pts


def rand_rational_sphere(d, M, seed):
    st = [seed]

    def nxt():
        st[0] = (st[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return st[0] >> 33

    pts = []
    for _ in range(M):
        p = [Fr(int(nxt() % 41) - 20, int(nxt() % 9) + 1) for _ in range(d - 1)]
        pp = sum(x * x for x in p)
        pts.append([2 * x / (1 + pp) for x in p] + [(pp - 1) / (pp + 1)])
    return pts


class QS5:
    """a + b*sqrt5 with rational a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, QS5) else QS5(o)
        return QS5(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, QS5) else QS5(o)
        return QS5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def __pow__(self, n):
        r = QS5(1)
        for _ in range(n):
            r = r * self
        return r

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        # opposite signs: compare a^2 with 5 b^2
        if a * a > 5 * b * b:
            return 1 if a > 0 else -1
        if a * a < 5 * b * b:
            return 1 if b > 0 else -1
        return 0

    def key(self):
        return (self.a, self.b)


# ---------------------------------------------------------------- per-certificate check
def check_cert(name, row, lp_rows, charts):
    lines = []
    o, raw = strict_load(os.path.join(SNAP, "certificates", name + ".json"))
    need(set(o) == set("id d s N D style a B F P G patch U floor".split()), "fields")
    need(o["id"] == name, "id binding")
    d, D, N, style = o["d"], o["D"], o["N"], o["style"]
    need(type(d) is int and 3 <= d <= 8 and type(D) is int and 0 <= D <= 16 and type(N) is int, "ints")
    s = rat(o["s"])
    need(-1 < s < 1, "s range")
    need(style in ("lp", "bv", "contact"), "style " + str(style))
    a = [rat(x) for x in o["a"]]
    L = len(a)
    need(L >= 1 and L % 2 == 0 and all(x >= 0 for x in a), "pair coefficients")
    B = sym_lower(o["B"], 2)
    need(type(o["F"]) is list and len(o["F"]) == D + 1, "F count")
    F = [sym_lower(o["F"][k], D + 1 - k) for k in range(D + 1)]
    r = max(D, L // 2)
    need(type(o["P"]) is list and len(o["P"]) == 2, "P count")
    P0 = sym_lower(o["P"][0], r + 1)
    P1 = sym_lower(o["P"][1], r)
    U = rat(o["U"])
    floor = o["floor"]
    need(type(floor) is int, "floor int")
    # portfolio binding
    need([d, o["s"], N, D, L, style, o["U"], floor] == row, "portfolio row mismatch")

    # ---- PSD of every block
    nblocks = 0
    for nm, M in [("B", B), ("P0", P0), ("P1", P1)] + [("F%d" % k, F[k]) for k in range(D + 1)]:
        need(psd(M), "not PSD: " + nm)
        nblocks += 1
    if style == "lp":
        need(D == 0 and o["G"] == {} and o["patch"] == [], "lp specialisation")
        need(all(x == 0 for rr in B for x in rr) and F[0][0][0] == 0, "lp has zero B,F")
        blk = []
    else:
        blk = blocks(D, style, s)
        need(type(o["G"]) is dict and set(o["G"]) == {b[0] for b in blk}, "G key set")
    Gm = {}
    for key, l, els in blk:
        M = sym_lower(o["G"][key], len(els))
        need(psd(M), "not PSD: " + key)
        Gm[key] = M
        nblocks += 1

    # ---- trivariate H (raw, unsymmetrised) and f2 from the BV definition
    Hraw = build_Hraw(d, D, F)
    b11, b12, b22 = B[0][0], B[0][1], B[1][1]
    pairP = [Fr(0)]
    for j in range(1, L + 1):
        pairP = uadd(pairP, [a[j - 1] * c for c in gegen_explicit(d, j)])
    threeH = [Fr(0)]
    for pat in (("x", "x", 1), ("x", 1, "x"), (1, "x", "x")):
        threeH = uadd(threeH, subst_uni(Hraw, pat))
    f2 = uadd(uadd([1 + 2 * b12 + b22], pairP), threeH)
    f2 = utrim(f2)
    # objective from definition: H(1,1,1)
    H111 = sum(Hraw.values()) if Hraw else 0
    Umine = 1 + sum(a) + b11 + H111
    need(Umine == U, "objective mismatch: %s vs %s" % (Umine, U))
    need(floor == U.numerator // U.denominator, "floor mismatch")
    need(N == 0 or N == floor + 1, "N binding")

    # ---- pair identity: f2 + z^T P0 z + h z^T P1 z == 0 (monomials in x)
    def uquad(P, m):
        out = [Fr(0)]
        for i in range(m + 1):
            for j in range(m + 1):
                if P[i][j]:
                    out = uadd(out, [P[i][j] * c for c in umul(CH[i], CH[j])])
        return out
    hx = [s, s - 1, Fr(-1)]
    sos2 = uadd(uquad(P0, r), umul(hx, uquad(P1, r - 1)))
    need(not utrim(uadd(f2, sos2)), "PAIR IDENTITY FAILS")

    # ---- triangle identity: R( b22 + Hraw + sum_l loc_l q_l + corr ) == 0
    total = dict(Hraw)
    tadd(total, {(0, 0, 0): b22})
    loc = localizers(s)
    for key, l, els in blk:
        q = quad_form(Gm[key], els)
        tadd(total, tmul(q, loc[l]))
    patch = o["patch"]
    need(type(patch) is list, "patch list")
    corr = {}
    seen = set()
    for ent in patch:
        need(type(ent) is list and len(ent) == 4, "patch entry")
        i, j, k = ent[:3]
        need(all(type(x) is int and 0 <= x <= 2 * D for x in (i, j, k)), "patch index")
        need((i, j, k) not in seen, "patch duplicate")
        seen.add((i, j, k))
        w = rat(ent[3])
        need(w != 0, "zero patch")
        if (i, j, k) == (0, 0, 0):
            need(w > 0, "negative constant patch")
            tadd(corr, {(0, 0, 0): w})
        else:
            tadd(corr, {(0, 0, 0): abs(w)})
            tadd(corr, tensor(i, j, k), w)
    corr = tclean(corr)
    if style == "contact":
        corr = tmul(corr, {(0, 0, 0): s, (1, 0, 0): -1})
    tadd(total, corr)
    resid = orbit_sums(tclean(total))
    need(not resid, "TRIANGLE IDENTITY FAILS (%d orbits nonzero)" % len(resid))
    lines.append("CERT %s d=%d s=%s D=%d L=%d style=%s blocks_psd=%d patch=%d U=%s floor=%d "
                 "pair_identity=EXACT triangle_identity=EXACT objective=EXACT"
                 % (name, d, o["s"], D, L, style, nblocks, len(patch), o["U"], floor))

    # ---- point evaluations
    Hs = symmetrize(Hraw)  # R(Hraw) expanded

    def f3(pt):
        return b22 + teval(Hs, pt)

    def f2v(x):
        return uni_eval(f2, x)

    def H(pt):
        return teval(Hs, pt)

    def ingamma(pt):
        u, v, t = pt
        return max(pt) <= s and min(pt) >= -1 and 1 + 2 * u * v * t - u * u - v * v - t * t >= 0

    viol = 0
    # pair grid
    grid = [Fr(-1) + (s + 1) * Fr(i, 400) for i in range(401)]
    for x in grid:
        if f2v(x) > 0:
            viol += 1
    # triple test points: boundary + Pythagorean g=0 + LCG interior
    fixed = [(s, s, s), (s, s, 2 * s * s - 1), (Fr(-1), Fr(0), Fr(0)), (Fr(-1), s, -s),
             (Fr(-1), -s, s), (Fr(0), Fr(0), Fr(0)), (-s, -s, -s)]
    # (-s,-s,-s) has Gram determinant 1-3s^2-2s^3 < 0 when s > 1/2: keep only domain points
    pts = [p for p in fixed if ingamma(p)]
    for m in range(1, 40):
        for nn in range(1, 12):
            ca, sa = Fr(1 - Fr(m, 13) ** 2) / (1 + Fr(m, 13) ** 2), 2 * Fr(m, 13) / (1 + Fr(m, 13) ** 2)
            cb, sb = Fr(1 - Fr(nn, 7) ** 2) / (1 + Fr(nn, 7) ** 2), 2 * Fr(nn, 7) / (1 + Fr(nn, 7) ** 2)
            for t in (ca * cb - sa * sb, ca * cb + sa * sb):
                p = (ca, cb, t)
                if ingamma(p):
                    pts.append(p)
    st = [12345 + 7 * len(name)]
    cnt = 0
    while cnt < 150:
        vals = []
        for _ in range(3):
            st[0] = (st[0] * 1103515245 + 12345) % (1 << 31)
            vals.append(Fr(st[0] % 2001 - 1000, 1000))
        p = tuple(vals)
        if ingamma(p):
            pts.append(p)
            cnt += 1
    ntrip = 0
    for p in pts:
        need(ingamma(p), "test point outside domain")
        if f3(p) > 0:
            viol += 1
        ntrip += 1
    outside = f3((Fr(-1), Fr(-1), Fr(1)))  # NOT in the triple domain (t=1 > s)
    contact = ""
    if style in ("contact",) or name in ("e8", "ico"):
        contact = " f2(s)=%s f3(s,s,s)=%s" % (f2v(s), f3((s, s, s)))
    lines.append("  POINTS %s pair_grid=%d triples=%d violations=%d f2(-1)=%s f2(s)=%s f3(s,s,s)=%s "
                 "[outside-domain f3(-1,-1,1)=%s]" % (name, len(grid), ntrip, viol,
                                                      f2v(Fr(-1)), f2v(s), f3((s, s, s)), outside))
    need(viol == 0, "SIGN VIOLATION")

    # ---- repeated-vertex accounting identity on explicit codes (any unit vectors)
    def accounting(G):
        M = len(G)
        lhs = U - M
        rhs = b11 + 2 * (M - 1) * b12 + (M - 1) ** 2 * b22
        Pk = [gegen_explicit(d, j) for j in range(1, L + 1)]
        pairsum = Fr(0)
        gsum = [Fr(0)] * L
        cache2 = {}
        for i in range(M):
            for j in range(M):
                if i != j:
                    x = G[i][j]
                    if x not in cache2:
                        cache2[x] = (f2v(x), [uni_eval(p, x) for p in Pk])
                    pairsum += cache2[x][0]
                    for kk in range(L):
                        gsum[kk] += cache2[x][1][kk]
        lhs += pairsum / M
        for kk in range(L):
            rhs += a[kk] * (M + gsum[kk]) / M
        cnts = {}
        for i in range(M):
            for j in range(M):
                for k in range(M):
                    key = (G[i][j], G[i][k], G[j][k], len({i, j, k}) == 3)
                    cnts[key] = cnts.get(key, 0) + 1
        hall = Fr(0)
        f3sum = Fr(0)
        for (u, v, t, dist), c in cnts.items():
            hv = H((u, v, t))
            hall += c * hv
            if dist:
                f3sum += c * (b22 + hv)
        lhs += f3sum / M
        rhs += hall / M
        return lhs == rhs, hall

    acc_ok = 0
    for M in (1, 2, 3, 4, 5):
        pts_r = rand_rational_sphere(d, M, 1000 * M + d + len(name))
        G = gram(pts_r)
        ok, hall = accounting(G)
        need(ok, "ACCOUNTING IDENTITY FAILS M=%d" % M)
        need(hall >= 0, "sum of H over all ordered triples negative")
        acc_ok += 1
    # kernel positivity check (unsymmetrised Y_k summed over all ordered triples), random code M=4
    Qs = build_Q(d - 1, D)
    pts_r = rand_rational_sphere(d, 4, 77 + d)
    G = gram(pts_r)
    kpos = 0
    for k in range(D + 1):
        n = D - k + 1
        S = [[Fr(0)] * n for _ in range(n)]
        for x in range(4):
            for y in range(4):
                for z in range(4):
                    u, v, t = G[x][y], G[x][z], G[y][z]
                    qk = teval(Qs[k], (u, v, t))
                    Tu = [uni_eval(CH[i], u) for i in range(n)]
                    Tv = [uni_eval(CH[i], v) for i in range(n)]
                    for i in range(n):
                        for j in range(n):
                            S[i][j] += Tu[i] * Tv[j] * qk
        Ssym = [[(S[i][j] + S[j][i]) / 2 for j in range(n)] for i in range(n)]
        need(psd(Ssym), "BV kernel sum not PSD k=%d" % k)
        kpos += 1

    # ---- known explicit codes inside the domain
    known = []
    if name == "cell24":
        V, nn = cell24()
        known.append(("24-cell", [[Fr(sum(x * y for x, y in zip(p, q)), nn) for q in V] for p in V]))
    if name == "e8":
        V, nn = e8()
        known.append(("E8", [[Fr(sum(x * y for x, y in zip(p, q)), nn) for q in V] for p in V]))
    if s >= 0:
        known.append(("cross-polytope", gram(cross_polytope(d))))
    for key, chart in charts.items():
        dd, nn = map(int, key.split("-"))
        if dd != d:
            continue
        P = stereo_points(chart, d)
        need(len(P) == nn, "chart size")
        G = gram(P)
        m = max(G[i][j] for i in range(nn) for j in range(nn) if i != j)
        if m <= s:
            need(nn <= floor, "CONTRADICTION: explicit %d-point code with max %s <= s" % (nn, m))
            known.append(("chart " + key, G))
        else:
            lines.append("  CHART %s max_ip-s=%s (>0: not in domain, consistent)" % (key, float_free(m - s)))
    for label, G in known:
        M = len(G)
        m = max(G[i][j] for i in range(M) for j in range(M) if i != j)
        need(m <= s and M <= floor, "known code outside or contradicts")
        pv = 0
        cache = {}
        for i in range(M):
            for j in range(i + 1, M):
                x = G[i][j]
                if x not in cache:
                    cache[x] = f2v(x)
                if cache[x] > 0:
                    pv += 1
        trip = set()
        if M <= 30:
            for i, j, k in combinations(range(M), 3):
                trip.add(tuple(sorted((G[i][j], G[i][k], G[j][k]))))
        else:
            st2 = [M * 7919 + d]
            idx = list(combinations(range(min(M, 14)), 3))
            for i, j, k in idx:
                trip.add(tuple(sorted((G[i][j], G[i][k], G[j][k]))))
            for _ in range(400):
                st2[0] = (st2[0] * 1103515245 + 12345) % (1 << 31)
                i = st2[0] % M
                st2[0] = (st2[0] * 1103515245 + 12345) % (1 << 31)
                j = st2[0] % M
                st2[0] = (st2[0] * 1103515245 + 12345) % (1 << 31)
                k = st2[0] % M
                if len({i, j, k}) == 3:
                    trip.add(tuple(sorted((G[i][j], G[i][k], G[j][k]))))
        tv = 0
        if D:
            for p in trip:
                if f3(p) > 0:
                    tv += 1
        ident = ""
        if M <= 24 or label == "E8":
            if label == "E8":
                ok = True  # LP row: H == 0; check pair accounting by value classes
                cl = {}
                for i in range(M):
                    for j in range(M):
                        if i != j:
                            cl[G[i][j]] = cl.get(G[i][j], 0) + 1
                lhs = U - M + sum(c * f2v(x) for x, c in cl.items()) / M
                rhs = sum(a[kk] * (M + sum(c * uni_eval(gegen_explicit(d, kk + 1), x) for x, c in cl.items())) / M
                          for kk in range(L))
                ok = lhs == rhs
                ident = " accounting_identity=%s U-M+sum f2/M=%s" % ("EXACT" if ok else "FAIL", lhs)
            else:
                ok, _ = accounting(G)
                ident = " accounting_identity=%s" % ("EXACT" if ok else "FAIL")
            need(ok, "accounting identity fails on " + label)
        need(pv == 0 and tv == 0, "SIGN VIOLATION on " + label)
        lines.append("  CODE %s M=%d max_ip<=s pairs_ok triples_tested=%d violations=0%s"
                     % (label, M, len(trip) if D else 0, ident))
    lines.append("  ACCOUNTING random rational codes M=1..5: %d/5 exact; BV kernel sums PSD k=0..%d: %d/%d"
                 % (acc_ok, D, kpos, D + 1))

    # ---- icosahedron in Q(sqrt5)
    if d == 3 and 5 * s * s >= 1 and s > 0:
        phi = QS5(Fr(1, 2), Fr(1, 2))
        V = []
        for sa in (1, -1):
            for sb in (1, -1):
                base = [QS5(0), QS5(sa), phi * sb]
                for c in range(3):
                    V.append(base[c:] + base[:c])
        norm2 = QS5(Fr(5, 2), Fr(1, 2))  # 1 + phi^2
        # inner products / norm2 in {-1, +-1/sqrt5}: verify classes
        w = QS5(0, Fr(1, 5))
        cls = [QS5(-1), w, QS5(0) + w * -1]
        G = []
        for p in V:
            rowv = []
            for q in V:
                ip = sum((x * y for x, y in zip(p, q)), QS5(0))
                if ip.key() == norm2.key():
                    rowv.append(QS5(1))
                    continue
                hit = [c for c in cls if (c * norm2).key() == ip.key()]
                need(len(hit) == 1, "ico inner product class")
                rowv.append(hit[0])
            G.append(rowv)
        pv = 0
        for i in range(12):
            for j in range(i + 1, 12):
                val = sum((f2[e] * G[i][j] ** e for e in range(len(f2))), QS5(0))
                if val.sign() > 0:
                    pv += 1
        tv = 0
        trips = {}
        for i, j, k in combinations(range(12), 3):
            p = (G[i][j], G[i][k], G[j][k])
            trips[tuple(x.key() for x in p)] = p
        if D:
            for p in trips.values():
                val = QS5(b22) + sum((c * p[0] ** e0 * p[1] ** e1 * p[2] ** e2 for (e0, e1, e2), c in Hs.items()), QS5(0))
                if val.sign() > 0:
                    tv += 1
        need(pv == 0 and tv == 0, "icosahedron sign violation")
        extra = ""
        if name == "ico":
            # exact LP value at the true threshold w=1/sqrt5 from the REPORT formula
            ww = QS5(0, Fr(1, 5))
            def pw(t):
                return (QS5(1) + t) * (t + ww) * (t + ww) * (t + ww * -1)
            # constant Gegenbauer coefficient in d=3: (1/2) int_{-1}^{1} p(t) dt  (exact via monomials)
            # expand p_w(t) as polynomial with Q(sqrt5) coefficients
            coeffs = [QS5(1)]
            for root in (QS5(1), ww, ww, ww * -1):
                new = [QS5(0)] * (len(coeffs) + 1)
                for e, c in enumerate(coeffs):
                    new[e + 1] = new[e + 1] + c
                    new[e] = new[e] + c * root
                coeffs = new
            c0 = sum((coeffs[e] * Fr(1, e + 1) for e in range(0, len(coeffs), 2)), QS5(0))
            val1 = sum(coeffs, QS5(0))
            # ratio val1/c0 == 12  <=>  val1 == 12*c0
            extra = " LP_at_1/sqrt5: p(1)/c0==12 is %s" % ((val1 + c0 * -12).key() == (0, 0))
            need((val1 + c0 * -12).key() == (0, 0), "ico sharp")
        lines.append("  CODE icosahedron(Q(sqrt5)) M=12 pairs_ok distinct_triple_patterns=%d violations=0%s"
                     % (len(trips), extra))

    # ---- LP obstruction
    if name in lp_rows:
        lines.append("  " + lp_check(name, lp_rows[name], d, s, floor))
    return lines


def float_free(q):
    # decimal rendering via integer arithmetic (12 digits, rounded down)
    sgn = "-" if q < 0 else ""
    q = abs(q)
    ip = q.numerator // q.denominator
    fp = (q - ip) * 10 ** 12
    return "%s%d.%012d" % (sgn, ip, fp.numerator // fp.denominator)


def sqrt_upper(E):
    """Rational r with r >= 0 and r*r >= E (exactly checked)."""
    S = 10 ** 30
    r = Fr(math.isqrt(E.numerator * S * S // E.denominator) + 1, S)
    need(r * r >= E, "sqrt upper")
    return r


def lp_check(name, data, d, s, floor):
    need(type(data) is list and len(data) == 2, "lp row")
    M, atoms = data
    need(type(M) is int and M == floor + 1 + (M - floor - 1) and M > floor, "M")
    at = []
    for row in atoms:
        need(type(row) is list and len(row) == 2, "atom")
        x, w = rat(row[0]), rat(row[1])
        need(-1 <= x <= s and w > 0, "atom range")
        at.append((x, w))
    need(sum(w for _, w in at) == M - 1, "mass != M-1")
    # P_k(x) by explicit closed form for small k as cross-check, then recurrence
    prev = [(Fr(1), x) for x, _ in at]  # (P_{k-1}, P_k) at k=1
    k = 1
    while k <= 5000:
        vals = [b for _, b in prev]
        mom = 1 + sum(w * b for (x, w), b in zip(at, vals))
        need(mom >= 0, "LP moment negative at k=%d" % k)
        if k <= 12:
            for (x, w), b in zip(at, vals):
                need(uni_eval(gegen_explicit(d, k), x) == b, "recurrence vs explicit")
        tail = Fr(0)
        for (x, w), (pa, pb) in zip(at, prev):
            if x == -1:
                E = Fr(1)
            else:
                E = (pa * pa + pb * pb - 2 * x * pa * pb) / (1 - x * x)
            tail += w * sqrt_upper(E)
        if tail <= 1:
            return ("LP %s M=%d atoms=%d all_degrees_ok exact_moments_k=1..%d tail_from_k=%d tail_bound=%s"
                    % (name, M, len(at), k, k, float_free(tail)))
        newp = []
        for (x, w), (pa, pb) in zip(at, prev):
            pc = ((2 * k + d - 2) * x * pb - k * pa) / (k + d - 2)
            newp.append((pb, pc))
        prev = newp
        k += 1
    raise Bad("LP tail not reached")


# ---------------------------------------------------------------- symbolic claim checks
def symbolic_checks():
    out = []
    # 1. recurrence (j+n-3)P_j = (2j+n-4) x P_{j-1} - (j-1) P_{j-2} vs explicit formula
    for n in range(2, 9):
        P = [gegen_explicit(n, 0), gegen_explicit(n, 1)]
        for j in range(2, 31):
            lhs = [(j + n - 3) * c for c in gegen_explicit(n, j)]
            rhs = uadd([(2 * j + n - 4) * c for c in [0] + P[-1]], [(j - 1) * c for c in P[-2]], -1)
            need(utrim(uadd(lhs, rhs, -1)) == [] if (j + n - 3) else True, "recurrence n=%d j=%d" % (n, j))
            P.append(gegen_explicit(n, j))
    out.append("SYM Gegenbauer recurrence == explicit Pochhammer formula for n=2..8, j<=30: OK")
    # 2. Gegenbauer ODE (1-z^2)p'' - (n-1) z p' + j(j+n-2) p = 0
    for n in range(3, 9):
        for j in range(0, 21):
            p = gegen_explicit(n, j)
            d1 = [i * p[i] for i in range(1, len(p))] or [0]
            d2 = [i * d1[i] for i in range(1, len(d1))] or [0]
            e = uadd(uadd(umul([1, 0, -1], d2), umul([0, -(n - 1)], d1)), [j * (j + n - 2) * c for c in p])
            need(utrim(e) == [], "ODE")
    out.append("SYM Gegenbauer ODE (1-z^2)p''-(n-1)zp'+j(j+n-2)p=0 for n=3..8, j<=20: OK")
    # 3. homogenised recurrence for Q_k equals explicit Y^{k/2} P_k(X/sqrt Y)
    for n in range(2, 8):
        Qs = build_Q(n, 10)
        X = {(0, 0, 1): 1, (1, 1, 0): -1}
        Y = {(0, 0, 0): 1, (2, 0, 0): -1, (0, 2, 0): -1, (2, 2, 0): 1}
        R = [{(0, 0, 0): Fr(1)}, dict(X)]
        for k in range(2, 11):
            nxt = {}
            tadd(nxt, tmul(X, R[-1]), Fr(2 * k + n - 4, k + n - 3))
            tadd(nxt, tmul(Y, R[-2]), Fr(1 - k, k + n - 3))
            R.append(tclean(nxt))
        for k in range(11):
            diff = dict(Qs[k])
            tadd(diff, R[k], -1)
            need(not tclean(diff), "Q_k recurrence n=%d k=%d" % (n, k))
    out.append("SYM homogenised Q_k recurrence == explicit X^(k-2m)Y^m expansion, n=2..7, k<=10: OK")
    # 4. elementary square identities
    V = [[1], [0, 2]]
    for _ in range(40):
        V.append(uadd([0] + [2 * c for c in V[-1]], V[-2], -1))
    Vm = lambda m: [0] if m < 0 else V[m]
    for m in range(0, 30):
        need(utrim(uadd([1], CH[2 * m])) == utrim([2 * c for c in umul(CH[m], CH[m])]), "1+T2m")
        need(utrim(uadd([1], CH[2 * m], -1)) == utrim([2 * c for c in umul([1, 0, -1], umul(Vm(m - 1), Vm(m - 1)))]), "1-T2m")
        for sg in (1, -1):
            sq = uadd(Vm(m), Vm(m - 1), -sg)
            need(utrim(uadd([1], CH[2 * m + 1], sg)) == utrim(umul([1, sg], umul(sq, sq))), "1+-T2m+1")
    out.append("SYM 1+T_2m=2T_m^2, 1-T_2m=2(1-x^2)V_{m-1}^2, 1+-T_{2m+1}=(1+-x)(V_m-+V_{m-1})^2, m<30: OK")
    # 5. repair identity |w| + w A B C = |w|/4 sum (1+eA)(1+hB)(1+e h sgn(w) C) (polynomial in A,B,C)
    for sg in (1, -1):
        acc = {}
        for e in (1, -1):
            for h in (1, -1):
                f1 = {(0, 0, 0): 1, (1, 0, 0): e}
                f2 = {(0, 0, 0): 1, (0, 1, 0): h}
                f3 = {(0, 0, 0): 1, (0, 0, 1): e * h * sg}
                tadd(acc, tmul(tmul(f1, f2), f3))
        need(tclean(acc) == {(0, 0, 0): 4, (1, 1, 1): 4 * sg}, "repair identity")
    out.append("SYM repair identity |w|+wABC=(|w|/4)sum(1+eA)(1+hB)(1+eh sgn(w)C): OK (both signs)")
    # 6. energy monotonicity E_{k+1}-E_k = (lam^2-1)(xb-a)^2/(1-x^2), random rationals
    for d in range(3, 9):
        for k in range(1, 40):
            for x in (Fr(-9, 10), Fr(-1, 3), Fr(0), Fr(2, 7), Fr(12, 25)):
                a, b = Fr(k % 7 - 3, 5), Fr(k % 5 - 2, 3)
                lam = Fr(k, k + d - 2)
                c = x * b + lam * (x * b - a)
                Ek = b * b + (a - x * b) ** 2 / (1 - x * x)
                Ek1 = c * c + (b - x * c) ** 2 / (1 - x * x)
                Ek1b = b * b + (c - x * b) ** 2 / (1 - x * x)
                need(Ek1 == Ek1b, "energy symmetric form")
                need(Ek1 - Ek == (lam * lam - 1) * (x * b - a) ** 2 / (1 - x * x), "energy identity")
                need(Ek1 <= Ek, "energy monotone")
    out.append("SYM LP energy: E_{k+1}-E_k=(lam^2-1)(xb-a)^2/(1-x^2)<=0 (lam=k/(k+d-2)<1, d>=3): OK")
    return out


def worker(args):
    name, row, lp_rows, charts = args
    try:
        return name, check_cert(name, row, lp_rows, charts), None
    except Bad as e:
        return name, [], str(e)


def main():
    out = []
    portfolio, _ = strict_load(os.path.join(SNAP, "portfolio.json"))
    lp_rows, _ = strict_load(os.path.join(SNAP, "lp_obstructions.json"))
    charts, _ = strict_load(os.path.join(SNAP, "charts.json"))
    files = sorted(f[:-5] for f in os.listdir(os.path.join(SNAP, "certificates")) if f.endswith(".json"))
    need(sorted(portfolio) == files and len(files) == 18, "file set != portfolio")
    need(sorted(lp_rows) == sorted(n for n in files if n[0] in "sb") and len(lp_rows) == 11, "lp set")
    out.extend(symbolic_checks())
    names = list(portfolio)
    only = sys.argv[1:]
    if only:
        names = [n for n in names if n in only]
    jobs = [(n, portfolio[n], lp_rows, charts) for n in names]
    nproc = min(len(jobs), 9)
    with ProcessPoolExecutor(max_workers=nproc) as ex:
        res = {n: (ls, err) for n, ls, err in ex.map(worker, jobs)}
    ok = 0
    lpok = 0
    for n in names:
        ls, err = res[n]
        out.extend(ls)
        if err:
            out.append("FAIL %s: %s" % (n, err))
        else:
            ok += 1
            lpok += any(l.strip().startswith("LP ") for l in ls)
    out.append("SUMMARY certificates_passed=%d/%d lp_obstructions_passed=%d/%d"
               % (ok, len(names), lpok, sum(1 for n in names if n in lp_rows)))
    text = "\n".join(out) + "\n"
    sys.stdout.write(text)
    sys.stdout.write("STDOUT_BODY_SHA256 %s\n" % hashlib.sha256(text.encode()).hexdigest())
    return 0 if ok == len(names) else 1


if __name__ == "__main__":
    sys.exit(main())
