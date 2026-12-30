#!/usr/bin/env python3
"""Blinded independent audit of the HR3519 all-ranks report (main numeric script).

Written from the mathematical text of HR3519_ALL_RANKS_REPORT.md only.
No code is imported or copied from the snapshot.  Zero-float discipline:
only int and fractions.Fraction; no true-division operator, no float
literals, no bare assert (self-checked by AST at start-up).

Usage: python3 -I -B hr3519_audit.py [SNAPSHOT_DIR]
Exit status 0 iff every check passes.
"""
import ast
import json
import os
import sys
from fractions import Fraction as Fr
from math import comb

SNAP_DEFAULT = os.path.join(os.path.expanduser("~"), ".cache", "aletheia-snaps",
                            "hr3519_all_ranks_blinded_r1")

FAILS = []
NCHECK = [0]


def check(cond, label):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(label)
        print("  FAIL:", label)
    return cond


def out(*a):
    print(*a)
    sys.stdout.flush()


def C(n, k):
    """Binomial with zero for inadmissible lower index (report convention)."""
    if n < 0 or k < 0 or k > n:
        return 0
    return comb(n, k)


def read_text(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def read_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def ceil_div(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------------------
# 0. AST hygiene (used on this file and on the sibling audit scripts)
# ---------------------------------------------------------------------------
def ast_hygiene(path):
    src = read_text(path)
    tree = ast.parse(src)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bad.append(("assert", node.lineno))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(("truediv", node.lineno))
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append(("truediv=", node.lineno))
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(("floatlit", node.lineno))
        elif isinstance(node, ast.Name) and node.id in ("fl" + "oat", "com" + "plex"):
            bad.append(("floatname", node.lineno))
    return bad


# ---------------------------------------------------------------------------
# Section 2: ranks 3, 4 numerics of the hand proof
# ---------------------------------------------------------------------------
def sec2_numerics():
    out("[S2] rank 3/4 hand-proof numerics")
    for (k, n) in ((3, 8), (4, 11)):
        D = C(n - 2, k - 2)
        check(C(n - 3, k - 3) + C(n - 3, k - 2) == D, "S2 pascal k=%d" % k)
        check(n - 2 >= 2 * (k - 1), "S2 EKR applicable k=%d" % k)
        gmax = C(n - 3, k - 2)
        check(gmax == (5 if k == 3 else 28), "S2 EKR cap value k=%d" % k)
        csize = (n - 3) - (k - 1)
        check(csize == (3 if k == 3 else 5), "S2 complement size k=%d" % k)
        single = C(csize, k - 2)
        worst = None
        for g in range(1, gmax + 1):
            r = ceil_div(g + max(0, g - k), k)
            if k == 3:
                sh = single
            else:
                sh = single if r < 6 else C(6, 2)
                if r >= 6:
                    check(r >= C(6, 5), "S2 lovasz premise g=%d" % g)
            check((g - r) <= sh, "S2 pair-cover k=%d g=%d r=%d shadow=%d" % (k, g, r, sh))
            if worst is None or (g - r) - sh > worst[0]:
                worst = ((g - r) - sh, g, r, sh)
        out("   k=%d n=%d D=%d EKR cap g<=%d; complement size %d; single shadow %d;"
            " max (g-r)-shadow = %d at g=%d (r=%d)" %
            (k, n, D, gmax, csize, single, worst[0], worst[1], worst[2]))
    check(C(4, 2) == C(6, 1), "S2 rank3 internal degree 6 <= D(8,3)=6")
    tot = C(6, 4) * 4 + (C(6, 3) // 2) * 5 * 3
    D4 = C(9, 2)
    out("   rank4 no-trace<=2: degree-sum bound %d vs 6*(D+1)=%d" % (tot, 6 * (D4 + 1)))
    check(tot == 210 and 6 * (D4 + 1) == 222 and tot < 6 * (D4 + 1), "S2 rank4 210<222")
    for k in (3, 4):
        for i in range(0, 3):
            for j in range(0, k + 1):
                check((k - j) < (k + 3 - i - j), "S2 small-trace forcing k=%d i=%d j=%d" % (k, i, j))


# ---------------------------------------------------------------------------
# Sections 3 and 7: polygons, J, G, Phi certificate for 5<=k<=598
# ---------------------------------------------------------------------------
def increments(k, l):
    n = 2 * k + 3
    res = []
    i = 1
    while 2 * i < l:
        a = C(n - l, k - i)
        dp = C(n - l, k + i - l)
        m = C(l - 1, i - 1)
        res.append((i, m * (a - dp), m * (i * a - (l - i) * dp), a, dp))
        i += 1
    return res


def polygon(k, l, label):
    incs = increments(k, l)
    ok = True
    for (i, X, Y, a, dp) in incs:
        if not (X > 0 and Y > 0 and 2 * Y <= l * X and a > 0):
            ok = False
            out("   bad increment k=%d l=%d i=%d" % (k, l, i))
    check(ok, "S3 polygon increments positive & slope<=l/2 (%s k=%d)" % (label, k))
    incs_sorted = sorted(incs, key=lambda r: (Fr(r[2], r[1]), r[0]))
    verts = [(0, 0)]
    q = 0
    p = 0
    for (i, X, Y, a, dp) in incs_sorted:
        q += X
        p += Y
        verts.append((q, p))
    return verts, Fr(l, 2)


def poly_eval(verts, slope_end, q):
    for idx in range(1, len(verts)):
        q0, p0 = verts[idx - 1]
        q1, p1 = verts[idx]
        if q <= q1:
            return p0 + Fr(p1 - p0, q1 - q0) * (q - q0)
    ql, pl = verts[-1]
    return pl + slope_end * (q - ql)


def poly_solve(verts, slope_end, target):
    for idx in range(1, len(verts)):
        q0, p0 = verts[idx - 1]
        q1, p1 = verts[idx]
        if target <= p1:
            return q0 + Fr(target - p0) * Fr(q1 - q0, p1 - p0)
    ql, pl = verts[-1]
    return ql + Fr(Fr(target - pl), slope_end)


class Smult:
    """S(y): sum of the y smallest entries of multiset with W_i copies of i."""

    def __init__(self, b):
        self.b = b
        self.cnt = [0]
        self.sm = [0]
        for i in range(1, b + 1):
            w = C(b, i) * C(b, i - 1)
            self.cnt.append(self.cnt[-1] + w)
            self.sm.append(self.sm[-1] + i * w)
        self.total = self.cnt[-1]

    def S(self, y):
        if y > self.total:
            return None
        lo, hi = 1, self.b
        while lo < hi:
            mid = (lo + hi) // 2
            if self.cnt[mid] >= y:
                hi = mid
            else:
                lo = mid + 1
        i = lo
        return self.sm[i - 1] + i * (y - self.cnt[i - 1])


def stopping_index(k):
    b = k + 1
    sm = Smult(b)
    B3 = b * (b - 1) * (b - 2)
    y = 1
    j = 0
    while j < b:
        p = (j + 1) * (j + 2) * (j + 3)
        s = sm.S(y)
        if s is None:
            return j, y, "exhausted"
        if not (s * (p + B3) >= b * y * p):
            return j, y, "ok"
        y = 1 + C(b + j, j)
        j += 1
    return j, y, "nostop"


def consts(k):
    n = 2 * k + 3
    b = k + 1
    t = k + 2
    M = C(n - 1, k - 1)
    D = C(n - 2, k - 2)
    L = M - D
    A = Fr((k + 1) * (k + 2), 6 * k)
    B = Fr(k * k, n) + (A - Fr(k, n)) * Fr(L, M)
    H = k - B
    c = (C(k + 1, 2) - 1) if k <= 11 else 0
    return n, b, t, M, D, L, A, B, H, c


def quad_min_positive(f, q0, q1):
    """f is an exact quadratic on [q0,q1]; certify its minimum > 0 exactly."""
    if q1 < q0:
        return True, None
    if q1 == q0:
        v = f(q0)
        return v > 0, v
    h = q1 - q0
    qm = q0 + h * Fr(1, 2)
    f0, f1, fm = f(q0), f(q1), f(qm)
    a = Fr(2 * (f1 - 2 * fm + f0), h * h)
    bb = Fr(f1 - f0 - a * h * h, h)
    vmin = min(f0, f1)
    if a > 0:
        xv = Fr(-bb, 2 * a)
        if 0 < xv < h:
            vmin = min(vmin, f0 - Fr(bb * bb, 4 * a))
    return vmin > 0, vmin


def phi_full(k, L, G, A, H, c, b):
    def phi(q, Cv, Rv):
        val = L * G - A * L * q - H * q * q + c * k * q + (L - G - c) * Cv
        if Rv > Cv:
            val += (Rv - Cv) * (Cv + q - b * c)
        return val
    return phi


def certify_rank(k, verbose=False):
    n, b, t, M, D, L, A, B, H, c = consts(k)
    U = L - t
    P, sP = polygon(k, t, "P")
    J, yJ, status = stopping_index(k)
    check(status == "ok", "S7 stopping index found k=%d (%s)" % (k, status))
    G = max(1 + C(b, 3), min(yJ, L // 10))
    Q = poly_solve(P, sP, U)
    check(poly_eval(P, sP, Q) == U, "S7 P(Q)=U k=%d" % k)
    check(H > 0, "S7 H>0 k=%d" % k)
    check(0 < G < L - c, "S7 0<G<L-c k=%d" % k)
    check(L >= b * c, "S7 L>=bc k=%d" % k)
    check(t * (L - Q - G) >= L + Q, "S7 t(L-Q-G)>=L+Q k=%d" % k)
    # Section 4 identity check (5) as polynomial identity in q
    N = C(n, k)
    lam1 = Fr(k, n - k)
    lam3 = Fr(C(k, 3), C(n - k, 3))
    Jc = Fr(1 + lam1, lam1 - lam3)
    check(Jc * Fr(k, n) == A, "S4 Jk/n=A k=%d" % k)
    for qq in (0, 1, 7, L):
        m = M - qq
        lhs = L * (m - Fr(m * m, N) - Fr(Jc * m * qq, N)) + n * (Fr(k * m, n) - D) ** 2
        rhs = L * L - (1 + A) * L * qq + B * qq * qq
        if not check(lhs == rhs, "S4 identity (5) k=%d q=%d" % (k, qq)):
            break
    check(k * M - n * D == L, "S5 total excess identity kM-nD=L k=%d" % k)
    minval = None
    if k >= 12:
        check(c == 0, "S7 c=0 for k>=12")
        pts = [Fr(0)] + [Fr(q) for (q, p) in P if 0 < q < Q] + [Q]
        for q in pts:
            Pq = poly_eval(P, sP, q)
            val = L * G - A * L * q - H * q * q + (L - G) * Pq
            if minval is None or val < minval[0]:
                minval = (val, q)
            if not check(val > 0, "S7 Phi0(P(q))>0 k=%d q=%s" % (k, q)):
                break
        # each piece concave: requires H>0 (checked) -> endpoint checks suffice
        return J, G, Q, minval, None
    # 5<=k<=11 : full exact piecewise minimisation
    R, sR = polygon(k, t + 1, "R")
    phi = phi_full(k, L, G, A, H, c, b)
    bps = set([Fr(0), Q])
    for (q, p) in P:
        if 0 < q < Q:
            bps.add(Fr(q))
    for (q, p) in R:
        if 0 < q < Q:
            bps.add(Fr(q))
    srt = sorted(bps)
    extra = set()
    for idx in range(1, len(srt)):
        q0, q1 = srt[idx - 1], srt[idx]
        # linear pieces: find crossings of R-P and R-U inside (q0,q1)
        d0 = poly_eval(R, sR, q0) - poly_eval(P, sP, q0)
        d1 = poly_eval(R, sR, q1) - poly_eval(P, sP, q1)
        if (d0 < 0 < d1) or (d1 < 0 < d0):
            extra.add(q0 + (q1 - q0) * Fr(d0, d0 - d1))
        e0 = poly_eval(R, sR, q0) - U
        e1 = poly_eval(R, sR, q1) - U
        if (e0 < 0 < e1) or (e1 < 0 < e0):
            extra.add(q0 + (q1 - q0) * Fr(e0, e0 - e1))
    srt = sorted(bps | extra)
    for idx in range(1, len(srt)):
        q0, q1 = srt[idx - 1], srt[idx]
        qm = (q0 + q1) * Fr(1, 2)
        Pm, Rm = poly_eval(P, sP, qm), poly_eval(R, sR, qm)
        cands = []
        cands.append(lambda q: phi(q, poly_eval(P, sP, q), poly_eval(R, sR, q)))
        cands.append(lambda q: phi(q, Fr(U), poly_eval(R, sR, q)))
        if Pm <= Rm <= U:
            cands.append(lambda q: phi(q, poly_eval(R, sR, q), poly_eval(R, sR, q)))
        for f in cands:
            ok, v = quad_min_positive(f, q0, q1)
            if minval is None or v < minval[0]:
                minval = (v, q0)
            check(ok, "S7 Phi>0 k=%d piece [%s,%s]" % (k, q0, q1))
    # also check a fine rational grid of (q,C) points as a sanity cross-check
    grid_ok = True
    for a in range(0, 41):
        q = Q * Fr(a, 40)
        Pq = poly_eval(P, sP, q)
        Rq = poly_eval(R, sR, q)
        for bb in range(0, 41):
            Cv = Pq + (U - Pq) * Fr(bb, 40)
            if phi(q, Cv, Rq) <= 0:
                grid_ok = False
    check(grid_ok, "S7 grid sanity k=%d" % k)
    # check that dropping the R term alone would fail or not (diagnostic)
    weak_ok = True
    for (q, p) in [(Fr(0), 0)] + [(Fr(q), p) for (q, p) in P if 0 < q < Q] + [(Q, 0)]:
        Pq = poly_eval(P, sP, q)
        val = L * G - A * L * q - H * q * q + c * k * q + (L - G - c) * Pq
        if val <= 0:
            weak_ok = False
    return J, G, Q, minval, weak_ok


def sec7_all(claims):
    out("[S7] exact finite certificate 5<=k<=598 recomputed from definitions")
    rows = {}
    first7 = []
    bad_rel = None
    for k in range(5, 599):
        J, G, Q, mv, weak = certify_rank(k)
        rows[k] = J
        if k <= 11:
            first7.append((k, J, G))
            out("   k=%d J=%d G=%d Q~%d minPhi~%s weak(c-only, no R) ok=%s" %
                (k, J, G, Q.numerator // Q.denominator,
                 "%.6s" % str(mv[0].numerator // mv[0].denominator), weak))
        if mv is not None:
            # relative margin min Phi / (L*G) as integer per-mille, for reporting
            rel = (mv[0] * 1000000) // (consts(k)[5] * G)
            if bad_rel is None or rel < bad_rel[0]:
                bad_rel = (rel, k)
        if k in (12, 100, 300, 500, 598):
            out("   k=%d J=%d G-digits=%d minPhi/(L*G) ppm=%d" %
                (k, J, len(str(G)), (mv[0] * 1000000) // (consts(k)[5] * G)))
    out("   smallest relative margin minPhi/(L*G) = %d ppm at k=%d" % bad_rel)
    check(first7 == [(5, 2, 21), (6, 2, 36), (7, 2, 57), (8, 4, 221), (9, 4, 287),
                     (10, 5, 1366), (11, 6, 6189)], "S7 first seven (k,J,G) match report")
    check(rows[598] == 429, "S7 k=598 J=429")
    if claims is not None:
        cr = claims.get("rank_rows")
        mine = [[k, rows[k]] for k in range(5, 599)]
        check(cr == mine, "S7 my stopping indices equal claims.json rank_rows (594 rows)")
        out("   claims.json rank_rows: %d rows, identical to recomputation: %s" %
            (len(cr), cr == mine))



# ---------------------------------------------------------------------------
# Section 8: constants (11) via exact integer powers against exp enclosures
# ---------------------------------------------------------------------------
def exp_partial(y, N):
    s = Fr(0)
    term = Fr(1)
    for i in range(0, N + 1):
        s += term
        term = term * y * Fr(1, i + 1)
    return s, term


def exp_lower(y, N=300):
    """Lower bound of exp(y) for rational y >= 0 (all Taylor terms positive)."""
    s, _ = exp_partial(y, N)
    return s


def exp_upper(y, N=400):
    """Upper bound of exp(y), 0 <= y < N+2: tail <= next term * (N+2)/(N+2-y)."""
    s, nxt = exp_partial(y, N)
    return s + Fr(nxt * (N + 2), N + 2 - y)


def ent_pow(a, m):
    """exp(m*H(a/m)) = m^m / (a^a (m-a)^(m-a)) as an exact rational."""
    return Fr(m ** m, (a ** a) * ((m - a) ** (m - a)))


def fpow(a, m):
    """exp(m*f(a/m)), f(x)=(1+x)log(1+x)-x log x, equals (m+a)^(m+a)/(m^m a^a)."""
    return Fr((m + a) ** (m + a), (m ** m) * (a ** a))


def sec8_constants():
    out("[S8] constants (11) by exact integer powers vs exp enclosures")
    # log 2 < 7/10  <=>  2^10 < e^7
    check(2 ** 10 < exp_lower(Fr(7)), "S8 log2<7/10")
    # 2H(1/5) < 501/500  <=>  ent_pow(1,5)^2 < exp(5*501/500)
    check(ent_pow(1, 5) ** 2 < exp_lower(Fr(5 * 501, 500)), "S8 2H(1/5)<501/500")
    # f(59/100) > 26/25  <=>  fpow(59,100) > exp(100*26/25)
    check(fpow(59, 100) > exp_upper(Fr(104)), "S8 f(59/100)>26/25")
    # f(3/5) > (7/4)(3/5)  <=>  fpow(3,5) > exp(5*21/20)
    check(fpow(3, 5) > exp_upper(Fr(21, 4)), "S8 f(3/5)>21/20")
    # 2H(1/9) < 3/4  <=>  ent_pow(1,9)^2 < exp(27/4)
    check(ent_pow(1, 9) ** 2 < exp_lower(Fr(27, 4)), "S8 2H(1/9)<3/4")
    # 2H(27/152) < 24/25  <=>  ent_pow(27,152)^2 < exp(152*24/25)
    check(ent_pow(27, 152) ** 2 < exp_lower(Fr(152 * 24, 25)), "S8 2H(27/152)<24/25")
    # tightness diagnostics: is 2H(1/5) < 1 false? (shows constant 501/500 is needed)
    out("   2H(1/5)<1 would be %s (so 501/500 is a deliberate near-tight constant)" %
        (ent_pow(1, 5) ** 2 < exp_lower(Fr(5))))
    # x^3/(1+x^3) at x=1/2 and 3/5
    check(Fr(1, 8) * Fr(8, 9) == Fr(1, 9), "S8 p(1/2)=1/9")
    check(Fr(27, 125) * Fr(125, 152) == Fr(27, 152), "S8 p(3/5)=27/152")


def sec8_elementary():
    out("[S8] elementary comparisons at b=600 and monotone continuation")
    l2 = Fr(7, 10)  # upper bound for log 2 (certified above)
    b = 600
    # middle strict inequality: (26/25)b - 2 - log(2b) > (501/500)(b+1) + log(6(b+1))
    check(1200 < 2 ** 11 and 3606 < 2 ** 12, "S8 1200<2^11, 3606<2^12")
    lhs = Fr(26, 25) * b - 2 - 11 * l2
    rhs = Fr(501, 500) * (b + 1) + 12 * l2
    out("   at b=600: (26/25)b-2-11*0.7 = %s  vs  (501/500)(b+1)+12*0.7 = %s" %
        (str(lhs), str(rhs)))
    check(lhs > rhs, "S8 middle inequality at b=600")
    ok = True
    for bb in range(600, 20001):
        if not (Fr(19, 500) > Fr(1, bb) + Fr(1, bb + 1)):
            ok = False
    check(ok, "S8 derivative 19/500>1/b+1/(b+1), 600<=b<=20000 (and trivially beyond)")
    # 30 P_* < 6(b+1) exp(...) : 30*h = 30*19t/100 = 5.7 t < 6 t
    check(30 * Fr(19, 100) < 6, "S8 30h<6t")
    # L >= C(2b-2,b) >= 2 C(b+u,b): check exact for a range of b, and the doubling step
    ok1 = True
    ok2 = True
    ok3 = True
    for bb in list(range(600, 700)) + [777, 1000, 1500, 2500]:
        u = (59 * bb) // 100
        L = C(2 * bb - 1, bb + 1)
        if not (L >= C(2 * bb - 2, bb) >= 2 * C(bb + u, bb)):
            ok1 = False
        if not (2 * bb - 2 >= bb + u + 1 and (bb + u + 1) > 2 * (u + 1)):
            ok2 = False
        if not ((u + 3) * 5 <= 3 * (bb - 2)):
            ok3 = False
    check(ok1, "S8 L>=C(2b-2,b)>=2C(b+u,b) (sampled exact)")
    check(ok2, "S8 doubling step (b+u+1)/(u+1)>2 and 2b-2>=b+u+1")
    check(ok3, "S8 x=(u+3)/(b-2)<=3/5 (sampled exact)")
    check(Fr(59, 100) - Fr(1, 600) > Fr(1, 2), "S8 rounding x>=1/2 so f'<log3<2")
    # q <= (L+P*)/h < 6L/k with P* < L/60 : (61/60)*100/(19(k+2)) < 6/k
    ok = True
    for k in range(599, 5000):
        if not (Fr(61, 60) * Fr(100, 19 * (k + 2)) < Fr(6, k)):
            ok = False
        h = Fr(19 * (k + 2), 100)
        A = Fr((k + 1) * (k + 2), 6 * k)
        if not (h - A - 6 > Fr(k, 150) and A + 6 < Fr(k, 5)):
            ok = False
        # t(L-q-G) >= L+q with q<6L/k, G<=L/2 : (k+2)(1/2-6/k) >= 1+6/k
        if not ((k + 2) * (Fr(1, 2) - Fr(6, k)) >= 1 + Fr(6, k)):
            ok = False
    check(ok, "S8 q<6L/k, h-A-6>k/150, A+6<k/5, t(L-q-G)>=L+q for 599<=k<5000")
    # linear-in-k growth beyond 5000: the three differences have positive k-coefficient
    check(Fr(19, 100) - Fr(1, 6) - Fr(1, 150) > 0 and Fr(1, 5) - Fr(1, 6) > 0,
          "S8 monotone continuation coefficients")
    # x^3 > 1/b branch: (b-2) b^{-1/3} >= (99/100) b^{2/3}  <=> b >= 200
    check(600 ** 2 > 70 ** 3 and 600 > 8 ** 3, "S8 600^(2/3)>70 and 600^(1/3)>8")
    check(11 * l2 < Fr(70, 9), "S8 log(1200)<70/9")
    check((Fr(24 * 99, 10000) - Fr(1, 9)) * 70 > 7, "S8 (24*99/10^4-1/9)*70>7")
    check((Fr(14, 100) * Fr(49, 100) * 8 - Fr(1, 9)) * 70 > 7, "S8 x>1/2 branch numeric")
    check(Fr(3, 2) * Fr(600, 598) <= Fr(151, 100) and Fr(8, 5) * Fr(600, 598) <= Fr(161, 100),
          "S8 600/598 factors")
    check(Fr(7, 4) * 1 - Fr(151, 100) == Fr(24, 100) and Fr(7, 4) - Fr(161, 100) == Fr(14, 100),
          "S8 final coefficient differences")
    # 7 = (7/4)*4 offset: (7/4)(j-1) = (7/4)(j+3) - 7
    check(Fr(7, 4) * 4 == 7, "S8 offset 7")
    # z=x^3<=27/125: 2-z>(1+z)^2 and log(1/z)>1 (1/z>=125/27>e)
    z = Fr(27, 125)
    check(2 - z > (1 + z) ** 2, "S8 2-z>(1+z)^2 at z=27/125 (and smaller z)")
    check(Fr(125, 27) > exp_upper(Fr(1)), "S8 1/z>e at z=27/125")
    # 4t/21 > 19t/100
    check(Fr(4, 21) > Fr(19, 100), "S8 4/21>19/100")

# ---------------------------------------------------------------------------
# Section 9: explicit families, sweeps, strict majority, gap-one construction
# ---------------------------------------------------------------------------
from itertools import combinations


def mask(s):
    m = 0
    for x in s:
        m |= 1 << x
    return m


def gen_family(n, k, gens):
    gm = [mask(g) for g in gens]
    fam = []
    for s in combinations(range(n), k):
        m = mask(s)
        for g in gm:
            if g & m == g:
                fam.append(s)
                break
    return fam


def is_intersecting(fam):
    ms = [mask(s) for s in fam]
    for i in range(len(ms)):
        a = ms[i]
        for j in range(i, len(ms)):
            if a & ms[j] == 0:
                return False
    return True


def degrees(n, fam):
    d = [0] * n
    for s in fam:
        for x in s:
            d[x] += 1
    return d


def dk2(n, k, fam):
    d = sorted(degrees(n, fam), reverse=True)
    return d[k + 1]


def H6():
    blocks = []
    for i in range(5):
        blocks.append(tuple(sorted((i, (i + 1) % 5, 5))))
        blocks.append(tuple(sorted((i, (i + 1) % 5, (i + 3) % 5))))
    return blocks


def sec9_examples(claims):
    out("[S9] explicit examples (built from definitions, brute-force degrees)")
    H = H6()
    check(len(set(H)) == 10 and is_intersecting(H), "S9 H6: 10 distinct intersecting triples")
    pairs_ok = all(sum(1 for blk in H if p[0] in blk and p[1] in blk) == 2
                   for p in combinations(range(6), 2))
    check(pairs_ok, "S9 H6 every pair in exactly two blocks")
    comp_ok = all((tuple(sorted(x)) in H) != (tuple(sorted(set(range(6)) - set(x))) in H)
                  for x in combinations(range(6), 3))
    check(comp_ok, "S9 H6 exactly one of each complementary triple pair")
    four_ok = all(any(set(blk) <= set(f) for blk in H) for f in combinations(range(6), 4))
    check(four_ok, "S9 H6 every 4-set contains a block")
    lines = [tuple(x) for x in claims["lines"]] if claims else None
    lines_def = [(0, 1, 2), (0, 3, 6), (0, 4, 5), (1, 3, 4), (1, 5, 6), (2, 3, 5), (2, 4, 6)]
    check(lines == lines_def, "S9 claims.json lines equal report's Fano lines")
    steiner = all(sum(1 for ln in lines_def if p[0] in ln and p[1] in ln) == 1
                  for p in combinations(range(7), 2))
    check(steiner and is_intersecting(lines_def), "S9 Fano Steiner pair property, lines meet")
    gens7 = [tuple(sorted(blk + (z,))) for blk in H for z in (6, 7, 8)]
    gens7 += [(i, 6, 7, 8) for i in range(6)]
    check(is_intersecting(gens7), "S9 rank-7 generators pairwise intersect")
    cases = [
        (3, 7, [tuple(x) for x in combinations(range(5), 3)]),
        (4, 10, H), (4, 11, H),
        (5, 12, lines_def), (5, 13, lines_def),
        (7, 16, gens7), (7, 17, gens7),
    ]
    table = []
    for (k, n, gens) in cases:
        fam = gen_family(n, k, gens)
        inter = is_intersecting(fam)
        d = degrees(n, fam)
        v = sorted(d, reverse=True)[k + 1]
        D = C(n - 2, k - 2)
        table.append([k, n, len(fam), v, D])
        out("   (k,n)=(%d,%d): |F|=%d intersecting=%s d_{k+2}=%d D=%d %s; distinct degrees=%s" %
            (k, n, len(fam), inter, v, D, "VIOLATES" if v > D else "ok",
             sorted(set(d), reverse=True)))
        check(inter, "S9 intersecting (%d,%d)" % (k, n))
        if (k, n) == (5, 12) and claims:
            edges = sorted(tuple(e) for e in claims["edges"])
            check([list(e) for e in edges] == claims["edges"], "S9 claims edges sorted lexicographically")
            check(edges == sorted(fam), "S9 claims.json 231 edges == all 5-sets containing a Fano line")
    gap2 = [r for r in table if r[1] == 2 * r[0] + 2 or (r[0], r[1]) == (3, 7)]
    check(gap2 == [[3, 7, 10, 6, 5], [4, 10, 55, 30, 28], [5, 12, 231, 125, 120],
                   [7, 16, 3767, 2023, 2002]], "S9 key examples rows")
    if claims:
        check(claims["examples"] == gap2, "S9 claims.json examples equal recomputation")
    gap3 = dict(((r[0], r[1]), r[3]) for r in table)
    check(gap3[(4, 11)] == 35 and gap3[(5, 13)] == 156 and gap3[(7, 17)] == 2764,
          "S9 gap-three degrees 35,156,2764")
    check(gap3[(4, 11)] <= C(9, 2) and gap3[(5, 13)] <= C(11, 3) and gap3[(7, 17)] <= C(15, 5),
          "S9 gap-three examples satisfy bound")
    fam16 = gen_family(16, 7, gens7)
    out("   (7,16) group degrees: H6 points %s, {6,7,8} %s, outside %s" %
        (sorted(set(degrees(16, fam16)[:6])), sorted(set(degrees(16, fam16)[6:9])),
         sorted(set(degrees(16, fam16)[9:]))))
    check(sorted(set(degrees(16, fam16)[:6])) == [2023] and sorted(set(degrees(16, fam16)[6:9])) == [2030]
          and sorted(set(degrees(16, fam16)[9:])) == [1163], "S9 (7,16) degrees 2023/2030/1163")
    # Fano lifted-core coefficients 3,16,15,6,1 and winning counts 7,28,21,7,1
    win = [0] * 8
    winv = [0] * 8
    lm = [mask(x) for x in lines_def]
    for s in range(1 << 7):
        if any(g & s == g for g in lm):
            pc = bin(s).count("1")
            win[pc] += 1
            if s & 1:
                winv[pc] += 1
    check(win[3:] == [7, 28, 21, 7, 1] and winv[3:] == [3, 16, 15, 6, 1], "S9 Fano trace counts")
    # (5,13) degree via formula
    check(sum(winv[j] * C(13 - 7, 5 - j) for j in range(3, 8)) == 156, "S9 Fano core degree at (5,13)")


def core_degrees(n, k, s, win_counts, win_counts_v):
    dcore = sum(win_counts_v[j] * C(n - s, k - j) for j in range(len(win_counts)))
    dout = sum(win_counts[j] * C(n - s - 1, k - j - 1) for j in range(len(win_counts)))
    return dcore, dout


def stat_k2(k, degs_with_mult):
    lst = []
    for (d, m) in degs_with_mult:
        lst.extend([d] * m)
    lst.sort(reverse=True)
    return lst[k + 1] if len(lst) > k + 1 else 0


def sec9_sweeps(claims):
    out("[S9] exploratory sweeps recomputed")
    cnt = 0
    best = None
    for k in range(4, 65):
        for r in range((k + 4) // 2, k + 1):
            for gap in (2, 3, 4, 5):
                n = 2 * k + gap
                s = 2 * r - 1
                dc = sum(C(2 * r - 2, j - 1) * C(n - s, k - j) for j in range(r, k + 1))
                do = sum(C(s, j) * C(n - s - 1, k - 1 - j) for j in range(r, k))
                v = stat_k2(k, [(dc, s), (do, n - s)])
                m = v - C(n - 2, k - 2)
                cnt += 1
                if best is None or m > best:
                    best = m
    out("   odd majorities: %d cases, max margin %d" % (cnt, best))
    cnt2 = 0
    best2 = None
    for k in range(4, 13):
        for s in range(k + 2, 2 * k):
            for a in range(1, s):
                for w in (2, 3, 5):
                    for gap in (2, 3, 4, 5):
                        n = 2 * k + gap
                        W = w * a + (s - a)
                        dh = dl = dz = 0
                        for i in range(0, k):
                            for j in range(0, k - i):
                                rest = k - 1 - i - j
                                if 2 * (w * (i + 1) + j) > W:
                                    dh += C(a - 1, i) * C(s - a, j) * C(n - s, rest)
                                if 2 * (w * i + j + 1) > W:
                                    dl += C(a, i) * C(s - a - 1, j) * C(n - s, rest)
                                if 2 * (w * i + j) > W:
                                    dz += C(a, i) * C(s - a, j) * C(n - s - 1, rest)
                        v = stat_k2(k, [(dh, a), (dl, s - a), (dz, n - s)])
                        m = v - C(n - 2, k - 2)
                        cnt2 += 1
                        if best2 is None or m > best2:
                            best2 = m
    out("   two positive weights: %d cases, max margin %d" % (cnt2, best2))
    if claims:
        check(claims["sweeps"] == [[cnt, best], [cnt2, best2]], "S9 sweeps equal claims.json")
    # cyclic systems
    systems = [(7, (0, 1, 3), range(4, 11), [7, 28, 21, 7, 1]),
               (13, (0, 1, 3, 9), range(7, 12), [13, 117, 468, 1014, 1170, 702, 286, 78, 13, 1]),
               (11, (1, 3, 4, 5, 9), range(6, 10), [11, 66, 165, 165, 55, 11, 1])]
    excess = []
    for (s, base, ranks, expect) in systems:
        blocks = [tuple(sorted((x + i) % s for x in base)) for i in range(s)]
        check(is_intersecting(blocks), "S9 cyclic blocks intersect s=%d" % s)
        bm = [mask(x) for x in blocks]
        win = [0] * (s + 1)
        winv = [0] * (s + 1)
        for t in range(1 << s):
            if any(g & t == g for g in bm):
                pc = bin(t).count("1")
                win[pc] += 1
                if t & 1:
                    winv[pc] += 1
        check(win[len(base):] == expect, "S9 cyclic winning counts s=%d" % s)
        for k in ranks:
            for gap in (2, 3, 4):
                n = 2 * k + gap
                if n < s:
                    continue
                dc, do = core_degrees(n, k, s, win, winv)
                v = stat_k2(k, [(dc, s), (do, n - s)])
                if v > C(n - 2, k - 2):
                    excess.append((s, k, n))
    out("   cyclic systems: strict excesses %s" % excess)
    check(excess == [(7, 5, 12)], "S9 only Fano (5,12) exceeds among cyclic sweeps")


def sec9_majority_proof():
    out("[S9] strict-majority gap-two claim and k>=13 inequality")
    ok_all = True
    ok_mono = True
    for k in range(4, 301):
        n = 2 * k + 2
        D = C(n - 2, k - 2)
        prev = None
        for r in range((k + 4) // 2, k + 1):
            s = 2 * r - 1
            dc = sum(C(2 * r - 2, j - 1) * C(n - s, k - j) for j in range(r, k + 1))
            do = sum(C(s, j) * C(n - s - 1, k - 1 - j) for j in range(r, k))
            if not (stat_k2(k, [(dc, s), (do, n - s)]) < D):
                ok_all = False
            if prev is not None and not dc < prev:
                ok_mono = False
            prev = dc
            if r < k:
                ratio = Fr((r - 1) * (k - r), r * (n - k - r))
                if not ratio < 1:
                    ok_mono = False
    check(ok_all, "S9 odd strict majority d_{k+2}<D at n=2k+2, 4<=k<=300 (all r)")
    check(ok_mono, "S9 core degree strictly decreasing in r")
    ok = True
    okb = True
    for k in range(13, 1201):
        a = (k + 2) // 2  # ceil((k+1)/2)
        d = k - a
        N = 2 * k + 1
        tot = C(N, k - 1)
        Qn = sum(C(2 * a, j) * C(N - 2 * a, k - 1 - j) for j in range(a, k))
        Q = Fr(Qn, tot)
        if not (1 - 2 * Q > Fr(3, 2 * k + 1)):
            ok = False
        pk = Fr(C(2 * a, a) * C(2 * d + 1, d), C(2 * k + 1, k))
        if not (pk * pk * 4 * (k + 1) ** 2 >= 3 * k + 4):
            okb = False
        if not (Fr(3 * a, k + 1) - 1 >= Fr(1, 2)):
            okb = False
    check(ok, "S9 1-2Q>3/(2k+1) exact for 13<=k<=1200")
    check(okb, "S9 p_k^2 >= (3k+4)/(4(k+1)^2) for 13<=k<=1200")
    oku = True
    for j in range(1, 3001):
        u2 = Fr(C(2 * j, j) ** 2, 16 ** j)
        if not (u2 * 4 * j >= 1 and u2 * (3 * j + 1) <= 1):
            oku = False
    check(oku, "S9 1/(4j)<=u_j^2<=1/(3j+1), 1<=j<=3000")
    check(43 * 4 > 169 and all(Fr(12 * (k + 1), 2 * k + 1) < Fr(13, 2) for k in range(13, 2000)),
          "S9 sqrt(3k+4)>13/2>12(k+1)/(2k+1)")
    # gap-one construction at n = 2k+1
    okg = True
    for k in range(4, 81):
        n = 2 * k + 1
        D = C(n - 2, k - 2)
        dA = (C(n - 2, k - 2) - (k - 1)) + k
        dz = C(n - 1, k - 1) - 1 - (k + 1) * (k - 1)
        if not (dA == D + 1 and dz > D and C(2 * k - 1, k - 1) > k * k):
            okg = False
    check(okg, "S9 gap-one construction formula: k+2 high points for 4<=k<=80")
    for k in (4, 5, 6):
        n = 2 * k + 1
        z = 0
        A = list(range(1, k + 2))
        fam = [tuple(s) for s in combinations(A, k)]
        for s in combinations(range(1, n), k - 1):
            if len(set(s) & set(A)) >= 2:
                fam.append((0,) + s)
        v = dk2(n, k, fam)
        check(is_intersecting(fam) and v > C(n - 2, k - 2),
              "S9 gap-one construction explicit k=%d" % k)
    # unlabeled graphs on 5 and 6 vertices via Burnside
    from itertools import permutations
    res = []
    for nv in (5, 6):
        edges = list(combinations(range(nv), 2))
        idx = dict((e, i) for i, e in enumerate(edges))
        tot = 0
        nperm = 0
        for p in permutations(range(nv)):
            seen = [False] * len(edges)
            cyc = 0
            for i in range(len(edges)):
                if not seen[i]:
                    cyc += 1
                    j = i
                    while not seen[j]:
                        seen[j] = True
                        a, b2 = edges[j]
                        e2 = tuple(sorted((p[a], p[b2])))
                        j = idx[e2]
            tot += 2 ** cyc
            nperm += 1
        res.append(tot // nperm)
    check(res == [34, 156], "S9 orbit counts 34,156")


def snapshot_hashes(snap):
    import hashlib
    out("[S10] snapshot manifest (read-only integrity, informational)")
    try:
        lines = read_text(os.path.join(snap, "SHA256SUMS")).splitlines()
    except OSError:
        out("   SHA256SUMS unreadable")
        return
    good = 0
    for ln in lines:
        h, name = ln.split()
        dg = hashlib.sha256(read_bytes(os.path.join(snap, name))).hexdigest()
        check(dg == h, "S10 manifest %s" % name)
        good += dg == h
    listed = set(ln.split()[1] for ln in lines)
    present = set(os.listdir(snap)) - {"SHA256SUMS"}
    check(listed == present, "S10 manifest covers exactly the release files")
    out("   %d/%d manifest digests match; manifest covers all files: %s" %
        (good, len(lines), listed == present))


def main():
    snap = sys.argv[1] if len(sys.argv) > 1 else SNAP_DEFAULT
    me = os.path.abspath(__file__)
    out("HR3519 blinded audit (independent, zero-float)")
    bad = ast_hygiene(me)
    check(bad == [], "AST hygiene of this script: %s" % bad)
    out("[S0] AST hygiene of own script: %s" % ("clean" if not bad else bad))
    claims = None
    try:
        claims = json.loads(read_text(os.path.join(snap, "claims.json")))
    except OSError:
        out("   claims.json not found; running without cross-comparison")
    if claims is not None:
        check(claims.get("first_rank") == 2 and claims.get("universal_gap") == 3 and
              claims.get("thresholds") == [4, 8, 11, 13] and claims.get("tail_b") == 600 and
              claims.get("delete_through") == 11, "claims.json scalar fields")
    snapshot_hashes(snap)
    sec2_numerics()
    sec8_constants()
    sec8_elementary()
    sec9_examples(claims)
    sec9_sweeps(claims)
    sec9_majority_proof()
    sec7_all(claims)
    out("SUMMARY: %d checks, %d failures" % (NCHECK[0], len(FAILS)))
    for f in FAILS:
        out("  failed:", f)
    out("VERDICT_NUMERIC: %s" % ("ALL_CHECKS_PASS" if not FAILS else "FAILURES_PRESENT"))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
