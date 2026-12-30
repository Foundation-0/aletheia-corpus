"""Independent exact verifier for cert_dual_{4..8}.json.gz (blinded audit).

Written from the equations of REPORT.md sections 1-6.  Integers and Fractions
only.  Usage:
    python3 -I -B indep_groth_verifier.py                 everything
    python3 -I -B indep_groth_verifier.py verify  D
    python3 -I -B indep_groth_verifier.py mutate  D
    python3 -I -B indep_groth_verifier.py identities
"""
import gzip
import json
import sys
from fractions import Fraction as Q

SNAP = "[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/grothendieck_blinded_r1/"
ORDERS = (4, 5, 6, 7, 8)


class Reject(Exception):
    def __init__(self, tag, msg=""):
        Exception.__init__(self, tag + ": " + msg)
        self.tag = tag


def req(ok, tag, msg=""):
    if ok is not True:
        raise Reject(tag, msg)


# ------------------------------------------------------------------ input
def load(d):
    with open(SNAP + "cert_dual_%d.json.gz" % d, "rb") as fh:
        blob = gzip.decompress(fh.read())

    def pairs(items):
        out = {}
        for k, v in items:
            req(k not in out, "schema", "duplicate key")
            out[k] = v
        return out

    def bad(_):
        raise Reject("schema", "non-integer number")
    return json.loads(blob, parse_float=bad, parse_constant=bad, object_pairs_hook=pairs)


def ints_everywhere(node):
    stack = [node]
    while stack:
        x = stack.pop()
        if type(x) is dict:
            stack.extend(x.values())
        elif type(x) is list:
            stack.extend(x)
        else:
            req(type(x) is int, "schema", "non-int leaf")


def keys_are(x, names):
    req(type(x) is dict and sorted(x) == sorted(names), "schema", "key set")


# ----------------------------------------------------- univariate positivity
def pmul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def padd(*many):
    out = [Q(0)] * max(len(p) for p in many)
    for p in many:
        for i, x in enumerate(p):
            out[i] += x
    return out


def pscale(k, p):
    return [k * x for x in p]


def pval(p, x):
    acc = Q(0)
    for a in reversed(p):
        acc = acc * x + a
    return acc


def binom(n, k):
    if k < 0 or k > n:
        return 0
    top = bot = 1
    for i in range(k):
        top *= n - i
        bot *= i + 1
    return top // bot


def to_bernstein(p, lo, hi):
    """Bernstein ordinates as blossom values: b_i = f[lo^(m-i), hi^i]."""
    m = len(p) - 1
    out = []
    for i in range(m + 1):
        # elementary symmetric functions of the multiset lo^(m-i) hi^i
        sym = [Q(1)] + [Q(0)] * m
        for z in [lo] * (m - i) + [hi] * i:
            for k in range(m, 0, -1):
                sym[k] += z * sym[k - 1]
        out.append(sum((p[k] * sym[k] / binom(m, k) for k in range(m + 1)), Q(0)))
    return out


def casteljau(b):
    left, right = [b[0]], [b[-1]]
    while len(b) > 1:
        b = [(x + y) / 2 for x, y in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return left, right[::-1]


def sturm_no_root_inside(p, lo, hi):
    """True if p has no root in the open interval, by a Sturm chain."""
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    if len(p) == 1:
        return p[0] != 0
    # deflate endpoint zeros
    for z in (lo, hi):
        while len(p) > 1 and pval(p, z) == 0:
            q, acc = [], Q(0)
            for a in reversed(p):
                acc = acc * z + a
                q.append(acc)
            p = q[:-1][::-1]
    if len(p) == 1:
        return True
    chain = [p, [k * a for k, a in enumerate(p)][1:]]
    while len(chain[-1]) > 1:
        a, b = list(chain[-2]), chain[-1]
        while len(a) >= len(b):
            f = a[-1] / b[-1]
            for i in range(len(b)):
                a[len(a) - len(b) + i] -= f * b[i]
            a.pop()
        while a and a[-1] == 0:
            a.pop()
        if not a:
            break
        chain.append([-x for x in a])

    def changes(x):
        s = [v for v in (pval(q, x) for q in chain) if v != 0]
        return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))
    return changes(lo) == changes(hi)


def nonneg(p, lo, hi, tag):
    """p >= 0 on [lo,hi]: Bernstein + de Casteljau, then a Sturm cross-check."""
    p = [Q(x) for x in p]
    lo, hi = Q(lo), Q(hi)
    req(lo <= hi, tag, "interval reversed")
    work = [(to_bernstein(p, lo, hi), 0)]
    while work:
        b, depth = work.pop()
        if all(x >= 0 for x in b):
            continue
        req(b[0] >= 0 and b[-1] >= 0, tag, "negative value")
        req(depth < 24, tag, "subdivision depth")
        l, r = casteljau(b)
        work += [(l, depth + 1), (r, depth + 1)]
    if lo < hi:
        req(pval(p, (lo + hi) / 2) > 0 and sturm_no_root_inside(p, lo, hi), tag, "Sturm")


# ------------------------------------------------------ bivariate positivity
def bmul(f, g):
    out = {}
    for (i, j), u in f.items():
        for (k, l), v in g.items():
            key = (i + k, j + l)
            out[key] = out.get(key, 0) + u * v
    return out


def bsum(*terms):
    out = {}
    for k, f in terms:
        for key, v in f.items():
            out[key] = out.get(key, 0) + k * v
    return out


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def nonneg2(poly, ybox, rbox, tag):
    dy = max(i for i, _ in poly)
    dr = max(j for _, j in poly)
    rows = []                                    # rows[i] = Bernstein in r of coeff y^i
    for i in range(dy + 1):
        rows.append(to_bernstein([Q(poly.get((i, j), 0)) for j in range(dr + 1)], *rbox))
    cols = [to_bernstein([rows[i][j] for i in range(dy + 1)], *ybox) for j in range(dr + 1)]
    den = 1
    for c in cols:
        for x in c:
            den = den // gcd(den, x.denominator) * x.denominator
    grid = [[int(x * den) for x in c] for c in cols]      # grid[j][i]
    work = [(grid, 0)]
    while work:
        g, depth = work.pop()
        if min(min(r) for r in g) >= 0:
            continue
        req(min(g[0][0], g[0][-1], g[-1][0], g[-1][-1]) >= 0, tag, "negative corner")
        req(depth < 40, tag, "bivariate depth")
        a, b = [], []
        for r in g:                               # split in the current second axis
            m = len(r) - 1
            tri = [r]
            for _ in range(m):
                last = tri[-1]
                tri.append([x + y for x, y in zip(last, last[1:])])
            a.append([tri[k][0] << (m - k) for k in range(m + 1)])
            b.append([tri[m - k][-1] << k for k in range(m + 1)])
        for h in (a, b):
            work.append(([list(t) for t in zip(*h)], depth + 1))


# -------------------------------------------------------------------- PSD
def psd_pivots(mat, tag="psd"):
    """Exact LDL^T; negative pivot or nonzero column under a zero pivot rejects."""
    m = [[Q(x) for x in row] for row in mat]
    size = len(m)
    req(all(len(r) == size for r in m), tag, "shape")
    req(all(m[i][j] == m[j][i] for i in range(size) for j in range(i)), tag, "asymmetric")
    out = []
    low = [[Q(int(i == j)) for j in range(size)] for i in range(size)]
    for k in range(size):
        piv = m[k][k] - sum((low[k][t] ** 2 * out[t] for t in range(k)), Q(0))
        req(piv >= 0, tag, "negative pivot")
        for i in range(k + 1, size):
            res = m[i][k] - sum((low[i][t] * low[k][t] * out[t] for t in range(k)), Q(0))
            if piv == 0:
                req(res == 0, tag, "residual at zero pivot")
            else:
                low[i][k] = res / piv
        out.append(piv)
    back = [[sum((low[i][t] * out[t] * low[j][t] for t in range(size)), Q(0))
             for j in range(size)] for i in range(size)]
    req(back == m, tag, "LDL reconstruction")
    if size == 2:
        req(m[0][0] >= 0 and m[1][1] >= 0 and m[0][0] * m[1][1] >= m[0][1] ** 2, tag, "minors")
    return out


# --------------------------------------------------------------- constants
def pi_bounds():
    """Machin; partial sums of an alternating decreasing series bracket atan."""
    def bracket(q):
        s, k = Q(0), 0
        prev = s
        while k < 40:
            prev = s
            s += Q((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
            k += 1
        return min(s, prev), max(s, prev)
    # tan(4 atan(1/5) - atan(1/239)) = 1
    t2 = Q(2, 5) / (1 - Q(1, 25))
    t4 = 2 * t2 / (1 - t2 * t2)
    req((t4 - Q(1, 239)) / (1 + t4 * Q(1, 239)) == 1, "pi", "Machin identity")
    a, b = bracket(5), bracket(239)
    lo, hi = 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]
    req(Q(333, 106) < lo < hi < Q(355, 113) and hi - lo < Q(1, 10 ** 50), "pi", "width")
    return lo, hi


PI = pi_bounds()


def mean_height(d):
    """Enclosure of E|x_d| on S^(d-1): mu_1=1, mu_2=2/pi, mu_d=(d-2)/(d-1) mu_{d-2}."""
    lo, hi = (Q(1), Q(1)) if d % 2 else (2 / PI[1], 2 / PI[0])
    k = 1 if d % 2 else 2
    while k < d:
        k += 2
        lo, hi = lo * Q(k - 2, k - 1), hi * Q(k - 2, k - 1)
    return lo, hi


def benchmarks(d):
    """Upper rational bounds for the cited explicit lower endpoints."""
    p2 = PI[1] ** 2
    main = {4: Q(9624375, 63093368) * p2, 5: Q(704, 455), 6: Q(2625, 16384) * p2,
            7: Q(2048, 1275), 8: Q(205065, 1245184) * p2}[d]
    # d=4: later public claim (hexagon-based, 20 Dec 2026) not cited by the submission.
    extra = {4: [Q(9563625, 62681888) * p2], 8: [Q(165, 109)]}.get(d, [])
    return main, extra


# REPORT.md section 3 table: c, s, delta, epsilon, tail
TABLE = {
    4: (Q(7000, 5211), Q(1575, 10 ** 4), Q(47100, 10 ** 7), Q(51, 100), Q(32, 100)),
    5: (Q(1000, 611), Q(112, 1000), Q(46000, 10 ** 7), Q(47, 100), Q(36, 100)),
    6: (Q(35, 18), Q(100, 1000), Q(43296, 10 ** 7), Q(44, 100), Q(41, 100)),
    7: (Q(40000, 17727), Q(91, 1000), Q(40786, 10 ** 7), Q(42, 100), Q(46, 100)),
    8: (Q(4125, 1604), Q(84, 1000), Q(38553, 10 ** 7), Q(41, 100), Q(51, 100))}
CLAIM = {4: "1.506178283344", 5: "1.552402662600", 6: "1.586313126012",
         7: "1.611161921979", 8: "1.630132150095"}
GAIN = {4: "0.0006512070", 5: "0.0051499153", 6: "0.0050319033",
        7: "0.0048874121", 8: "0.0047415038"}
SLACKNESS = {4: "0.996415188", 5: "0.996559574", 6: "0.996751740",
             7: "0.996932777", 8: "0.997095250"}
LEAVES = {4: 38, 5: 39, 6: 46, 7: 51, 8: 57}


# ------------------------------------------------------- sphere inequality
class Setup:
    """All scalars of sections 3-6, built from the tensor identities."""

    def __init__(self, d, dual):
        keys_are(dual, ["s", "eps", "slack", "x0", "z0", "split", "tail", "rows", "strips", "psd"])
        g = Q(1, 10 ** 9)
        self.d, self.n = d, d - 1
        n = self.n
        e = self.e = Q(1, n)
        self.s, self.eps, self.delta = dual["s"] * g, dual["eps"] * g, dual["slack"] * g
        self.x0, self.z0 = dual["x0"] * g, dual["z0"] * g
        self.split, self.tail, self.xi = dual["split"] * g, dual["tail"] * g, dual["psd"] * g
        s = self.s
        req(0 < s < Q(1, 2), "range", "s")
        req(self.delta > 0, "range", "delta")
        req(0 < self.xi < 1, "range", "xi")
        req(0 < self.x0 < self.split < self.tail < 1 and self.z0 > 0, "range", "regions")
        self.S = S = Q(n + 6, 2) - s
        self.c = Q((n + 2) * (n + 4), 6) / S
        D3 = S * self.c                           # weight of |m3|^2/mu^2 inside G
        V = S * (1 - self.xi)
        # Blocks of m3(v): multiplicity * D3 * normalisation, minus first moment.
        self.K = [[3 * D3 / (n + 2) - V, -e * V], [-e * V, 3 * D3 * e * e - V * e * e]]
        self.J = [[3 * D3 * e - V, -e * V], [-e * V, D3 * e * e - V * e * e]]
        req(6 * D3 * e / (n + 2) == 1 + 4 * e, "identity", "pi_2 W_1 coefficient")
        req(6 * D3 / ((n + 2) * (n + 4)) == 1, "identity", "pi_3 W_0 coefficient")

        # Common-response quadratic, read off from its definition.
        def f(x, z):
            r3 = Q(2, n + 2) - e * z
            m = 1 - x
            return (S - D3 * Q(3 * n + 4, (n + 2) ** 2) - S * m * m
                    + D3 * (r3 ** 2 + 3 * e * (m - r3) ** 2))
        c00 = f(0, 0)
        cx2 = (f(1, 0) + f(-1, 0)) / 2 - c00
        cx1 = (f(1, 0) - f(-1, 0)) / 2
        cz2 = (f(0, 1) + f(0, -1)) / 2 - c00
        cz1 = (f(0, 1) - f(0, -1)) / 2
        cxz = f(1, 1) - c00 - cx1 - cx2 - cz1 - cz2
        self.A = (1 + 4 * e) / 3
        self.B0 = (1 + 2 * e) * (1 + 4 * e)
        self.C = (1 + 3 * e) * self.B0 / 6
        req(c00 == 0 and cx1 == 2 - 2 * s and cx2 == 4 * e + s, "identity", "X part")
        req(cz1 == self.A and cxz == -self.B0 and cz2 == self.C, "identity", "Z part")
        req(3 * D3 * e * e == self.B0 / 2, "identity", "rho coefficient")
        self.cx1, self.cx2 = cx1, cx2
        self.pivots = []

    def residual(self, lam, tau):
        """C' of equation (3)."""
        req(lam >= 0 and tau >= 0, "multiplier", "lambda/tau")
        return self.C + self.e * lam - tau - (1 - self.e) * lam ** 2 / (2 * self.B0)

    def psd(self, m, tag):
        self.pivots.append(psd_pivots(m, tag))


def schur_needed(big, form):
    """Least lam with [[big - f11, -f12],[-f12, lam - f22]] PSD."""
    head = big - form[0][0]
    req(head > 0, "psd-local", "Schur head")
    return form[1][1] + form[0][1] ** 2 / head


def meridian_pole(u):
    """Inequality (4), section 4."""
    n, eps = u.n, u.eps
    a0, b0 = Q(n + 4, 3), Q(1, n + 2)
    req(0 < eps <= 1 and a0 * b0 <= 1, "pole", "range")
    # r^3 chi' : value at r=1 and derivative coefficient match
    req(1 - a0 * b0 - a0 * (n + 1) * b0 + a0 - 1 == 0, "pole", "chi")
    req((a0 - 1) * (n + 4) == a0 * (n + 1), "pole", "chi'")
    for q2 in (Q(0), b0):
        req(2 - 3 * a0 * (b0 - q2) - eps * n * (b0 + q2) >= 0, "pole", "reflection")
    w = [n + 2 - a0 / 2, Q(n + 2)]
    lead = padd(w, [a0 - eps * n, Q(0), -Q(5, 2) * a0])
    nonneg(lead, 0, 1, "pole")
    ww = pmul(w, w)
    nonneg(padd(pmul(lead, lead), pscale(-1, pmul(ww, [Q(1), Q(0), Q(-1)]))), 0, 1, "pole")


def small_deficit(u, strips):
    """Section 4 (and 5 for order 4): X <= x0, Z <= z0."""
    e, s, eps, A, B0, dl = u.e, u.s, u.eps, u.A, u.B0, u.delta
    meridian_pole(u)
    lam = schur_needed(Q(1), u.K)
    tau = schur_needed(1 + 4 * e, u.J)
    u.psd([[1 - u.K[0][0], -u.K[0][1]], [-u.K[0][1], lam - u.K[1][1]]], "psd-local")
    u.psd([[1 + 4 * e - u.J[0][0], -u.J[0][1]], [-u.J[0][1], tau - u.J[1][1]]], "psd-local")
    C1 = u.residual(lam, tau)
    req(C1 <= 0, "local", "C' sign")

    def zcoef(a):
        """delta + P_a(X,Z) as [Z^0, Z^1, Z^2] polynomials in X."""
        return ([dl, -2 * s, 4 * e + s + a], [A + 2 * e, -(B0 + lam) - 2 * a * e], [C1 + a * e * e])

    def along(coef, num, den, lo, hi, tag):
        nonneg(padd(pmul(coef[0], pmul(den, den)), pmul(coef[1], pmul(num, den)),
                    pmul(coef[2], pmul(num, num))), lo, hi, tag)
    tenth = Q(1, 10)
    req(tenth <= u.x0, "local", "x0 below 1/10")
    P = zcoef(eps)
    req(P[2][0] <= 0, "local", "concavity")
    # d/dZ below the curve Z = X^2/(1+2eX): sqrt Z <= X <= x0
    req((A + 2 * e + eps) * u.x0 <= 1, "local", "slope below curve")
    req(u.x0 ** 2 <= u.z0, "local", "curve above z0")
    along(P, [Q(0), Q(0), Q(1)], [Q(1), 2 * e], tenth, u.x0, "local")
    along(P, [u.z0], [Q(1)], tenth, u.x0, "local")
    if u.n == 3:
        zlow = Q(11, 1000)
        req(zlow <= u.z0, "local", "z0 too small")
        along(P, [zlow], [Q(1)], Q(0), tenth, "local")
        along(P, [u.z0], [Q(1)], Q(0), tenth, "local")
        order_four(u, strips, tenth, zlow, tau)
        return
    req(strips == [], "schema", "strips present")
    yc = 2 / (11 * A)
    r0 = tenth / yc
    req(2 * yc <= Q(u.n, u.n + 2), "sharp", "reflection-free")
    req(3 * A * yc <= Q(1, 2) + A * yc / 4, "sharp", "absorb W1")
    req(0 < r0 <= 1 and eps >= A * (2 * r0 - r0 ** 2), "sharp", "tangent")
    g = (1 - 2 * e) / 3
    phi = [Q(0), Q(0), Q(1), g]
    slope = lambda x: 2 * x + 3 * g * x * x
    req(g >= 0 and e * slope(Q(1)) <= 1, "sharp", "phi slope at 1")
    req(2 - 2 * A * tenth >= (A + 2 * e) * slope(tenth), "sharp", "retained term")
    P = zcoef(A)
    req(P[2][0] <= 0 and pval(phi, tenth) <= u.z0, "sharp", "concavity")
    along(P, phi, [Q(1)], Q(0), tenth, "sharp")
    along(P, [u.z0], [Q(1)], Q(0), tenth, "sharp")


MOM4 = (Q(315, 143), Q(63, 143))
MOM6 = (Q(275625, 46189), Q(77175, 3553), Q(1587600, 46189))


STRIPS_OK = set()                                 # exact arguments already proved


def strip_profile(P, H, b, cp):
    """Inequality (7) for all Y in [0,3/5], R' in [0,32], z^2 in [0,1]."""
    if (P, H, b, cp) in STRIPS_OK:
        return
    strip_profile_proof(P, H, b, cp)
    STRIPS_OK.add((P, H, b, cp))


def strip_profile_proof(P, H, b, cp):
    A, q = Q(7, 9), Q(7, 3)
    req(P > 0 and b > 0 and cp > 0 and H >= 0, "strip", "signs")
    req(P >= q * Q(3, 5), "strip", "P >= 3q/5")
    req(2 / P - b * b / (4 * cp) >= Q(1, 2), "strip", "large R'")
    one = {(0, 0): Q(1)}
    den = {(0, 0): Q(1), (1, 0): -A}
    Rr = {(0, 1): Q(1)}
    V0 = bsum((1, bmul(den, {(0, 0): P, (0, 1): 2 / P, (1, 2): -b, (2, 3): cp})), (H, {(1, 0): Q(1)}))
    V1 = bmul(den, {(1, 0): -q})
    bracket = ({(0, 0): Q(2), (1, 0): -A}, {(0, 0): -Q(1, 2), (1, 0): -A / 4},
               {(0, 0): -Q(1, 8), (1, 0): A / 16})
    cost = bmul(bmul(den, den), Rr)
    t = [bsum((1, bmul(V0, V0)), (-4, bmul(cost, bracket[0]))),
         bsum((2, bmul(V0, V1)), (-4, bmul(cost, bracket[1]))),
         bsum((1, bmul(V1, V1)), (-4, bmul(cost, bracket[2])))]
    ctrl = [t[0], bsum((1, t[0]), (Q(1, 2), t[1])), bsum((1, t[0]), (1, t[1]), (1, t[2]))]
    cut = P * P / 2
    req(0 < cut < 32, "strip", "cut")
    for poly in ctrl:
        nonneg2(bmul(one, poly), (Q(0), Q(3, 5)), (Q(0), cut), "strip")
        nonneg2(poly, (Q(0), Q(3, 5)), (cut, Q(32)), "strip")


def order_four(u, strips, xmax, zmax, tau):
    e, s, A, B0 = u.e, u.s, u.A, u.B0
    lam = schur_needed(Q(0), u.K)
    u.psd([[-u.K[0][0], -u.K[0][1]], [-u.K[0][1], lam - u.K[1][1]]], "psd-local")
    C1 = u.residual(lam, tau)
    req(C1 < 0 and B0 + lam >= 0, "strip", "C' sign")
    lo = Q(0)
    req(type(strips) is list and len(strips) > 0, "strip-cover", "none")
    for item in strips:
        req(type(item) is list and len(item) == 4, "schema", "strip")
        hi, P, b, cp = Q(item[0], 1000), Q(item[1], 1000), Q(item[2], 10 ** 4), Q(item[3], 10 ** 4)
        req(lo < hi <= xmax, "strip-cover", "order")
        H = A + e * P - (B0 + lam) * hi + zmax * C1
        strip_profile(P, H, b, cp)
        over = max(Q(0), cp * MOM6[1] - b * MOM4[1] / (2 * hi))
        cube = cp * MOM6[0] + over ** 2 / (4 * cp * MOM6[2])
        # min over X in [lo,hi] of (4e+s)X^2 + (2-2s-P)X
        lin, quad = 2 - 2 * s - P, 4 * e + s
        x = -lin / (2 * quad)
        x = lo if x < lo else hi if x > hi else x
        low = quad * x * x + lin * x
        for probe in (lo, hi, (lo + hi) / 2):
            req(low <= quad * probe ** 2 + lin * probe, "strip", "X minimum")
        nonneg([u.delta + low, 1 - 2 / P, b * MOM4[0], -cube], 0, 2 * hi, "strip")
        lo = hi
    req(lo == xmax, "strip-cover", "incomplete")


def quad_region(lo, hi, zmin, r, p, v, a, b, t, tag="middle"):
    """rX^2+pX+v+(a+bX)Z+tZ^2 >= 0 for X in [lo,hi], Z >= zmin."""
    req(t > 0, tag, "t")
    slope = lambda x: a + b * x + 2 * t * zmin     # d/dZ at Z = zmin
    clamp = [v + a * zmin + t * zmin ** 2, p + b * zmin, r]
    free = [v - a * a / (4 * t), p - a * b / (2 * t), r - b * b / (4 * t)]
    points = [lo, hi]
    if b != 0:
        root = -(a + 2 * t * zmin) / b
        if lo < root < hi:
            points = [lo, root, hi]
    for x, y in zip(points, points[1:]):
        mid = (x + y) / 2
        nonneg(clamp if slope(mid) >= 0 else free, x, y, tag)


def middle_region(u, rows):
    """Section 6 apart from the meridian cover."""
    e, s, n = u.e, u.s, u.n
    # Gram matrix by int t^k g dt = n^((k+1)/2) int u^k r^(n+1-k) du (k odd).
    # int_0^1 u^k r^q du = (1/2) Beta((k+1)/2,(q+2)/2)... for odd k a finite product.
    def odd_integral(k, q):
        a = (k + 1) // 2
        val = Q(1, 2)
        for i in range(1, a):
            val *= i
        for i in range(a):
            val /= Q(q + 2, 2) + i
        return val
    g11 = n * odd_integral(1, n + 2)
    g12 = n ** 2 * odd_integral(3, n)
    g22 = n ** 3 * odd_integral(5, n - 2)
    req(g11 == 1 / (1 + 4 * e) and g12 == 2 / u.B0 and g22 == 8 / u.B0, "identity", "Gram")
    det = g11 * g22 - g12 ** 2
    req(det > 0, "identity", "Gram determinant")
    u.psd([[g22 / det - u.J[0][0], -g12 / det - u.J[0][1]],
           [-g12 / det - u.J[1][0], g11 / det - u.J[1][1]]], "psd-middle")
    out = []
    req(type(rows) is list and len(rows) == 2, "schema", "rows")
    for idx, row in enumerate(rows):
        req(type(row) is list and len(row) == 5, "schema", "row")
        P, extra, k, th, hs = (Q(x, 1000) for x in row)
        H = e + extra
        req(P >= 1 and H >= e, "profile", "D_t <= C_t")
        req(0 < k <= 1 and 0 <= th <= 1 and hs >= 0, "profile", "k/theta/h")
        a11 = 1 + k * th ** 2 - u.K[0][0]
        a12 = -k * th - u.K[0][1]
        req(a11 > 0, "psd-middle", "head")
        lam = u.K[1][1] - k + a12 ** 2 / a11
        u.psd([[a11, a12], [a12, k + lam - u.K[1][1]]], "psd-middle")
        t = u.residual(lam, Q(0))
        q = (u.cx2, u.cx1 - P, u.delta - hs, u.A + P * e - H, -(u.B0 + lam), t)
        if idx == 0:
            quad_region(Q(0), u.x0, u.z0, *q)
            quad_region(u.x0, u.split, Q(0), *q)
        else:
            quad_region(u.split, u.tail, Q(0), *q)
        out.append((P, H, k, th, hs))
    return out


def decagon():
    """24/25 cut: exact arithmetic in Z[z]/(z^4-z^3+z^2-z+1), z = exp(i pi/5)."""
    def power(k):
        v = [1, 0, 0, 0]
        for _ in range(k % 10):
            top = v[3]
            v = [-top, v[0] + top, v[1] - top, v[2] + top]
        return v
    req(power(5) == [-1, 0, 0, 0], "decagon", "root")
    for freq in (1, 3, 7, 9):
        tot = [0] * 4
        for k in range(5):
            tot = [x + (-1) ** k * y for x, y in zip(tot, power(freq * k))]
        req(tot == [0] * 4, "decagon", "annihilation")
    worst = Q(0)
    for mask in range(32):
        f = [1 if mask >> i & 1 else -1 for i in range(5)]
        alt = f[0] - f[1] + f[2] - f[3] + f[4]
        proj = [x - Q(alt * (-1) ** i, 5) for i, x in enumerate(f)]
        worst = max(worst, sum(x * x for x in proj))
    req(worst == Q(24, 5), "decagon", "maximum")
    return worst / 5


def far_region(u, gamma):
    d, c = u.d, u.c
    alpha = (1 - 3 * c / (d + 2)) / d
    beta = 6 * c / (d * (d + 2) * (d + 4))
    req(alpha >= beta > 0 and alpha >= u.xi / d, "tail", "alpha/beta")
    lo, hi = mean_height(d)
    lhs = gamma * beta + (alpha - beta) * d * hi ** 2 * (1 - u.tail) ** 2
    factor = 1 - c * Q(3 * d + 1, (d + 1) ** 2) + u.delta / u.S
    req(factor > 0, "tail", "bound sign")
    # The report promises a LOWER enclosure on the right; the submitted code
    # uses the upper one.  Require the stronger statement.
    req(lhs <= lo ** 2 * factor, "tail", "projection bound")
    return hi ** 2 * factor


def sphere_bound(d, dual):
    u = Setup(d, dual)
    small_deficit(u, dual["strips"])
    rows = middle_region(u, dual["rows"])
    ustar = far_region(u, decagon())
    w = (u.xi / 4, 1 - u.xi / 2, u.xi / 4)
    # C = w0|m(a)|^2 + w1 m(a).m(b) + w2|m(b)|^2 - c m3(a).m3(b); compare p,v form
    req(sum(w) == 1 and min(w) >= 0, "cut", "weights")
    for a, b in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 3)):
        p, v = Q(a + b, 2), Q(a - b, 2)
        req(p * p - (1 - u.xi) * v * v == w[0] * a * a + w[1] * a * b + w[2] * b * b, "cut", "form")
        req(p * p - v * v == a * b, "cut", "polarisation")
    u.psd([[w[0], (w[1] - 1) / 2], [(w[1] - 1) / 2, w[2]]], "cut")
    return u, ustar, rows


# --------------------------------------------------------- meridian cover
CELLS = 1536
UP = 10 ** 18


def meridian_table(n, row):
    P, H, k, th, hs = row
    p1, h1, t1 = P * 1000, H * n * 1000, th * 1000
    req(p1.denominator == h1.denominator == t1.denominator == 1, "schema", "row scale")
    p1, h1, t1 = int(p1), int(h1), int(t1)
    M2 = CELLS * CELLS
    out = []
    for i in range(CELLS + 1):
        r, u, v = M2 - i * i, 2 * i * CELLS, M2 + i * i
        req(r * r + u * u == v * v, "identity", "circle")
        front = 2 * n * M2 * r ** (n - 1) * UP
        out.append((8 * r * 1000 * r * r, 8 * r * (1000 * n * u * u - t1 * r * r),
                    4 * u * (p1 * r * r + h1 * u * u), 1000 * u * v * v, front, v ** (n + 3)))
    return out


def rectangle_value(n, row, table, box):
    """Rational upper bound of (9); every node value is rounded up."""
    P, H, k, th, hs = row
    y0, z0 = (box[0] + box[1]) / 2, (box[2] + box[3]) / 2
    den = y0.denominator * z0.denominator // gcd(y0.denominator, z0.denominator)
    yi, zi = int(y0 * den), int(z0 * den)
    total = 0
    for i, (cy, cz, cost, bonus, front, vv) in enumerate(table):
        first = abs(cy * yi + cz * zi) - den * cost
        best = max(0, first, first // 2 + den * bonus)
        if best:
            val = -((-front * best) // (vv * 4000 * den))
            total += val if i in (0, CELLS) else 2 * val
    m = n + 3
    curv = 2 * n * (4 * m * m + 2 * m) * (2 * abs(y0 - z0 * th) + 2 * n * abs(z0) + P + n * H + 1)
    integral = Q(total, 2 * CELLS * UP) + curv / (12 * CELLS ** 2)
    ay, az = (box[1] - box[0]) / 2, (box[3] - box[2]) / 2
    return integral + n * (ay ** 2 - y0 ** 2 + (az ** 2 - z0 ** 2) / k)


COVER_CACHE = {}


def walk_cover(n, row, code):
    key = (n, row, tuple(code))
    if key in COVER_CACHE:
        return COVER_CACHE[key]
    table = meridian_table(n, row)
    pos = [0]
    stats = [0, Q(0)]                             # leaves, covered area

    def visit(box, depth):
        req(pos[0] < len(code), "cover", "truncated")
        bit = code[pos[0]]
        pos[0] += 1
        req(bit in (0, 1) and depth < 60, "cover", "symbol")
        l, r, b, t = box
        if bit == 0:
            req(rectangle_value(n, row, table, box) <= row[4], "cover-value", "leaf above h*")
            stats[0] += 1
            stats[1] += (r - l) * (t - b)
        elif r - l >= t - b:
            c = (l + r) / 2
            visit((l, c, b, t), depth + 1)
            visit((c, r, b, t), depth + 1)
        else:
            c = (b + t) / 2
            visit((l, r, b, c), depth + 1)
            visit((l, r, c, t), depth + 1)
    visit((Q(0), Q(1), Q(-2), Q(2)), 0)
    req(pos[0] == len(code), "cover", "trailing")
    req(stats[1] == 4, "cover", "area")
    COVER_CACHE[key] = stats[0]
    return stats[0]


# ------------------------------------------------------------ finite game
TABLES = {}


def polar_tables(N, L, W, d):
    key = (N, L, W, d)
    if key not in TABLES:
        h2 = 4 * N * N
        pts = [((L * (h2 - l * l)) // (h2 + l * l), (L * 4 * N * l) // (h2 + l * l))
               for l in range(2 * N + 1)]
        wts = []
        for j in range(2, d + 1):
            wts.append([(W * h2 * (h2 - l * l) ** (j - 2)) // (h2 + l * l) ** (j - 1)
                        for l in range(2 * N + 1)])
        TABLES[key] = (pts, wts)
    return TABLES[key]


def check_grid(d, grid):
    keys_are(grid, ["N", "L", "W", "nodes", "weights"])
    N, L, W = grid["N"], grid["L"], grid["W"]
    req(1 <= N <= 10 ** 5 and L > 0 and W > 0, "grid", "scales")
    req(type(grid["nodes"]) is list and len(grid["nodes"]) == 2 * N + 1, "grid", "node count")
    for q in grid["nodes"]:
        req(type(q) is list and len(q) == 2 and min(q) >= 0 and q[0] ** 2 + q[1] ** 2 <= L * L,
            "grid-norm", "r^2+u^2 > L^2")
    pts, wts = polar_tables(N, L, W, d)
    req([tuple(q) for q in grid["nodes"]] == pts, "grid", "node table")
    req(grid["weights"] == wts, "grid", "weight table")
    return N, L, W, pts, wts


def level_sums(N, pts, col):
    """g[p,q,s,t] = sum over cells and Simpson nodes of w r^p u^q rm^s um^t."""
    g = {}
    shape = [(p, q) for p in range(4) for q in range(4 - p)]
    for i in range(N):
        rm, um = pts[2 * i + 1]
        cell = [0] * len(shape)
        for off, mult in ((0, 1), (1, 4), (2, 1)):
            r, u = pts[2 * i + off]
            w = mult * col[2 * i + off]
            rp = (1, r, r * r, r * r * r)
            up = (w, w * u, w * u * u, w * u * u * u)
            for a, (p, q) in enumerate(shape):
                cell[a] += rp[p] * up[q]
        for a, (p, q) in enumerate(shape):
            for key, f in (((p, q, 0, 0), 1), ((p, q, 1, 0), rm), ((p, q, 0, 1), um)):
                g[key] = g.get(key, 0) + cell[a] * f
    return g


GAMES = {}


def game_values(N, L, W, pts, wts, c0, c1):
    """Exact Q, witness and total mass by lifting joint moments level by level.

    A state (k, f) holds sum_nodes w * U_k * prod_{a in f} X_a over the polar
    levels treated so far (k = 0: no coarse coordinate chosen yet).
    """
    key = (N, L, W, len(wts), c0, c1)
    if key in GAMES:
        return GAMES[key]
    d = len(wts) + 1
    base = {}
    for k in (0, 1):
        for q in range(4):
            if (k + q) % 2 == 0:
                base[k, (1,) * q] = 2
    sign = None
    mass = 2
    totals = []
    for j in range(2, d + 1):
        g = level_sums(N, pts, wts[j - 2])
        totals.append(g[0, 0, 0, 0])
        mass *= 2 * g[0, 0, 0, 0]
        unit = L ** (j - 2)

        def lift(flip):
            new = {}
            for (k, f), val in base.items():
                p = len(f)
                for q in range(4 - p):
                    for pick in ((0, 1) if k == 0 else (0,)):
                        if (q + pick + flip) % 2:
                            continue
                        kk = j if pick else k
                        s = 1 if k else 0
                        nk = (kk, f + (j,) * q)
                        new[nk] = new.get(nk, 0) + 2 * val * g[p, q, s, pick] * unit ** (q + pick)
            return new
        if j == d:
            sign = lift(1)
        base = lift(0)
    R = L ** (d - 1)

    def form(state, wanted):
        one = three = 0
        for (k, f), val in state.items():
            if not wanted(k):
                continue
            if len(f) == 1:
                one += val * val
            elif len(f) == 3:
                kinds = len(set(f))
                three += {1: 1, 2: 3, 3: 6}[kinds] * val * val
        return c0 * R ** 4 * one - c1 * three
    num = form(base, lambda k: k > 0)
    wit = form(sign, lambda k: k == 0)
    GAMES[key] = (num, wit, mass, totals)
    return GAMES[key]


def fourth_derivative(p):
    series = [1, 0, 0, 0, 0]
    for _ in range(p):
        up = [series[i] + (series[i - 1] if i else 0) for i in range(5)]      # (1+z)
        acc, series = 0, []
        for x in up:                                                           # /(1-z)
            acc += x
            series.append(acc)
    return 24 * series[4]


def transfer_error(d, N, L, W, totals, c):
    # Simpson exact on cubics; fourth moments of the displacement (cell width 1)
    for k in range(4):
        exact = Q(1, (k + 1) * 2 ** k) if k % 2 == 0 else Q(0)
        rule = (Q(-1, 2) ** k + 4 * Q(0) ** k + Q(1, 2) ** k) / 6
        req(exact == rule, "transfer", "cubic exactness")
    req((Q(1, 80) + Q(1, 48)) / 24 == Q(1, 720), "transfer", "constant")
    out = Q(0)
    for h, coef in ((1, Q(1)), (3, c)):
        tot = Q(0)
        for j, t in enumerate(totals, 2):
            m = Q(t, 6 * N * W)
            req(m > 0, "transfer", "mass")
            tot += (Q(fourth_derivative(j - 1 + h) + fourth_derivative(j - 1), 720 * N ** 4)
                    + Q(2, W)) / m + Q(2 * h, L)
        out += 2 * coef * tot
    return out


def close_bound(num, wit, R, scale, ustar, err):
    req(ustar > 0 and err >= 0 and scale > 0, "close", "signs")
    x = scale * (ustar + err)
    B = -((-x.numerator) // x.denominator)
    req(num > 0, "close", "Q <= 0")
    req(wit > 0, "close", "witness <= 0")
    req(wit <= B, "witness", "sign vector beats the claimed upper bound")
    return B, Q(num, R * R * B)


# ----------------------------------------------------------------- driver
def verify(cert, d, stored=True, table=True):
    """stored=False: ignore redundant stored fields, test the mathematics only."""
    try:
        return verify_inner(cert, d, stored, table)
    except (TypeError, KeyError, IndexError, AttributeError, ZeroDivisionError) as exc:
        raise Reject("schema", type(exc).__name__)


def verify_inner(cert, d, stored, table):
    ints_everywhere(cert)
    keys_are(cert, ["d", "dual", "pivots", "cover", "grid", "coeff", "witness_rule", "result"])
    req(d in ORDERS and cert["d"] == d, "dimension", "d")
    req(cert["witness_rule"] == [d, d], "dimension", "witness rule")
    N, L, W, pts, wts = check_grid(d, cert["grid"])
    u, ustar, rows = sphere_bound(d, cert["dual"])
    if table:
        req((u.c, u.s, u.delta, u.eps, u.tail) == TABLE[d], "report-table", "section 3 table")
        req((u.x0, u.z0, u.split) == (Q(19, 100), Q(16, 100), Q(27, 100)), "report-table", "regions")
        req(u.xi == Q(1, 10 ** 5), "report-table", "xi")
    if stored:
        req(cert["pivots"] == [[[x.numerator, x.denominator] for x in p] for p in u.pivots],
            "pivots", "stored LDL")
    req(type(cert["cover"]) is list and len(cert["cover"]) == 2, "cover", "two covers")
    leaves = sum(walk_cover(d - 1, row, code) for row, code in zip(rows, cert["cover"]))
    excess = 0
    R = L ** (d - 1)
    c0, c1 = u.c.denominator, u.c.numerator
    req(cert["coeff"] == [c0 * R ** 4, -c1], "coefficients", "c0 R^4, -c1")
    num, wit, mass, totals = game_values(N, L, W, pts, wts, c0, c1)
    scale = c0 * R ** 6 * mass ** 2
    err = transfer_error(d, N, L, W, totals, u.c)
    B, ratio = close_bound(num, wit, R, scale, ustar, err)
    if stored:
        res = cert["result"]
        keys_are(res, ["size", "R", "Q", "witness", "B", "scale", "quadrature_error", "ratio"])
        # Any integer >= the least admissible B is a valid denominator.  The file
        # may exceed mine because it used a coarser enclosure of pi.
        claimed = res["B"]
        req(claimed >= B, "result-B", "claimed B below the proved upper bound")
        req((claimed - B) * 10 ** 20 < B, "result-B", "claimed B unexpectedly loose")
        excess = claimed - B
        B, ratio = claimed, Q(num, R * R * claimed)
        mine = {"size": 2 * (2 * N) ** (d - 1), "R": R, "Q": num, "witness": wit, "B": B,
                "scale": scale, "quadrature_error": [err.numerator, err.denominator],
                "ratio": [ratio.numerator, ratio.denominator]}
        for name in mine:
            req(res[name] == mine[name], "result-" + name, "stored value differs")
    main, others = benchmarks(d)
    req(ratio > main and all(ratio > x for x in others), "benchmark", "no strict gain")
    return {"ratio": ratio, "B": B, "Q": num, "wit": wit, "leaves": leaves, "err": err,
            "main": main, "ustar": ustar, "u": u, "scale": scale, "R": R,
            "excess": excess}


def digits(x, k):
    n = x.numerator * 10 ** k // x.denominator
    return "%d.%s" % (n // 10 ** k, str(n % 10 ** k).zfill(k))


def digits_up(x, k):
    """k-place decimal strictly above x."""
    return digits(Q(x.numerator * 10 ** k // x.denominator + 1, 10 ** k), k)


def run_verify(d):
    out = verify(load(d), d)
    r = out["ratio"]
    req(r > Q(CLAIM[d]) and digits(r, 12) == CLAIM[d], "claim", "decimal")
    req(r - out["main"] > Q(GAIN[d]) and digits(r - out["main"], 10) == GAIN[d], "claim", "gain")
    req(digits(Q(out["wit"], out["B"]), 9) == SLACKNESS[d], "claim", "witness/B")
    req(out["leaves"] == LEAVES[d], "claim", "leaves")
    print("d=%d ACCEPT K_G(%d) > %s | benchmark < %s | gain > %s | witness/B = %s.. | leaves %d | "
          "E_grid < 1e-9: %s | ratio bits %d/%d"
          % (d, d, digits(r, 18), digits_up(out["main"], 18), digits(r - out["main"], 15),
             digits(Q(out["wit"], out["B"]), 12), out["leaves"], out["err"] < Q(1, 10 ** 9),
             r.numerator.bit_length(), r.denominator.bit_length()))
    for x in benchmarks(d)[1]:
        print("d=%d further benchmark < %s, exceeded by more than %s" % (d, digits_up(x, 18), digits(r - x, 12)))


# --------------------------------------- analytic identities (sections 3, 5)
def sdiff2(f, nv):
    """Laplacian of {exponent tuple (nv spatial, rest parameters): coeff}."""
    out = {}
    for ex, v in f.items():
        for i in range(nv):
            if ex[i] > 1:
                key = ex[:i] + (ex[i] - 2,) + ex[i + 1:]
                out[key] = out.get(key, 0) + v * ex[i] * (ex[i] - 1)
    return {k: v for k, v in out.items() if v}


def smul(f, g):
    out = {}
    for a, x in f.items():
        for b, y in g.items():
            key = tuple(map(int.__add__, a, b))
            out[key] = out.get(key, 0) + x * y
    return {k: v for k, v in out.items() if v}


def ssum(*terms):
    out = {}
    for k, f in terms:
        for key, v in f.items():
            out[key] = out.get(key, 0) + k * v
    return {k: v for k, v in out.items() if v}


def harmonic_part(f, deg, want, nv):
    """Restriction to the sphere of f (homogeneous of degree deg), projected to
    degree-`want` harmonics.  Uses Delta(|x|^(2j) h_l) = 2j(2j+2l+nv-2)|x|^(2j-2) h_l."""
    width = len(next(iter(f)))
    rad = {tuple(2 * int(i == a) for i in range(width)): 1 for a in range(nv)}
    comp = {}
    rest = f
    for j in range(deg // 2, -1, -1):
        l = deg - 2 * j
        g = rest
        con = 1
        for t in range(j, 0, -1):
            g = sdiff2(g, nv)
            con *= 2 * t * (2 * t + 2 * l + nv - 2)
        h = ssum((Q(1, con), g))
        req(not sdiff2(h, nv), "identity", "not harmonic")
        comp[l] = h
        back = h
        for _ in range(j):
            back = smul(back, rad)
        rest = ssum((1, rest), (-1, back))
    req(not rest, "identity", "harmonic decomposition")
    return comp.get(want, {})


def sphere_mean(f, nv):
    out = {}
    for ex, v in f.items():
        sp = ex[:nv]
        if any(a % 2 for a in sp):
            continue
        num, tot = 1, 0
        for a in sp:
            for b in range(1, a, 2):
                num *= b
                tot += 1
        den = 1
        for i in range(tot):
            den *= nv + 2 * i
        key = (0,) * nv + ex[nv:]
        out[key] = out.get(key, 0) + v * Q(num, den)
    return {k: v for k, v in out.items() if v}


def identities():
    # Kernels t^k: Schur's lemma on each O(m)-irreducible harmonic space, so one
    # test harmonic per degree determines the eigenvalue.
    for m in range(3, 9):
        nv = m
        ex = lambda *p: tuple(p) + (0,) * (2 * m - len(p))
        tests = {0: {ex(): 1}, 1: {ex(1): 1}, 2: {ex(1, 1): 1}, 3: {ex(1, 1, 1): 1}}
        want = {(0, 0): Q(1), (1, 1): Q(1, m), (2, 0): Q(1, m), (2, 2): Q(2, m * (m + 2)),
                (3, 1): Q(3, m * (m + 2)), (3, 3): Q(6, m * (m + 2) * (m + 4))}
        dot = {}
        for i in range(m):
            v = [0] * (2 * m)
            v[i] = v[m + i] = 1
            dot[tuple(v)] = 1
        ker = {ex(): 1}
        for k in range(4):
            for l, h in tests.items():
                got = sphere_mean(smul(ker, h), nv)
                shifted = {(0,) * m + key[:m]: v for key, v in h.items()}
                target = ssum((want.get((k, l), Q(0)), shifted))
                # homogenise: eigenvalue * h(x) * |x|^(k-l)
                for _ in range((k - l) // 2):
                    target = smul(target, {(0,) * (m + i) + (2,) + (0,) * (m - 1 - i): 1
                                           for i in range(m)})
                req(got == target, "identity", "t^%d on degree %d in R^%d" % (k, l, m))
            ker = smul(ker, dot)
    print("identities: kernels 1,t,t^2,t^3 on S^(m-1), m=3..8: OK")
    # Fourth/sixth moments for the general harmonic cubic on S^2.
    nv, np = 3, 7
    cubics = [{(3, 0, 0): 1, (1, 2, 0): -3}, {(0, 3, 0): 1, (2, 1, 0): -3}, {(1, 1, 1): 1},
              {(2, 0, 1): 1, (0, 2, 1): -1}, {(0, 0, 3): 2, (2, 0, 1): -3, (0, 2, 1): -3},
              {(1, 0, 2): 4, (3, 0, 0): -1, (1, 2, 0): -1}, {(0, 1, 2): 4, (0, 3, 0): -1, (2, 1, 0): -1}]
    for i, a in enumerate(cubics):
        req(not sdiff2(a, 3), "identity", "cubic not harmonic")
        for b in cubics[:i]:
            req(not sphere_mean(smul(a, b), 3), "identity", "cubics not orthogonal")
    h = {}
    for i, a in enumerate(cubics):
        for key, v in a.items():
            h[key + tuple(int(i == t) for t in range(np))] = v
    h2 = smul(h, h)
    h3 = smul(h2, h)
    Nh = sphere_mean(h2, nv)
    m = harmonic_part(h2, 6, 2, nv)
    Dh = sphere_mean(smul(m, m), nv)
    Qh = harmonic_part(smul(h, m), 5, 3, nv)
    T = sphere_mean(smul(Qh, Qh), nv)
    N2 = smul(Nh, Nh)
    req(not ssum((1, sphere_mean(smul(h2, h2), nv)), (-MOM4[0], N2), (-MOM4[1], Dh)),
        "identity", "fourth moment")
    req(not ssum((1, sphere_mean(smul(h3, h3), nv)), (-MOM6[0], smul(N2, Nh)),
                 (-MOM6[1], smul(Nh, Dh)), (MOM6[2], T)), "identity", "sixth moment")
    req(not ssum((1, sphere_mean(smul(h, Qh), nv)), (-1, Dh)), "identity", "<h,Q>=D")
    print("identities: <h^4>, <h^6>, <h,Q_h>=D_h for all harmonic cubics on S^2: OK")


# -------------------------------------------------------------- mutations
def clone(x):
    if type(x) is dict:
        return {k: clone(v) for k, v in x.items()}
    if type(x) is list:
        return [clone(v) for v in x]
    return x


def with_change(cert, *changes):
    out = clone(cert)
    for path, val in changes:
        at = out
        for key in path[:-1]:
            at = at[key]
        req(at[path[-1]] != val, "no-op", str(path))
        at[path[-1]] = val
    return out


def mutation_list(d, cert, good):
    """(name, thunk, accepted rejection tags).  'forged' ones ignore stored
    pivots/results, so only the mathematics can reject them."""
    res, grid, dual = cert["result"], cert["grid"], cert["dual"]
    N, L = grid["N"], grid["L"]
    out = []

    def full(name, tags, *ch):
        out.append((name, lambda: verify(with_change(cert, *ch), d), tags))

    def forged(name, tags, *ch):
        out.append(("forged " + name, lambda: verify(with_change(cert, *ch), d, False, False), tags))

    def raw(name, tags, fn):
        out.append((name, fn, tags))
    full("ratio numerator +1", {"result-ratio"}, (("result", "ratio", 0), res["ratio"][0] + 1))
    full("ratio denominator -1", {"result-ratio"}, (("result", "ratio", 1), res["ratio"][1] - 1))
    full("Q sign flipped", {"result-Q"}, (("result", "Q"), -res["Q"]))
    full("B lowered to witness-1", {"result-B"}, (("result", "B"), res["witness"] - 1))
    low = good["B"] - good["excess"] - 1            # one below the least admissible B
    lowq = Q(res["Q"], res["R"] ** 2 * low)
    full("B one below admissible, ratio made consistent", {"result-B"}, (("result", "B"), low),
         (("result", "ratio"), [lowq.numerator, lowq.denominator]))
    full("B lowered by one, ratio kept", {"result-B", "result-ratio"}, (("result", "B"), res["B"] - 1))
    full("transfer error zeroed", {"result-quadrature_error"}, (("result", "quadrature_error"), [0, 1]))
    full("cubic sign flipped", {"coefficients"}, (("coeff", 1), -cert["coeff"][1]))
    full("linear sign flipped", {"coefficients"}, (("coeff", 0), -cert["coeff"][0]))
    full("node off the ball", {"grid-norm"}, (("grid", "nodes", N, 0), L))
    full("node inside ball but altered", {"grid"}, (("grid", "nodes", 3, 1), grid["nodes"][3][1] - 1))
    full("density entry +1", {"grid"}, (("grid", "weights", d - 2, 7), grid["weights"][d - 2][7] + 1))
    full("witness rule axis 1", {"dimension"}, (("witness_rule", 0), 1))
    full("stored pivot negated", {"pivots"}, (("pivots", 0, 0, 0), -cert["pivots"][0][0][0]))
    full("zero pivot replaced", {"pivots"}, (("pivots", -1, 1), [1, 10 ** 9]))
    full("cover 0 last leaf dropped", {"cover"}, (("cover", 0), cert["cover"][0][:-1]))
    full("cover 1 trailing leaf", {"cover"}, (("cover", 1), cert["cover"][1] + [0]))
    full("cover 0 collapsed to root", {"cover-value"}, (("cover", 0), [0]))
    full("cover 1 collapsed to root", {"cover-value"}, (("cover", 1), [0]))
    # semantic attacks on the dual, stored fields ignored
    forged("slack 0.7x", {"local", "sharp", "strip"}, (("dual", "slack"), dual["slack"] * 7 // 10))
    forged("slack 1e-9", {"local", "sharp", "strip"}, (("dual", "slack"), 1))
    forged("eps 0.70", {"pole"}, (("dual", "eps"), 700000000))
    forged("eps 0.05", {"local", "sharp"}, (("dual", "eps"), 50000000))
    forged("tail start 0.28", {"tail"}, (("dual", "tail"), 280000000))
    forged("s 0.30", {"local", "sharp", "strip", "tail"}, (("dual", "s"), 300000000))
    forged("h* row 0 minus 6/1000", {"cover-value"}, (("dual", "rows", 0, 4), dual["rows"][0][4] - 6))
    forged("h* row 1 minus 12/1000", {"cover-value"}, (("dual", "rows", 1, 4), dual["rows"][1][4] - 12))
    forged("h* row 0 0.5", {"middle"}, (("dual", "rows", 0, 4), 500))
    forged("h* row 1 0.5", {"middle"}, (("dual", "rows", 1, 4), 500))
    forged("P row 0 below 1", {"profile"}, (("dual", "rows", 0, 0), 990))
    forged("H row 1 below e", {"profile"}, (("dual", "rows", 1, 1), -1))
    forged("P row 1 to 1.9", {"middle"}, (("dual", "rows", 1, 0), 1900))
    forged("xi zero", {"range"}, (("dual", "psd"), 0))
    forged("xi 0.6", {"psd-local", "local", "sharp", "strip", "multiplier"}, (("dual", "psd"), 600000000))
    forged("x0 beyond slope range", {"local"}, (("dual", "x0"), 265000000))
    # closing inequality
    raw("U* lowered below witness", {"witness"}, lambda: close_bound(
        good["Q"], good["wit"], good["R"], good["scale"],
        good["ustar"] * Q(good["wit"], good["B"]) * Q(999, 1000), Q(0)))
    raw("witness set to B+1", {"witness"}, lambda: close_bound(
        good["Q"], good["B"] + 1, good["R"], good["scale"], good["ustar"], good["err"]))
    raw("Q negated at closing", {"close"}, lambda: close_bound(
        -good["Q"], good["wit"], good["R"], good["scale"], good["ustar"], good["err"]))
    raw("negative transfer budget", {"close"}, lambda: close_bound(
        good["Q"], good["wit"], good["R"], good["scale"], good["ustar"], -good["err"]))
    if d == 4:
        st = dual["strips"]
        forged("strip last dropped", {"strip-cover"}, (("dual", "strips"), st[:-1]))
        forged("strip duplicated", {"strip-cover"}, (("dual", "strips"), [st[0]] + st))
        forged("strips empty", {"strip-cover"}, (("dual", "strips"), []))
        forged("strips merged into one", {"strip"}, (("dual", "strips"), [st[-1]]))
        for i in (0, 9, 19):
            forged("strip %d b +20%%" % i, {"strip"}, (("dual", "strips", i, 2), st[i][2] * 6 // 5))
            forged("strip %d c' halved" % i, {"strip"}, (("dual", "strips", i, 3), st[i][3] // 2))
            forged("strip %d P below 7/5" % i, {"strip"}, (("dual", "strips", i, 1), 1390))
            forged("strip %d P +0.3" % i, {"strip"}, (("dual", "strips", i, 1), st[i][1] + 300))
    else:
        forged("extraneous strip", {"schema"}, (("dual", "strips"), [[100, 1660, 5247, 2468]]))
    if d == 5:
        tiny = Q(1, 10 ** 12)
        raw("PSD: indefinite", {"psd"}, lambda: psd_pivots([[1, 2], [2, 1]]))
        raw("PSD: zero pivot residual", {"psd"}, lambda: psd_pivots([[0, 1], [1, 5]]))
        raw("PSD: tiny negative pivot", {"psd"}, lambda: psd_pivots([[1, 1], [1, 1 - tiny]]))
        raw("PSD: asymmetric", {"psd"}, lambda: psd_pivots([[1, 1], [0, 1]]))
        raw("PSD: late zero-pivot residual", {"psd"},
            lambda: psd_pivots([[1, 1, 0], [1, 1, tiny], [0, tiny, 1]]))
        raw("Bernstein: interior dip -1e-12", {"t"},
            lambda: nonneg(padd(pmul([Q(-1, 3), Q(1)], [Q(-1, 3), Q(1)]), [-tiny]), 0, 1, "t"))
        raw("Bernstein: endpoint -1e-12", {"t"}, lambda: nonneg([-tiny, Q(1)], 0, 1, "t"))
        dip = {(2, 0): Q(1), (1, 0): Q(-2, 3), (0, 0): Q(1, 9) + Q(4, 25) - Q(1, 10 ** 6),
               (0, 2): Q(1), (0, 1): Q(-4, 5)}
        raw("Bernstein 2D: interior dip -1e-6", {"t"},
            lambda: nonneg2(dip, (Q(0), Q(1)), (Q(0), Q(1)), "t"))
        raw("Bernstein 2D: corner -1e-12", {"t"},
            lambda: nonneg2({(0, 0): -tiny, (1, 0): Q(1), (0, 1): Q(1)}, (Q(0), Q(1)), (Q(0), Q(1)), "t"))
        # f = Z^2 - 2XZ + X^2 - 1e-9: nonnegative at Z=zmin=0 edges, negative along Z=X
        raw("middle_quad: negative only past the crossing", {"middle"}, lambda: quad_region(
            Q(1, 10), Q(1), Q(1, 2), Q(1), Q(0), -Q(1, 10 ** 9), Q(0), Q(-2), Q(1)))
        raw("middle_quad: negative only before the crossing", {"middle"}, lambda: quad_region(
            Q(0), Q(1), Q(1, 2), Q(5), Q(0), Q(-1, 5), Q(0), Q(-1), Q(3, 4)))
        raw("middle_quad: t <= 0", {"middle"}, lambda: quad_region(
            Q(0), Q(1), Q(0), Q(1), Q(0), Q(1), Q(0), Q(-1), Q(0)))
    return out


def run_mutate(d):
    cert = load(d)
    good = verify(cert, d)
    verify(cert, d, False, False)                 # control for the forged entry point
    killed = 0
    tally = {}
    muts = mutation_list(d, cert, good)
    for name, thunk, tags in muts:
        try:
            thunk()
        except Reject as why:
            req(why.tag in tags, "mutation", "%s killed by unexpected check %s" % (name, why))
            killed += 1
            tally[why.tag] = tally.get(why.tag, 0) + 1
        else:
            raise Reject("mutation", "SURVIVED d=%d %s" % (d, name))
    print("d=%d mutations killed %d/%d (%d ignore stored fields) by %s" % (d, killed, len(muts),
          sum(1 for name, _, _ in muts if name.startswith("forged")),
          ", ".join("%s:%d" % (k, tally[k]) for k in sorted(tally))))
    return killed


def main(argv):
    if argv[:1] == ["verify"]:
        run_verify(int(argv[1]))
    elif argv[:1] == ["mutate"]:
        run_mutate(int(argv[1]))
    elif argv == ["identities"]:
        identities()
    elif not argv:
        identities()
        for d in ORDERS:
            run_verify(d)
        total = sum([run_mutate(d) for d in ORDERS])
        print("TOTAL mutations killed %d/%d, survivors 0" % (total, total))
        print("ALL CERTIFICATES ACCEPTED")
    else:
        raise Reject("usage", " ".join(argv))


if __name__ == "__main__":
    main(sys.argv[1:])
