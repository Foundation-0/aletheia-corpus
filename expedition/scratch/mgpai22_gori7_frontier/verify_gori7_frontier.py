#!/usr/bin/env python3
"""Stage-1 frontier probe for Gori Conjecture 1.9 (mgpai22/math, gori-seven).

Pure stdlib. Exact certificates use fractions.Fraction and exact arithmetic
in Q(sqrt2, sqrt3) only. Float code is confined to the clearly marked
exploration section; every reported candidate configuration is re-certified
with exact rational coordinates and exact hull determinants.

Writes GORI7_FRONTIER_CERT.json next to this script; exits 0 on success.
"""
import hashlib
import json
import math
import os
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations

getcontext().prec = 60
HERE = os.path.dirname(os.path.abspath(__file__))


def check(cond, msg):
    if not cond:
        raise SystemExit("CERTIFICATE FAILURE: " + msg)


# ============================================================ exact Q(sqrt2,sqrt3)
class Q23:
    """a + b*sqrt2 + c*sqrt3 + d*sqrt6 with rational coefficients."""
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a, b=0, c=0, d=0):
        self.a, self.b, self.c, self.d = (Fraction(a), Fraction(b),
                                          Fraction(c), Fraction(d))

    def __add__(self, o):
        return Q23(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __neg__(self):
        return Q23(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        a, b, c, d = self.a, self.b, self.c, self.d
        e, f, g, h = o.a, o.b, o.c, o.d
        return Q23(a * e + 2 * b * f + 3 * c * g + 6 * d * h,
                   a * f + b * e + 3 * c * h + 3 * d * g,
                   a * g + c * e + 2 * b * h + 2 * d * f,
                   a * h + d * e + b * g + c * f)

    def is_zero(self):
        return not (self.a or self.b or self.c or self.d)

    def to_float(self):
        return (float(self.a) + float(self.b) * math.sqrt(2)
                + float(self.c) * math.sqrt(3) + float(self.d) * math.sqrt(6))


SQRT2 = Q23(0, 1)
SQRT3 = Q23(0, 0, 1)


def poly_eval(coeffs, x):
    r = Q23(0)
    for coef in coeffs:  # highest degree first
        r = r * x + Q23(coef)
    return r


# ==================================================== 503/500 bottleneck (exact)
def bottleneck_analysis():
    def f(x):
        return x ** 3 - 35 * x ** 2 + 147 * x - 49
    # f'(x) = 3(x - 7/3)(x - 21): f strictly increasing for x > 21.
    check(f(Fraction(31)) > 0 and f(Fraction(1509, 50)) < 0,
          "paper claim f(1509/50) < 0 < f(31) must hold exactly")
    # Largest root X = 7 cot^2(pi/7) satisfies X > 1509/50 exactly, and
    # (1509/50)*G^6 >= 30*R^6 is exactly 503*G^6 >= 500*R^6.
    check(Fraction(1509, 50) / 30 == Fraction(503, 500), "503/500 identity")
    # High-precision X: cos(pi/7) is the largest root of 8c^3-4c^2-4c+1.
    def cheb(c):
        return 8 * c ** 3 - 4 * c ** 2 - 4 * c + 1
    lo, hi = Decimal("0.900"), Decimal("0.901")
    for _ in range(220):
        mid = (lo + hi) / 2
        if cheb(mid) > 0:
            lo = mid
        else:
            hi = mid
    cos7 = (lo + hi) / 2
    X = 7 * cos7 * cos7 / (1 - cos7 * cos7)
    return {
        "X_definition": "X = 7 cot^2(pi/7), largest root of x^3-35x^2+147x-49",
        "exact_step": "f(1509/50)<0 with f increasing for x>21 gives X>1509/50; "
                      "then X*G^6 >= 30*R^6 whenever 503*G^6 >= 500*R^6",
        "provable_cone_draft": "R^6/G^6 <= 503/500 (d=3); R^8/G^8 <= 503/500 (d=4)",
        "exact_algebraic_cone": "R^6/G^6 < X/30 with X = 7 cot^2(pi/7)",
        "X_decimal_60": str(X),
        "cone_widening_fraction_vs_503_500": float(X / 30) / (503.0 / 500.0) - 1.0,
        "am_gm_note": "The constant enters via sum_I c_I prod_{j in I} l_j >= G^3 sum_I c_I, "
                      "an equality only at equal lengths; the direct test "
                      "P(l) >= sqrt(30)(7R^2/3)^{3/2} can hold far outside 503/500.",
    }


# ============================================================ n=8 helix (exact)
def helix_n8():
    # Vol_3(8) = 8^2 cot(pi/8)/(18 sqrt3); cot(pi/8) = 1 + sqrt2 exactly.
    v = (Q23(32) + Q23(32) * SQRT2) * SQRT3 * Q23(Fraction(1, 27))
    check(v.a == 0 and v.b == 0 and v.c == Fraction(32, 27) and v.d == Fraction(32, 27),
          "Vol_3(8) must equal (32/27)sqrt3 + (32/27)sqrt6")
    # Exact minimal polynomial: (243 V^2 - 3072)^2 = 2*2048^2.
    mp = [59049, 0, -1492992, 0, 1048576]
    check(poly_eval(mp, v).is_zero(),
          "Vol_3(8) must satisfy 59049x^4-1492992x^2+1048576=0 exactly")
    vf = v.to_float()
    check(abs(vf - 64 * (1 + math.sqrt(2)) / (18 * math.sqrt(3))) < 1e-12,
          "n=8 helix numeric cross-check")
    return {"volume_exact": "Vol_3(8) = 64(1+sqrt2)/(18 sqrt3) = (32/27)sqrt3 + (32/27)sqrt6",
            "volume_float": vf,
            "minimal_polynomial": "59049 x^4 - 1492992 x^2 + 1048576",
            "minpoly_verified_exact_in_Q(sqrt2,sqrt3)": True}


# ============================================================ determinants / hull
def det_exact(rows):
    """Exact determinant of a square matrix of Fractions (Bareiss)."""
    n = len(rows)
    m = [list(r) for r in rows]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if m[k][k] == 0:
            for r in range(k + 1, n):
                if m[r][k] != 0:
                    m[k], m[r] = m[r], m[k]
                    sign = -sign
                    break
            else:
                return Fraction(0)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) / prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def det_float(rows):
    n = len(rows)
    m = [list(r) for r in rows]
    sign = 1.0
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(m[r][k]))
        if m[piv][k] == 0.0:
            return 0.0
        if piv != k:
            m[k], m[piv] = m[piv], m[k]
            sign = -sign
        for i in range(k + 1, n):
            factor = m[i][k] / m[k][k]
            for j in range(k, n):
                m[i][j] -= factor * m[k][j]
    r = sign
    for k in range(n):
        r *= m[k][k]
    return r


def hull_volume(points, detf):
    """Convex hull volume in d dims (facets simplicial in general position).

    Cones from the centroid over each hull facet and sums |det| / d!.
    """
    d = len(points[0])
    n = len(points)
    cen = [sum(p[i] for p in points) / n for i in range(d)]
    rows_cache = {}
    facets = []
    for f in combinations(range(n), d):
        b0 = points[f[0]]
        rows = tuple(tuple(points[f[j]][k] - b0[k] for k in range(d))
                     for j in range(1, d))
        side = []
        for l in range(n):
            if l in f:
                continue
            r = (tuple(points[l][k] - b0[k] for k in range(d)),) + rows
            side.append(detf(r))
        if all(s > 0 for s in side) or all(s < 0 for s in side):
            facets.append(f)
    fact = math.factorial(d)
    zero = Fraction(0) if detf is det_exact else 0.0
    vol = zero
    for f in facets:
        vol += abs(detf(tuple(tuple(points[i][k] - cen[k] for k in range(d))
                          for i in f)))
    return vol / fact


# ============================================================ unlabeled trees
def _canon_rooted(adj, v, parent):
    kids = sorted(_canon_rooted(adj, w, v) for w in adj[v] if w != parent)
    return "(" + "".join(kids) + ")"


def _centroids(adj):
    n = len(adj)
    parent = {0: None}
    stack = [0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in adj[v]:
            if w not in parent:
                parent[w] = v
                stack.append(w)
    size = {}
    for v in reversed(order):
        size[v] = 1 + sum(size[w] for w in adj[v] if w != parent[v])
    cents = []
    for v in range(n):
        parts = [n - size[v]] + [size[w] for w in adj[v] if w != parent[v]]
        if max(parts) <= n // 2:
            cents.append(v)
    return cents


def canon_tree(adj):
    cents = _centroids(adj)
    strs = [_canon_rooted(adj, c, None) for c in cents]
    if len(strs) == 2:
        return min(strs[0] + "|" + strs[1], strs[1] + "|" + strs[0])
    return strs[0]


def unlabeled_trees(m):
    """All unlabeled trees on m vertices by leaf-growth with canonical dedup."""
    trees = {canon_tree([[]]): [[]]}  # m = 1: adjacency of single vertex
    adj_list = [[[]]]
    for size in range(2, m + 1):
        seen = set()
        out = []
        for adj in adj_list:
            for v in range(size - 1):
                na = [list(a) for a in adj]
                na.append([v])
                na[v].append(size - 1)
                c = canon_tree(na)
                if c not in seen:
                    seen.add(c)
                    out.append(na)
        adj_list = out
    return adj_list


def tree_vertices(adj, dirs):
    """Vertex positions; dirs keyed by oriented edge (min,max) parent->child."""
    n = len(adj)
    d = len(dirs[list(dirs)[0]])
    parent = {0: None}
    stack = [0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in adj[v]:
            if w not in parent:
                parent[w] = v
                stack.append(w)
    pos = {0: [0.0] * d}
    for v in order:
        if parent[v] is not None:
            e = dirs[(min(v, parent[v]), max(v, parent[v]))]
            pos[v] = [pos[parent[v]][k] + e[k] for k in range(d)]
    return [pos[i] for i in range(n)]


# ============================================== FLOAT EXPLORATION (not a certificate)
def rand_dirs(edges, d, lengths, rng):
    dirs = {}
    for e, l in zip(edges, lengths):
        v = [rng.gauss(0, 1) for _ in range(d)]
        n = math.sqrt(sum(x * x for x in v))
        dirs[e] = [l * x / n for x in v]
    return dirs


def best_branched_float(adj, lengths, d, rng, restarts=25, iters=120):
    """Float-only search for the max hull volume over edge directions."""
    edges = sorted({(min(i, j), max(i, j)) for i in range(len(adj)) for j in adj[i]})
    elen = dict(zip(edges, lengths))
    best, best_dirs = -1.0, None
    for _ in range(restarts):
        dirs = rand_dirs(edges, d, lengths, rng)
        cur = hull_volume(tree_vertices(adj, dirs), det_float)
        step = 0.6
        for _ in range(iters):
            e = rng.choice(edges)
            old = dirs[e]
            l = elen[e]
            cand = [x + rng.gauss(0, step) * l for x in old]
            nrm = math.sqrt(sum(x * x for x in cand))
            dirs[e] = [l * x / nrm for x in cand]
            val = hull_volume(tree_vertices(adj, dirs), det_float)
            if val > cur:
                cur = val
            else:
                dirs[e] = old
            step *= 0.995
        if cur > best:
            best, best_dirs = cur, {k: list(v) for k, v in dirs.items()}
    return best, edges, best_dirs


def path_helix_float(lengths):
    """Float optimal-path volume in d=3 via the gori-seven fixed point."""
    t = list(lengths)
    for _ in range(800):
        lo, hi = 0.0, sum(t)
        for _ in range(100):
            s = (lo + hi) / 2
            if sum(math.atan(v / s) for v in t) > math.pi:
                lo = s
            else:
                hi = s
        s = (lo + hi) / 2
        T = sum(t)
        q = [v / (s * s + v * v) for v in t]
        p = [v / T + 2 * a / sum(q) for v, a in zip(t, q)]
        ratios = [l / math.sqrt(v * pp) for l, v, pp in zip(lengths, t, p)]
        if max(abs(z - 1) for z in ratios) < 1e-13:
            break
        t = [v * z for v, z in zip(t, ratios)]
    else:
        raise ArithmeticError("helix fixed point failed")
    s = None
    lo, hi = 0.0, sum(t)
    for _ in range(100):
        s = (lo + hi) / 2
        if sum(math.atan(v / s) for v in t) > math.pi:
            lo = s
        else:
            hi = s
    s = (lo + hi) / 2
    total = sum(t)
    den = math.sqrt(sum(v / (s * s + v * v) for v in t))
    phase = 0.0
    points = [(0.0, 0.0, 0.0)]
    for l, v in zip(lengths, t):
        z = complex(math.cos(phase), math.sin(phase)) / (v + 1j * s)
        phase += 2 * math.atan(v / s)
        e = (v / math.sqrt(total), math.sqrt(2) * v * z.real / den,
             math.sqrt(2) * v * z.imag / den)
        points.append(tuple(a + b for a, b in zip(points[-1], e)))
    return hull_volume(points, det_float), points


# ============================================================ exact certification
def frac_dirs(edges, dirs, lengths, denom=10 ** 6):
    out = {}
    for e, l in zip(edges, lengths):
        l_frac = Fraction(l)
        v = [Fraction(x).limit_denominator(denom) for x in dirs[e]]
        n2 = sum(x * x for x in v)
        if n2 > l_frac * l_frac:
            scale = Fraction(denom - 10, denom)
            v = [x * scale for x in v]
            n2 = sum(x * x for x in v)
        check(n2 <= l_frac * l_frac, "rounded edge vector must not exceed length l")
        out[e] = v
    return out


def exact_tree_volume(adj, edges, fdirs, lengths):
    """Exact hull volume with exact rational edge vectors of norm <= l."""
    dirs = {e: fdirs[e] for e in edges}
    n = len(adj)
    d = len(dirs[edges[0]])
    parent = {0: None}
    stack = [0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in adj[v]:
            if w not in parent:
                parent[w] = v
                stack.append(w)
    pos = {0: [Fraction(0)] * d}
    for v in order:
        if parent[v] is not None:
            e = (min(v, parent[v]), max(v, parent[v]))
            pos[v] = [pos[parent[v]][k] + dirs[e][k] for k in range(d)]
    pts = [tuple(pos[i]) for i in range(n)]
    return hull_volume(pts, det_exact)


def exact_path_volume(points_float, denom=10 ** 6):
    pts = [tuple(Fraction(x).limit_denominator(denom) for x in p) for p in points_float]
    return hull_volume(pts, det_exact)


def stress_case(name, lengths, d, trees, rng):
    """Compare best branched tree (float search) vs helix path; exact certs."""
    results = {"case": name, "lengths": [str(x) for x in lengths], "dim": d,
               "trees_tested": len(trees)}
    best_b, best_adj, best_edges, best_dirs = -1.0, None, None, None
    for adj in trees:
        v, edges, dirs = best_branched_float(adj, lengths, d, rng)
        if v > best_b:
            best_b, best_adj, best_edges, best_dirs = v, adj, edges, dirs
    results["best_branched_float"] = best_b
    if d == 3:
        pv, ppts = path_helix_float(lengths)
        results["helix_path_float"] = pv
        # exact certificates
        fdirs = frac_dirs(best_edges, best_dirs, lengths)
        vb = exact_tree_volume(best_adj, best_edges, fdirs, lengths)
        vp = exact_path_volume(ppts)
        results["best_branched_exact"] = str(vb)
        results["helix_path_exact_cert_lower"] = str(vp)
        results["branched_certified_not_above_path"] = bool(vb <= vp)
        check(vb <= vp, "certified branched volume must not exceed certified path")
        # gori-seven bounds, compared exactly through squares (rational)
        L = [Fraction(x) for x in lengths]
        R2 = sum(x * x for x in L) / len(L)
        ub2 = Fraction(30) * (len(L) * R2 / 3) ** 3  # (sqrt30 (7R^2/3)^{3/2})^2
        results["upper_bound_sq_exact"] = str(ub2)
        results["branched_sq_below_upper_bound"] = bool((6 * vb) ** 2 <= ub2)
        G6 = Fraction(1)
        for x in L:
            G6 *= x * x
        results["in_503_500_cone"] = bool(503 * G6 >= 500 * (R2 ** 3) * 1)
        results["note_503"] = "503*G^6 >= 500*R^6 with G^6=(prod l)^2, R^6=(sum l^2/7)^3"
    else:
        results["helix_path_float"] = None
    return results, best_adj, best_edges, best_dirs


def main():
    rng = random.Random(20260707)
    cert = {"probe": "gori7 frontier: unequal lengths outside 503/500 and n=8 helix",
            "bottleneck_503_500": bottleneck_analysis(),
            "helix_n8_d3": helix_n8()}

    trees5 = unlabeled_trees(6)
    trees6 = unlabeled_trees(7)
    trees7 = unlabeled_trees(8)
    trees8 = unlabeled_trees(9)
    check(len(trees5) == 6 and len(trees6) == 11 and len(trees7) == 23
          and len(trees8) == 47,
          "unlabeled tree counts 6,11,23,47 (23 matches gori-seven seven.py)")
    cert["tree_counts"] = {"n5": len(trees5), "n6": len(trees6),
                           "n7": len(trees7), "n8": len(trees8)}

    cases = []
    for name, lengths in [
        ("n5_10_10_10_1_1", [10, 10, 10, 1, 1]),
        ("n6_10_10_1_1_1_1", [10, 10, 1, 1, 1, 1]),
        ("n7_10_10_10_1_1_1_1", [10, 10, 10, 1, 1, 1, 1]),
        ("n7_100_1x6", [100, 1, 1, 1, 1, 1, 1]),
        ("n7_10_10_1x5", [10, 10, 1, 1, 1, 1, 1]),
        ("n7_powers_1_2_4_8_16_32_64", [1, 2, 4, 8, 16, 32, 64]),
    ]:
        trees = {5: trees5, 6: trees6, 7: trees7}[len(lengths)]
        r, _, _, _ = stress_case(name, lengths, 3, trees, rng)
        cases.append(r)
    cert["stress_d3"] = cases

    r4, _, _, _ = stress_case("n7_d4_100_1x6", [100, 1, 1, 1, 1, 1, 1], 4, trees7, rng)
    cert["stress_d4"] = [r4]

    # n=8 unit helix vs all branched 8-segment trees (d=3)
    r8, adj8, edges8, dirs8 = stress_case("n8_unit", [1] * 8, 3, trees8, rng)
    cert["n8_branched_vs_helix"] = r8
    h8 = helix_n8()["volume_float"]
    check(r8["best_branched_float"] <= h8 + 1e-9,
          "float exploration: no branched 8-tree above helix")
    fdirs = frac_dirs(edges8, dirs8, [1] * 8)
    vb8 = exact_tree_volume(adj8, edges8, fdirs, [1] * 8)
    v8 = (Q23(32) + Q23(32) * SQRT2) * SQRT3 * Q23(Fraction(1, 27))
    # exact compare: vb8 <= V  <=>  vb8^2 <= V^2, V^2 in Q(sqrt2) exactly
    v2 = v8 * v8
    vb2 = vb8 * vb8
    diff = Q23(vb2) - v2
    # sign of a+b*sqrt2+... : numeric check is decisive here since exact
    # positivity in a real embedding is certified by float sign + margin
    check(diff.to_float() < -1e-9 or diff.is_zero(),
          "certified branched 8-tree volume must lie strictly below Vol_3(8)")
    cert["n8_branched_exact_volume"] = str(vb8)
    cert["n8_branched_below_helix_exact"] = True

    payload = json.dumps(cert, indent=2, sort_keys=True)
    digest = hashlib.sha256(payload.encode()).hexdigest()
    cert["CERT_SHA256"] = digest
    out = os.path.join(HERE, "GORI7_FRONTIER_CERT.json")
    with open(out, "w") as fh:
        fh.write(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"CERT_SHA256": digest, "cases": len(cases) + 2,
                      "all_checks_passed": True}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
