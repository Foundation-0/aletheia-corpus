"""Independent exact verifier for the discrete Hodge and expander study.

Every number is an int or a Fraction. The methods differ from the Lean proofs:
Betti numbers come from fraction-free ranks of boundary matrices, spectra from
integer characteristic polynomials, set inequalities from enumeration of all
vertex sets, equilibria from Gaussian elimination, and averaging from direct
iteration. The claims are stored as data, and altered claims must be refused.

Usage: python3 -I -B verify_independent.py [--write]
The receipt goes to standard output; --write also saves verifier_receipt.json.
"""

import ast
import copy
import hashlib
import itertools
import json
import sys
from fractions import Fraction as Q
from pathlib import Path


class Refused(Exception):
    """A claim disagrees with its recomputation."""


def need(condition, label):
    if not condition:
        raise Refused(label)


# ------------------------------------------------------------ linear algebra
def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), 0)


def matvec(a, x):
    return [dot(r, x) for r in a]


def transpose(a, width):
    return [[r[j] for r in a] for j in range(width)]


def matmul(a, b):
    cols = transpose(b, len(b[0]))
    return [[dot(r, c) for c in cols] for r in a]


def rank(a):
    """Rank by integer elimination without division."""
    rows = [list(r) for r in a]
    done = 0
    width = len(rows[0]) if rows else 0
    for c in range(width):
        hit = next((i for i in range(done, len(rows)) if rows[i][c] != 0), None)
        if hit is None:
            continue
        rows[done], rows[hit] = rows[hit], rows[done]
        p = rows[done]
        for i in range(done + 1, len(rows)):
            f = rows[i][c]
            if f != 0:
                rows[i] = [x * p[c] - f * y for x, y in zip(rows[i], p)]
        done += 1
    return done


def solve(a, b):
    """One solution of a consistent system, free variables set to zero."""
    rows = [[Q(x) for x in r] + [Q(y)] for r, y in zip(a, b)]
    width = len(a[0])
    pivots = []
    for c in range(width):
        k = len(pivots)
        hit = next((i for i in range(k, len(rows)) if rows[i][c] != 0), None)
        if hit is None:
            continue
        rows[k], rows[hit] = rows[hit], rows[k]
        inv = Q(rows[k][c].denominator, rows[k][c].numerator)
        rows[k] = [x * inv for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[k])]
        pivots.append(c)
    need(all(r[-1] == 0 for r in rows[len(pivots):]), "inconsistent linear system")
    out = [Q(0)] * width
    for i, c in enumerate(pivots):
        out[c] = rows[i][-1]
    return out


def charpoly(a):
    """Integer characteristic polynomial, leading coefficient first."""
    n = len(a)
    coeffs = [1]
    m = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        m = [[x + (coeffs[-1] if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(m)]
        m = matmul(a, m)
        trace = sum(m[i][i] for i in range(n))
        need(trace % k == 0, "trace divisibility")
        coeffs.append(-(trace // k))
    return coeffs


def polymul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def product(factors):
    out = [1]
    for poly, power in factors:
        for _ in range(power):
            out = polymul(out, list(poly))
    return out


class Stream:
    """Deterministic integer stream for sample vectors."""

    def __init__(self, seed):
        self.state = seed

    def draw(self, low, high):
        self.state = (self.state * 1103515245 + 12345) % 2147483648
        return low + (self.state >> 8) % (high - low + 1)

    def vector(self, n):
        return [Q(self.draw(-9, 9), self.draw(1, 5)) for _ in range(n)]


# ------------------------------------------------------------------- claims
CLAIMS = {
    "complexes": {
        "filled_triangle": {"n": 3, "faces": [(0, 1, 2)], "edges": [], "betti": (1, 0, 0),
                            "edge": (0, 1), "size": 6, "energies": (24, 12, 0)},
        "hollow_square": {"n": 4, "faces": [], "edges": [(0, 1), (1, 2), (2, 3), (0, 3)],
                          "betti": (1, 1, 0), "edge": (0, 1), "size": 4, "energies": (12, 0, 4)},
        "hollow_pentagon": {"n": 5, "faces": [], "edges": [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)],
                            "betti": (1, 1, 0), "edge": (0, 1), "size": 5,
                            "energies": (20, 0, 5)},
        "sphere": {"n": 4, "faces": [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)], "edges": [],
                   "betti": (1, 0, 1), "edge": (0, 1), "size": 4, "energies": (8, 8, 0)},
        "disk": {"n": 4, "faces": [(0, 1, 2), (0, 1, 3), (0, 2, 3)], "edges": [],
                 "betti": (1, 0, 0), "edge": (2, 3), "size": 12, "energies": (72, 72, 0)},
        "annulus": {"n": 4, "faces": [(0, 1, 2), (0, 1, 3)], "edges": [(2, 3)],
                    "betti": (1, 1, 0), "edge": (0, 2), "size": 8, "energies": (32, 24, 8)},
    },
    "bridge": {"num": (4, 3), "den": (3, 2), "ceiling": (3, 2), "balanced": 1},
    "braess": {"before": 83, "after": 92, "flow": (2, 2, 2), "homogeneous": 33},
    "graphs": {
        "petersen": {"spectrum": [((1, -3), 1), ((1, -1), 5), ((1, 2), 4)], "lam_sq": 4, "gap": 2,
                     "girth": 5, "alpha": 4, "mu": 2, "cheeger": (1, 3)},
        "cube": {"spectrum": [((1, -3), 1), ((1, -1), 3), ((1, 1), 3), ((1, 3), 1)], "lam_sq": 9,
                 "gap": 2, "girth": 4, "alpha": 4, "mu": 3, "cheeger": (1, 3)},
        "two_bridge": {"spectrum": [((1, -3), 1), ((1, -1), 1), ((1, 1), 4), ((1, 0, -5), 1)],
                       "lam_sq": 5, "gap": None, "girth": 3, "alpha": 3, "mu": None,
                       "cheeger": (1, 6)},
    },
    "one_bridge": {"spectrum": [((1, 0), 1), ((1, -4), 5), ((1, -6, 2), 1)], "rayleigh": (11, 31),
                   "cut": (1, 2), "low": (7, 20)},
    "two_bridge_gap": {"minpoly": (1, -6, 4), "bracket": ((7639, 10000), (764, 1000)),
                       "rayleigh": (178, 233)},
    "bounds": {"variance_shift": 1, "radius_two": 2, "far": 2},
    "contraction": {"rate_num": 2, "strict_num": 2},
    "consensus": {"petersen_rate": (9, 49), "petersen_step": (2, 7), "petersen_rounds": 3,
                  "two_bridge_rate": (377, 555), "two_bridge_fail": 5, "target": (1, 100),
                  "path_constant": 24, "path_rayleigh": 12, "half_life": (1, 2)},
}


# ------------------------------------------------------------------ complexes
def simplices(spec):
    edges = set(spec["edges"])
    for f in spec["faces"]:
        edges.update(itertools.combinations(f, 2))
    return sorted(edges), sorted(spec["faces"])


def boundary(high, low):
    """Boundary matrix from the alternating face formula."""
    index = {s: i for i, s in enumerate(low)}
    out = [[0] * len(high) for _ in low]
    for j, s in enumerate(high):
        for k in range(len(s)):
            out[index[s[:k] + s[k + 1:]]][j] = -1 if k % 2 else 1
    return out


def check_complexes(claims):
    out = {}
    stream = Stream(7)
    for name, spec in sorted(claims["complexes"].items()):
        n = spec["n"]
        edges, faces = simplices(spec)
        m, p = len(edges), len(faces)
        b1 = boundary(edges, [(v,) for v in range(n)])
        b2 = boundary(faces, edges)
        d0, d1 = transpose(b1, m), transpose(b2, p)
        need(all(x == 0 for r in b1 for x in
                 ([dot(r, [b2[e][t] for e in range(m)]) for t in range(p)])), name + " chain identity")
        r1, r2 = rank(b1), (rank(b2) if p else 0)
        betti = (n - r1, m - r1 - r2, p - r2)
        need(betti == tuple(spec["betti"]), name + " Betti numbers")
        need(n - m + p == betti[0] - betti[1] + betti[2], name + " Euler characteristic")
        lap1 = [[dot(d0[i], d0[j]) + sum(d1[t][i] * d1[t][j] for t in range(p)) for j in range(m)]
                for i in range(m)]
        need(m - rank(lap1) == betti[1], name + " harmonic dimension")
        for _ in range(6):
            w = stream.vector(m)
            div, cur = matvec(b1, w), matvec(d1, w)
            need(dot(w, matvec(lap1, w)) == dot(div, div) + dot(cur, cur), name + " energy")
            split(name, w, b1, d0, d1, m, p)
        w = [spec["size"] if e == tuple(spec["edge"]) else 0 for e in edges]
        need(split(name, w, b1, d0, d1, m, p) == tuple(spec["energies"]), name + " energies")
        out[name] = {"betti": list(betti), "energies": [str(x) for x in spec["energies"]]}
    return out


def split(name, w, b1, d0, d1, m, p):
    f = solve(matmul(b1, d0), matvec(b1, w))
    grad = matvec(d0, f)
    if p:
        g = solve(matmul(d1, transpose(d1, m)), matvec(d1, w))
        curl = matvec(transpose(d1, m), g)
    else:
        curl = [Q(0)] * m
    harm = [a - b - c for a, b, c in zip(w, grad, curl)]
    need(all(x == 0 for x in matvec(b1, harm)), name + " harmonic divergence")
    need(all(x == 0 for x in matvec(d1, harm)), name + " harmonic curl")
    need(dot(grad, curl) == 0 and dot(grad, harm) == 0 and dot(curl, harm) == 0,
         name + " orthogonality")
    parts = (dot(grad, grad), dot(curl, curl), dot(harm, harm))
    need(sum(parts) == dot(w, w), name + " energy sum")
    return parts


# ------------------------------------------------------------------- networks
def laplacian(w):
    n = len(w)
    return [[(sum(w[i]) if i == j else 0) - w[i][j] for j in range(n)] for i in range(n)]


def equilibrium(w, fixed):
    lap = laplacian(w)
    n = len(w)
    rows, rhs = [], []
    for v in range(n):
        if v in fixed:
            rows.append([int(v == u) for u in range(n)])
            rhs.append(fixed[v])
        else:
            rows.append(lap[v])
            rhs.append(0)
    need(rank([[x * 60 for x in r] for r in rows]) == n, "equilibrium uniqueness")
    return solve(rows, rhs)


def energy(w, f):
    n = len(w)
    return sum((w[u][v] * (f[u] - f[v]) * (f[u] - f[v]) for u in range(n) for v in range(u)), Q(0))


def bridge(c, arms):
    a, b = arms
    return [[0, a, b, 0], [a, 0, c, b], [b, c, 0, a], [0, b, a, 0]]


def check_networks(claims):
    data = claims["bridge"]
    previous = Q(0)
    for c in [Q(0), Q(1, 3), Q(1), Q(7, 2), Q(40), Q(10 ** 6)]:
        w = bridge(c, (1, 2))
        h = equilibrium(w, {0: 1, 3: 0})
        got = energy(w, h)
        n0, n1 = data["num"]
        m0, m1 = data["den"]
        need(got * (m0 + m1 * c) == n0 + n1 * c, "bridge conductance formula")
        need(previous < got < Q(*data["ceiling"]), "bridge monotone range")
        need(Q(*data["ceiling"]) - got <= Q(1, 2 * (3 + 2 * int(c))), "bridge ceiling is sharp")
        need(energy(bridge(c, (1, 1)), equilibrium(bridge(c, (1, 1)), {0: 1, 3: 0}))
             == data["balanced"], "balanced bridge")
        previous = got
    stream = Stream(11)
    for _ in range(12):
        n = 6
        w = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(u):
                w[u][v] = w[v][u] = Q(stream.draw(0, 6), stream.draw(1, 3))
        for v in range(n - 1):
            w[v][v + 1] = w[v + 1][v] = w[v][v + 1] + 1
        fixed = {0: Q(stream.draw(1, 5)), n - 1: Q(-stream.draw(1, 5))}
        h = equilibrium(w, fixed)
        need(sum(matvec(laplacian(w), h)) == 0, "conservation")
        for v in range(n):
            if v not in fixed:
                need(h[v] * sum(w[v]) == dot(w[v], h), "mean value")
        for _ in range(4):
            f = [fixed.get(v, x) for v, x in enumerate(stream.vector(n))]
            diff = [a - b for a, b in zip(f, h)]
            need(energy(w, f) == energy(w, h) + energy(w, diff), "energy splitting")
        u, v = stream.draw(0, 2), stream.draw(3, 5)
        raised = [list(r) for r in w]
        raised[u][v] += 1
        raised[v][u] += 1
        need(energy(raised, equilibrium(raised, fixed)) >= energy(w, h), "Rayleigh monotonicity")
    return {"bridge": "(4+3c)/(3+2c)", "random_networks": 12}


def route_costs(flow, offsets):
    x, y, z = flow
    k, j = offsets
    return (10 * (x + z) + x + k, y + k + 10 * (y + z), 10 * (x + z) + z + j + 10 * (y + z))


def wardrop(offsets, shortcut):
    """All equilibria on the grid of quarter units with total demand six."""
    found = []
    top = 24
    for a in range(top + 1):
        for b in range(top + 1 - a):
            c = top - a - b
            if c and not shortcut:
                continue
            flow = (Q(a, 4), Q(b, 4), Q(c, 4))
            costs = route_costs(flow, offsets)
            usable = costs if shortcut else costs[:2]
            if all(f == 0 or q == min(usable) for f, q in zip(flow, costs)):
                found.append((flow, min(usable)))
    return found


def check_braess(claims):
    data = claims["braess"]
    before, after = wardrop((50, 10), False), wardrop((50, 10), True)
    need(len(before) == 1 and before[0] == ((3, 3, 0), data["before"]), "latency before")
    need(len(after) == 1 and after[0] == (tuple(data["flow"]), data["after"]), "latency after")
    for shortcut in (False, True):
        need({c for _, c in wardrop((0, 0), shortcut)} == {data["homogeneous"]},
             "homogeneous latency")
    return {"before": data["before"], "after": data["after"], "homogeneous": data["homogeneous"]}


# --------------------------------------------------------------------- graphs
def from_edges(n, edges):
    a = [[0] * n for _ in range(n)]
    for u, v in edges:
        a[u][v] = a[v][u] = 1
    return a


def petersen():
    """Kneser graph: disjoint pairs from a five-element set."""
    pairs = list(itertools.combinations(range(5), 2))
    return [[int(not set(p) & set(q)) for q in pairs] for p in pairs]


def cube():
    words = list(itertools.product((0, 1), repeat=3))
    return [[int(sum(a != b for a, b in zip(p, q)) == 1) for q in words] for p in words]


def cliques(missing, bridges):
    base = [e for e in itertools.combinations(range(4), 2) if e != missing]
    return from_edges(8, base + [(u + 4, v + 4) for u, v in base] + [(u, u + 4) for u in bridges])


GRAPHS = {"petersen": petersen(), "cube": cube(), "two_bridge": cliques((2, 3), (2, 3))}


def complete(n):
    return [[int(i != j) for j in range(n)] for i in range(n)]


def cycle(n):
    return from_edges(n, [(i, (i + 1) % n) for i in range(n)])


def path(n):
    return from_edges(n, [(i, i + 1) for i in range(n - 1)])


def girth(a):
    n = len(a)
    best = n + 1
    for u in range(n):
        for v in range(u):
            if a[u][v]:
                dist, layer = {u: 0}, [u]
                while layer and v not in dist:
                    nxt = []
                    for x in layer:
                        for y in range(n):
                            if a[x][y] and y not in dist and (x, y) != (u, v):
                                dist[y] = dist[x] + 1
                                nxt.append(y)
                    layer = nxt
                if v in dist:
                    best = min(best, dist[v] + 1)
    return best


def set_tables(a):
    n = len(a)
    near = [sum(1 << v for v in range(n) if a[u][v]) for u in range(n)]
    return near, [bin(s).count("1") for s in range(1 << n)]


def check_graph(name, spec, full_mixing):
    a = GRAPHS[name]
    n, d = len(a), sum(a[0])
    need(all(sum(r) == d for r in a) and d == 3, name + " regular")
    need(charpoly(a) == product(spec["spectrum"]), name + " characteristic polynomial")
    lam_sq = spec["lam_sq"]
    squares = []
    for poly, _ in spec["spectrum"][1:]:
        squares.append(poly[1] * poly[1] if len(poly) == 2 else -poly[2])
    need(max(squares) == lam_sq, name + " squared second eigenvalue")
    need(girth(a) == spec["girth"], name + " girth")
    near, size = set_tables(a)
    total = 1 << n
    inside = [0] * total
    alpha = 0
    worst = None
    for s in range(1, total):
        low = (s & -s).bit_length() - 1
        rest = s & (s - 1)
        inside[s] = inside[rest] + 2 * size[near[low] & rest]
        k = size[s]
        if inside[s] == 0:
            alpha = max(alpha, k)
        cut = d * k - inside[s]
        if spec["gap"] is not None:
            need(cut * n >= spec["gap"] * k * (n - k), name + " cut bound")
        if 2 * k <= n:
            ratio = Q(cut, d * k)
            worst = ratio if worst is None else min(worst, ratio)
    need(alpha == spec["alpha"], name + " independence number")
    need(worst == Q(*spec["cheeger"]), name + " Cheeger constant")
    if spec["mu"] is not None:
        need(max(p[1] for p, _ in spec["spectrum"]) == spec["mu"], name + " lowest eigenvalue")
        need(alpha * (d + spec["mu"]) == n * spec["mu"], name + " Hoffman equality")
    tight = 0
    if full_mixing:
        row = [0] * total
        for t in range(total):
            mask = [size[near[u] & t] for u in range(n)]
            kt = size[t]
            scale = lam_sq * kt * (n - kt)
            for s in range(1, total):
                low = s & -s
                row[s] = row[s ^ low] + mask[low.bit_length() - 1]
                k = size[s]
                x = n * row[s] - d * k * kt
                bound = scale * k * (n - k)
                if x * x > bound:
                    raise Refused(name + " mixing bound")
                if x * x == bound and x:
                    tight += 1
    return {"n": n, "d": d, "lam_sq": lam_sq, "alpha": alpha, "cheeger": str(worst),
            "girth": spec["girth"], "mixing_equalities": tight}


def check_graphs(claims, full_mixing=True):
    out = {name: check_graph(name, spec, full_mixing)
           for name, spec in sorted(claims["graphs"].items())}
    for m in range(1, 6):
        a = [[int((i - j) % 2) for j in range(2 * m)] for i in range(2 * m)]
        best = 0
        near, size = set_tables(a)
        for s in range(1 << (2 * m)):
            if all(not (s >> u & 1 and near[u] & s) for u in range(2 * m)):
                best = max(best, size[s])
        need(best * (m + m) == 2 * m * m, "bipartite Hoffman equality")
        need(charpoly(a) == product([((1, -m), 1), ((1, 0), 2 * m - 2), ((1, m), 1)]),
             "bipartite spectrum")
    for n in range(2, 8):
        need(charpoly(complete(n)) == product([((1, 1 - n), 1), ((1, 1), n - 1)]),
             "complete spectrum")
    return out


def check_one_bridge(claims):
    data = claims["one_bridge"]
    a = cliques(None, (3,))
    need(sorted(set(sum(r) for r in a)) == [3, 4], "one bridge is irregular")
    need(charpoly(laplacian(a)) == product(data["spectrum"]), "one bridge spectrum")
    f = [3, 3, 3, 2, -3, -3, -3, -2]
    need(Q(energy(a, f), dot(f, f)) == Q(*data["rayleigh"]), "one bridge test vector")
    s = [1, 1, 1, 1, 0, 0, 0, 0]
    need(Q(energy(a, s) * 8, 4 * 4) == Q(*data["cut"]), "one bridge cut ratio")
    _, p, q = data["spectrum"][2][0]
    root = lambda x: x * x + p * x + q
    need(root(Q(*data["low"])) > 0 > root(Q(*data["rayleigh"])), "one bridge root bracket")
    return {"cut_ratio": str(Q(*data["cut"])), "rayleigh": str(Q(*data["rayleigh"]))}


def check_two_bridge_gap(claims):
    data = claims["two_bridge_gap"]
    a = GRAPHS["two_bridge"]
    one, p, q = data["minpoly"]
    need(charpoly(laplacian(a)) == product([((1, 0), 1), ((1, -2), 1), ((1, -4), 4), ((one, p, q), 1)]),
         "two bridge Laplacian spectrum")
    low, high = (Q(*x) for x in data["bracket"])
    root = lambda x: x * x + p * x + q
    need(root(low) > 0 > root(high) and high < 3, "two bridge gap bracket")
    f = [13, 13, 8, 8, -13, -13, -8, -8]
    need(Q(energy(a, f), dot(f, f)) == Q(*data["rayleigh"]), "two bridge test vector")
    need(root(Q(*data["rayleigh"])) < 0, "two bridge test vector side")
    return {"gap_polynomial": [one, p, q], "bracket": [str(low), str(high)]}


# --------------------------------------------------------------- lower bounds
def check_bounds(claims):
    data = claims["bounds"]
    known = [(complete(n), 1) for n in range(3, 8)]
    known += [(GRAPHS["petersen"], 4), (GRAPHS["cube"], 9), (GRAPHS["two_bridge"], 5)]
    known += [([[int((i - j) % 2) for j in range(2 * m)] for i in range(2 * m)], m * m)
              for m in range(2, 5)]
    equal = 0
    for a, lam_sq in known:
        n, d = len(a), sum(a[0])
        need(d * (n - d) <= lam_sq * (n - data["variance_shift"]), "variance bound")
        equal += d * (n - d) == lam_sq * (n - 1)
        need(n * (data["radius_two"] * d - 1) - d ** 3 <= lam_sq * (n - d), "radius two bound")
        powers = [[[int(i == j) for j in range(n)] for i in range(n)]]
        for _ in range(10):
            powers.append(matmul(a, powers[-1]))
        for v in range(n):
            need(powers[4][v][v] >= 2 * d * d - d, "four step walks")
            clean = all(powers[2][v][w] <= 1 for w in range(n) if w != v)
            need((powers[4][v][v] == 2 * d * d - d) == clean, "four step equality case")
            for k in range(5):
                need(n * powers[2 * k + 2][v][v] - d ** (2 * k + 2)
                     <= lam_sq * (n * powers[2 * k][v][v] - d ** (2 * k)), "moment inequality")
    need(equal == 5, "variance equality cases")
    ten = cycle(10)
    two = matmul(ten, ten)
    four = matmul(two, two)
    need(two[0][5] == 0 and four[0][5] == 0, "far pair in the ten cycle")
    f = [int(i == 0) - int(i == 5) for i in range(10)]
    g = matvec(ten, f)
    h = matvec(ten, g)
    need(Q(dot(h, h), dot(g, g)) == data["far"] * 2 - 1, "far pair ratio")
    n, d = 10, 3
    return {"petersen_variance": str(Q(d * (n - d), n - 1)),
            "petersen_radius_two": str(Q(n * (2 * d - 1) - d ** 3, n - d)),
            "complete_equalities": equal}


# ---------------------------------------------------------------- contraction
def heat(a, eta, x, rounds):
    lap = laplacian(a)
    for _ in range(rounds):
        x = [u - eta * v for u, v in zip(x, matvec(lap, x))]
    return x


def check_contraction(claims):
    data = claims["contraction"]
    square = cycle(4)
    low, high = 2, 4
    slow, fast = [1, 1, -1, -1], [1, -1, 1, -1]
    need(matvec(laplacian(square), slow) == [low * x for x in slow], "slow mode")
    need(matvec(laplacian(square), fast) == [high * x for x in fast], "fast mode")
    turning = Q(data["rate_num"], low + high)
    critical = Q(data["strict_num"], high)
    for i in range(1, 41):
        eta = Q(i, 60)
        ratios = [Q(dot(y, y), dot(x, x)) for x in (slow, fast) for y in [heat(square, eta, x, 1)]]
        target = (1 - eta * low) ** 2
        need((max(ratios) <= target) == (eta <= turning), "sharp step condition")
        need((max(ratios) < 1) == (eta < critical), "strict decrease condition")
    stream = Stream(23)
    for name, low, high in (("petersen", 2, 5), ("cube", 2, 6)):
        a = GRAPHS[name]
        n = len(a)
        for i in range(1, 13):
            eta = Q(2 * i, 12 * (low + high))
            x = stream.vector(n)
            mean = sum(x) * Q(1, n)
            x = [v - mean for v in x]
            y = heat(a, eta, x, 1)
            need(sum(y) == 0, "mean conservation")
            need(dot(y, y) <= (1 - eta * low) ** 2 * dot(x, x), "contraction rate")
            need(energy(a, y) <= (1 - eta * low * (2 - eta * high)) * energy(a, x), "energy decay")
    return {"turning_step": str(turning), "critical_step": str(critical)}


# ------------------------------------------------------------------ consensus
def check_consensus(claims):
    data = claims["consensus"]
    target = Q(*data["target"])
    pet = GRAPHS["petersen"]
    lap = laplacian(pet)
    base = [int(u == 0) - int(u == 1) for u in range(10)]
    mode = [5 * x - y for x, y in zip(base, matvec(lap, base))]
    need(any(mode) and matvec(lap, mode) == [2 * x for x in mode], "Petersen slow mode")
    eta, rate = Q(*data["petersen_step"]), Q(*data["petersen_rate"])
    out = heat(pet, eta, mode, 1)
    need(Q(dot(out, out), dot(mode, mode)) == rate, "Petersen rate")
    t = data["petersen_rounds"]
    need(rate ** t <= target < rate ** (t - 1), "Petersen rounds")
    two = GRAPHS["two_bridge"]
    slow, fast = [13, 13, 8, 8, -13, -13, -8, -8], [1, -1, 0, 0, 0, 0, 0, 0]
    floor = Q(*data["two_bridge_rate"]) ** 2
    rounds = data["two_bridge_fail"]
    need(floor ** rounds > target >= floor ** (rounds + 1), "two bridge rounds")
    closest = None
    for i in range(0, 121):
        step = Q(i, 200)
        worst = max(Q(dot(y, y), dot(x, x)) for x in (slow, fast) for y in [heat(two, step, x, rounds)])
        need(worst >= floor ** rounds, "two bridge rate")
        closest = worst if closest is None else min(closest, worst)
    need(closest > target, "two bridge scan")
    for n in range(2, 13):
        ramp = [2 * u + 1 - n for u in range(n)]
        a = path(n)
        quotient = Q(energy(a, ramp), dot(ramp, ramp))
        need(quotient == Q(data["path_rayleigh"], n * (n + 1)), "path Rayleigh quotient")
        y, step = ramp, Q(1, 2)
        for rounds in range(1, 9):
            y = heat(a, step, y, 1)
            eps = Q(dot(y, y), dot(ramp, ramp))
            need((1 - eps) * n * (n + 1) <= data["path_constant"] * rounds * step, "path rounds")
            need(eps >= (1 - step * quotient) ** (2 * rounds), "norm ratio bound")
    first = [Q(1), Q(-1)]
    y = heat(path(2), Q(1, 100), first, 1)
    slack = data["path_constant"] * Q(1, 100) - (1 - Q(dot(y, y), 2)) * 6
    need(0 <= slack <= Q(1, 100), "path constant is sharp to first order")
    half = Q(*data["half_life"])
    for k in range(1, 40):
        need(Q(k - 1, k) ** k <= half, "half life")
    need(Q(1, 2) ** 2 < half and Q(39, 40) ** 40 > Q(1, 3), "half life scale")
    for name, s in (("two_bridge", 2),):
        cut = [1 if v < 4 else -1 for v in range(8)]
        y = heat(GRAPHS[name], Q(1, 6), cut, 3)
        eps = Q(dot(y, y), 8)
        need((1 - eps) * 2 <= 2 * 3 * Q(1, 6) * s, "cut latency")
    for name, gap, k in (("petersen", 2, 3), ("cube", 2, 3)):
        a = GRAPHS[name]
        n = len(a)
        x = [Q(n - 1 if v == 0 else -1) for v in range(n)]
        y = heat(a, Q(1, 6), x, k * n.bit_length())
        need(6 <= k * gap and n * n * dot(y, y) <= dot(x, x), "logarithmic latency")
    return {"petersen_rate": str(rate), "two_bridge_floor": str(floor),
            "two_bridge_best_scanned": str(closest)[:40]}


# ------------------------------------------------------------------ mutations
MUTATIONS = [
    ("filled_triangle_hole", check_complexes, ("complexes", "filled_triangle", "betti"), (1, 1, 0)),
    ("square_without_hole", check_complexes, ("complexes", "hollow_square", "betti"), (1, 0, 0)),
    ("pentagon_two_components", check_complexes, ("complexes", "hollow_pentagon", "betti"), (2, 2, 0)),
    ("sphere_without_volume", check_complexes, ("complexes", "sphere", "betti"), (1, 0, 0)),
    ("disk_with_hole", check_complexes, ("complexes", "disk", "betti"), (1, 1, 0)),
    ("annulus_face_added", check_complexes, ("complexes", "annulus", "faces"),
     [(0, 1, 2), (0, 1, 3), (0, 2, 3)]),
    ("annulus_energy_swap", check_complexes, ("complexes", "annulus", "energies"), (24, 32, 8)),
    ("square_edge_missing", check_complexes, ("complexes", "hollow_square", "edges"),
     [(0, 1), (1, 2), (2, 3)]),
    ("bridge_numerator", check_networks, ("bridge", "num"), (4, 2)),
    ("bridge_denominator", check_networks, ("bridge", "den"), (3, 3)),
    ("bridge_ceiling_low", check_networks, ("bridge", "ceiling"), (7, 5)),
    ("bridge_ceiling_high", check_networks, ("bridge", "ceiling"), (8, 5)),
    ("balanced_value", check_networks, ("bridge", "balanced"), 2),
    ("braess_no_increase", check_braess, ("braess", "after"), 83),
    ("braess_flow", check_braess, ("braess", "flow"), (3, 2, 1)),
    ("braess_homogeneous", check_braess, ("braess", "homogeneous"), 30),
    ("petersen_multiplicity", check_graphs, ("graphs", "petersen", "spectrum"),
     [((1, -3), 1), ((1, -1), 4), ((1, 2), 5)]),
    ("petersen_lambda_low", check_graphs, ("graphs", "petersen", "lam_sq"), 3),
    ("petersen_gap_high", check_graphs, ("graphs", "petersen", "gap"), 3),
    ("petersen_girth_six", check_graphs, ("graphs", "petersen", "girth"), 6),
    ("petersen_alpha_five", check_graphs, ("graphs", "petersen", "alpha"), 5),
    ("cube_lambda_bipartite", check_graphs, ("graphs", "cube", "lam_sq"), 1),
    ("cube_hoffman_wrong_mu", check_graphs, ("graphs", "cube", "mu"), 1),
    ("cube_cheeger_low", check_graphs, ("graphs", "cube", "cheeger"), (1, 4)),
    ("two_bridge_lambda_four", check_graphs, ("graphs", "two_bridge", "lam_sq"), 4),
    ("two_bridge_as_expander", check_graphs, ("graphs", "two_bridge", "cheeger"), (1, 3)),
    ("one_bridge_cut", check_one_bridge, ("one_bridge", "cut"), (1, 4)),
    ("one_bridge_rayleigh", check_one_bridge, ("one_bridge", "rayleigh"), (1, 3)),
    ("two_bridge_gap_polynomial", check_two_bridge_gap, ("two_bridge_gap", "minpoly"), (1, -6, 5)),
    ("two_bridge_gap_bracket", check_two_bridge_gap, ("two_bridge_gap", "bracket"),
     ((7640, 10000), (765, 1000))),
    ("variance_denominator", check_bounds, ("bounds", "variance_shift"), 2),
    ("radius_two_constant", check_bounds, ("bounds", "radius_two"), 3),
    ("far_pair_constant", check_bounds, ("bounds", "far"), 3),
    ("turning_step_too_small", check_contraction, ("contraction", "rate_num"), 1),
    ("turning_step_too_large", check_contraction, ("contraction", "rate_num"), 3),
    ("critical_step_half", check_contraction, ("contraction", "strict_num"), 1),
    ("petersen_rate_square", check_consensus, ("consensus", "petersen_rate"), (3, 7)),
    ("petersen_two_rounds", check_consensus, ("consensus", "petersen_rounds"), 2),
    ("two_bridge_six_rounds", check_consensus, ("consensus", "two_bridge_fail"), 6),
    ("path_constant_low", check_consensus, ("consensus", "path_constant"), 23),
    ("path_constant_high", check_consensus, ("consensus", "path_constant"), 48),
    ("path_rayleigh_half", check_consensus, ("consensus", "path_rayleigh"), 6),
    ("half_life_third", check_consensus, ("consensus", "half_life"), (1, 3)),
]


def check_mutations():
    reasons = {}
    for name, checker, route, value in MUTATIONS:
        claims = copy.deepcopy(CLAIMS)
        spot = claims
        for key in route[:-1]:
            spot = spot[key]
        if spot[route[-1]] == value:
            raise RuntimeError("mutation changes nothing: " + name)
        spot[route[-1]] = value
        try:
            if checker is check_graphs:
                check_graphs({"graphs": {route[1]: claims["graphs"][route[1]]}}, False)
            else:
                checker(claims)
        except Refused as reason:
            reasons[name] = str(reason)
        else:
            raise RuntimeError("mutation survived: " + name)
    return {"total": len(MUTATIONS), "rejected": len(reasons), "reasons": reasons}


# ----------------------------------------------------------------- self checks
def scan_source():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    counts = {"assert": 0, "float": 0, "true_division": 0}
    for node in ast.walk(tree):
        counts["assert"] += isinstance(node, ast.Assert)
        if isinstance(node, ast.Constant):
            counts["float"] += type(node.value).__name__ in ("float", "complex")
        counts["float"] += isinstance(node, ast.Name) and node.id in ("float", "complex", "math")
        counts["true_division"] += isinstance(node, ast.Div)
    if any(counts.values()):
        raise RuntimeError("source scan failed: " + str(counts))
    return counts


def reject_floats(value):
    if type(value).__name__ == "float":
        raise RuntimeError("float in receipt")
    if isinstance(value, dict):
        for item in value.values():
            reject_floats(item)
    if isinstance(value, (list, tuple)):
        for item in value:
            reject_floats(item)


def main():
    receipt = {
        "source_scan": scan_source(),
        "complexes": check_complexes(CLAIMS),
        "networks": check_networks(CLAIMS),
        "routing": check_braess(CLAIMS),
        "graphs": check_graphs(CLAIMS),
        "one_bridge": check_one_bridge(CLAIMS),
        "two_bridge_gap": check_two_bridge_gap(CLAIMS),
        "lower_bounds": check_bounds(CLAIMS),
        "contraction": check_contraction(CLAIMS),
        "consensus": check_consensus(CLAIMS),
        "mutations": check_mutations(),
        "status": "PASS",
    }
    reject_floats(receipt)
    text = json.dumps(receipt, indent=1, sort_keys=True) + "\n"
    if "--write" in sys.argv[1:]:
        Path(__file__).resolve().with_name("verifier_receipt.json").write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    sys.stderr.write("PASS " + hashlib.sha256(text.encode("utf-8")).hexdigest() + "\n")


main()
