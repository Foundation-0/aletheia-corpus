"""Builds the certificates, checks them, and tests the theorems on small cases.

  python3 -I -B test_eq_transport.py                    compare with the stored files, run all tests
  python3 -I -B test_eq_transport.py --write            write certificates.json, receipt.json and the Lean suite
  python3 -I -B test_eq_transport.py --mutants 0 3      print random altered certificates as a Lean program (first
                                                        of three parts)
  python3 -I -B test_eq_transport.py --mutant-verdicts  print what the Python checker says about them

The genuine certificates are found by the solvers in this file. The expected faults of the tampered ones are
written down by hand. The scans at the end recompute the theorems on many small cases without the checker.
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "EqTransport"
SUITE = LEAN / "Suite"
MODES = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
MUTANTS = 1800


class Failed(Exception):
    """A test did not give the expected result."""


def require(ok, message):
    if not ok:
        raise Failed(message)


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load("check_eq_transport")


# ------------------------------------------------------------------ numbers
def fr(text):
    return [F(x) for x in text.split()]


def enc(x):
    """Exact value to JSON: whole numbers as integers, other fractions as strings."""
    if isinstance(x, (bool, str)):
        return x
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    x = F(x)
    return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


class Random:
    """A small generator with a fixed seed, so that every run makes the same choices."""
    def __init__(self, seed):
        self.state = seed

    def below(self, k):
        self.state = (self.state * 1103515245 + 12345) % 2 ** 31
        return (self.state >> 8) % k

    def pick(self, items):
        return items[self.below(len(items))]


# ------------------------------------------------------------------ solvers
def solve(a, b):
    """Gauss elimination for a square system with one solution."""
    n = len(a)
    m = [[F(x) for x in r] + [F(y)] for r, y in zip(a, b)]
    for k in range(n):
        p = next(i for i in range(k, n) if m[i][k] != 0)
        m[k], m[p] = m[p], m[k]
        m[k] = [x / m[k][k] for x in m[k]]
        for i in range(n):
            if i != k and m[i][k] != 0:
                m[i] = [x - m[i][k] * y for x, y in zip(m[i], m[k])]
    return [r[n] for r in m]


def cheapest(cost, a, b):
    """Cheapest plan by repeated cancelling of negative loops, and prices from shortest walks."""
    m, n = len(a), len(b)
    plan = [[F(0)] * n for _ in range(m)]
    left, right = list(a), list(b)
    i = j = 0
    while i < m and j < n:
        x = min(left[i], right[j])
        plan[i][j] += x
        left[i] -= x
        right[j] -= x
        if left[i] == 0 and i < m - 1:
            i += 1
        elif right[j] == 0:
            j += 1
        else:
            i += 1
    while True:
        # nodes 0..m-1 are sources, m..m+n-1 targets; going back over a used pair refunds its cost
        price = [F(0)] * (m + n)
        before = [None] * (m + n)
        edges = [(i, m + j, F(cost[i][j])) for i in range(m) for j in range(n)]
        edges += [(m + j, i, -F(cost[i][j])) for i in range(m) for j in range(n) if plan[i][j] > 0]
        changed = None
        for _ in range(m + n):
            changed = None
            for s, t, x in edges:
                if price[s] + x < price[t]:
                    price[t], before[t], changed = price[s] + x, s, t
        if changed is None:
            return plan, [-p for p in price[:m]], price[m:]
        at = changed
        for _ in range(m + n):
            at = before[at]
        loop, s = [at], before[at]
        while s != at:
            loop.append(s)
            s = before[s]
        loop.reverse()
        way = list(zip(loop, loop[1:] + loop[:1]))
        amount = min(plan[t][s - m] for s, t in way if s >= m)
        for s, t in way:
            if s < m:
                plan[s][t - m] += amount
            else:
                plan[t][s - m] -= amount


def value(cost, plan):
    return sum(F(x) * y for r, s in zip(cost, plan) for x, y in zip(r, s))


def shortest(size):
    """Distances and walks in a graph; length zero means no edge."""
    n = len(size)
    d = [[F(0) if i == j else F(size[i][j]) if size[i][j] else None for j in range(n)] for i in range(n)]
    walk = [[[] for _ in range(n)] for _ in range(n)]
    for k, i, j in itertools.product(range(n), repeat=3):
        if d[i][k] is not None and d[k][j] is not None and len({i, j, k}) == 3:
            x = d[i][k] + d[k][j]
            if d[i][j] is None or x < d[i][j]:
                d[i][j], walk[i][j] = x, walk[i][k] + [k] + walk[k][j]
    return d, walk


def steady_weight(w):
    """Steady state of a connected network, scaled to total one."""
    n = len(w)
    a = [[F(w[j][i]) - (sum(map(F, w[i])) if i == j else 0) for j in range(n)] for i in range(n - 1)]
    return solve(a + [[1] * n], [0] * (n - 1) + [1])


def fluxes(w, p):
    n = len(w)
    return [[p[i] * F(w[i][j]) for j in range(n)] for i in range(n)]


def currents(w, p):
    f = fluxes(w, p)
    n = len(w)
    return [[f[i][j] - f[j][i] for j in range(n)] for i in range(n)]


def loss(w, p):
    """Sum over edges of 2 J^2 / A."""
    f = fluxes(w, p)
    n = len(w)
    return sum((2 * (f[i][j] - f[j][i]) ** 2 / (f[i][j] + f[j][i])
                for i in range(n) for j in range(i) if f[i][j] + f[j][i]), F(0))


def peel(x):
    """Write a circulating current as a sum of directed cycles: follow the current until a state repeats."""
    x = [list(r) for r in x]
    n = len(x)
    out = []
    while True:
        at = next((i for i in range(n) if any(v > 0 for v in x[i])), None)
        if at is None:
            return out
        way = [at]
        while way.count(way[-1]) == 1:
            way.append(next(j for j in range(n) if x[way[-1]][j] > 0))
        way = way[way.index(way[-1]):]
        amount = min(x[i][j] for i, j in zip(way, way[1:]))
        for i, j in zip(way, way[1:]):
            x[i][j] -= amount
            x[j][i] += amount
        out.append((amount, way[0], way[1:-1]))


def adjacency(n, edges):
    e = [[False] * n for _ in range(n)]
    for i, j in edges:
        e[i][j] = e[j][i] = True
    return e


def divide_flow(n, edges, x):
    """Potential and remainder: the potential solves the network equation with the flow's sources."""
    e = adjacency(n, edges)
    a = [[F(sum(e[i])) if i == j else -F(e[i][j]) for j in range(n)] for i in range(n)]
    b = [-sum(x[i]) for i in range(n)]
    q = [F(0)] + solve([r[1:] for r in a[1:]], b[1:])
    slope = [[q[j] - q[i] if e[i][j] else F(0) for j in range(n)] for i in range(n)]
    return q, slope, [[x[i][j] - slope[i][j] for j in range(n)] for i in range(n)]


def implicit_step(q, b, t, x):
    n = len(q)
    return solve([[F(q[i][j]) + (1 / F(t) if i == j else 0) for j in range(n)] for i in range(n)],
                 [F(b[i]) + F(x[i]) / F(t) for i in range(n)])


def responses(f, ends):
    """Answers to unit deviations at the terminals, and the currents out of the terminals."""
    n = len(f)
    rate = [[(sum(f[i]) if i == j else 0) - f[j][i] for j in range(n)] for i in range(n)]
    answer = [[F(0)] * n for _ in range(n)]
    for b in ends:
        a = [[F(i == j) for j in range(n)] if i in ends else rate[i] for i in range(n)]
        answer[b] = solve(a, [F(i == b) for i in range(n)])
    matrix = [[sum(rate[a][j] * answer[b][j] for j in range(n)) if a in ends and b in ends else F(0)
               for b in range(n)] for a in range(n)]
    return answer, matrix


def split_ratio(r, parts):
    """r as a product of factors near one: r = 1 + s, with factors (k+i+1)/(k+i) for whole numbers."""
    top, low = r.numerator * parts, r.denominator * parts
    return [F(k + 1, k) for k in range(low, top)]


def flow_table(n, values):
    x = [[F(0)] * n for _ in range(n)]
    for (i, j), v in values.items():
        x[i][j], x[j][i] = F(v), -F(v)
    return x


# ------------------------------------------------------------------ genuine certificates
RING = [[0, 2, 1], [1, 0, 2], [2, 1, 0]]
SQUARE = [[0, 2, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]]
LOOPS = [[0, 3, 1, 0], [1, 0, 2, 1], [2, 1, 0, 1], [0, 1, 2, 0]]
HIDDEN = [[0, 2, 1, 0], [1, 0, 0, 1], [1, 0, 0, 4], [0, 1, 2, 0]]
EVEN = [[0, 2, 3], [1, 0, 3], [1, 2, 0]]
ROTATION = [[1, 0, 3], [3, 1, 0], [0, 3, 1]]


def genuine():
    out = {}

    def add(name, **fields):
        kind = name.split("_")[0]
        order = CK.KINDS[kind][1]
        require(set(fields) == set(order), f"{name}: fields {set(fields) ^ set(order)}")
        out[name] = {"kind": kind, **{k: enc(fields[k]) for k in order}}

    # transport
    def plan(name, cost, a, b):
        p, u, v = cheapest(cost, a, b)
        add("transport_" + name, cost=cost, source=a, target=b, plan=p, left=u, right=v, total=value(cost, p))

    plan("mixed", [[4, 1, 3], [2, 0, 5], [3, 2, 2]], fr("1/2 1/3 1/6"), fr("1/4 1/4 1/2"))
    plan("wide", [[3, 1, 4, 1], [5, 9, 2, 6]], fr("3/5 2/5"), fr("1/10 1/5 3/10 2/5"))
    plan("rotation", ROTATION, fr("1 1 1"), fr("1 1 1"))
    plan("empty_source", [[0, 2], [1, 0], [3, 3]], fr("1 0 1"), fr("3/2 1/2"))
    plan("negative_cost", [[-1, F(1, 2)], [F(-1, 3), 0]], fr("2 1"), fr("1 2"))
    plan("point", [[7]], fr("2/3"), fr("2/3"))

    def better(name, cost, p, start, rest, amount):
        used = [start] + rest
        saving = sum(F(cost[i][j]) - cost[i][k] for (i, j), (_, k) in zip(used, rest + [start]))
        add("reroute_" + name, cost=cost, source=[sum(r) for r in p], target=[sum(c) for c in zip(*p)], plan=p,
            start=start, rest=rest, amount=amount, saving=saving)

    better("greedy", [[0, 1], [1, 10]], [[1, 0], [0, 1]], (0, 0), [(1, 1)], 1)
    better("rotation", ROTATION, [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (0, 0), [(1, 1), (2, 2)], 1)
    better("partial", [[2, 5, 1], [2, 3, 3]], [fr("1/3 1/6 0"), fr("0 1/4 1/4")], (0, 0), [(1, 2)], F(1, 8))

    def metric(name, n, lengths, a, b):
        size = [[0] * n for _ in range(n)]
        for (i, j), x in lengths.items():
            size[i][j] = size[j][i] = x
        d, walk = shortest(size)
        p, _, v = cheapest(d, a, b)
        # one potential from the prices of the targets
        f = [min(d[i][j] - v[j] for j in range(n)) for i in range(n)]
        add("distance_" + name, length=size, distance=d, walks=walk, source=a, target=b, plan=p, potential=f,
            total=value(d, p))

    metric("path", 4, {(0, 1): 1, (1, 2): 1, (2, 3): 1}, fr("1/2 1/2 0 0"), fr("0 1/4 1/4 1/2"))
    metric("ring", 5, {(0, 1): 1, (1, 2): 2, (2, 3): 1, (3, 4): 3, (0, 4): 1}, fr("1 0 1 0 0"), fr("0 0 0 1 1"))
    metric("chord", 4, {(0, 1): F(1, 2), (1, 2): F(1, 3), (0, 2): 2, (2, 3): 1, (0, 3): 1},
           fr("3/4 0 1/4 0"), fr("0 1/2 0 1/2"))

    def divided(name, cost, a, b):
        p, _, _ = cheapest(cost, a, b)
        prices = [sum(F(cost[i][j]) * a[i] for i, j in enumerate(t))
                  for t in itertools.product(range(len(b)), repeat=len(a))
                  if all(sum((a[i] for i, j in enumerate(t) if j == k), F(0)) == b[k] for k in range(len(b)))]
        add("split_" + name, cost=cost, source=a, target=b, plan=p, maps=len(prices),
            margin=min(prices, default=value(cost, p) + 1) - value(cost, p))

    divided("forced", [[1, 1]], fr("1"), fr("1/2 1/2"))
    divided("dearer", [[0, 10], [10, 0], [1, 1]], fr("1 1 2"), fr("2 2"))
    divided("thirds", [[0, 1, 2], [2, 1, 0]], fr("1/2 1/2"), fr("1/3 1/3 1/3"))

    # jump networks
    add("balance_ring", rates=EVEN, weight=fr("1/6 1/3 1/2"))
    add("balance_square", rates=[[0, 2, 0, 1], [1, 0, 3, 0], [0, 1, 0, F(1, 6)], [1, 0, 1, 0]], weight=[1, 2, 6, 1])
    add("balance_single", rates=[[5]], weight=[1])
    for name, w, rest in (("ring", RING, [1, 2]), ("square", SQUARE, [1, 2, 3]),
                          ("slight", [[0, 1, 1], [1, 0, 1], [F(1001, 1000), 1, 0]], [1, 2]),
                          ("figure_eight", LOOPS, [1, 3, 2, 1, 2])):
        ahead = back = F(1)
        for i, j in zip([0] + rest, rest + [0]):
            ahead, back = ahead * w[i][j], back * w[j][i]
        add("affinity_" + name, rates=w, start=0, rest=rest, forward=ahead, backward=back)
    for name, w in (("ring", RING), ("square", SQUARE), ("loops", LOOPS), ("even", EVEN)):
        p = steady_weight(w)
        add("steady_" + name, rates=w, weight=p, loss=loss(w, p), balanced=loss(w, p) == 0)
    for name, w, parts in (("ring", RING, 10), ("square", SQUARE, 6), ("even", EVEN, 1)):
        p = steady_weight(w)
        f, x = fluxes(w, p), currents(w, p)
        n = len(w)
        factors = [[split_ratio(f[i][j] / f[j][i], parts) if x[i][j] > 0 else [] for j in range(n)] for i in range(n)]
        low = sum((x[i][j] * 2 * (r - 1) / (r + 1) for i in range(n) for j in range(n) for r in factors[i][j]), F(0))
        high = sum((x[i][j] * (r - 1) for i in range(n) for j in range(n) for r in factors[i][j]), F(0))
        scale = 1000
        add("entropy_" + name, rates=w, weight=p, factors=factors, lower=F(low * scale // 1, scale),
            upper=-F(-high * scale // 1, scale))
    two = flow_table(5, {(0, 1): 3, (1, 2): 3, (0, 2): -2, (0, 3): -1, (2, 3): 1})
    for name, x in (("rings", two), ("ring", currents(RING, steady_weight(RING))),
                    ("loops", currents(LOOPS, steady_weight(LOOPS))), ("still", [[F(0)] * 3] * 3)):
        add("circulation_" + name, flow=x, cycles=peel(x))
    add("forest_path", rates=[[0, 2, 0], [5, 0, 1], [0, 7, 0]], parent=[0, 0, 1])
    add("forest_star", rates=[[0, 1, 2, 3], [4, 0, 0, 0], [5, 0, 0, 0], [6, 0, 0, 0]], parent=[0, 0, 0, 0])
    add("forest_parts", rates=[[0, 1, 0, 0], [3, 0, 0, 0], [0, 0, 0, F(1, 2)], [0, 0, 2, 0]], parent=[0, 0, 0, 2])

    # gradient flows
    def implicit(name, q, b, lam, squares, t, x, count, rest):
        path, at = [], x
        for _ in range(count):
            at = implicit_step(q, b, t, at)
            path.append(at)
        add("proximal_" + name, matrix=q, linear=b, modulus=lam, squares=squares, step=t, start=x, path=path, rest=rest)

    implicit("strong", [[2, 1], [1, 2]], [3, 3], 1, [(1, [1, 1])], F(1, 2), [4, -2], 4, [1, 1])
    implicit("flat", [[1, -1], [-1, 1]], [0, 0], 0, [(1, [1, -1])], 3, [5, 1], 3, [3, 3])
    implicit("resting", [[3]], [6], 3, [], 100, [2], 2, [2])
    implicit("long", [[2, -1, 0], [-1, 2, -1], [0, -1, 2]], [1, 0, 1], 0,
             [(1, [1, 0, 0]), (1, [1, -1, 0]), (1, [0, 1, -1]), (1, [0, 0, 1])], 10, [0, 5, -3], 3, [1, 1, 1])
    for name, t, way in (("below", F(3, 5), "settles"), ("wall", F(2, 3), "alternates"), ("beyond", F(7, 10), "diverges")):
        add("explicit_" + name, matrix=[[2, -1], [-1, 2]], direction=[1, -1], curvature=3, step=t, regime=way)
    add("explicit_graph", matrix=[[1, -1, 0], [-1, 2, -1], [0, -1, 1]], direction=[1, -2, 1], curvature=3,
        step=F(2, 3), regime="alternates")
    turn = [((x, y), (-y, x)) for x, y in ((1, 0), (0, 1), (-1, 0), (0, -1))]
    add("work_turn", start=turn[0], rest=turn[1:], work=4)
    skew = [((x, y), (x + 2 * y, 0)) for x, y in ((0, 0), (0, 1), (1, 1), (1, 0))]
    add("work_skew", start=skew[0], rest=skew[1:],
        work=sum(g[0] * (y[0] - x[0]) + g[1] * (y[1] - x[1]) for (x, g), (y, _) in zip(skew, skew[1:] + skew[:1])))

    # flows on graphs
    ring = [(0, 1), (1, 2), (2, 3), (0, 3)]
    both = ring + [(0, 2)]
    slope = divide_flow(4, both, flow_table(4, {(0, 1): 2, (1, 2): 1, (0, 2): 3, (0, 3): -1, (2, 3): -4}))
    require(not any(any(r) for r in slope[2]), "the example is a gradient")
    add("gradient_chord", edges=both, flow=slope[1], potential=slope[0])
    add("gradient_tree", edges=[(0, 1), (1, 2), (1, 3)], flow=flow_table(4, {(0, 1): 5, (1, 2): -2, (1, 3): F(1, 2)}),
        potential=[0, 5, 3, F(11, 2)])
    around = flow_table(4, {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 3): -1})
    add("curl_ring", edges=ring, flow=around, start=0, rest=[1, 2, 3], circulation=4)
    add("curl_chord", edges=both, flow=flow_table(4, {(0, 1): 2, (1, 2): 1, (0, 2): 3, (0, 3): -1, (2, 3): F(-7, 2)}),
        start=0, rest=[2, 3], circulation=F(1, 2))
    for name, edges, x in (("ring", ring, flow_table(4, {(0, 1): 3, (1, 2): 1, (2, 3): 1, (0, 3): -1})),
                           ("chord", both, flow_table(4, {(0, 1): 1, (1, 2): 2, (0, 2): F(1, 2), (2, 3): 1})),
                           ("pure", ring, around)):
        q, s, r = divide_flow(4, edges, x)
        add("hodge_" + name, edges=edges, flow=x, potential=q, remainder=r, gradientPart=value(s, s),
            circulationPart=value(r, r))

    # precision and response
    def counted(name, w, count):
        p = steady_weight(w)
        f, x, n = fluxes(w, p), currents(w, p), len(w)
        if count is None:
            count = [[x[i][j] / (f[i][j] + f[j][i]) if x[i][j] else F(0) for j in range(n)] for i in range(n)]
        seen = sum((F(count[i][j]) * x[i][j] for i in range(n) for j in range(i + 1, n)), F(0))
        spread = sum((F(count[i][j]) ** 2 * (f[i][j] + f[j][i]) for i in range(n) for j in range(i + 1, n)), F(0))
        add("precision_" + name, rates=w, weight=p, count=count, current=seen, variance=spread, loss=loss(w, p),
            tight=2 * seen ** 2 == spread * loss(w, p))

    counted("best", LOOPS, None)
    counted("turns", RING, flow_table(3, {(0, 1): 1, (1, 2): 1, (0, 2): -1}))
    counted("one_edge", RING, flow_table(3, {(0, 1): 1}))
    counted("blind", RING, flow_table(3, {(0, 1): 1, (1, 2): -1}))
    counted("balanced", EVEN, flow_table(3, {(0, 1): 1, (1, 2): 2, (0, 2): 3}))

    def seen_from(name, w, parent, ends):
        p = steady_weight(w)
        answer, matrix = responses(fluxes(w, p), ends)
        add("response_" + name, rates=w, weight=p, parent=parent, terminals=[i in ends for i in range(len(w))],
            answer=answer, matrix=matrix,
            reciprocal=all(matrix[a][b] == matrix[b][a] for a in ends for b in ends))

    seen_from("balanced", EVEN, [0, 0, 0], [0, 1, 2])
    seen_from("hidden", HIDDEN, [0, 0, 0, 1], [0, 1, 2])
    seen_from("tree", [[0, 1, 0, 0], [2, 0, 1, 3], [0, 1, 0, 0], [0, 4, 0, 0]], [0, 0, 1, 1], [0, 2, 3])
    seen_from("driven", RING, [0, 0, 0], [0, 1, 2])
    seen_from("driven_two", RING, [0, 0, 0], [0, 1])
    seen_from("driven_hidden", LOOPS, [0, 0, 0, 1], [0, 1, 2])
    return out


# ------------------------------------------------------------------ tampered certificates
def put(path, x):
    """A change that overwrites one entry, addressed by keys and positions."""
    def change(c):
        at = c
        for p in path[:-1]:
            at = at[p]
        at[path[-1]] = x
    return change


def fields(**new):
    """A change that overwrites whole fields."""
    return lambda c: c.update(new)


def tampered(good):
    """(name, base, changes, expected tags). The tags are written down here, not computed."""
    one_way = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    thirds = ["1/3", "1/3", "1/3"]
    nothing = [[0] * 3 for _ in range(3)]
    plan = [
        ("transport_debt", "transport_point",
         [fields(plan=[["-2/3"]], source=["-2/3"], target=["-2/3"], total="-14/3")], ["planNegative"]),
        ("transport_source", "transport_negative_cost", [put(["source", 0], 3)], ["rowMismatch"]),
        ("transport_target", "transport_negative_cost", [put(["target", 1], 3)], ["columnMismatch"]),
        ("transport_price", "transport_empty_source", [put(["left", 1], 1)], ["priceTooHigh"]),
        ("transport_slack", "transport_mixed", [put(["left", 0], 2)], ["pairNotTight"]),
        ("transport_total", "transport_mixed", [put(["total"], 1)], ["totalMismatch"]),
        ("transport_not_cheapest", "transport_rotation", [fields(plan=[[1, 0, 0], [0, 1, 0], [0, 0, 1]])],
         ["pairNotTight", "totalMismatch"]),
        ("reroute_debt", "reroute_partial", [fields(plan=[["1/3", "7/24", "-1/8"], [0, "1/8", "3/8"]])],
         ["planNegative"]),
        ("reroute_source", "reroute_greedy", [put(["source", 0], 2)], ["rowMismatch"]),
        ("reroute_target", "reroute_greedy", [put(["target", 1], 0)], ["columnMismatch"]),
        ("reroute_unused", "reroute_greedy", [put(["rest"], [[0, 1], [1, 1]])], ["pairUnused"]),
        ("reroute_unused_start", "reroute_greedy", [fields(start=[1, 0], rest=[[0, 1]])],
         ["pairUnused", "savingMismatch", "amountTooLarge"]),
        ("reroute_saving", "reroute_greedy", [put(["saving"], 7)], ["savingMismatch"]),
        ("reroute_swap", "reroute_rotation", [fields(rest=[[1, 1]], saving=-1)], ["savingNotPositive"]),
        ("reroute_nothing", "reroute_greedy", [put(["amount"], 0)], ["amountNotPositive"]),
        ("reroute_too_much", "reroute_greedy", [put(["amount"], 2)], ["amountTooLarge"]),
        ("distance_negative", "distance_path", [put(["length", 0, 2], -1), put(["length", 2, 0], -1)],
         ["lengthNegative"]),
        ("distance_one_way", "distance_path", [put(["length", 0, 2], 5)], ["lengthAsymmetric"]),
        ("distance_self", "distance_path", [put(["distance", 0, 0], 1)], ["selfDistance"]),
        ("distance_detour", "distance_chord", [put(["distance", 0, 2], 2), put(["walks", 0, 2], [])], ["shortcut"]),
        ("distance_gap", "distance_path", [put(["walks", 0, 3], [2])], ["walkFails"]),
        ("distance_too_short", "distance_path", [put(["distance", 0, 3], 2)], ["walkFails", "potentialSteep"]),
        ("distance_debt", "distance_path",
         [put(["plan", 2, 2], "-1/4"), put(["source", 2], "-1/4"), put(["target", 2], 0)], ["planNegative"]),
        ("distance_source", "distance_path", [put(["source", 0], 1)], ["rowMismatch"]),
        ("distance_target", "distance_path", [put(["target", 0], 1)], ["columnMismatch"]),
        ("distance_steep", "distance_ring", [put(["potential", 1], 5)], ["potentialSteep"]),
        ("distance_level", "distance_path", [put(["potential"], [0, 0, 0, 0])], ["potentialLoose"]),
        ("distance_total", "distance_path", [put(["total"], 2)], ["totalMismatch"]),
        ("split_debt", "split_forced", [fields(plan=[["-1/2", "3/2"]], target=["-1/2", "3/2"])], ["planNegative"]),
        ("split_source", "split_forced", [put(["source", 0], 2)], ["rowMismatch"]),
        ("split_target", "split_forced", [put(["target", 1], "1/3")], ["columnMismatch"]),
        ("split_count", "split_dearer", [put(["maps"], 3)], ["mapCountMismatch"]),
        ("split_margin", "split_dearer", [put(["margin"], 0)], ["marginNotPositive"]),
        ("split_cheap_map", "split_dearer", [put(["margin"], 11)], ["mapTooCheap"]),
        ("balance_negative", "balance_square", [put(["rates", 0, 2], -6), put(["rates", 2, 0], -1)],
         ["rateNegative"]),
        ("balance_one_way", "balance_square", [put(["rates", 0, 2], 1)], ["jumpNotUndoable", "notBalanced"]),
        ("balance_empty", "balance_ring", [put(["weight"], [0, 0, 0])], ["weightNotPositive"]),
        ("balance_uniform", "balance_ring", [put(["weight"], thirds)], ["notBalanced"]),
        ("affinity_negative", "affinity_square", [put(["rates", 0, 2], -1)], ["rateNegative"]),
        ("affinity_one_way", "affinity_square", [put(["rates", 0, 2], 1)], ["jumpNotUndoable"]),
        ("affinity_missing", "affinity_square", [put(["rest"], [2, 3])], ["stepMissing", "productMismatch"]),
        ("affinity_missing_equal", "affinity_square", [fields(rest=[2, 3], forward=0, backward=0)],
         ["stepMissing", "productsEqual"]),
        ("affinity_product", "affinity_ring", [put(["forward"], 9)], ["productMismatch"]),
        ("affinity_there_and_back", "affinity_ring", [fields(rest=[1], forward=2, backward=2)], ["productsEqual"]),
        ("steady_negative", "steady_square", [put(["rates", 0, 2], -3), put(["rates", 2, 0], -2)], ["rateNegative"]),
        ("steady_one_way", "steady_ring", [fields(rates=one_way, loss=2)], ["jumpNotUndoable"]),
        ("steady_empty", "steady_even", [put(["weight"], [0, 0, 0])], ["weightNotPositive"]),
        ("steady_moving", "steady_even", [fields(weight=thirds, loss="46/45", balanced=False)], ["notSteady"]),
        ("steady_loss", "steady_ring", [put(["loss"], "3/4")], ["lossMismatch"]),
        ("steady_free_current", "steady_ring", [fields(loss=0, balanced=True)], ["lossMismatch"]),
        ("steady_verdict", "steady_ring", [put(["balanced"], True)], ["verdictMismatch"]),
        ("entropy_negative", "entropy_square", [put(["rates", 0, 2], -3), put(["rates", 2, 0], -2)],
         ["rateNegative"]),
        ("entropy_one_way", "entropy_ring", [put(["rates"], one_way)], ["jumpNotUndoable", "factorProductWrong"]),
        ("entropy_empty", "entropy_even", [put(["weight"], [0, 0, 0])], ["weightNotPositive"]),
        ("entropy_moving", "entropy_even",
         [fields(weight=thirds, factors=[[[], [2], [3]], [[], [], ["3/2"]], [[], [], []]], lower=1, upper=2)],
         ["notSteady"]),
        ("entropy_small_factor", "entropy_ring", [put(["factors", 1, 0], ["1/2"])], ["factorBelowOne"]),
        ("entropy_factors", "entropy_ring", [put(["factors", 0, 1], ["11/10"]), put(["lower"], 0)],
         ["factorProductWrong"]),
        ("entropy_lower", "entropy_ring", [put(["lower"], "7/10")], ["lowerTooHigh"]),
        ("entropy_upper", "entropy_ring", [put(["upper"], "7/10")], ["upperTooLow"]),
        ("circulation_one_sided", "circulation_rings", [put(["flow", 0, 4], 1)], ["notAntisymmetric", "sumMismatch"]),
        ("circulation_empty_cycle", "circulation_rings",
         [put(["cycles"], [[2, 0, [1, 2]], [1, 0, [1, 2, 3]], [0, 0, [1, 2]]])], ["cycleNotPositive"]),
        ("circulation_twice", "circulation_rings", [put(["cycles"], [[1, 0, [1, 2, 0, 1, 2, 3]], [1, 0, [1, 2]]])],
         ["cycleBroken"]),
        ("circulation_amount", "circulation_rings", [put(["cycles", 0, 0], 3)], ["sumMismatch"]),
        ("forest_negative", "forest_star", [put(["rates", 1, 2], -1)], ["rateNegative"]),
        ("forest_one_way", "forest_path", [put(["rates", 0, 1], 0)], ["jumpNotUndoable"]),
        ("forest_own_parent", "forest_parts", [put(["parent", 2], 2)], ["parentOrder"]),
        ("forest_ring", "forest_path", [put(["rates", 0, 2], 1), put(["rates", 2, 0], 1)], ["edgeOutsideForest"]),
        ("proximal_one_sided", "proximal_strong", [put(["matrix", 0, 1], 0), fields(path=[], linear=[2, 3])],
         ["matrixAsymmetric", "squaresMismatch"]),
        ("proximal_concave", "proximal_strong",
         [fields(modulus=-1, squares=[[1, [1, 1]], [2, [1, 0]], [2, [0, 1]]])], ["modulusNegative"]),
        ("proximal_square", "proximal_strong", [fields(modulus=3, squares=[[-1, [1, -1]]])], ["squareNegative"]),
        ("proximal_modulus", "proximal_strong", [put(["modulus"], 2)], ["squaresMismatch"]),
        ("proximal_no_step", "proximal_strong", [fields(step=0, path=[])], ["stepNotPositive"]),
        ("proximal_no_step_path", "proximal_strong", [fields(step=0)], ["stepNotPositive", "pathBroken"]),
        ("proximal_explicit_step", "proximal_strong", [put(["path"], [["5/2", "-1/2"]])], ["pathBroken"]),
        ("proximal_rest", "proximal_strong", [put(["rest", 1], 2)], ["restMoves"]),
        ("explicit_no_direction", "explicit_wall", [put(["direction"], [0, 0])], ["directionZero"]),
        ("explicit_direction", "explicit_wall", [put(["direction"], [1, 1])], ["eigenFails"]),
        ("explicit_flat", "explicit_wall",
         [fields(matrix=[[1, -1], [-1, 1]], direction=[1, 1], curvature=0, regime="settles")],
         ["curvatureNotPositive"]),
        ("explicit_no_step", "explicit_wall", [fields(step=0, regime="settles")], ["stepNotPositive"]),
        ("explicit_wall_settles", "explicit_wall", [put(["regime"], "settles")], ["regimeMismatch"]),
        ("explicit_beyond_settles", "explicit_beyond", [put(["regime"], "settles")], ["regimeMismatch"]),
        ("work_amount", "work_turn", [put(["work"], 3)], ["workMismatch"]),
        ("work_of_slope", "work_turn", [fields(start=[[1, 0], [1, 0]], work=-4, rest=[
            [[0, 1], [0, 1]], [[-1, 0], [-1, 0]], [[0, -1], [0, -1]]])], ["workNotPositive"]),
        ("gradient_one_sided", "gradient_tree", [put(["flow", 0, 2], 1)], ["notAntisymmetric"]),
        ("gradient_potential", "gradient_chord", [put(["potential", 3], 0)], ["differenceMismatch"]),
        ("curl_one_sided", "curl_ring", [put(["flow", 0, 2], 1)], ["notAntisymmetric"]),
        ("curl_missing", "curl_ring", [fields(rest=[2, 3], circulation=2)], ["stepMissing"]),
        ("curl_amount", "curl_ring", [put(["circulation"], 3)], ["circulationMismatch"]),
        ("curl_still_loop", "curl_chord", [fields(rest=[1, 2], circulation=0)], ["circulationZero"]),
        ("hodge_one_sided", "hodge_ring",
         [put(["flow", 0, 1], 4), put(["flow", 0, 3], -2), put(["remainder", 0, 1], "5/2"),
          put(["remainder", 0, 3], "-5/2"), put(["circulationPart"], 26)], ["notAntisymmetric"]),
        ("hodge_outside", "hodge_ring",
         [fields(flow=[[0, 4, -1, -1], [-4, 0, 2, 0], [1, -2, 0, 1], [1, 0, -1, 0]],
                 remainder=[[0, "5/2", -1, "-3/2"], ["-5/2", 0, "5/2", 0], [1, "-5/2", 0, "3/2"],
                            ["3/2", 0, "-3/2", 0]], circulationPart=36)], ["flowOutsideGraph"]),
        ("hodge_remainder", "hodge_ring", [put(["flow", 0, 1], 4), put(["flow", 1, 0], -4)], ["remainderMismatch"]),
        ("hodge_no_potential", "hodge_ring",
         [fields(potential=[0, 0, 0, 0], remainder=good["hodge_ring"]["flow"], gradientPart=0, circulationPart=24)],
         ["remainderLeaks"]),
        ("hodge_parts", "hodge_ring", [put(["gradientPart"], 5)], ["partsMismatch"]),
        ("precision_negative", "precision_best", [put(["rates", 0, 3], -23), put(["rates", 3, 0], -26)],
         ["rateNegative"]),
        ("precision_one_way", "precision_turns", [fields(rates=one_way, variance=1, loss=2)], ["jumpNotUndoable"]),
        ("precision_empty", "precision_balanced", [fields(weight=[0, 0, 0], variance=0)], ["weightNotPositive"]),
        ("precision_moving", "precision_balanced",
         [fields(weight=thirds, current=3, variance="59/3", loss="46/45", tight=False)], ["notSteady"]),
        ("precision_count", "precision_turns", [put(["count", 1, 0], 1)], ["countAsymmetric"]),
        ("precision_current", "precision_one_edge", [put(["current"], "1/2")], ["currentMismatch"]),
        ("precision_variance", "precision_one_edge", [put(["variance"], 2)], ["varianceMismatch"]),
        ("precision_loss", "precision_one_edge", [put(["loss"], 1)], ["lossMismatch"]),
        ("precision_verdict", "precision_one_edge", [put(["tight"], True)], ["verdictMismatch"]),
        ("precision_beats_bound", "precision_turns", [put(["variance"], 2), put(["tight"], False)],
         ["varianceMismatch"]),
        ("response_negative", "response_hidden", [put(["rates", 0, 0], -1)], ["rateNegative"]),
        ("response_one_way", "response_driven",
         [fields(rates=one_way, parent=[0, 0, 1],
                 matrix=[["1/3", 0, "-1/3"], ["-1/3", "1/3", 0], [0, "-1/3", "1/3"]])], ["jumpNotUndoable"]),
        ("response_empty", "response_balanced", [fields(weight=[0, 0, 0], matrix=nothing)], ["weightNotPositive"]),
        ("response_moving", "response_driven",
         [fields(weight=["1/2", "1/4", "1/4"],
                 matrix=[["3/2", "-1/4", "-1/2"], [-1, "3/4", "-1/4"], ["-1/2", "-1/2", "3/4"]])], ["notSteady"]),
        ("response_parent", "response_hidden", [put(["parent", 3], 0)], ["notConnected"]),
        ("response_no_terminal", "response_balanced", [put(["terminals"], [False, False, False])],
         ["terminalMissing"]),
        ("response_shifted", "response_balanced", [put(["answer", 0], [2, 1, 1])], ["answerNotFixed"]),
        ("response_leak", "response_driven_two",
         [put(["answer", 0, 2], "1/2"), put(["matrix", 0, 0], "2/3"), put(["matrix", 1, 0], "-5/6"),
          put(["reciprocal"], False)], ["answerLeaks"]),
        ("response_leak_kept", "response_driven_two", [put(["answer", 0, 2], "1/2")],
         ["answerLeaks", "matrixMismatch"]),
        ("response_matrix", "response_driven_two", [put(["matrix", 0, 0], 1)], ["matrixMismatch"]),
        ("response_verdict", "response_driven", [put(["reciprocal"], True)], ["verdictMismatch"]),
        ("response_symmetrized", "response_driven",
         [fields(matrix=[[1, "-1/2", "-1/2"], ["-1/2", 1, "-1/2"], ["-1/2", "-1/2", 1]], reciprocal=True)],
         ["matrixMismatch"]),
    ]
    out = []
    for name, base, changes, expected in plan:
        c = copy.deepcopy(good[base])
        for change in changes:
            change(c)
        require(c != good[base], f"{name} changes nothing")
        out.append({"name": name, "base": base, "expected": expected, "certificate": c})
    return out


# ------------------------------------------------------------------ malformed inputs
def malformed(good):
    text = json.dumps(good["steady_ring"])

    def edit(name, *changes):
        c = copy.deepcopy(good[name])
        for change in changes:
            change(c)
        return json.dumps(c)

    def without(name, field):
        return json.dumps({k: v for k, v in good[name].items() if k != field})

    rows = [
        ("not_json", "notJson", text[:-1]),
        ("empty_text", "notJson", ""),
        ("deep_nesting", "notJson", "[" * 100000),
        ("top_level_list", "notObject", "[" + text + "]"),
        ("duplicate_key", "duplicateKey", text[:-1] + ', "loss": "2/3"}'),
        ("kind_missing", "unknownKind", without("steady_ring", "kind")),
        ("kind_unknown", "unknownKind", edit("steady_ring", put(["kind"], "Steady"))),
        ("kind_number", "unknownKind", edit("steady_ring", put(["kind"], 3))),
        ("field_missing", "missingField", without("steady_ring", "loss")),
        ("field_extra", "unknownField", edit("steady_ring", put(["note"], 1))),
        ("decimal", "floatNumber", text.replace('"2/3"', "0.5")),
        ("not_a_number", "floatNumber", text.replace('"2/3"', "NaN")),
        ("infinite", "floatNumber", text.replace('"2/3"', "-Infinity")),
        ("exponent", "floatNumber", text.replace('"2/3"', "1e0")),
        ("decimal_string", "badRational", edit("steady_ring", put(["loss"], "0.5"))),
        ("zero_denominator", "badRational", edit("steady_ring", put(["loss"], "1/0"))),
        ("spaces", "badRational", edit("steady_ring", put(["loss"], " 2/3"))),
        ("line_break", "badRational", edit("steady_ring", put(["loss"], "2/3\n"))),
        ("other_digits", "badRational", edit("steady_ring", put(["loss"], "\u0662/3"))),
        ("minus_zero", "notReduced", edit("steady_ring", put(["loss"], "-0/3"))),
        ("truth_as_number", "badRational", edit("steady_ring", put(["loss"], True))),
        ("null_number", "badRational", edit("steady_ring", put(["loss"], None))),
        ("not_reduced", "notReduced", edit("steady_ring", put(["loss"], "4/6"))),
        ("whole_as_fraction", "notReduced", edit("steady_ring", put(["loss"], "2/1"))),
        ("number_as_truth", "badBoolean", edit("steady_ring", put(["balanced"], 0))),
        ("unknown_regime", "badRegime", edit("explicit_wall", put(["regime"], "explodes"))),
        ("negative_index", "badNatural", edit("affinity_ring", put(["start"], -1))),
        ("fraction_index", "badNatural", edit("affinity_ring", put(["rest", 0], "1/2"))),
        ("negative_count", "badNatural", edit("split_forced", put(["maps"], -1))),
        ("state_outside", "badIndex", edit("affinity_ring", put(["rest", 0], 3))),
        ("source_outside", "badIndex", edit("reroute_greedy", put(["rest", 0], [2, 1]))),
        ("edge_outside", "badIndex", edit("curl_ring", put(["edges", 0], [0, 4]))),
        ("parent_outside", "badIndex", edit("forest_path", put(["parent", 2], 3))),
        ("walk_outside", "badIndex", edit("distance_path", put(["walks", 0, 2], [4]))),
        ("cycle_outside", "badIndex", edit("circulation_rings", put(["cycles", 0, 1], 5))),
        ("huge_count", "tooLarge", edit("split_forced", put(["maps"], 10 ** 6))),
        ("huge_integer", "tooLarge", edit("steady_ring", put(["loss"], 0)).replace('"loss": 0', '"loss": ' + "9" * 500)),
        ("huge_fraction", "tooLarge", edit("steady_ring", put(["loss"], "1/" + "3" * 900))),
        ("too_many_states", "tooLarge", edit("balance_ring", fields(rates=[[0] * 17] * 17, weight=[1] * 17))),
        ("too_many_maps", "tooLarge", edit("split_forced", fields(
            source=[1] * 10, target=[10, 0, 0], plan=[[1, 0, 0]] * 10, cost=[[0] * 3] * 10))),
        ("table_not_square", "badShape", edit("balance_ring", put(["rates", 1], [1, 0]))),
        ("table_empty", "badShape", edit("balance_ring", fields(rates=[], weight=[]))),
        ("vector_too_short", "badShape", edit("balance_ring", put(["weight"], [1, 2]))),
        ("vector_as_object", "badShape", edit("balance_ring", put(["weight"], {"0": 1, "1": 2, "2": 3}))),
        ("plan_turned", "badShape", edit("split_dearer", put(["plan"], [[1, 0, 1], [0, 1, 1]]))),
        ("pair_of_three", "badShape", edit("reroute_greedy", put(["start"], [0, 0, 0]))),
        ("cycle_of_two", "badShape", edit("circulation_rings", put(["cycles", 0], [2, 0]))),
        ("square_too_long", "badShape", edit("proximal_strong", put(["squares", 0, 1], [1, 1, 1]))),
        ("path_too_short", "badShape", edit("proximal_strong", put(["path", 1], [1]))),
        ("polygon_mixed", "badShape", edit("work_turn", put(["rest", 0, 1], [1, 0, 0]))),
        ("terminals_short", "badShape", edit("response_driven", put(["terminals"], [True, True]))),
    ]
    return [{"name": n, "expected": [e], "text": t} for n, e, t in rows]


# ------------------------------------------------------------------ Lean suite
def lean_list(x, item):
    return "[" + ", ".join(item(v) for v in x) + "]"


def lean_row(x, item=str):
    return "#v[" + ", ".join(item(v) for v in x) + "]"


def lean_table(x, item=str):
    return "#v[" + ", ".join(lean_row(r, item) for r in x) + "]"


def lean_pair(x):
    return f"({x[0]}, {x[1]})"


def lean_point(x):
    return f"({lean_row(x[0])}, {lean_row(x[1])})"


def lean_value(kind, field, x):
    if isinstance(x, bool):
        return "true" if x else "false"
    if field == "regime":
        return "." + x
    if field in ("walks", "factors"):
        return lean_table(x, lambda v: lean_list(v, str))
    if field == "terminals":
        return lean_row(x, lambda v: "true" if v else "false")
    if field == "cycles":
        return lean_list(x, lambda k: f"({k[0]}, {k[1]}, {lean_list(k[2], str)})")
    if field == "squares":
        return lean_list(x, lambda k: f"({k[0]}, {lean_row(k[1])})")
    if field == "edges" or (kind == "reroute" and field == "rest"):
        return lean_list(x, lean_pair)
    if kind == "reroute" and field == "start":
        return lean_pair(x)
    if kind == "work" and field == "start":
        return lean_point(x)
    if kind == "work" and field == "rest":
        return lean_list(x, lean_point)
    if field == "path":
        return lean_list(x, lean_row)
    if kind in ("affinity", "curl") and field == "rest":
        return lean_list(x, str)
    if isinstance(x, list):
        return lean_table(x) if x and isinstance(x[0], list) else lean_row(x)
    return str(x)


def lean_type(c):
    kind = c["kind"]
    if kind in ("transport", "reroute", "split"):
        size = f"{len(c['source'])} {len(c['target'])}"
    elif kind == "work":
        size = str(len(c["start"][0]))
    else:
        size = str(len(next(c[f] for f in ("length", "rates", "flow", "matrix") if f in c)))
    return f"{kind.capitalize()}Cert {size}"


def lean_fields(c, gap):
    return "\u27e8" + gap.join(lean_value(c["kind"], f, c[f]) for f in CK.KINDS[c["kind"]][1]) + "\u27e9"


FILES = {
    "Transport": ("transport", "reroute", "distance", "split"),
    "Balance": ("balance", "affinity", "steady", "entropy", "circulation", "forest"),
    "Flow": ("proximal", "explicit", "work", "gradient", "curl", "hodge"),
    "Precision": ("precision", "response"),
}


def lean_suite(good, bad):
    files = {}
    for file, kinds in FILES.items():
        lines = ["import EqTransport.Checker",
                 "/- Written by python/test_eq_transport.py. The kernel recomputes every verdict. -/",
                 "namespace EqTransport.Suite", "", "/-! ### Genuine certificates -/", ""]
        for name, c in good.items():
            if c["kind"] in kinds:
                text = lean_fields(c, ",\n   ")
                lines += [f"def {name} : {lean_type(c)} :=\n  {text}\n"
                          f"theorem {name}_verdict : {name}.faults = [] := by decide +kernel\n"
                          f"theorem {name}_claim : {name}.Claim := {name}.sound {name}_verdict\n"]
        lines += ["/-! ### Tampered certificates -/", ""]
        for item in bad:
            c, name = item["certificate"], "bad_" + item["name"]
            if c["kind"] in kinds:
                found = ", ".join("." + t for t in item["expected"])
                text = lean_fields(c, ",\n   ")
                lines += [f"def {name} : {lean_type(c)} :=\n  {text}\n"
                          f"theorem {name}_verdict : {name}.faults = [{found}] := by decide +kernel\n"]
        lines += ["end EqTransport.Suite", ""]
        files[file] = "\n".join(lines)
    return files


def lean_tags():
    """The tags of every kind, in order, read from the text of Checker.lean."""
    text = (LEAN / "Checker.lean").read_text(encoding="utf-8")
    shared = {name: re.findall(r"\) \.(\w+)", text.split(f"def {name} ")[1].split("\n\n")[0])
              for name in ("planFaults", "rateFaults")}
    out = {}
    for block in text.split("\nnamespace ")[2:]:
        kind = block.split("Cert\n")[0].lower()
        body = block.split("def faults : List Tag :=")[1].split("\n\n")[0]
        tags = []
        for word in re.findall(r"planFaults|rateFaults|\) \.\w+", body):
            tags += shared.get(word) or [word[3:]]
        out[kind] = tags
    listed = text.split("inductive Tag where")[1].split("deriving")[0]
    return out, set(re.findall(r"\w+", listed))


# ------------------------------------------------------------------ random altered certificates
def leaves(x, path=()):
    """Positions of all single values and of all lists below the top level."""
    if isinstance(x, dict):
        return [p for k, v in x.items() if k != "kind" for p in leaves(v, (k,))]
    if isinstance(x, list):
        return [path] + [p for i, v in enumerate(x) for p in leaves(v, path + (i,))]
    return [path]


def mutants(good):
    """Well-formed certificates, each made from a genuine one by one to three random changes."""
    draw = Random(20261227)
    kinds = list(CK.KINDS)
    out = []
    while len(out) < MUTANTS:
        kind = kinds[len(out) % len(kinds)]
        base = draw.pick([g for g in good.values() if g["kind"] == kind])
        c = copy.deepcopy(base)
        for _ in range(1 + draw.below(3)):
            path = draw.pick(leaves(c))
            at = c
            for p in path[:-1]:
                at = at[p]
            x = at[path[-1]]
            if isinstance(x, bool):
                new = not x
            elif isinstance(x, list):
                k = draw.below(len(x) + 1)
                new = x[:k] + x[k + 1:] if draw.below(2) else x[:k] + x[max(k - 1, 0):]
            elif x in ("settles", "alternates", "diverges"):
                new = draw.pick(["settles", "alternates", "diverges"])
            else:
                v = F(x)
                new = enc(draw.pick([F(0), F(1), F(2), F(-1), F(1, 3), v + 1, v - 1, -v, v / 2, 2 * v, v + F(1, 7)]))
            at[path[-1]] = new
        outcome, found = CK.verdict(json.dumps(c))
        if outcome != "refused" and c != base:
            out.append((c, found))
    return out


def mutant_program(items, part, parts):
    """Every certificate whose number leaves the remainder `part`, so that the parts can run side by side."""
    lines = ["import EqTransport", "open EqTransport", "def tell (k : Nat) (l : List Tag) : IO Unit :=",
             "  IO.println (toString k ++ String.join (l.map fun t => \" \" ++ ((reprStr t).splitOn \".\").getLast!))"]
    for k, (c, _) in list(enumerate(items))[part::parts]:
        lines.append(f"#eval tell {k} (({lean_fields(c, ', ')} : {lean_type(c)}).faults)")
    return "\n".join(lines) + "\n"


def mutant_verdicts(items):
    return "".join(" ".join([str(k)] + found) + "\n" for k, (_, found) in enumerate(items))


# ------------------------------------------------------------------ scans of small cases, without the checker
class Tally:
    """Counts the comparisons of one scan. The first one that fails ends the run."""
    def __init__(self):
        self.count = 0

    def __call__(self, ok, message):
        self.count += 1
        require(ok, message)


def simple_loops(n, joined):
    """Every simple cycle of a graph once per direction, as a list of vertices with the smallest first."""
    out = []
    for k in range(3, n + 1):
        for way in itertools.permutations(range(n), k):
            if way[0] == min(way) and all(joined[i][j] for i, j in zip(way, way[1:] + way[:1])):
                out.append(way)
    return out


def closed(way):
    return list(zip(way, way[1:] + way[:1]))


def scan_transport():
    """Assignments of three items, unequal masses, and maps, each against a full search."""
    check = Tally()
    swaps_miss = greedy_miss = 0
    draw = Random(7)
    orders = list(itertools.permutations(range(3)))
    for _ in range(400):
        cost = [[draw.below(6) for _ in range(3)] for _ in range(3)]
        least = min(sum(cost[i][s[i]] for i in range(3)) for s in orders)
        plan, u, v = cheapest(cost, [F(1)] * 3, [F(1)] * 3)
        check(value(cost, plan) == least == sum(u) + sum(v), "equal masses: maps reach the least cost")
        check(all(u[i] + v[j] <= cost[i][j] for i in range(3) for j in range(3)), "prices")
        for s in orders:
            def extra(way):
                return sum(cost[i][s[j]] - cost[i][s[i]] for i, j in closed(way))
            two = all(extra(way) >= 0 for way in itertools.combinations(range(3), 2))
            three = all(extra(way) >= 0 for way in ((0, 1, 2), (0, 2, 1)))
            best = sum(cost[i][s[i]] for i in range(3)) == least
            check(best == (two and three), "cheapest iff no rotation saves")
            swaps_miss += two and not best
        left, taken = [0, 1, 2], 0
        free = [0, 1, 2]
        while left:
            i, j = min(((i, j) for i in left for j in free), key=lambda x: (cost[x[0]][x[1]], x))
            taken += cost[i][j]
            left.remove(i)
            free.remove(j)
        check(taken >= least, "greedy")
        greedy_miss += taken > least
    no_map = split_wins = 0
    for _ in range(300):
        cost = [[draw.below(5) for _ in range(2)] for _ in range(3)]
        a = [1 + draw.below(3) for _ in range(3)]
        b0 = 1 + draw.below(sum(a) - 1)
        whole = [sum(cost[i][0] * x + cost[i][1] * (y - x) for i, x, y in zip(range(3), p, a))
                 for p in itertools.product(*(range(y + 1) for y in a)) if sum(p) == b0]
        plan, u, v = cheapest(cost, [F(x) for x in a], [F(b0), F(sum(a) - b0)])
        check(value(cost, plan) == min(whole) == sum(x * y for x, y in zip(u, a)) + v[0] * b0 + v[1] * (sum(a) - b0),
                "least cost over all plans in whole units equals the best prices")
        maps = [sum(cost[i][j] * a[i] for i, j in enumerate(t)) for t in itertools.product(range(2), repeat=3)
                if sum(x for x, j in zip(a, t) if j == 0) == b0]
        check(all(x >= min(whole) for x in maps), "maps are plans")
        no_map += not maps
        split_wins += bool(maps) and min(maps) > min(whole)
    require(min(swaps_miss, greedy_miss, no_map, split_wins) > 0, "all exceptions occur")
    return {"checks": check.count, "swaps_fine_but_not_cheapest": swaps_miss, "greedy_not_cheapest": greedy_miss,
            "no_map": no_map, "splitting_strictly_cheaper": split_wins}


def scan_metric():
    """Transport on random graphs against every whole-number potential."""
    check = Tally()
    draw = Random(11)
    for _ in range(120):
        size = [[0] * 4 for _ in range(4)]
        for i, j in [(0, 1), (1, 2), (2, 3)] + [e for e in ((0, 2), (0, 3), (1, 3)) if draw.below(2)]:
            size[i][j] = size[j][i] = 1 + draw.below(3)
        d, _ = shortest(size)
        a = [draw.below(3) for _ in range(4)]
        b = list(a)
        for _ in range(3):
            i, j = draw.below(4), draw.below(4)
            if b[i] > 0:
                b[i] -= 1
                b[j] += 1
        plan, _, _ = cheapest(d, [F(x) for x in a], [F(x) for x in b])
        top = int(max(max(r) for r in d))
        best = None
        for f in itertools.product(range(-top, top + 1), repeat=3):
            f = (0,) + f
            on_edges = all(f[i] - f[j] <= size[i][j] for i in range(4) for j in range(4) if size[i][j])
            check(on_edges == all(f[i] - f[j] <= d[i][j] for i in range(4) for j in range(4)), "edges suffice")
            if on_edges:
                x = sum(f[i] * (a[i] - b[i]) for i in range(4))
                best = x if best is None or x > best else best
        check(best == value(d, plan), "one potential reaches the least cost")
    return {"checks": check.count}


def scan_balance():
    """All three-state networks with rates 1, 2, 3, and random networks with four states."""
    check = Tally()
    balanced = 0
    draw = Random(13)
    nets = [[[0, r[0], r[1]], [r[2], 0, r[3]], [r[4], r[5], 0]] for r in itertools.product((1, 2, 3), repeat=6)]
    trees = 0
    for _ in range(250):
        w = [[0] * 4 for _ in range(4)]
        edges = [(draw.below(j), j) for j in range(1, 4)]
        extra = [e for e in itertools.combinations(range(4), 2) if e not in edges and draw.below(3) == 0]
        for i, j in edges + extra:
            w[i][j], w[j][i] = 1 + draw.below(3), 1 + draw.below(3)
        nets.append(w)
    for w in nets:
        size = len(w)
        p = steady_weight(w)
        f = fluxes(w, p)
        x = currents(w, p)
        check(all(v > 0 for v in p) and all(sum(r) == 0 for r in x), "steady state")
        loops = simple_loops(size, w)
        fair = True
        for way in loops:
            ahead = back = 1
            for i, j in closed(way):
                ahead, back = ahead * w[i][j], back * w[j][i]
            fair = fair and ahead == back
        s = loss(w, p)
        flat = not any(v for r in x for v in r)
        check(flat == fair == (s == 0), "cycle criterion, zero current and zero loss agree")
        if not loops:
            check(flat, "a tree is balanced")
            trees += 1
        parts = peel(x)
        again = [[F(0)] * size for _ in range(size)]
        for amount, start, rest in parts:
            for i, j in closed([start] + rest):
                again[i][j] += amount
                again[j][i] -= amount
        busy = sum(v > 0 for r in x for v in r)
        check(again == x and len(parts) <= busy, "cycles add up to the current")
        by_cycles = sum((amount * sum(2 * x[i][j] / (f[i][j] + f[j][i]) for i, j in closed([start] + rest))
                         for amount, start, rest in parts), F(0))
        check(by_cycles == s, "loss is a sum over cycles")
        for i, j in itertools.permutations(range(size), 2):
            if x[i][j] > 0:
                r = f[i][j] / f[j][i]
                q = 2 * (r - 1) / (r + 1)
                check(all((1 + q / k) ** k <= r for k in (1, 2, 5, 17)), "bound below the logarithm")
                check(2 * x[i][j] ** 2 / (f[i][j] + f[j][i]) == x[i][j] * q, "edge loss")
        balanced += flat
    require(balanced > trees > 0 and balanced < len(nets), "both sides occur")
    return {"checks": check.count, "networks": len(nets), "balanced": balanced, "trees": trees}


def scan_flows():
    """All flows with entries -1, 0, 1 on the complete graph with four vertices, and on a ring with a chord."""
    check = Tally()
    gradients = 0
    for edges in (list(itertools.combinations(range(4), 2)), [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)]):
        joined = adjacency(4, edges)
        loops = simple_loops(4, joined)
        inner = [(0, i, j) for i, j in edges if i and all(joined[0][k] for k in (i, j))]
        for values in itertools.product((-1, 0, 1), repeat=len(edges)):
            x = flow_table(4, dict(zip(edges, values)))
            q, slope, r = divide_flow(4, edges, x)
            pure = r == [[0] * 4] * 4
            still = all(sum(x[i][j] for i, j in closed(way)) == 0 for way in loops)
            basic = all(sum(x[i][j] for i, j in closed(way)) == 0 for way in inner)
            check(pure == still == basic, "gradient iff all loops vanish iff the loops outside a tree vanish")
            check(value(slope, r) == 0 and all(sum(line) == 0 for line in r), "the two parts are orthogonal")
            check(value(x, x) == value(slope, slope) + value(r, r), "squares add")
            gradients += pure
    return {"checks": check.count, "gradient_flows": gradients}


def scan_steps():
    """Implicit and explicit steps on quadratic energies in one and two dimensions."""
    check = Tally()
    systems = [([[2, 1], [1, 2]], [0, 0], 1), ([[1, -1], [-1, 1]], [2, -2], 0), ([[3, 0], [0, 1]], [3, 1], 1),
               ([[5, 2], [2, 1]], [0, 0], 0)]

    def energy(q, b, x):
        return sum(x[i] * q[i][j] * x[j] for i in range(2) for j in range(2)) / 2 - sum(map(lambda s, t: s * t, b, x))

    def slope(q, b, x):
        return [sum(q[i][j] * x[j] for j in range(2)) - b[i] for i in range(2)]

    def square(x):
        return sum(v * v for v in x)

    for (q, b, lam), t, x0, x1 in itertools.product(systems, (F(1, 9), F(1), F(40)), range(-3, 4), range(-3, 4)):
        x = [F(x0), F(x1)]
        y = implicit_step(q, b, t, x)
        move = [s - r for r, s in zip(x, y)]
        lost = energy(q, b, x) - energy(q, b, y)
        check(all(g + v / t == 0 for g, v in zip(slope(q, b, y), move)), "step equation")
        check(lost == square(move) / t + sum(move[i] * q[i][j] * move[j] for i in range(2) for j in range(2)) / 2,
                "dissipation identity")
        check(lost >= square(move) / (2 * t), "descent")
        check((not any(move)) == (not any(slope(q, b, x))), "the step rests iff the slope is zero")
        z = implicit_step(q, b, t, [F(1), F(-2)])
        check((1 + lam * t) ** 2 * square([s - r for r, s in zip(y, z)]) <= square([x[0] - 1, x[1] + 2]),
                "contraction")
    for size, k in itertools.product((F(1, 3), F(1), F(3), F(7)), range(1, 41)):
        t = F(k, 10) / size
        x = F(1)
        run = [x]
        for _ in range(12):
            x -= t * size * x
            run.append(x)
        away = [abs(v) for v in run]
        if t * size < 2:
            check(away[-1] <= away[0] * F(9, 10) ** 12, "below the wall")
        elif t * size == 2:
            check(run == [F((-1) ** i) for i in range(13)], "on the wall")
        else:
            check(away[-1] >= F(11, 10) ** 12, "beyond the wall")
        check(abs(1 / (1 + t * size)) < 1, "implicit factor")
    for step in range(11, 60):
        t = F(step, 10)
        y = 2 / (1 - t) if t != 1 else None
        if y is not None:
            check((-y * y / 2 > -2) == (t > 2), "without convexity the step equation can raise the energy")
    return {"checks": check.count}


def scan_precision():
    """The precision bound and the response of all three-state networks with rates 1, 2, 3."""
    check = Tally()
    tight = symmetric = hidden_symmetric = 0
    counts = list(itertools.product((-1, 0, 1, 2), repeat=3))
    for r in itertools.product((1, 2, 3), repeat=6):
        w = [[0, r[0], r[1]], [r[2], 0, r[3]], [r[4], r[5], 0]]
        p = steady_weight(w)
        f, x, s = fluxes(w, p), currents(w, p), loss(w, p)
        pairs = [(x[i][j], f[i][j] + f[j][i]) for i, j in ((0, 1), (0, 2), (1, 2))]
        for c in counts:
            seen = sum(k * j for k, (j, _) in zip(c, pairs))
            spread = sum(k * k * a for k, (_, a) in zip(c, pairs))
            check(2 * seen ** 2 <= spread * s, "precision bound")
            if spread and s:
                line = [(j, k * a) for k, (j, a) in zip(c, pairs)]
                parallel = all(line[i][0] * line[j][1] == line[j][0] * line[i][1] for i in range(3) for j in range(i))
                check((2 * seen ** 2 == spread * s) == parallel, "tight iff proportional")
                tight += parallel
        best = [j / a for j, a in pairs]
        check(2 * sum(k * j for k, (j, _) in zip(best, pairs)) ** 2
                == sum(k * k * a for k, (_, a) in zip(best, pairs)) * s, "the bound is reached")
        _, full = responses(f, [0, 1, 2])
        even = all(full[a][b] == full[b][a] for a in range(3) for b in range(3))
        check(even == (s == 0), "full response is symmetric iff balanced")
        symmetric += even
        _, two = responses(f, [0, 1])
        check(two[0][1] == two[1][0] == -(f[1][0] + f[1][2] * f[2][0] / sum(f[2])), "two terminals, one hidden state")
        hidden_symmetric += s != 0
        for g in ((1, 0, 0), (1, -1, 0), (1, 2, -3), (-2, 1, 5)):
            power = sum(g[a] * full[a][b] * g[b] for a in range(3) for b in range(3))
            check(power == sum(f[i][j] * (g[i] - g[j]) ** 2 for i in range(3) for j in range(3)) / 2, "power")
    # one step of a walk: forward 9/10, back 1/10; ln 9 is at most 4 because ln 3 is at most 2
    mean, second = F(9, 10) - F(1, 10), F(1)
    check((second - mean ** 2) / mean ** 2 * (mean * 4) == F(9, 5), "a walk in steps goes below 2")
    check(second / mean ** 2 * 2 * mean ** 2 == 2, "with the second moment the bound is reached")
    return {"checks": check.count, "tight_counts": tight, "symmetric_full_responses": symmetric,
            "driven_but_symmetric_for_two_terminals": hidden_symmetric}


# ------------------------------------------------------------------ run
def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def run():
    for name in ("check_eq_transport.py", "test_eq_transport.py"):
        tree = ast.parse((HERE / name).read_text(encoding="utf-8"))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "assert statement in " + name)
        require(not any(isinstance(node, ast.Constant) and isinstance(node.value, float)
                        for node in ast.walk(tree)), "decimal number in " + name)
    good = genuine()
    bad = tampered(good)
    broken = malformed(good)
    for name, c in good.items():
        got = CK.verdict(json.dumps(c))
        require(got == ("accepted", []), f"{name}: {got}")
    seen, alone = {}, set()
    for item in bad:
        got = CK.verdict(json.dumps(item["certificate"]))
        require(got == ("rejected", item["expected"]), f"{item['name']}: {got}")
        kind = item["certificate"]["kind"]
        seen.setdefault(kind, set()).update(item["expected"])
        if len(item["expected"]) == 1:
            alone.add((kind, item["expected"][0]))
    for item in broken:
        got = CK.verdict(item["text"])
        require(got == ("refused", item["expected"]), f"{item['name']}: {got}")
    order, listed = lean_tags()
    require(set(order) == set(CK.KINDS), "the two checkers have the same kinds")
    for kind in CK.KINDS:
        mine = [tag for _, tag in CK.tests(next(c for c in good.values() if c["kind"] == kind))]
        require(mine == order[kind], f"tags of {kind} differ from Checker.lean")
        require(set(mine) == seen[kind], f"tags of {kind} not all exercised: {set(mine) ^ seen[kind]}")
    require(set().union(*seen.values()) == listed, "every tag of Checker.lean occurs")
    altered = mutants(good)
    scans = {"transport": scan_transport(), "metric": scan_metric(), "balance": scan_balance(),
             "flows": scan_flows(), "steps": scan_steps(), "precision": scan_precision()}
    suite = {"format": "equilibrium-transport-certificates",
             "genuine": [{"name": n, "certificate": c} for n, c in good.items()],
             "tampered": bad, "malformed": broken}
    stored = json.dumps(suite, indent=1, ensure_ascii=True) + "\n"
    lean = lean_suite(good, bad)
    summary = {
        "kinds": len(CK.KINDS), "genuine_accepted": len(good), "tampered_rejected": len(bad),
        "malformed_refused": len(broken), "fault_tags": len(listed),
        "kind_tag_pairs": sum(len(v) for v in seen.values()), "pairs_seen_alone": len(alone),
        "refusal_reasons": len({r["expected"][0] for r in broken}),
        "mutants": {"total": len(altered), "accepted": sum(not f for _, f in altered),
                    "rejected": sum(bool(f) for _, f in altered),
                    "fault_tags": len({t for _, f in altered for t in f}),
                    "verdicts_sha256": digest(mutant_verdicts(altered))},
        "scans": scans, "scan_checks": sum(s["checks"] for s in scans.values()),
        "headline": headline(good),
        "certificates_sha256": digest(stored),
        "lean_suite_sha256": {k: digest(v) for k, v in lean.items()},
    }
    return summary, stored, lean


def headline(good):
    """The numbers quoted in the prose files."""
    keep = {
        "reroute_greedy": ("saving",), "reroute_rotation": ("saving",), "split_dearer": ("maps", "margin"),
        "split_forced": ("maps",), "distance_chord": ("total",), "affinity_ring": ("forward", "backward"),
        "affinity_square": ("forward", "backward"), "steady_ring": ("loss",), "steady_even": ("loss",),
        "steady_square": ("loss",), "entropy_ring": ("lower", "upper"), "work_turn": ("work",),
        "curl_ring": ("circulation",), "hodge_ring": ("gradientPart", "circulationPart"),
        "explicit_below": ("curvature", "step", "regime"), "explicit_wall": ("curvature", "step", "regime"),
        "explicit_beyond": ("curvature", "step", "regime"),
        "precision_turns": ("current", "variance", "loss", "tight"),
        "precision_one_edge": ("current", "variance", "loss", "tight"),
        "response_driven": ("matrix", "reciprocal"), "response_driven_two": ("matrix", "reciprocal"),
        "response_hidden": ("matrix", "reciprocal"),
    }
    return {name: {f: good[name][f] for f in wanted} for name, wanted in keep.items()}


def show(summary):
    return json.dumps(summary, indent=1, sort_keys=True) + "\n"


def main(argv):
    if len(argv) == 4 and argv[1] == "--mutants" and argv[2].isdigit() and argv[3].isdigit() \
            and int(argv[2]) < int(argv[3]):
        sys.stdout.write(mutant_program(mutants(genuine()), int(argv[2]), int(argv[3])))
        return 0
    if argv[1:] == ["--mutant-verdicts"]:
        sys.stdout.write(mutant_verdicts(mutants(genuine())))
        return 0
    if argv[1:] not in ([], ["--write"], ["--core"]):
        print("usage: test_eq_transport.py [--write | --mutants PART PARTS | --mutant-verdicts]")
        return 2
    others = {}
    if argv[1:] == ["--write"]:
        # the three modes run side by side with this process
        others = {" ".join(mode): subprocess.Popen([sys.executable, *mode, str(Path(__file__).resolve()), "--core"],
                                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE) for mode in MODES}
    summary, stored, lean = run()
    text = show(summary)
    if argv[1:] == ["--core"]:
        sys.stdout.write(text)
        return 0
    if argv[1:] == ["--write"]:
        SUITE.mkdir(parents=True, exist_ok=True)
        (HERE / "certificates.json").write_text(stored, encoding="utf-8")
        for file, body in lean.items():
            (SUITE / f"{file}.lean").write_text(body, encoding="utf-8")
        modes = {}
        for mode, process in others.items():
            out, err = process.communicate()
            require(process.returncode == 0 and err == b"" and out == text.encode(),
                    "interpreter modes disagree: " + mode)
            modes["python3 " + mode] = {"exit": 0, "stderr_bytes": 0, "stdout_sha256": digest(text)}
        receipt = {"summary": summary, "modes": modes, "modes_identical": True}
        (HERE / "receipt.json").write_text(show(receipt), encoding="utf-8")
        sys.stdout.write(text)
        return 0
    receipt = json.loads((HERE / "receipt.json").read_text(encoding="utf-8"))
    require(receipt["summary"] == summary, "receipt.json differs from this run")
    require(all(m["stdout_sha256"] == digest(text) for m in receipt["modes"].values()), "stored digest differs")
    require((HERE / "certificates.json").read_text(encoding="utf-8") == stored, "certificates.json differs")
    for file, body in lean.items():
        require((SUITE / f"{file}.lean").read_text(encoding="utf-8") == body, f"Suite/{file}.lean differs")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
