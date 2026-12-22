#!/usr/bin/env python3
"""Finite exact checks for LPI-284A. No search code is imported.

Default mode is standalone. With --live-m9 VERGE_ROOT the final integration
test also builds three generic Lean proof terms in an isolated scratch project.
"""
from fractions import Fraction as Q
import sys

SIZES = (2, 3, 4, 6, 8, 12)
counts = {}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def check(group, ok, message):
    need(ok, group + " / " + message)
    counts[group] = counts.get(group, 0) + 1


def exact(x):
    return type(x) in (int, Q)


def zero(n, m):
    return [[Q(0)] * m for _ in range(n)]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def sub(a, b):
    return [[x - y for x, y in zip(row, other, strict=True)]
            for row, other in zip(a, b, strict=True)]


def mul(a, b):
    cols = list(zip(*b, strict=True))
    return [[dot(row, col) for col in cols] for row in a]


def mv(a, x):
    return [dot(row, x) for row in a]


def block(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def inverse(a):
    n = len(a)
    b = [list(map(Q, row)) + rhs for row, rhs in zip(a, eye(n), strict=True)]
    for j in range(n):
        p = next((k for k in range(j, n) if b[k][j]), None)
        need(p is not None, "singular solve")
        b[p], b[j] = b[j], b[p]
        b[j] = [x / b[j][j] for x in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [x - b[i][j] * y for x, y in zip(b[i], b[j], strict=True)]
    inv = [row[n:] for row in b]
    need(mul(a, inv) == eye(n), "inverse residual")
    return inv


def lap(n, edges):
    a = zero(n, n)
    for u, v, g in edges:
        need(0 <= u < v < n and exact(g) and g > 0, "edge domain")
        a[u][u] += g
        a[v][v] += g
        a[u][v] -= g
        a[v][u] -= g
    return a


def leverage(n, edges):
    # Ground only vertex n-1, leaving other ports free for resistance.
    a = lap(n, edges)
    r = range(n - 1)
    z = inverse(block(a, r, r))
    z = [row + [Q(0)] for row in z] + [[Q(0)] * n]
    degree = [0] * n
    for u, v, _ in edges:
        degree[u] += 1
        degree[v] += 1
    floor = Q(min(g for _, _, g in edges)) / (max(degree) * max(g for _, _, g in edges))
    lev = []
    for u, v, g in edges:
        p = [row[u] - row[v] for row in z]
        want = [int(i == u) - int(i == v) for i in range(n)]
        ell = g * (p[u] - p[v])
        check("leverage", mv(a, p) == want and floor <= ell <= 1, "unit injection")
        lev.append(ell)
    check("leverage", sum(lev) == n - 1, "trace")
    return lev


def flow(n, edges, boundary):
    # First boundary vertex has voltage one. All remaining ports have zero.
    a = lap(n, edges)
    b = boundary
    i = [k for k in range(n) if k not in b]
    extension = mul(inverse(block(a, i, i)), block(a, i, b))
    lam = sub(block(a, b, b), mul(block(a, b, i), extension))
    check("schur", lam == list(map(list, zip(*lam, strict=True))) and
          all(sum(row) == 0 and row[j] > 0 and all(x <= 0 for k, x in enumerate(row)
              if k != j) for j, row in enumerate(lam)), "response signs")
    # Check every column and one non-binary superposition against the full graph.
    current = []
    for col, y in enumerate(eye(len(b)) + [[Q(k - 3, k + 2) for k in range(len(b))]]):
        v = [Q(0)] * n
        for u, t in zip(b, y, strict=True):
            v[u] = t
        for u, t in zip(i, mv(extension, y), strict=True):
            v[u] = -t
        j = mv(a, v)
        e = sum(g * (v[u] - v[w]) ** 2 for u, w, g in edges)
        check("schur", all(j[k] == 0 for k in i) and [j[k] for k in b] == mv(lam, y)
              and dot(y, mv(lam, y)) == e, "KCL, DtN and energy")
        if col == 0:
            current = [g * (v[u] - v[w]) for u, w, g in edges]
    total = lam[0][0]
    law = [-row[0] / total for row in lam[1:]]
    check("flow", sum(law) == 1 and min(law) > 0, "port simplex")
    return law, [x / total for x in current], lam


def routed(n, edges, ports, eta, use_lev):
    ell = leverage(n, edges)
    c = [(u, v, g * (e if use_lev else 1) * h)
         for (u, v, g), e, h in zip(edges, ell, eta, strict=True)]
    law, currents, lam = flow(n, c, [0] + ports)
    return law, currents, lam, ell


def relax(x, y, rate):
    need(0 <= rate <= 1 and exact(rate), "step size")
    return [(1 - rate) * a + rate * b for a, b in zip(x, y, strict=True)]


def pair(p):
    return [p, 1 - p]


def star(m, mask, anti, use_lev):
    # Edge order is stem, H_ij row-major, D, G. Bits record seen H,D.
    a = Q(1, m + 1)
    b = 1 - a
    pos = relax(pair(a), pair(a), Q(1, 3))[0]  # ACS at its fixed point
    labels = [0] + [1] * (m * m) + [2, 0]
    neg = [relax(pair(a), pair(b), int(anti and bool(mask & key)))[0]
           for key in labels]
    ends = [(0, 1)] + [(1, i + 2) for i in range(m) for _ in range(m)]
    ends += [(1, m + 2), (1, m + 3)]
    edges = [(u, v, pos / z) for (u, v), z in zip(ends, neg, strict=True)]
    law, flux, lam, lev = routed(m + 4, edges, list(range(2, m + 4)),
                                 [Q(1)] * len(edges), use_lev)
    check("orbit", len(set(neg[1:-2])) == 1 and neg[-1] == a and
          neg[1] == (b if anti and mask & 1 else a) and
          neg[-2] == (b if anti and mask & 2 else a), "broadcast scope")
    check("flow", lev == [1] + [Q(1, m)] * (m*m) + [1, 1] and flux[0] == 1 and
          flux[1:] == [p / m for p in law[:-2] for _ in range(m)] + law[-2:],
          "leverage and alias split")
    x = Q(m if use_lev else m*m)
    r = Q(1, m) if anti else Q(1)
    weights = [x * (r if mask & 1 else 1), r if mask & 2 else Q(1), Q(1)]
    mass = sum(weights)
    p = [sum(law[:-2]), *law[-2:]]
    check("flow", p == [w / mass for w in weights] and lam[0][0] == mass / (1 + mass),
          "lumped Kirchhoff transition")
    return p


def chain(m, anti, use_lev):
    # One full absorbing matrix over m checkpoints, with four masks per layer.
    laws = [star(m, s, anti, use_lev) for s in range(4)]
    n = 4 * m
    p = zero(n + 1, n + 1)
    p[n][n] = Q(1)
    x = Q(m if use_lev else m*m)
    r = Q(1, m) if anti else Q(1)
    h = [1 + r*(x + 1) + (1-r)*((0 if s & 1 else x/(x+1)) +
                                  (0 if s & 2 else Q(1, 2))) for s in range(4)]
    for i in range(n):
        k, s = divmod(i, 4)
        ph, pd, pg = laws[s]
        p[i][i | 1] += ph
        p[i][i | 2] += pd
        p[i][4*k + 4] += pg
    check("markov", all(sum(row) == 1 and min(row) >= 0 for row in p), "stochastic P")
    t = block(p, range(n), range(n))
    fund = inverse(sub(eye(n), t))
    times = [sum(row) for row in fund]
    check("markov", mv(fund, [row[-1] for row in p[:-1]]) == [1] * n
          and min(map(min, fund)) >= 0, "absorption and nonnegative visits")
    for i in range(n):
        k, s = divmod(i, 4)
        check("markov", times[i] == 1 + dot(t[i], times) == (m-1-k)*h[0] + h[s],
              "hitting time at every transient state")
    mutant = p[0].copy()
    mutant[0], mutant[4] = mutant[4], Q(0)
    check("negative", sum(mutant) == 1 and
          1 + dot(mutant[:-1], times) != times[0], "success redirected to retry")
    return times[0]


def greedy(m, raw_costs):
    # Acyclic raw retry chain. Nonzero entries are P[i,i+1]=1, P[last,last]=1.
    order = sorted(raw_costs, key=lambda row: (row[0], -row[1]))
    stop = next(i + 1 for i, row in enumerate(order) if row[2])
    n = m * stop
    h = [0] * (n + 1)
    for i in reversed(range(n)):
        h[i] = 1 + h[i+1]
    check("markov", stop == m*m + 2 and all(t == n-i for i, t in enumerate(h)),
          "deterministic chain")
    by_ray = sorted(raw_costs, key=lambda row: (-row[1], row[0]))
    t = next(i+1 for i, row in enumerate(by_ray) if row[2])
    check("markov", t == m*m+1, "ray-first variant")
    return h[0]


def sos_ok(a, terms):
    n = len(a)
    return (n > 0 and all(len(row) == n and all(map(exact, row)) for row in a)
            and all(exact(d) and d > 0 and len(v) == n and all(map(exact, v))
                    for d, v in terms)
            and all(sum(d*v[i]*v[j] for d, v in terms) == a[i][j]
                    for i in range(n) for j in range(n)))


def di1(base, size, allowed, used):
    return 0 < size < base and used <= allowed


def terminal(a, terms, poly, target, base, size, used, report):
    # Finite model of the trust boundary. Only the integration test supplies
    # facts extracted from real Lean. The numeric truth table grants no receipts.
    return (sos_ok(a, terms) and poly == target and di1(base, size, set(), used)
            and report is not None and report.get("fresh") is True
            and report.get("goal") == "step" and report.get("axioms") == []
            and report.get("binding") is True and report.get("union_ok") is True)


def pencil(alpha):
    return [[Q(alpha-2), Q(0)], [Q(0), Q(alpha-1)]]


def dag(m, i, j, mode):
    # Sparse polynomial with sorted variable tuples, and a separate node log.
    log = []

    def emit(op, poly):
        log.append(op)
        return poly

    def plus(a, b):
        return emit("ADD", {k: a.get(k, 0) + b.get(k, 0) for k in a.keys() | b.keys()})

    def times(a, b, op):
        c = {}
        for x, u in a.items():
            for y, v in b.items():
                key = tuple(sorted(x + y))
                c[key] = c.get(key, 0) + u*v
        return emit(op, c)

    def group(offset, start):
        xs = [emit("VAR", {(offset + (start+k) % m,): 1}) for k in range(m)]
        s = xs[0]
        for z in xs[1:]:
            s = plus(s, z)
        return s

    def both():
        return plus(group(0, i), group(m, j))

    s = both()
    if mode == "base":
        poly = times(s, both(), "MUL")
    elif mode == "ef":
        ref = emit("DEF_INTRO", s)
        poly = times(emit("DEF_REF", ref), emit("DEF_REF", ref), "MUL")
    else:
        need(mode == "short", "unknown recipe")
        poly = times(s, s, "SQUARE")
    return poly, len(log)


def fixture(m):
    target = {(u, v): 1 if u == v else 2 for u in range(2*m) for v in range(u, 2*m)}
    base_poly, base = dag(m, 0, 0, "base")
    good, size = dag(m, 0, 0, "ef")
    check("dag", base_poly == good == target and (base, size) == (8*m-1, 4*m+3)
          and di1(base, size, set(), set()), "ground and constructive DAG")
    e, f = [1, 0], [0, 1]
    terms = [(1, f)]
    for v in (e, f):
        # Unit rows are already primitive RREF. Also test nontrivial scaling.
        row = [-Q(3, m)*z for z in v]
        normal = [z / next(t for t in row if t) for z in row]
        ray = -dot(normal, mv(pencil(0), normal)) / dot(normal, normal)
        check("ldl", normal == v and ray == (2 if v == e else 1)
              and dot(v, mv(pencil(ray), v)) == 0, "rank-one tightening")
    check("ldl", sos_ok(pencil(2), terms) and dot(e, mv(pencil(1), e)) == -1
          and dot(e, mv(pencil(2-Q(1, m)), e)) == -Q(1, m), "strict refutation")
    off = [[0, m], [m, 0]]
    check("negative", dot([1, -1], mv(off, [1, -1])) == -2*m and
          not sos_ok(off, []), "zero diagonals are insufficient")
    raw = []
    for i in range(m):
        for j in range(m):
            poly, k = dag(m, i, j, "short")
            inflated = {"Classical.choice"}
            check("dag", poly == target and k == 4*m and sos_ok(pencil(2), terms)
                  and not di1(base, k, set(), inflated), "rotated short branch")
            raw.append((k, 2, False))
    d, k = dag(m, 0, 0, "short")
    check("dag", d == target and di1(base, k, set(), set()) and
          not sos_ok(pencil(1), terms), "weak cut fails only PSD here")
    raw += [(k, 1, False), (size, 2, True)]

    # Exhaustive pass/fail combinations of independent gate inputs.
    valid = dict(fresh=True, goal="step", axioms=[], binding=True, union_ok=True)
    for flags in range(512):
        rep = dict(valid)
        if flags & 16:
            rep["fresh"] = False
        if flags & 32:
            rep["goal"] = "unrelated"
        if flags & 64:
            rep["axioms"] = ["sorryAx"]
        if flags & 128:
            rep["binding"] = False
        if flags & 256:
            rep["union_ok"] = False
        ok = terminal(pencil(2), [(2, f)] if flags & 1 else terms,
                      {} if flags & 2 else good, target, base, base if flags & 4 else size,
                      {"MUL_INV"} if flags & 8 else set(), rep)
        check("firewall", ok == (flags == 0), "gate truth table")
    for fake in (None, {}, dict(valid, axioms=["Classical.choice"]), dict(valid, fresh=1)):
        check("negative", not terminal(pencil(2), terms, good, target, base, size, set(), fake),
              "missing, inflated or malformed report")
    for bad in ([], [(-1, f)], [(0, e), (1, f)], [(1, e)], [(1, [1])]):
        check("negative", not sos_ok(pencil(2), bad), "invalid decomposition")
    check("negative", not di1(base, size, {"DISTRIB"}, {"MUL_INV"}), "equal cardinality")
    return raw


def separation(m):
    h_greedy = greedy(m, fixture(m))
    scalar = chain(m, False, False)
    no_anti = chain(m, False, True)
    no_lev = chain(m, True, False)
    full = chain(m, True, True)
    want = Q(7, 2) + Q(1, 2*m) - Q(2, m+1)
    check("separation", scalar == h_greedy == m*(m*m+2) and
          full == m*want < Q(7*m, 2) and no_anti == m*(m+2)
          and m*m < no_lev and full < min(no_anti, no_lev) <= max(no_anti, no_lev) < scalar,
          "matched policies")
    check("separation", scalar / full == Q(m*m+2) / want > Q(2*m*m, 7),
          "speed ratio")
    # Edge-only blame leaves untouched ports at unit weight. Even removing
    # a whole visited port per failed draw cannot beat the following tail.
    survive = Q(1)
    for t in range(m):
        fresh = m-t
        survive *= Q(fresh, fresh+1)
        check("escape", survive == Q(m-t, m+1), "untouched-port tail")
    check("escape", sum(Q(m+1-t, m+1) for t in range(m+1)) == Q(m+2, 2),
          "local-blame mean lower bound")
    # Collapse all classes into one WRONG anti-key, cancelling the effect.
    bad_law, _, _, _ = routed(m+4, [(0, 1, Q(1))] +
                              [(1, 2+i, Q(1, m)) for i in range(m) for _ in range(m)] +
                              [(1, m+2, Q(1, m)), (1, m+3, Q(1, m))],
                              list(range(2, m+4)), [Q(1)] * (m*m+3), True)
    check("negative", bad_law == [Q(1, m+2)] * (m+2), "overmerged key")
    # Reverse the success assignment. All H aliases succeed, D,G fail.
    reverse_full = 1 + Q(2, m*m) + (1-Q(1, m))*Q(2, m+1)
    reverse_raw = 1 + Q(2, m*m)
    # Recompute the reversed chain independently, with two singleton flags.
    rev = zero(4, 4)
    for s in range(4):
        w = [Q(1, m) if s & bit else Q(1) for bit in (1, 2)]
        for bit, t in zip((1, 2), w, strict=True):
            rev[s][s | bit] += t / (m + sum(w))
    check("negative", sum(inverse(sub(eye(4), rev))[0]) == reverse_full > reverse_raw,
          "hub can be the answer")
    print(f"m={m} greedy={h_greedy} scalar={scalar} no_anti={no_anti} "
          f"no_leverage={no_lev} full={full} ratio={scalar/full}")


def project(z, a, b):
    # Euclidean projection onto a boxed simplex, exact breakpoint scan.
    n = len(z)
    need(n*a <= 1 <= n*b and 0 < a <= b, "infeasible box")
    knots = sorted({x - y for x in z for y in (a, b)})

    def at(t):
        return [min(b, max(a, x-t)) for x in z]

    for k, t in enumerate(knots):
        y = at(t)
        if sum(y) == 1:
            return y
        if sum(y) < 1:
            s = knots[k-1]
            excess = sum(at(s)) - 1
            return at(s + (t-s)*excess / (1+excess-sum(y)))
    raise RuntimeError("projection not found")


def dist(x, y):
    return sum((u-v)**2 for u, v in zip(x, y, strict=True))


def mirror(m):
    a, b = Q(1, 2*m), Q(m+1, 2*m)
    z = [Q(i*i - m, m+1) for i in range(m)]
    y = project(z, a, b)
    vertices = [[a + Q(i == j, 2) for j in range(m)] for i in range(m)]
    x = [Q(1, m)] * m
    check("mirror", sum(y) == 1 and min(y) >= a and max(y) <= b and
          project(y, a, b) == y, "boxed projection")
    for v in vertices:
        check("mirror", dot([p-q for p, q in zip(z, y, strict=True)],
                            [p-q for p, q in zip(v, y, strict=True)]) <= 0,
              "projection normal cone")
    for rate in (Q(0), Q(1, 7), Q(2, 3), Q(1)):
        for start in vertices + [x]:
            u = relax(start, y, rate)
            check("mirror", min(u) >= a and max(u) <= b and sum(u) == 1 and
                  dist(u, y) == (1-rate)**2 * dist(start, y), "fixed target contraction")
            v = relax(u, x, Q(1, 3))
            check("mirror", min(v) >= a and max(v) <= b and sum(v) == 1 and
                  dist(v, x) == Q(4, 9)*dist(u, x), "ACS invariance")
    check("negative", dist(relax(y, x, Q(1, 3)), y) > 0, "moving target loss")
    check("negative", sum(min(b, max(a, t)) for t in [b]*m) != 1, "independent clipping")


def network(m):
    # A cycle, a balanced cross edge, two outlet bridges and an inlet bridge.
    g = Q(1, m)
    edges = [(0, 1, g), (1, 2, Q(m)), (1, 3, Q(m)), (2, 3, Q(1)),
             (2, 4, g), (3, 4, g), (4, 5, Q(1)), (4, 6, g)]
    eta = [Q(1), Q(3, 2), Q(3, 2), Q(1), Q(1, 2), Q(1, 2), Q(1, 2), Q(3, 2)]
    p, j, lam, ell = routed(7, edges, [5, 6], eta, True)
    check("flow", p == [Q(m, m+3), Q(3, m+3)] and j == [1, Q(1, 2), Q(1, 2), 0,
          Q(1, 2), Q(1, 2), *p] and ell[0] == ell[-1] == ell[-2] == 1,
          "balanced cycle and cut bridges")
    check("negative", ell[3] > 0 and j[3] == 0, "zero current despite leverage")
    cmin, cmax = g*g / (2*4*m), Q(3*m, 2)
    lower = (cmin/(4*cmax))**3 * (g/2)/(4*cmax)
    check("escape", min(p) >= lower > 0 and lam[0][0] > 0, "four-edge path floor")
    survival = Q(1)
    for k in range(1, m+1):
        survival *= (1-p[k % 2])**m
        check("escape", survival <= (1-lower**m)**k, "block tail bound")
    # Post-hoc leverage weighting disrupts KCL on this graph.
    _, plain, _ = flow(7, edges, [0, 5, 6])
    check("negative", plain[0]*ell[0] != plain[1]*ell[1] + plain[2]*ell[2],
          "post-weighting without re-solve")
    # Eliminate one interior node, then the other three.
    c = [(u, v, w*r*h) for (u, v, w), r, h in zip(edges, ell, eta, strict=True)]
    l = lap(7, c)
    keep = [0, 1, 3, 4, 5, 6]
    red = [[l[i][j] - l[i][2]*l[2][j]/l[2][2] for j in keep] for i in keep]
    compressed = [(i, j, -red[i][j]) for i in range(6)
                  for j in range(i+1, 6) if red[i][j]]
    _, _, again = flow(6, compressed, [0, 4, 5])
    check("schur", again == lam, "nested elimination")


def farkas(y, a, b):
    if min(y) < 0 or sum(y) <= 0 or any(dot(y, col) for col in zip(*a, strict=True)):
        return None
    return -dot(y, b)/Q(sum(y))


def features(m):
    # LDL on [[d,1],[1,0]] has signed Schur pivot -1/d.
    # A Farkas separator for z <= 0 and -z <= -1/d uses y=(1,1).
    def observe(d):
        a = [[Q(d), Q(1)], [Q(1), Q(0)]]
        t = Q(1, d)
        l = [[Q(1), Q(0)], [t, Q(1)]]
        ld = mul(l, [[Q(d), Q(0)], [Q(0), -t]])
        v = [1, -d]
        check("ldl", mul(ld, list(zip(*l, strict=True))) == a and
              dot(v, mv(a, v)) == -d and dot(v, v) == 1+d*d, "lifted pivot")
        y = [1, 1]
        b = [Q(0), -t]
        gap = farkas(y, [[1], [-1]], b)
        check("dual", gap == t/2 and gap > 0, "Farkas separator")
        return [Q(d, 1+d*d), gap, Q(1, d*d)]

    before, after = observe(m), observe(m+1)

    def eta(u, v):
        gain = [u[0]-v[0], u[1]-v[1], v[2]-u[2]]
        return 1 + sum(min(Q(1), max(Q(-1), g)) for g in gain) / 6

    val = eta(before, after)
    check("dual", Q(1, 2) <= val <= Q(3, 2) and val + eta(after, before) == 2
          and eta(before, before) == 1, "visibility symmetry")
    check("negative", farkas([1, 0], [[1], [-1]], [0, -m]) is None,
          "invalid dual rejected")
    # Potential conflicting gains for feasible, shorter, smaller footprint.
    def split(delta):
        return [(i, j) for i, x in enumerate(delta) for j, y in enumerate(delta)
                if x > 0 > y]

    def bridge(pos, i, j):
        return [min(x, y) for x, y in zip(pos[i], pos[j], strict=True)]

    a, b = Q(1, m+1), Q(m, m+1)
    pos = [[b, a, a], [a, b, Q(1, 2)], [b, a, Q(1, 2)]]
    check("pareto", split([0, 3, -1]) == [(1, 2)] and not split([1, 0, m])
          and bridge(pos, 1, 2) == [a, a, Q(1, 2)], "split and maximin routing")
    # Exhaust the rectangular box corners, including the anti-channel ratio.
    for x in (a, b):
        for y in (a, b):
            for rate in (Q(0), Q(2, 5), Q(1)):
                used = relax(pair(x), pair(a), rate)
                repelled = relax(pair(y), pair(b), rate)
                g = used[0] / repelled[0]
                check("mirror", Q(1, m) <= g <= m and sum(used) == sum(repelled) == 1
                      and used[0] <= x and repelled[0] >= y, "clamp and ACS order")
    # Ideal single-objective extremes (0,3),(3,0) hide (1,1).
    check("pareto", all(any(x > y for x, y in zip([1, 1], u, strict=True))
                        for u in ([0, 3], [3, 0])) and
          min(1, 1) > max(min(0, 3), min(3, 0)), "unsupported compromise")


def live_m9(root):
    """Optional live integration. Use exactly the same statement for all three."""
    import os
    from pathlib import Path
    import shutil
    import subprocess
    import tempfile

    root = Path(root).resolve()
    sys.path.insert(0, str(root))
    from verge.lean_axiom_auditor import audit_lean_library, check_di1_axiom_inflation
    header = """import SignedArith
open VergeCore
set_option warningAsError true
"""
    statement = """ (p q X Y : Z) :
    Z.le Z.zero (Z.add (Z.mul Z.zero (Z.sq p)) (Z.mul (Z.ofNat 1) (Z.sq q))) ∧
    Z.eq (Z.mul (Z.add X Y) (Z.add X Y))
         (Z.add (Z.mul X (Z.add X Y)) (Z.mul Y (Z.add X Y))) := by
  constructor
  · exact Z.le_of_eq_right (Z.le_add_nonneg (Z.le_refl Z.zero) (Z.sq_nonneg q))
      (Z.eq_symm (Z.eq_add (Z.zero_mul (Z.sq p)) (Z.one_mul (Z.sq q))))
"""
    proofs = {
        "LpiBase": "  · exact Z.add_mul X Y (Z.add X Y)\n",
        "LpiClean": "  · let z := Z.add X Y\n    exact Z.add_mul X Y z\n",
        "LpiBad": "  · exact Classical.choice ⟨Z.add_mul X Y (Z.add X Y)⟩\n",
    }
    work = Path(__file__).resolve().parent
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(dir=work, prefix="m9_") as name:
        d = Path(name)
        old_tmp = tempfile.tempdir
        tempfile.tempdir = str(d)
        try:
            shutil.copyfile(root/"lean"/"lean-toolchain", d/"lean-toolchain")
            shutil.copyfile(root/"lean"/"VergeCore"/"SignedArith.lean", d/"SignedArith.lean")
            cfg = 'name = "LpiFixtures"' + "\n"
            for mod, proof in proofs.items():
                cfg += '\n[[lean_lib]]\nname = "' + mod + '"\n'
                (d/(mod+".lean")).write_text(header+"theorem "+mod+".step"+statement+proof,
                                               encoding="utf-8")
            cfg += '\n[[lean_lib]]\nname = "SignedArith"\n'
            cfg += '\n[[lean_lib]]\nname = "LpiReplay"\n'
            (d/"LpiReplay.lean").write_text("".join("import " + mod + "\n" for mod in proofs),
                                             encoding="utf-8")
            (d/"lakefile.toml").write_text(cfg, encoding="utf-8")

            def run(*args):
                proc = subprocess.run(args, cwd=d, env=env, text=True, capture_output=True,
                                      timeout=360, check=False)
                need(proc.returncode == 0, "Lean failure: " + proc.stdout + proc.stderr)

            run("lake", "build", "LpiReplay")
            run("lake", "env", "leanchecker", "--fresh", "LpiReplay")
            reports = {}
            for mod in proofs:
                rep = audit_lean_library(d, mod)
                reports[mod] = rep
                rows = rep["public_theorems"]
                expected = ["Classical.choice"] if mod == "LpiBad" else []
                check("live", rep["root_module"] == mod and len(rows) == 1 and
                      rows[0]["name"] == mod+".step" and rows[0]["axioms"] == expected and
                      rows[0]["total_binders"] == 4 and not rows[0]["unused_prop_hypotheses"]
                      and not rows[0]["unused_value_binders"], "M9 declaration")
            for mod in ("LpiClean", "LpiBad"):
                verdict = check_di1_axiom_inflation(reports["LpiBase"], reports[mod])
                row = reports[mod]["public_theorems"][0]
                check("live", verdict["admitted"] == (mod == "LpiClean"), "live DI-1")
                data = dict(fresh=True, goal="step", binding=True, axioms=row["axioms"],
                            union_ok=verdict["admitted"])
                for m in SIZES:
                    poly, size = dag(m, 0, 0, "ef" if mod == "LpiClean" else "short")
                    target, base = dag(m, 0, 0, "base")
                    ok = terminal(pencil(2), [(1, [0, 1])], poly, target, base, size,
                                  set(row["axioms"]), data)
                    check("live", ok == (mod == "LpiClean"), "live joined gate")
        finally:
            tempfile.tempdir = old_tmp
    print("M9 fresh=LpiReplay LpiBase=[] LpiClean=[] LpiBad=[Classical.choice] DI1=accept,reject")


def main():
    need(len(sys.argv) == 1 or (len(sys.argv) == 3 and sys.argv[1] == "--live-m9"),
         "usage: verify_verge_aco_theory.py [--live-m9 VERGE_ROOT]")
    for m in SIZES:
        separation(m)
        network(m)
        mirror(m)
        features(m)
    if len(sys.argv) == 3:
        live_m9(sys.argv[2])
    print("checks " + " ".join(f"{k}={counts[k]}" for k in sorted(counts)))
    print(f"PASS LPI-284A sizes={len(SIZES)} checks={sum(counts.values())}")


if __name__ == "__main__":
    main()
