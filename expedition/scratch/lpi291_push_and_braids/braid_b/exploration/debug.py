"""Exact six-draw certificate and pricing replay. Python standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm
from operator import add, neg


class Invalid(ValueError):
    pass


def check(condition, name):
    if not condition:
        raise Invalid(name)


def reject(name, operation):
    try:
        operation()
    except Invalid as e:
        check(str(e) == name, "unexpected rejection")
        return
    raise Invalid("accepted mutation " + name)


V = range(6)
PAIRS = list(combinations(V, 2))
BIT = {(i, j): 1 << k for k, (a, b) in enumerate(PAIRS)
       for i, j in ((a, b), (b, a))}
# 0, 1 condition on the root pair. 2 uses four unconditional roots.
KINDS = (0, 1, 2)


def orbits():
    triangles = [BIT[i, j] + BIT[j, k] + BIT[i, k]
                 for i, j, k in combinations(V, 3)]
    graphs = {m for m in range(32768) if all(m & t != t for t in triangles)}
    check(len(graphs) == 5789, "triangle sieve")
    moves = [(p, [BIT[p[i], p[j]] for i, j in PAIRS]) for p in permutations(V)]
    seen, counts, cols = set(), Counter(), []
    for m in sorted(graphs):
        if m in seen:
            continue
        edges = [i for i in range(15) if m >> i & 1]
        aut = []
        for p, row in moves:
            h = sum(row[i] for i in edges)
            seen.add(h)
            if h == m:
                aut.append(p)
        covered = set()
        for s in range(64):
            if s in covered:
                continue
            masks = {sum(1 << p[i] for i in V if s >> i & 1) for p in aut}
            covered.update(masks)
            counts[s.bit_count()] += 1
            if all(63 - t not in covered for t in masks - {s}) and 63-s not in covered:
                cols.append((m, s))
            elif 63-s in masks:
                cols.append((m, s))
    check(seen == graphs and [counts[i] for i in range(7)] ==
          [38, 111, 231, 271, 231, 111, 38], "ordered orbits")
    check(len(cols) == 538, "flip quotient")
    return cols


@lru_cache(None)
def flag(m, i, j):
    # Label-free five-point type with i distinguished and j omitted.
    return min(sum(1 << h for h, e in enumerate(combinations((i,) + p, 2))
                   if m & BIT[e])
               for p in permutations([x for x in V if x not in (i, j)]))


def statistics(m, s):
    mono = [(i, j) for i, j in PAIRS
            if m & BIT[i, j] and not (s >> i ^ s >> j) & 1]
    h = sum(len({a, b, c, d}) == 4 for (a, b), (c, d) in combinations(mono, 2))
    total = Counter(flag(m, i, j) for i, j in permutations(V, 2))
    good = Counter(flag(m, i, j) for a, b in mono for i, j in ((a, b), (b, a)))
    return h, total, good


def bits(m, v, roots):
    return sum(1 << k for k, r in enumerate(roots) if m & BIT[v, r])


def tables(m):
    out = [Counter() for _ in KINDS]
    for i, j in PAIRS:
        if m & BIT[i, j]:
            rest = [r for r in V if r != i and r != j]
            for n in (2, 4):
                for roots in permutations(rest, n):
                    t = int(bool(m & BIT[roots])) if n == 2 else 2
                    pair = tuple(sorted((bits(m, i, roots), bits(m, j, roots))))
                    out[t][pair] += 1
    # LHS in units of 1/720. Each unordered edge gives 12 or 24 root orders.
    for key, value in out[2].items():
        check(value % 2 == 0, "root multiplicity")
        out[2][key] //= 2
    return out


def mass(t, d):
    return (1-d, d, Q(1))[t]


def integer_vector(vals):
    scale = lcm(*(x.denominator for x in vals))
    return [int(x*scale) for x in vals], scale


class Model:
    def __init__(self):
        self.cols = orbits()
        data = [statistics(*c) for c in self.cols]
        keys = sorted(set().union(*(a for _, a, _ in data)))
        check(len(keys) == 35, "stationarity types")
        self.count = [m.bit_count() for m, _ in self.cols]
        self.h = [h for h, _, _ in data]
        self.total = [[a[t] for _, a, _ in data] for t in keys]
        self.good = [[b[t] for _, _, b in data] for t in keys]
        self.tab = {m: tables(m) for m, _ in self.cols}
        self.n = len(data)

    def cut(self, rule):
        t, s = rule
        check(t in KINDS and len(s) == (16 if t == 2 else 4)
              and all(x in ((-1, 1) if t == 2 else (-1, 0, 1)) for x in s),
              "cut alphabet")
        prices = {m: sum(w*(1+s[i]*s[j]) for (i, j), w in tab[t].items())
                  for m, tab in self.tab.items()}
        return [prices[m] for m, _ in self.cols]

    def aggregate(self, weights, t):
        z = Counter()
        for col, w in weights.items():
            z[self.cols[col][0]] += w
        out = Counter()
        for m, w in z.items():
            for k, v in self.tab[m][t].items():
                out[k] += w*v
        return out

    def equations(self, d, f):
        # Each pair consists of one integer coefficient row and its RHS.
        rows = [([1]*self.n, 1), ([d.denominator*x for x in self.count], 15*d.numerator)]
        a, b = (2*f).as_integer_ratio()
        rows.extend(([b*x-a*y for x, y in zip(g, l)], 0)
                    for g, l in zip(self.good, self.total))
        rows.append(([b*b*x for x in self.h], 45*a*a))
        return rows


def price(tab, t):
    """Minimum sum w(1+s_i s_j). Branch on cells, bound each free cell
    against the fixed ones, then drop the nonnegative free/free cross terms."""
    size = 16 if t == 2 else 4
    check(all(w >= 0 for w in tab.values()), "negative flag mass")
    order = sorted(range(size), key=lambda i: -sum(w for k, w in tab.items() if i in k))
    diag = [tab[i, i] for i in order]
    allowed = [(-1, 0, 1) if t != 2 and d else (-1, 1) for d in diag]
    cross = [[tab[tuple(sorted((i, j)))] for j in order] for i in order]
    best, sol, nodes = 2*sum(tab.values()) + 1, None, 0
    labels = [0]*size

    def search(k, cost, free, flipped):
        nonlocal best, sol, nodes
        nodes += 1
        if k == size:
            if cost < best:
                best, sol = cost, tuple(labels)
            return
        lower = cost
        for i, (a, b) in enumerate(free, k):
            lower += min(a+b*x+diag[i]*(1+x*x) for x in allowed[i])
        if lower >= best:
            return
        a, b = free[0]
        for delta, s in sorted((a+b*x+diag[k]*(1+x*x), x) for x in allowed[k]
                               if flipped or x <= 0):
            labels[order[k]] = s
            child = [(u+cross[i][k], v+cross[i][k]*s)
                     for i, (u, v) in enumerate(free[1:], k+1)]
            search(k+1, cost+delta, child, flipped or s != 0)

    search(0, 0, [(0, 0)]*size, False)
    check(sol is not None and best == sum(w*(1+sol[i]*sol[j]) for (i, j), w in tab.items()),
          "price attainer")
    return best, sol, nodes


def eliminate(row, pivot, j):
    if not row[j]:
        return row
    a, b = pivot[j], row[j]
    g = gcd(a, b)
    a, b = a//g, b//g
    out = [a*x-b*y for x, y in zip(row, pivot)]
    g = gcd(*out)
    return [x//g for x in out] if g > 1 else out


class Master:
    """Integer simplex. Variables are the orbit masses, T = 720 times the
    competitor floor and nonnegative slacks. Each row has its own scale."""
    def __init__(self, model, d, f):
        self.n = model.n
        self.pivots = 0
        eq = model.equations(d, f)
        self.rows = [a+[0, b] for a, b in eq]
        self.basic = [-1]*len(eq)
        self.obj = [-sum(col) for col in zip(*self.rows)]
        self.optimize()
        check(self.obj[-1] == 0, "phase one")
        for i, j in enumerate(self.basic):
            if j < 0:
                k = next(k for k, v in enumerate(self.rows[i][:-1]) if v)
                self.pivot(i, k)
        # Start with one Boolean rule assigning a constant side.
        self.obj = [0]*model.n + [-1, 0]
        self.rules = []
        self.append(model, d, (2, (-1,)*16))
        self.optimize()

    def pivot(self, i, j):
        self.pivots += 1
        if self.pivots%100==0:print(self.pivots,i,j,sum(w<0 for w in self.obj),len(set(self.basic)),max(map(int.bit_length,self.obj)),float(Q(self.rows[i][-1],self.rows[i][j])) )
        check(self.pivots < 5000, "pivot limit")
        p = self.rows[i]
        if p[j] < 0:
            p = list(map(neg, p))
        self.basic[i] = j
        self.rows = [p if k == i else eliminate(r, p, j) for k, r in enumerate(self.rows)]
        self.obj = eliminate(self.obj, p, j)

    def optimize(self):
        while min(self.obj[:-1]) < 0:
            j = self.obj.index(min(self.obj[:-1]))
            _, _, i = min((Q(r[-1], r[j]), self.basic[i], i)
                          for i, r in enumerate(self.rows) if r[j] > 0)
            self.pivot(i, j)

    def append(self, model, d, rule):
        check(rule not in self.rules, "repeat column")
        a, b = mass(rule[0], d).as_integer_ratio()
        row = [-b*x for x in model.cut(rule)]+[a]+[0]*len(self.rules)+[b, 0]
        for r, j in zip(self.rows, self.basic):
            r.insert(-1, 0)
            row = eliminate(row, r, j)
        self.obj.insert(-1, 0)
        self.basic.append(len(row)-2)
        self.rows.append(row)
        self.rules.append(rule)

    def reoptimize(self):
        while any(r[-1] < 0 for r in self.rows):
            i = next(i for i, r in enumerate(self.rows) if r[-1] < 0)
            _, _, j = min((Q(self.obj[j], -x), x, j) for j, x in enumerate(self.rows[i][:-1])
                       if x < 0)
            self.pivot(i, j)
        check(min(self.obj[:-1]) >= 0, "dual simplex")

    def solution(self):
        sol = {j: Q(r[-1], r[j]) for j, r in zip(self.basic, self.rows)}
        check(min(sol.values()) >= 0 and min(self.obj[:-1]) >= 0, "restricted optimum")
        z = {j: v for j, v in sol.items() if j < self.n and v}
        return z, sol[self.n]


def generate(model, d, f, verbose=False):
    master = Master(model, d, f)
    nodes = 0
    while True:
        z, floor = master.solution()
        den = lcm(*(x.denominator for x in z.values()))
        weights = {i: int(w*den) for i, w in z.items()}
        choices = []
        for t in KINDS:
            v, s, count = price(model.aggregate(weights, t), t)
            nodes += count
            choices.append((Q(v, den)/mass(t, d), (t, s)))
        value, rule = min(choices)
        if verbose:
            print(len(master.rules), master.pivots, float(floor/720), float(value/720), rule)
        if value >= floor:
            check(value == floor, "pricing closure")
            break
        master.append(model, d, rule)
        master.reoptimize()
    active = [r for i, r in enumerate(master.rules) if master.obj[model.n+1+i]]
    return master, z, floor, active, nodes
