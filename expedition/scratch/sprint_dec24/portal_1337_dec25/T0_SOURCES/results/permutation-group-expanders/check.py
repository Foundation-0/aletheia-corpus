"""Small exact checks of the construction, with no external dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("failed cross-check")


class Union:
    def __init__(self, items):
        self.parent = {x: x for x in items}

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        self.parent[self.find(x)] = self.find(y)

    def groups(self):
        parts = defaultdict(list)
        for x in self.parent:
            parts[self.find(x)].append(x)
        return list(parts.values())


def edge(i, j):
    return (i, j) if i < j else (j, i)


def directions(adj):
    edges = [(v, w) for v, nbrs in enumerate(adj) for w in nbrs if w > v]
    u = Union(edges)
    seen = set()
    for v, nbrs in enumerate(adj):
        for x, y in combinations(sorted(nbrs), 2):
            if y in adj[x]:
                u.join(edge(x, v), edge(y, v))
            if (x, y) in seen:
                continue
            seen.add((x, y))
            if y in adj[x]:
                # Chorded squares have all edges linked by triangles already.
                continue
            for a, b in combinations(adj[x] & adj[y], 2):
                u.join(edge(x, a), edge(b, y))
                u.join(edge(x, b), edge(a, y))
    return u.groups()


def johnson_labels(adj):
    # Assign a set of letter indices to each vertex, using incidence alone.
    n = len(adj)
    if all(len(a) == n - 1 for a in adj):
        return [frozenset([i]) for i in range(n)]
    stars = set()
    for x, nbrs in enumerate(adj):
        for y in nbrs:
            if x >= y:
                continue
            common = adj[x] & adj[y]
            z = min(common)
            p = (common & adj[z]) | {z}
            q = common - p
            require(min(len(p), len(q)) > 0 and len(p) != len(q))
            stars.add(frozenset({x, y} | max((p, q), key=len)))
    stars = sorted(stars, key=lambda a: tuple(sorted(a)))
    next_graph = [{j for j, t in enumerate(stars) if i != j and s & t}
                  for i, s in enumerate(stars)]
    lower = johnson_labels(next_graph)
    return [frozenset().union(*(lower[j] for j, s in enumerate(stars) if x in s))
            for x in range(n)]


def decode(adj):
    classes = directions(adj)
    supports = set()
    for d, layer in enumerate(classes):
        u = Union(range(len(adj)))
        for e, other in enumerate(classes):
            if e != d:
                for x, y in other:
                    u.join(x, y)
        parts = u.groups()
        index = {x: i for i, part in enumerate(parts) for x in part}
        factor = [set() for _ in parts]
        for x, y in layer:
            i, j = index[x], index[y]
            require(i != j)
            factor[i].add(j)
            factor[j].add(i)
        labels = johnson_labels(factor)
        for letter in set().union(*labels):
            supports.add(frozenset(x for x in index if letter in labels[index[x]]))
    return supports


def check_geometry():
    rng = Random(1639)
    cases = [(6, 1, 3), (17, 1, 2), (7, 2, 2), (14, 2, 1),
             (10, 3, 1), (11, 4, 1), (12, 5, 1), (65, 1, 1)]
    edges = 0
    for r, k, t in cases:
        letters = list(range(r))
        vertices = list(product([set(z) for z in combinations(letters, k)], repeat=t))
        rng.shuffle(vertices)
        adj = [set() for _ in vertices]
        for i, j in combinations(range(len(vertices)), 2):
            if sum(len(x - y) for x, y in zip(vertices[i], vertices[j])) == 1:
                adj[i].add(j)
                adj[j].add(i)
                edges += 1
        expected = {frozenset(j for j, v in enumerate(vertices) if a in v[d])
                    for d in range(t) for a in letters}
        require(decode(adj) == expected)
    tests = 0
    for t, k, step in product(range(1, 17), range(1, 41), (1, 5, 82)):
        r = 63 * t * k + step
        u = k * (r-k)
        require(u * u > t * u)
        for j in range(2, k+1):
            require(comb(k, j) * comb(r-k, j) > t * u)
            tests += 1
    print(f"Johnson recovery: {len(cases)} products, {edges} edges, {tests} valencies")


def mul(x, y):
    return tuple(x[j] for j in y)


def even(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i+1:]) % 2 == 0


def chain(group):
    out = [group]
    for i in range(len(group[0])):
        sub = [g for g in out[-1] if g[i] == i]
        if len(sub) < len(out[-1]):
            out.append(sub)
    return out


def enlarge(b, groups):
    x = groups[-1][0]

    def mean(y, u):
        total = Fraction(0)
        for i in b:
            orbit = {v[i] for v in u}
            total += Fraction(sum(y[j] in b for j in orbit), len(orbit))
        return total

    val = mean(x, groups[0])
    for v, w in zip(groups, groups[1:]):
        unused = set(v)
        candidates = []
        while unused:
            a = min(unused)
            unused.difference_update(mul(a, h) for h in w)
            y = mul(x, a)
            candidates.append((mean(y, w), y))
        require(len(candidates) * len(w) == len(v))
        require(sum(t for t, _ in candidates) == len(candidates) * val)
        val, x = min(candidates)
    return x


def check_short_words():
    cases = 0
    moves = 0
    elements = 0
    for n in range(3, 7):
        sym = list(permutations(range(n)))
        for group in (sym, [g for g in sym if even(g)],
                      [g for g in sym if {g[0], g[1]} == {0, 1}]):
            groups = chain(group)
            expressible = set(groups[-1])
            for i in reversed(range(len(groups) - 1)):
                v, w = groups[i:i+2]
                a = next(j for j in range(n) if any(g[j] != j for g in v))
                b = {a}
                trans = {a: groups[-1][0]}
                size = len(v) // len(w)
                while len(b) < size:
                    x = enlarge(b, groups[i:])
                    moved = {x[j]: mul(x, trans[j]) for j in b}
                    require(len(set(moved) & b) * size <= len(b) ** 2)
                    trans.update(moved)
                    b.update(moved)
                    moves += 1
                expressible = {mul(t, g) for t in trans.values() for g in expressible}
                require(expressible == set(v))
            cases += 1
            elements += len(expressible)
    print(f"Coset growth: {cases} chains, {moves} steps, {elements} final elements")


def check_maps():
    # The second map is an automorphic copy of the first. One binary
    # coordinate is the sum of two others, not a duplicate.
    alt = [x for x in permutations(range(5)) if even(x)]
    a = (1, 0, 2, 3, 4)
    one = tuple(range(5))
    rows = [(x, mul(mul(a, x), a), y, i, j, i ^ j)
            for x, y, i, j in product(alt, alt, range(2), range(2))]
    units = (one, one, one, 0, 0, 0)
    for order in (range(6), reversed(range(6)), (3, 5, 1, 4, 0, 2)):
        kept = []
        b = rows
        for i in order:
            c = {g[i] for g in b}
            if len(c) == 1:
                continue
            require(len(c) == (60 if i < 3 else 2))
            kept.append(i)
            b = [g for g in b if g[i] == units[i]]
        require(len(kept) == 4 and len(b) == 1)
        require(len({tuple(g[i] for i in kept) for g in rows}) == len(rows))
        for i in kept:
            lifts = {g[i] for g in rows if all(g[j] == units[j] for j in kept if j != i)}
            require(len(lifts) == (60 if i < 3 else 2))
    print(f"Kernel selection: {len(rows)} elements in each of 3 coordinate orders")


def check_pair_set():
    # Certify an initial half-bias list and the final symmetric set by
    # raising the centered Gram operator to a power, using integer counts.
    p = 509
    rng = Random(23)
    words = [rng.randrange(p) for _ in range(98)] + [0, 7, 7]
    require(p > 4 * len(words) + 2)

    def squared_bias_at_most(values, num, den, length):
        # The convolution power of AA* minus uniform has every nontrivial
        # Fourier coefficient bounded by its l1 norm.
        kernel = Counter((i-j) % p for i in values for j in values)
        vec = [1] + [0] * (p-1)
        for _ in range(length):
            out = [0] * p
            for x, val in enumerate(vec):
                for y, mult in kernel.items():
                    out[(x+y) % p] += val * mult
            vec = out
        total = len(values)**(2 * length)
        require(sum(vec) == total)
        require(sum(abs(v*p - total) for v in vec)*den**length
                <= num**length * p * total)

    squared_bias_at_most(words, 1, 4, 5)
    t = set()
    for s in words:
        if s:
            x = next(i for i in range(1, p) if i not in t and (i+s) % p not in t | {0})
            t.update([x, (x+s) % p])
    require(len(t) == 2 * sum(x != 0 for x in words))
    result = t | {(-i) % p for i in t}
    require(0 not in result)
    squared_bias_at_most(result, 81, 100, 3)
    print(f"Pair removal: {len(words)} list entries, {len(t)} paired, {len(result)} symmetric")


def main():
    check_geometry()
    check_short_words()
    check_maps()
    check_pair_set()


if __name__ == "__main__":
    main()
