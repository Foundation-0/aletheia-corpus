"""Finite consistency checks for BINARY.md with Python 3.10+.

Check the overlap counts, short paths, and alternative parents.
These tests do not prove the asymptotic probability estimates.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def depth(v):
    return v.bit_length() - 1


def descendants(v, levels):
    return range(v << levels, (v + 1) << levels)


def overlaps(h, mask):
    # Heap numbering starts at 1. Mark exactly the full intervals of leaves.
    m = 1 << h
    r = mask.bit_count()
    marked = {v for v in range(1, 2*m)
              if all(mask >> (i-m) & 1 for i in descendants(v, h-depth(v)))}
    pieces = {v for v in marked if v//2 not in marked}
    forks = {v for v in range(1, m) if (2*v in marked) != (2*v+1 in marked)}
    charged = {v for v in range(2, m) if 2*v in marked or 2*v+1 in marked}
    delta = int(1 in marked)
    eta = int(2 in marked or 3 in marked)
    assert len(charged) == r-delta-eta
    assert len(pieces) == len(forks)+delta
    assert sum(1 << (h-depth(v)) for v in pieces) == r
    assert sum((1 << (h-depth(v)))-1 for v in pieces) == len(marked)-r

    groups = defaultdict(list)
    for v in forks:
        w = v
        while any(w >> j in forks for j in (1, 2, 3)):
            w = next(w >> j for j in (1, 2, 3) if w >> j in forks)
        groups[w].append(v)
    paths = []
    for top, component in sorted(groups.items()):
        for d, count in Counter(depth(v)-depth(top) for v in component).items():
            assert count <= 7**(d//3) * 2**(d % 3)
        child = 2*top + int(2*top not in marked)
        assert child in pieces
        if depth(top) < 4:
            assert 16*r >= m
            continue
        path = tuple(child >> j for j in reversed(range(6)))
        assert all(v not in charged and v not in marked for v in path[1:4])
        assert path[4] in forks and path[4] in charged
        paths.append(set(path))
    counts = Counter(v for path in paths for v in path)
    assert max(counts.values(), default=0) <= 63
    used = set()
    b = 0
    for path in paths:
        if used.isdisjoint(path):
            used.update(path)
            b += 1
    assert all(used & path for path in paths)
    assert len(groups) <= 378*b + 15
    if 0 < 16*r < m:
        assert 1 <= len(groups) <= 378*b
    return b


def diamonds(h):
    # Give each sibling pair a second common neighbour with a negative label.
    g = defaultdict(set)
    for v in range(1, 1 << h):
        for a, b in product((v, -v), (2*v, 2*v+1)):
            g[a].add(b)
            g[b].add(a)
    return g


def check_pieces(h):
    g = diamonds(h)
    m = 1 << h
    assert max(len(g[a] & g[b]) for a, b in combinations(g, 2)) == 2
    for d in range(1, h+1):
        for x, y in combinations(descendants(1, d), 2):
            for a, b in product(({x, -x} & g.keys()), ({y, -y} & g.keys())):
                assert a != b
                if g[a] & g[b]:
                    assert a == x and b == y and x//2 == y//2

    # Enumerate every injective ordered full subtree with original leaves,
    # allowing either parent whenever two images admit both.
    maps = [(v, frozenset([v]), (v,)) for v in range(m, 2*m)]
    for k in range(1, h+1):
        next_maps = []
        for (a, s, p), (b, t, q) in product(maps, repeat=2):
            if s & t:
                continue
            for w in (g[a] & g[b]) - s - t:
                assert set(p+q) == set(descendants(abs(w), k))
                next_maps.append((w, s | t | {w}, p+q))
        maps = next_maps
        counts = Counter(abs(v) for v, _, _ in maps)
        assert len(counts) == m >> k
        assert set(counts.values()) == {2 * 2**((1 << k)-1)}
    return len(maps)


def check_paths(g):
    balls = {v: {v} | ns | set().union(*(g[w] for w in ns)) for v, ns in g.items()}
    counts = Counter()

    def visit(path):
        if len(path) == 6:
            s, _, a, b, _, t = path
            assert a in balls[s] and b in balls[t]
            counts[s, a, b, t] += 1
            return
        for v in g[path[-1]]:
            if v not in path:
                visit(path + (v,))

    for v in g:
        visit((v,))
    assert max(counts.values()) <= 4
    return sum(counts.values()), max(counts.values())


def main():
    for mask in range(1 << 16):
        overlaps(4, mask)
    print("height 4 overlap patterns", 1 << 16)
    rng = Random(1085)
    for h in (5, 6, 7, 8):
        m = 1 << h
        masks = [rng.getrandbits(m) for _ in range(128)]
        masks.extend(1 << i for i in range(m))
        masks.extend(sum(1 << j for j in range(0, m, step)) for step in range(2, m))
        print("height", h, "patterns", len(masks),
              "max disjoint paths", max(overlaps(h, mask) for mask in masks))
    print("full ordered maps at height 3", check_pieces(3))
    grid = set(product(range(6), repeat=2))
    graph = {(x, y): {(x+1, y), (x-1, y), (x, y+1), (x, y-1)} & grid for x, y in grid}
    for name, g in (("grid", graph), ("diamonds", diamonds(4))):
        n, k = check_paths(g)
        print(name, "oriented simple paths of length five", n, "max per middle edge and endpoints", k)


if __name__ == "__main__":
    main()
