"""Finite consistency checks for TREES.md using Python 3.10+.

These check the overlap accounting and an exact geometric example.
They do not establish the asymptotic estimates.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, isqrt
from random import Random
from typing import NamedTuple


class State(NamedTuple):
    selected: int
    one: int
    two: int
    three: int
    root_marked: int
    root_touched: int
    mixed: int
    pieces: int


def extend(children, leaves):
    """Combine three independently chosen ordered subtrees."""
    r = sum(c.selected for c in children)
    marked = sum(c.root_marked for c in children)
    mixed = 0 < r < leaves
    full = r == leaves
    return State(r, sum(c.one for c in children) + (marked == 1),
                 sum(c.two for c in children) + (marked == 2),
                 sum(c.three for c in children) + (marked == 3),
                 int(marked >= 2), int(marked > 0),
                 sum(c.mixed for c in children) + mixed,
                 1 if full else sum(c.pieces for c in children))


def check_counts():
    counts = Counter({State(0, 0, 0, 0, 0, 0, 0, 0): 1,
                      State(1, 0, 0, 0, 1, 0, 0, 1): 1})
    for h in range(1, 4):
        m = 3**h
        out = Counter()
        for a, b, c in combinations_with_replacement(counts, 3):
            ways = (1, 3, 6)[len({a, b, c}) - 1]
            out[extend((a, b, c), m)] += ways * counts[a] * counts[b] * counts[c]
        counts = out
        histogram = Counter()
        for state, ways in out.items():
            r, n1, n2, n3, delta, eta, mixed, pieces = state
            histogram[r] += ways
            t = n1 + n2
            internal = t + n3 - eta
            assert r == t + 2*n3 + delta
            assert 2*internal - r == t - 2*eta - delta
            assert 0 <= internal <= r
            assert mixed <= h*t and pieces <= 1 + 3*h*t
            if not r:
                continue
            if t >= 4:
                assert 8*eta + 4*delta - 4*t <= -t
            elif not eta:
                assert t > 0 and not delta
            else:
                assert 3*r*3**t >= m*2**t and 12*r > m
        assert [histogram[r] for r in range(m + 1)] == [comb(m, r) for r in range(m + 1)]
        print(f'height {h}, {len(counts)} states, {sum(histogram.values())} subsets')


def check_embeddings():
    # Coordinates in units of 1/sqrt(D). The graph on integer pairs
    # allows two common neighbours and many four-cycles.
    D = 5*13*17*29*37
    moves = set()
    for x in range(-isqrt(D), isqrt(D)+1):
        y = isqrt(D - x*x)
        if x*x + y*y == D:
            moves.update(((x, y), (x, -y)))
    q = len(moves)
    assert q == 128

    def neighbours(p):
        a, b = p
        return {(a+x, b+y) for x, y in moves}

    def embed(choices):
        points = [(0, 0)]
        # counts[z] is the number of previous points adjacent to z.
        counts = Counter(neighbours(points[0]))
        for i, choice in enumerate(choices, 1):
            parent = points[(i-1)//3]
            allowed = []
            for v in sorted(neighbours(parent)):
                if v in points or counts[v] != 1:
                    continue
                if any(w != parent and counts[w] >= 2 for w in neighbours(v)):
                    continue
                allowed.append(v)
            assert len(allowed) >= q//2
            child = allowed[choice]
            points.append(child)
            counts.update(neighbours(child))
        assert len(set(points)) == len(points)
        assert all(w in points for w, k in counts.items() if k >= 3)
        for i, p in enumerate(points):
            assert {j for j, v in enumerate(points[:i]) if v in neighbours(p)} == (
                {(i-1)//3} if i else set())
        return points

    rng = Random(1085)
    overlaps = Counter()
    h = 3
    leaves = 3**h
    first_leaf = (leaves-1)//2
    for _ in range(2):
        initial = [rng.randrange(q//2) for _ in range(first_leaf+leaves-1)]
        first = embed(initial)
        # Preserve part of the choice sequence to force large overlaps.
        for k in (0, 3, 10, 14, 15, 20, 31, len(initial)):
            second = embed(initial[:k] + [rng.randrange(q//2) for _ in initial[k:]])
            complete = {i for i in range(first_leaf, len(second))
                        if second[i] in first[first_leaf:]}
            overlaps[len(complete)] += 1
            for i in reversed(range(first_leaf)):
                if all(j in complete for j in range(3*i+1, 3*i+4)):
                    assert second[i] in first
                    complete.add(i)
            roots = [i for i in complete if i == 0 or (i-1)//3 not in complete]
            assert sum(3**(h - depth(i)) for i in roots) == len(
                set(first[first_leaf:]) & set(second[first_leaf:]))
    assert 0 in overlaps and leaves in overlaps and len(overlaps) > 3
    print(f'degree {q}, overlap sizes and counts {sorted(overlaps.items())}')


def depth(i):
    if i == 0:
        return 0
    return 1 + depth((i-1)//3)


if __name__ == '__main__':
    check_counts()
    check_embeddings()
