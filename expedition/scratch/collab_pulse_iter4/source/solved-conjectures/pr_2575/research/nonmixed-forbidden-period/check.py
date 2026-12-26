"""Finite checks for PERIOD.md. The general arguments are in the note.

Every quantity is an exact integer or fraction. Run from the repository root:

    python3 research/nonmixed-forbidden-period/check.py
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd


def require(test, *detail):
    if not test:
        raise ArithmeticError(repr(detail))


def digest(values):
    return sha256(json.dumps(values, sort_keys=True, default=str).encode()).hexdigest()


def words(n, forbidden):
    """All 0/1 words of length n, as bit masks, avoiding the given differences."""
    states = [0]
    for i in range(n):
        mask = sum(1 << (i - d) for d in forbidden if d <= i)
        states += [x | (1 << i) for x in states if x & mask == 0]
    return states


def graph_bound(forbidden, bound, tight=False):
    """Upper bound, and optionally attainment, for the density of a set avoiding
    `forbidden`, on the de Bruijn graph of admissible windows.

    A feasible potential rules out every cycle of positive cost, so the density
    is at most `bound`. A cycle of tight edges gives a periodic set attaining it.
    """
    n = max(forbidden)
    nodes = words(n, forbidden)
    mask = (1 << n) - 1
    stop = sum(1 << (d - 1) for d in forbidden)
    edges = [(x, (2 * x + b) & mask, b * bound.denominator - bound.numerator)
             for x in nodes for b in range(1 if x & stop else 2)]
    h = dict.fromkeys(nodes, 0)
    for _ in nodes:
        old = h.copy()
        for x, y, cost in edges:
            h[y] = max(h[y], h[x] + cost)
        if h == old:
            break
    require(all(h[y] >= h[x] + c for x, y, c in edges), 'positive cycle', forbidden, bound)
    if tight:
        live = set(nodes)
        while live:
            new = {x for x, y, c in edges if y in live and h[y] == h[x] + c}
            if new == live:
                break
            live = new
        require(live, 'unattained', forbidden, bound)
    return len(nodes)


def nonmixed_family():
    """The block dichotomy and the strict bound for small nonmixed parameters."""
    anchored, payload = 0, []
    for a in range(2, 8):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            for k, m in product(range(1, 5), repeat=2):
                z, r = divmod(a - b, k + m + 1)
                L = a * k + b * m
                if not r or L + a > 16:
                    continue
                p, h, q, c = L + b, b + k * z, L + a, a - m * (z + 1)
                if r > m:
                    p, h, q, c = q, c, p, h
                D = {i * a + j * b for i in range(k + 1) for j in range(m + 1) if i + j}
                require(c * p < h * q, 'strict second count', a, b, k, m)
                for x in words(max(p, q), D):
                    if x & 1:
                        anchored += 1
                        require((x % (1 << p)).bit_count() <= h or
                                (x % (1 << q)).bit_count() <= c, 'dichotomy', a, b, k, m, x)
                for t in range(1, 4):
                    bound = max(Q(t * h, t * p + 1), Q(t * h + c, t * p + q))
                    require(bound < Q(h, p), 'strict loss', a, b, k, m, t)
                    if t * p <= 13:
                        payload.append((a, b, k, m, t, str(bound), graph_bound(D | {t * p}, bound)))
    return dict(anchored_words=anchored, graph_bounds=len(payload), sha256=digest(payload))


def one_three_four():
    base = {1, 3, 4}
    # The exact value 2t/(7t+1) for every nonempty H in {7t-2,7t,7t+2}.
    exact = []
    for t in (1, 2):
        target = Q(2 * t, 7 * t + 1)
        for size in (1, 2, 3):
            for H in combinations((7 * t - 2, 7 * t, 7 * t + 2), size):
                graph_bound(base | set(H), target, tight=True)
                exact.append([t, list(H)])
    # The explicit packing modulo 7t+1 avoids all six differences at once.
    for t in range(1, 129):
        n = 7 * t + 1
        chosen = {7 * j + r for j in range(t) for r in (0, 2)}
        require(len(chosen) == 2 * t and all((x + d) % n not in chosen for x in chosen
                for d in (1, 3, 4, 7 * t - 2, 7 * t, 7 * t + 2)), 'packing', t)
        # Pair-count comparisons, cleared: the smallest margin is t-1.
        for j in range(t):
            require((2 * j + 2) * (7 * t + 1) <= 2 * t * (7 * j + 8), 'paired run', t, j)
        for j in range(t + 1):
            require((2 * j + 1) * (7 * t + 1) <= 2 * t * (7 * j + 5), 'unpaired run', t, j)
        require(2 * t * (7 * t + 5) - (2 * t + 1) * (7 * t + 1) == t - 1, 'margin', t)
    # d = 2 gives 1/5, and every d avoiding 0 and +-2 modulo 7 keeps 2/7.
    graph_bound(base | {2}, Q(1, 5), tight=True)
    kept = []
    for d in range(5, 30):
        if d % 7 in (1, 3, 4, 6):
            require(all((x + d) % 7 not in (0, 2) for x in (0, 2)), 'period seven', d)
            if d <= 16:
                graph_bound(base | {d}, Q(2, 7), tight=True)
            kept.append(d)
    # Adding 8 leaves the original density 2/7.
    require(8 in kept, 'eight')
    return dict(exact=exact, packing_to=128, kept_two_sevenths=kept)


def main():
    record = dict(family=nonmixed_family(), single=one_three_four())
    raw = json.dumps(record, sort_keys=True, default=str).encode()
    f = record['family']
    print('period: dichotomy on', f['anchored_words'], 'anchored words;', f['graph_bounds'],
          'independent graph bounds for D with tp added')
    print('period: mu({1,3,4} with H) = 2t/(7t+1) attained for every nonempty H, t=1,2;'
          ' packing checked through t=128')
    print('PASS', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
