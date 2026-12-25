"""Test the tree and two-tour alternatives in forest.md, using Python with assertions."""
from collections import Counter
from itertools import pairwise, permutations, product
from random import Random

from check_fractional import cost, cuts
from check_tours import reaches, semi_transitive


def alternatives(c, p, q, tree, counts):
    n = len(c)
    assert all(c[u][v] <= c[u][w]+c[w][v] for u, v, w in product(range(n), repeat=3))
    assert all(c[u][u] == 0 for u in range(n))
    assert all(c[u][v] >= 0 and c[u][v]+c[v][u] in (1, 2)
               for u, v in permutations(range(n), 2))
    for t in (p, q):
        assert cost(c, t) <= len(t)//2
    a = tree[::2]
    labels = [0]
    for x, s, y in zip(a, tree[1::2], a[1:]):
        labels.append(labels[-1]+c[x][s]+c[s][y]-1)
    if any(c[x][y] != 1+labels[j]-labels[i]
           for (i, x), (j, y) in permutations(enumerate(a), 2)):
        return
    assert all(c[u][v]+c[v][u] == 1 for u, v in pairwise(tree))
    counts['tests'] += 1
    if len(set(labels)) > 1:
        counts['shifted'] += 1

    # Search the actual orders, independently of the normalized-cost proof.
    def join():
        for u, v in product(cuts(p), cuts(q)):
            for i, j in product(range(len(a)), repeat=2):
                path = tree[2*min(i, j):2*max(i, j)+1]
                if i > j:
                    path = path[::-1]
                for t in (u+path+v, v+path+u):
                    if cost(c, t) <= len(t)//2:
                        assert len(set(t)) == len(t)
                        return True
        # A single insertion into one tour followed by a join can
        # cut the inserted path, so also test this order of operations.
        for p0, q0 in ((p, q), (q, p)):
            for u in cuts(p0):
                for i, j in product(range(len(a)), repeat=2):
                    path = tree[2*min(i, j):2*max(i, j)+1]
                    if i > j:
                        path = path[::-1]
                    if cost(c, u+path) > len(u+path)//2:
                        continue
                    for v, b in product(cuts(q0), cuts(u+path)):
                        if cost(c, v+b) <= len(v+b)//2:
                            return True
        return False

    if join():
        counts['joined'] += 1
        return
    counts['obstruction'] += 1
    isolated_triangle = False
    for t in (p, q):
        attached = {v for v in t if any(c[x][v]+c[v][x] == 1 for x in a)}
        assert len(attached) <= 1
        counts['one_attachment'] += bool(attached)
        isolated_triangle |= len(t) == 3 and not attached
    assert isolated_triangle


def random_orders(counts):
    rng = Random(5171451)
    for l, m in product((3, 5), repeat=2):
        for _ in range(450):
            perm = rng.sample(range(l+m+3), l+m+3)
            p, q, tree = tuple(perm[:l]), tuple(perm[l:l+m]), tuple(perm[-3:])
            n = len(perm)
            edges = {tuple(sorted(e)) for t in (p+p[:1], q+q[:1], tree) for e in pairwise(t)}
            edges.update(tuple(sorted((v, w))) for v, w in product(tree[::2], p+q)
                         if rng.random() < .23)
            reach = reaches(n, edges)
            if not semi_transitive(edges, reach):
                continue
            c = [[0 if i == j or (i, j) in reach else
                  2 if (j, i) in reach and (j, i) not in edges else 1
                  for j in range(n)] for i in range(n)]
            p, q = (min((t, t[::-1]), key=lambda r: cost(c, r)) for t in (p, q))
            alternatives(c, p, q, tree, counts)


def layered(counts):
    # Two disjoint odd cycles, with extra zero comparisons from all
    # lower and middle vertices of either cycle to all opposite tops.
    for l, m in product((3, 5, 7), repeat=2):
        p, q = tuple(range(l)), tuple(range(l, l+m))
        tree = tuple(range(l+m, l+m+3))
        n = l+m+3
        for touch_p, touch_q in product((False, True), repeat=2):
            order = {(v, w) for v in tree[::2] for w in p+q+(tree[1],)}
            edges = {tuple(sorted((v, tree[1]))) for v in tree[::2]}
            for t, other, touch in ((p, q, touch_p), (q, p, touch_q)):
                mid, high = t[1], t[2::2]
                # Steps starting at indices 0 and 1 have cost zero, then
                # alternate positive and zero, finishing with a positive.
                low = t[:1]+t[3::2]
                order.update(product(low, high+other[2::2]))
                order.add((t[0], mid))
                order.add((mid, t[2]))
                if touch:
                    order.update((mid, v) for v in other[2::2])
                edges.update(tuple(sorted(e)) for e in pairwise(t+t[:1]))
                if touch:
                    edges.update(tuple(sorted((v, t[0]))) for v in tree[::2])
            c = [[0 if v == w or (v, w) in order else
                  2 if (w, v) in order and tuple(sorted((v, w))) not in edges else 1
                  for w in range(n)] for v in range(n)]
            alternatives(c, p, q, tree, counts)
            alternatives([row[:-2] for row in c[:-2]], p, q, tree[:1], counts)


if __name__ == '__main__':
    stats = Counter()
    random_orders(stats)
    print('Forward graphs', stats)
    stats.clear()
    layered(stats)
    print('Layered matrices', stats)
