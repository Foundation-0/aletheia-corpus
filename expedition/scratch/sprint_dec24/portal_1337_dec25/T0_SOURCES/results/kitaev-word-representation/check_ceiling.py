"""Exercise the three reductions of ceiling.md, then check the whole word."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_fractional import cost, cuts, join
from check_splice import check as splice
from check_tours import check as word, reaches, semi_transitive


def nonempty_subsets(s):
    for k in range(1, len(s)+1):
        for sub in combinations(sorted(s), k):
            yield set(sub)


def matching(a, b, adj):
    """Saturate a using b. Return the map from a or None."""
    mate = {}

    def augment(u, seen):
        for v in sorted(adj[u] & b):
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = u
                return True
        return False

    for u in sorted(a):
        if not augment(u, set()):
            return None
    return {u: v for v, u in mate.items()}


def trees(roots, mate, adj):
    # One dictionary of paths per root. Keys are tree vertices.
    forest = [{r: (r,)} for r in sorted(roots)]
    pool = set(mate)
    while True:
        step = next(((tree, v, u) for tree in forest for v in tree
                     for u in sorted(pool & adj[v])), None)
        if step is None:
            return forest
        tree, v, u = step
        pool.remove(u)
        tree[mate[u]] = tree[v] + (u, mate[u])


def paths(tree):
    for p, q in product(tree.values(), repeat=2):
        i = max(j for j in range(min(len(p), len(q))) if p[j] == q[j])
        assert i % 2 == 0
        yield p[i:][::-1] + q[i+1:]


def off_path(tree, p):
    # Peel leaves toward the path, independent of the initial root.
    labels = {q[-2]: {q[-3], q[-1]} for q in tree.values()
              if len(q) > 1 and q[-2] not in p}
    pairs = []
    while labels:
        deg = Counter(x for e in labels.values() for x in e)
        v = next(x for x in deg if deg[x] == 1 and x not in p)
        u = next(y for y in labels if v in labels[y])
        pairs.append((v, u))
        del labels[u]
    return pairs


def two(c, forest, counts):
    p, q = forest
    for a, b in ((p, q), (q, p)):
        for seq in paths(a):
            if len(seq) == 1 or 2*cost(c, seq) >= len(seq):
                continue
            root = (next(iter(b)),)
            cycle = next(z+root for z in cuts(seq) if 2*cost(c, z+root) <= len(z)+1)
            counts['one successful path'] += 1
            return [cycle] + off_path(a, seq) + off_path(b, root)
    # Search directly for the two expanded paths, without the potential test.
    a, b = next((a, b) for a, b in product(paths(p), paths(q))
                if 2*cost(c, a+b) <= len(a+b))
    counts['two paths'] += 1
    return [a+b] + off_path(p, a) + off_path(q, b)


def reverse(c, k, u, y, adj, counts):
    for root in sorted(u):
        m = matching(y-set(k), u-{root}, adj)
        assert m is not None
        tree, = trees({root}, m, adj)
        assert set(tree) == u
        # Check the claimed total of the four minima against actual path costs.
        values = []
        for z in cuts(k):
            values.append(min((cost(c, z+p)-cost(c, z)-len(p)//2, z, p)
                              for p in paths(tree)))
        assert sum(delta for delta, _, _ in values) <= 2
        delta, z, p = min(values)
        assert delta <= 0
        tours = [z+p] + off_path(tree, p)
        assert set().union(*tours) == u | y
        assert sum(map(len, tours)) == len(u)+len(y)
        counts['reversed trees'] += 1
        counts['nontrivial reverse path'] += len(p) > 1
    return tours


def reduce(c, x, s, k, adj, counts):
    neighbors = lambda u: set().union(*(adj[i] & x for i in u))
    four = set(k)
    if matching(s, x-four, adj) is not None:
        return 4, [k]
    for j in combinations(k, 3):
        if matching(s, x-set(j), adj) is not None:
            continue
        m = next(m for t in [2, 1, 0] for z in combinations(j, t)
                 if (m := matching(s, x-set(z), adj)) is not None)
        free = x - set(m.values())
        saved = free & set(j)
        saved.update(sorted(free-saved)[:2-len(saved)])
        a = set().union(*trees(free-saved, m, adj))
        u = s - set().union(*(adj[v] for v in a))
        y = x - a
        assert set(j) <= y and len(y) == len(u)+2
        forest = trees(saved, {i: m[i] for i in u}, adj)
        assert set().union(*forest) == y
        return 2, two(c, forest, counts)
    u = next(u for u in nonempty_subsets(s) if len(neighbors(u)-four) < len(u))
    y = neighbors(u)
    assert four <= y and len(y) == len(u)+3
    return 3, reverse(c, k, u, y, adj, counts)


def consolidate(c, tours):
    odd = [z for z in tours if len(z) % 2]
    even = [z for z in tours if not len(z) % 2]
    while len(odd) > 2:
        odd.append(join(c, odd.pop(), odd.pop(), odd.pop()))
    if len(odd) == 2:
        even.append(join(c, *odd))
        return even
    if not odd:
        return even
    z, = odd
    for e in even:
        z = next(a+b for a, b in product(cuts(z), cuts(e))
                 if cost(c, a+b) <= (len(a+b)+1)//2)
    return [z]


def test(n, edges, x, s, tours, counts):
    rel = reaches(n, edges)
    if not semi_transitive(edges, rel):
        return
    vs = set(range(n))
    adj = [{j for j in vs if (i, j) in edges or (j, i) in edges} for i in range(n)]
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in range(n)] for i in range(n)]
    neighbors = lambda u: set().union(*(adj[v] for v in u))
    steps = 0
    while True:
        assert neighbors(x) == s and not s & x
        assert vs == x | s | set().union(*tours)
        assert n == len(x)+len(s)+sum(map(len, tours))
        assert all(len(z) > 1 and 2*cost(c, z) <= len(z) for z in tours)
        m = matching(s, x, adj)
        assert m is not None
        d = len(x)-len(s)
        if d < 2:
            break
        u = next((u for u in nonempty_subsets(s) if len(neighbors(u) & x) == len(u)), None)
        if u:
            drop = 0
            extra = [(v, m[v]) for v in sorted(u)]
        else:
            pairs = sorted((a, b) for a, b in rel if a in x and b in x)
            k = next((p+q for p, q in combinations(pairs, 2)
                      if all(c[a][b] == c[b][a] == 1 for a, b in product(p, q))), None)
            if k is None:
                break
            steps += 1
            drop, extra = reduce(c, x, s, k, adj, counts)
        touched = set().union(*extra)
        assert d - (len(x-touched)-len(s-touched)) == drop
        counts[f'drop {drop}'] += 1
        x = x - touched
        s = s - touched
        tours.extend(extra)
    counts['repeat'] += steps > 1
    counts['odd order'] += n % 2
    counts['even order'] += n % 2 == 0
    if d >= 2:
        assert len(s)+1+(n-len(s)-len(x)+1)//2 <= (n+1)//2
        prev = counts['words']
        splice(n, edges, x, consolidate(c, tours), counts)
        assert counts['words'] == prev+1 and not counts['obstructions']
        return
    tours.extend(m.items())
    if d:
        root, = x - set(m.values())
        i = min(range(len(tours)), key=lambda i: (len(tours[i]) % 2 == 0, i))
        tour = tours.pop(i)
        tours.append(min((a+(root,) for a in cuts(tour)), key=lambda b: cost(c, b)))
    if n % 2:
        # A singleton may have made an odd tour exceed half by one.
        if d and 2*cost(c, tours[-1]) > len(tours[-1]):
            z = tours.pop()
            assert all(len(e) % 2 == 0 for e in tours)
            for e in tours:
                z = next(a+b for a, b in product(cuts(z), cuts(e))
                         if cost(c, a+b) <= (len(a+b)+1)//2)
        else:
            z, = consolidate(c, tours)
    else:
        tours = consolidate(c, tours)
        z = tours.pop()
        while tours:
            e = next(e for e in tours if neighbors(z).intersection(e))
            tours.remove(e)
            z = join(c, z, e)
            assert z
    assert word(n, edges, rel, z) <= (n+1)//2
    counts['tour words'] += 1


def run():
    rng = Random(1451034)
    counts = Counter()
    for size in range(2, 8):
        for d in range(2, 10):
            for j in range(120):
                t = (0, 0, 2, 3)[j % 4]
                n = 2*size+d+t
                p = rng.sample(range(n), n)
                s, x, rest = p[:size], p[size:n-t], p[n-t:]
                edges = set()
                def edge(a, b):
                    edges.add(tuple(sorted((a, b))))
                # A path using all labels, with additional vertices and incidences.
                for i, v in enumerate(s):
                    edge(v, x[i])
                    edge(v, x[i+1])
                for v in x[size+1:]:
                    edge(v, rng.choice(s))
                for u, v in product(s, x):
                    if rng.random() < .13:
                        edge(u, v)
                for u, v in combinations(s, 2):
                    if rng.random() < .09:
                        edge(u, v)
                tours = []
                if t:
                    tours.append(tuple(sorted(rest)))
                    for u, v in combinations(rest, 2):
                        edge(u, v)
                    edge(rest[0], s[0])
                test(n, edges, set(x), set(s), tours, counts)
    for label in ('drop 2', 'drop 3', 'drop 4', 'nontrivial reverse path', 'repeat',
                  'one successful path', 'two paths', 'tour words', 'words'):
        assert counts[label] > 0, (label, counts)
    assert counts['one successful path'] + counts['two paths'] == counts['drop 2']
    assert counts['words'] + counts['tour words'] == counts['even order'] + counts['odd order']
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()
