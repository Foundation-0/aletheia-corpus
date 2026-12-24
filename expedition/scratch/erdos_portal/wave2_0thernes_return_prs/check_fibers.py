"""Independent tuple-coordinate check of the progression and fiber bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


checks = 0


def check(value, expected):
    global checks
    if value != expected:
        raise ValueError((value, expected))
    checks += 1


def cube(n):
    return tuple(product(range(2), repeat=n))


def dot(p, q):
    return sum(x * y for x, y in zip(p, q)) % 2


def plus(p, q):
    return tuple((x + y) % 2 for x, y in zip(p, q))


def progression():
    witness = tuple((0 + k * 2) % 4 for k in range(4))
    check(witness, (0, 2, 0, 2))
    bad = []
    for size in range(5):
        for subset in combinations(range(4), size):
            starts = {d for x in subset for d in range(1, 4)
                      if all((x + j * d) % 4 in subset for j in range(4))}
            diffs = []
            for p in range(2):
                high = [x // 2 for x in subset if x % 2 == p]
                diffs.append({(a - b) % 2 for a in high for b in high})
            condition = 1 in diffs[0] & diffs[1]
            check(any((2 * d) % 4 for d in starts), condition)
            if starts and not condition:
                bad.append(subset)
    check(bad, [(0, 2), (1, 3), *combinations(range(4), 3)])
    print("Z4 subsets", 16, "nonzero-step failures", len(bad), "least witness", witness)


def maximal_cliques(vertices, adjacent, root=None):
    """Bron–Kerbosch on an explicit undirected graph, with optional fixed vertex."""
    neighbors = [set() for _ in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        if adjacent(vertices[i], vertices[j]):
            neighbors[i].add(j)
            neighbors[j].add(i)
    counts = Counter()
    largest = ()

    def visit(clique, possible, seen):
        nonlocal largest
        if not possible:
            if not seen:
                counts[len(clique)] += 1
                if len(clique) > len(largest):
                    largest = clique
            return
        pivot = max(possible | seen, key=lambda x: len(neighbors[x] & possible))
        for i in sorted(possible - neighbors[pivot]):
            visit(clique + (i,), possible & neighbors[i], seen & neighbors[i])
            possible.remove(i)
            seen.add(i)

    if root is None:
        visit((), set(range(len(vertices))), set())
    else:
        visit((root,), neighbors[root].copy(), set())
    return [vertices[i] for i in largest], counts


def anchored_four():
    space = cube(4)
    pairs = [(p, v) for p in space for v in space if dot(p, v)]
    check(len(pairs), 120)

    def adjacent(first, second):
        p, v = first
        q, u = second
        return dot(p, u) * dot(q, v) == 0

    # A basis consisting of p and a basis of ker(v) sends any vertex to pairs[0].
    clique, counts = maximal_cliques(pairs, adjacent, root=0)
    check(sum(counts.values()), 76856)
    check(max(counts), 11)
    check(len(clique), 11)
    for p, v in clique:
        check(dot(v, p), 1)
    for (p, v), (q, u) in combinations(clique, 2):
        check(max(dot(v, plus(p, q)), dot(u, plus(p, q))), 1)
    print("Rooted maximal cliques", sorted(counts.items()))
    print("Witness in lexicographic coordinates", [(space.index(p), space.index(v))
                                                     for p, v in clique])
    return len(clique)


def light_fiber():
    # A shortest odd dependence has no proper dependence. Use coordinate
    # vectors for all but the final member and its forced sum for that one.
    space = cube(5)
    caps = []
    for length in (3, 5):
        forbidden = {tuple(int(i == j) for i in range(5)) for j in range(length - 1)}
        forbidden.add(tuple(int(i < length - 1) for i in range(5)))
        clique, counts = maximal_cliques(space, lambda p, q: plus(p, q) not in forbidden)
        print("Circuit", length, "maximal independent sets", sorted(counts.items()))
        caps.append(len(clique))
    check(caps, [8, 10])
    return max(caps)


def five(anchor, light):
    space = cube(5)
    flats = [{x for x in space if dot(v, x) == c} for v in space[1:] for c in (0, 1)]
    check(len(set(map(frozenset, flats))), 62)
    for flat in flats:
        check(len(flat), 16)
    linear = [flat for flat in flats if space[0] in flat]
    check(len(linear), 31)
    degrees = [sum(p in flat for flat in linear) for p in space[1:]]
    check(set(degrees), {15})
    heavy = len(linear) * anchor // min(degrees)
    check(heavy, 22)
    exceptional = 32 + 16 * heavy + (31 - heavy) * light
    check(exceptional, 474)

    # Each ordinary heavy p has a distinct affine flat p + ker(v_p).
    # Other heavy points in that flat must form an anchored family.
    needed = 16 - 1 - anchor
    check(needed, 4)
    triples = Counter(t for h in flats for t in combinations(sorted(h), 3))
    check(len(triples), 4960)
    check(set(triples.values()), {7})
    check(10 * 7 < 4 * (32 - 5), True)
    # Translation moves one marked point to zero and permutes all the flats.
    histogram = Counter()
    for rest in combinations(space[1:], 4):
        marked = {space[0], *rest}
        histogram[sum(len(marked & h) >= needed for h in flats)] += 1
    check(histogram, {7: 5425, 11: 26040})
    check(4 * max(histogram) <= 10 * 7, True)
    ordinary = 26 * 16 + 6 * light
    check(ordinary, 476)
    print("Five marked points through zero", sorted(histogram.items()))
    print("Upper bounds", exceptional, ordinary, "density", Fraction(max(exceptional, ordinary), 1024))


def density():
    for n, expected in ((5, Fraction(33, 64)), (6, Fraction(55, 112))):
        fibers = 2 ** n
        length = max(range(3, n + 2, 2))
        normals = min((n + 1) ** 2, fibers)
        ordinary = Fraction((length - 1) * fibers, 2 * length)
        total = (fibers - normals) * ordinary + (normals + 1) * (fibers // 2)
        check(Fraction(total, 4 ** n), expected)
        print("General estimate", n, "density", expected, "cardinality", total)


if __name__ == "__main__":
    progression()
    five(anchored_four(), light_fiber())
    density()
    print("Checks", checks)
