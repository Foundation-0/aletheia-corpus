"""Independent finite checks of relation, rank, smoothness and coding claims."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, gcd, perm


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def subsets(base):
    parts = [frozenset()]
    for item in base:
        parts.extend([s.union((item,)) for s in parts])
    return parts


def flip(r):
    return frozenset((y, x) for x, y in r)


def compose(r, s):
    return frozenset((x, z) for x, y in r for v, z in s if y == v)


def pull(f, r):
    return frozenset(x for x, label in f.items() if label in r)


def paths(points, f):
    # Compare exactly the pairs of atoms contributing to each output entry.
    for a, c in product(points, repeat=2):
        i, j = f[a, c]
        if {(f[a, b], f[b, c]) for b in points} != {((i, k), (k, j)) for k in points}:
            return False
    return True


def literal(n):
    points = range(n)
    atoms = tuple(product(points, repeat=2))
    universe = frozenset(atoms)
    relations = subsets(atoms)
    pairs = [(x, y, universe - (x | y), compose(x, y))
             for x, y in product(relations, repeat=2)]
    wins = 0
    for labels in product(atoms, repeat=len(atoms)):
        f = dict(zip(atoms, labels))
        j = {r: pull(f, r) for r in relations}
        require(all(j[t] == universe - (j[x] | j[y]) for x, y, t, _ in pairs), "NOR")
        ok = all(j[t] == compose(j[x], j[y]) for x, y, _, t in pairs)
        require(ok == paths(points, f), "atom paths")
        wins += ok
    require(wins == factorial(n), "endomorphism count")
    if n == 2:
        # An onto map from a larger target can inflate the unit.
        f = {(a, b): (a // 2, b // 2) for a, b in product(range(4), repeat=2)}
        j = {r: pull(f, r) for r in relations}
        require(all(j[t] == f.keys() - (j[x] | j[y]) and
                    j[u] == compose(j[x], j[y]) for x, y, t, u in pairs), "inflation")
        require(len(j[frozenset((a, a) for a in points)]) == 8, "inflated unit")
    print("literal", n, "Boolean maps", len(atoms) ** len(atoms), "survivors", wins)


def fixed_graphs(p):
    # Period sieve on the original points. A subset fixed by p^k consists
    # of whole orbits of p^k, so there is no need to permute subset lists.
    n = len(p)
    periods = []
    for start in range(n):
        x, length = p[start], 1
        while x != start:
            x, length = p[x], length + 1
        periods.append(length)
    exact = {}
    ways = 1
    for k in range(1, n + 1):
        orbits = sum(periods.count(t) // t * gcd(t, k) for t in set(periods))
        exact[k] = 2 ** orbits - sum(m for t, m in exact.items() if k % t == 0)
        require(exact[k] % k == 0, "period divisibility")
        for used in range(periods.count(k) // k):
            ways *= max(0, exact[k] - used * k)
    return ways


def graph_tests(n):
    points = range(n)
    cols = subsets(points)
    atoms = tuple(product(points, repeat=2))
    unit = frozenset((a, a) for a in points)
    universe = frozenset(atoms)
    if n <= 3:
        matrices = subsets(atoms)
        total = [e for e in matrices if compose(universe, e) == universe]
        for columns in permutations(cols, n):
            m = frozenset((a, b) for b in points for a in columns[b])
            missing = universe - m
            mt = flip(m)
            unequal = compose(mt, missing) | compose(universe - mt, m)
            require(universe - unequal == unit, "term for equality")
            units = [e for e in total if compose(m, e) == m and compose(missing, e) == missing]
            require(units == [unit], "image of equality")
            transposes = [v for v in matrices if unit.isdisjoint(compose(m, universe - v))
                          and unit.isdisjoint(compose(missing, v))]
            require(transposes == [mt], "image of transpose")
    pairs = wins = 0
    for p in product(points, repeat=n):
        # Paths force f(a,b).second = f(b,c).first for every triple.
        # Thus every surviving labelling has this form before testing surjectivity.
        f = {(a, b): (p[a], p[b]) for a, b in atoms}
        ok = paths(points, f)
        require(ok == (len(set(p)) == n), "surjectivity")
        if not ok:
            continue
        wins += 1
        require(pull(f, unit) == unit, "unit")
        for atom in atoms:
            r = frozenset((atom,))
            require(pull(f, flip(r)) == flip(pull(f, r)), "transpose on atoms")
        fixed = fixed_graphs(p)
        if n <= 4:
            moved = {s: frozenset(p[i] for i in s) for s in cols}
            direct = sum(all(c[p[i]] == moved[c[i]] for i in points)
                         for c in permutations(cols, n))
            require(fixed == direct, "equivariant injections")
        pairs += fixed
    graphs = perm(2 ** n, n)
    require(wins == factorial(n) and (pairs > graphs) == (n > 1), "symmetries")
    print("order", n, "path candidates", n ** n, "survivors", wins,
          "extensional graphs", graphs, "nonidentity fixed pairs", pairs - graphs)


def subgroups(modulus, arity):
    # Close a subgroup under adjoining one generator and all its multiples.
    vectors = tuple(product(range(modulus), repeat=arity))
    zero = (0,) * arity
    start = frozenset([zero])
    groups = {start}
    pending = [start]
    while pending:
        h = pending.pop()
        for v in vectors:
            if v in h:
                continue
            extension = frozenset(tuple((i + k*j) % modulus for i, j in zip(u, v))
                                  for u in h for k in range(modulus))
            if extension not in groups:
                groups.add(extension)
                pending.append(extension)
    return vectors, groups


def log_size(group):
    exponent = len(group).bit_length() - 1
    require(2 ** exponent == len(group), "power of two")
    return exponent


def rank_tests(modulus, counts):
    # Work in units of 1/log_2(modulus). All ranks of subgroups are integral
    # in these units, including the half-rank obstruction for Z/4.
    indices = range(len(counts))
    tables = [subgroups(modulus, d) for d in indices]
    scale = modulus.bit_length() - 1
    require([len(g) for _, g in tables] == counts, "subgroup counts")
    size = {}
    sums, metric = {}, {}
    for d, (vectors, groups) in enumerate(tables):
        size.update((h, log_size(h)) for h in groups)
        require(size[frozenset(vectors)] == d * scale, "normalisation")
        for h, k in product(groups, repeat=2):
            total = frozenset(tuple((i + j) % modulus for i, j in zip(u, v))
                              for u in h for v in k)
            require(total in groups and h & k in groups, "lattice")
            require(not h < k or size[h] < size[k], "strictness")
            require(size[total] + size[h & k] == size[h] + size[k], "modularity")
            sums[h, k] = total
            metric[h, k] = size[total] - size[h & k]
            require((metric[h, k] == 0) == (h == k), "separation")
        for h, k, w in product(groups, repeat=3):
            require(metric[h, k] <= metric[h, w] + metric[w, k], "triangle")
    matrices = records = 0
    for d, e in product(indices, repeat=2):
        inputs, left = tables[d]
        right = tables[e][1]
        # Matrices specified by columns, including the two empty shapes.
        for columns in product(tables[e][0], repeat=d):
            matrices += 1
            function = {u: tuple(sum(a * c[j] for a, c in zip(u, columns)) % modulus
                                 for j in range(e)) for u in inputs}
            direct = {h: frozenset(function[u] for u in h) for h in left}
            inverse = {k: frozenset(u for u in inputs if function[u] in k) for k in right}
            kernel = inverse[frozenset([(0,) * e])]
            require(right.issuperset(direct.values()) and left.issuperset(inverse.values()),
                    "stability under matrices")
            for h, image in direct.items():
                require(size[h] == size[h & kernel] + size[image], "exactness")
                for k, preimage in inverse.items():
                    records += 1
                    require((image <= k) == (h <= preimage), "adjunction")
                    require(size[sums[image, k]] + size[h & preimage] == size[h] + size[k],
                            "paired conservation")
            for operation in (direct, inverse):
                for h, k in product(operation, repeat=2):
                    require(metric[operation[h], operation[k]] <= metric[h, k], "contraction")
    if modulus == 4:
        doubles = frozenset([(0,), (2,)])
        r = Fraction(size[doubles], scale)
        require(r == Fraction(1, 2) and r * r != Fraction(size[doubles & doubles], scale),
                "trivial action fails independent product")
    print("modulus", modulus, "subgroups", counts, "matrices", matrices, "paired records", records)


def smooth_tests():
    # A finite window with spare points, acting on subsets of size at most two.
    window = range(6)
    objects = [s for s in subsets(window) if len(s) <= 2]
    group = list(permutations(window))
    fixed = {}
    for s in objects:
        stabiliser = [p for p in group if all(p[i] == i for i in s)]
        fixed[s] = {x for x in objects if all(frozenset(p[i] for i in x) == x
                                              for p in stabiliser)}
        require(fixed[s] == {x for x in objects if x <= s}, "fresh points")
    for s, t in product(objects, repeat=2):
        require(fixed[s] & fixed[t] == fixed[s & t], "intersection")
    for s in objects:
        extensions = {}
        for p in group:
            key = tuple(p[i] for i in sorted(s))
            moved = {x: frozenset(p[i] for i in x) for x in fixed[s]}
            require(moved == extensions.setdefault(key, moved), "extension independence")
            require(set(moved.values()) == fixed[moved[s]], "transport")
        require(len(extensions) == perm(len(window), len(s)), "all injections")
    # If the complement has only one point the intersection rule can fail.
    complement = set(window) - {0}
    require(all(p[0] == 0 for p in group if all(p[i] == i for i in complement))
            and frozenset((0,)) not in fixed[frozenset()], "finite boundary")
    print("permutations", len(group), "small witnesses", len(objects), "finite boundary detected")


def binary_slices():
    # Two binary sites give four arguments, hence sixteen binary-valued functions.
    def lift(site, w):
        def slice_value(u, a):
            return ((u >> a) & 1) + 2 * ((u >> (a | site)) & 1)
        return frozenset(u for u in range(16)
                         if all(slice_value(u, a) in w for a in range(4) if not (a & site)))

    def swap(u):
        return (u & 9) | ((u & 2) << 1) | ((u & 4) >> 1)

    def rank(z):
        return Fraction(log_size(z), 4)

    spaces2 = [frozenset(i + 2*j for i, j in h) for h in subgroups(2, 2)[1]]
    failures = 0
    for w, v in product(spaces2, repeat=2):
        x, y, z = lift(1, w), lift(1, v), lift(2, v)
        require(rank(x) == Fraction(log_size(w), 2), "slice normalisation")
        require(frozenset(map(swap, y)) == z, "site equivariance")
        require(rank(x & z) == rank(x) * rank(z), "independent multiplicativity")
        failures += rank(x & y) != rank(x) * rank(y)
    require(failures == 9, "all nine pairs of lines fail on one site")
    x, z = lift(1, frozenset((0, 1))), lift(2, frozenset((0, 1)))
    cost = rank({a ^ b for a, b in product(x, z)}) - rank(x & z)
    floor, budget = Fraction(1, 2), Fraction(1, 4)
    require(floor == cost > budget, "missing upper comparison")
    print("independent slice pairs", len(spaces2) ** 2, "same-site failures", failures,
          "distance", cost, "budget", budget)


def pairing_tests():
    def double(x, y):
        return frozenset((x, y))

    def ordered(x, y):
        return double(double(x, x), double(x, y))

    zero = frozenset()
    one = double(zero, zero)
    two = double(zero, one)
    seed = frozenset((zero, one, two))
    first = seed.union(ordered(x, y) for x, y in product(seed, repeat=2))
    singleton = double(two, two)
    require(ordered(two, two) in first and singleton not in first, "literal closure")
    # Every ordered pair has a singleton member. The only member of {2} is 2.
    require(len(two) > 1 and singleton not in seed, "permanent omission")
    stage = seed
    for _ in range(3):
        old = stage
        stage = old.union(double(x, y) for x, y in product(old, repeat=2))
        require(all(x <= stage for x in stage), "transitivity")
        require(all(ordered(x, y) <= stage for x, y in product(old, repeat=2)), "pair members")
    words = set()
    for x, y in product(subsets(seed), repeat=2):
        word = {ordered(zero, a) for a in x} | {ordered(one, b) for b in y}
        require(word <= stage, "tags in carrier")
        read = tuple(frozenset(a for a in seed if ordered(tag, a) in word) for tag in (zero, one))
        require(read == (x, y), "two projections")
        words.add(frozenset(word))
    require(len(words) == 64, "all tag words")
    print("literal transitivity failure detected, tagged words", len(words))


if __name__ == "__main__":
    for order in (1, 2):
        literal(order)
    for order in range(1, 7):
        graph_tests(order)
    rank_tests(2, [1, 2, 5, 16])
    rank_tests(4, [1, 3, 15])
    smooth_tests()
    binary_slices()
    pairing_tests()
    print("PASS")
