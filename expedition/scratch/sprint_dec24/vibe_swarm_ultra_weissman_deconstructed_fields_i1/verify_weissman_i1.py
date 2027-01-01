"""Exact finite certificates for two relation operations and ranked systems.

The checks use integer bitsets, finite sets and rational numbers. All ranges
are explicit. No file inputs, randomness or removable checks are used.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import factorial, perm


def test(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def move(mask, p):
    """Direct image on bits for an injection p."""
    return sum(1 << p[i] for i in bits(mask))


def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i not in seen:
            cycle = []
            while i not in seen:
                seen.add(i)
                cycle.append(i)
                i = p[i]
            test(i == cycle[0], "cycle", p)
            yield tuple(cycle)


def small_boolean():
    """Every Boolean endomorphism on two vertices, every operand pair.

    Each output bit of a Boolean homomorphism evaluates a unique input
    atom, so choosing an input for each output exhausts all candidates.
    """
    r = range(16)

    def compose(a, b):
        return sum(1 << (2*i + k) for i, k in product(range(2), repeat=2)
                   if any(a >> (2*i + j) & b >> (2*j + k) & 1 for j in range(2)))

    table = [(a, b, 15 ^ (a | b), compose(a, b)) for a, b in product(r, repeat=2)]
    # Membership with columns 0 and 1 gives the transitive pair 0, {0}.
    # Reverse inclusion fails for the ordered pair (0, {0}).
    m, transpose = 2, 4
    test(compose(transpose, 15 ^ m) == 4 and (15 ^ 4) != 9, "one-sided term")
    survivors = []
    negative = 0
    for h in product(range(4), repeat=4):
        j = [sum(((a >> x) & 1) << i for i, x in enumerate(h)) for a in r]
        ok = True
        for a, b, nor, ab in table:
            test(j[nor] == 15 ^ (j[a] | j[b]), "NOR")
            if j[ab] != table[j[a]*16 + j[b]][3]:
                ok = False
        if h == (2, 1, 0, 3):
            test(j[m] == m and j[9] == 12 and j[transpose] == 1 and not ok,
                 "NOR alone")
            negative += 1
        if ok:
            survivors.append(h)
            test(j[9] == 9, "diagonal")
            if h[0] != 0:
                test(j[6] == 6 and j[1] == 8, "moving two-cycle")
    test(negative == 1 and survivors == [(0, 1, 2, 3), (3, 2, 1, 0)], survivors)
    print("Two vertices: 256 Boolean maps x 256 operand pairs, 2 survivors, swap moves a point.")


def candidates(n):
    """Row images are unions of rows since R;U = R. Dually for columns.

    They give partitions because NOR gives all finite Boolean operations.
    Column i ; Row j is universal for i=j and empty otherwise. The two
    partitions therefore coincide, with every block nonempty. Test this
    last condition on all common labels p, then every product of cells.
    """
    v = range(n)
    for p in product(v, repeat=n):
        if len(set(p)) < n:
            missing = next(i for i in v if i not in p)
            test(not any(p[x] == missing for x in v), "lost middle")
            continue
        # Permutations and their inverses parametrise the same list of maps.
        cell = tuple(n*p[i] + p[j] for i in v for j in v)
        test(sorted(cell) == list(range(n*n)), "Boolean permutation")
        identity = sum(1 << (n*i + i) for i in v)
        test(move(identity, cell) == identity, "identity", p)
        for i, j, k, l in product(v, repeat=4):
            u, b = divmod(cell[n*i+j], n)
            c, w = divmod(cell[n*k+l], n)
            lhs = cell[n*i+l] if j == k else -1
            rhs = n*u+w if b == c else -1
            test(lhs == rhs, "composition", p)
        # Fixed matrices are unions of cell orbits. Test transpose on
        # every orbit, hence simultaneously for all their unions.
        for orbit in cycles(cell):
            flip = sum(1 << (n*(x % n) + x//n) for x in orbit)
            test(move(flip, cell) == flip, "transpose", p)
        yield p


def fixed_count(p, subsets):
    """Distinct columns form an injective map from vertices to subsets.

    An equivariant injection sends a k-cycle to a fresh k-cycle and
    chooses one of k phases. This counts labelled matrices exactly.
    """
    source = Counter(map(len, cycles(p)))
    target = Counter(map(len, cycles(subsets)))
    count = 1
    for k, copies in source.items():
        count *= perm(target[k], copies) * k**copies
    return count


def triangular(n, prefix=()):
    """One canonical representative per well-founded class.

    Sort by the recursive code sum(2**code(child)). Replacing earlier
    codes by their increasing indices preserves comparison at the highest
    differing bit. Columns increase strictly and column i uses only bits
    below i. Conversely these tests force code order.
    """
    if len(prefix) == n:
        yield prefix
    else:
        for column in range(prefix[-1]+1 if prefix else 0, 1 << len(prefix)):
            yield from triangular(n, prefix+(column,))


def term_check(cols):
    """Column masks for M. Compute both differences and apply NOR."""
    full = (1 << len(cols))-1
    for i, a in enumerate(cols):
        for j, b in enumerate(cols):
            left = a & (full ^ b)
            right = (full ^ a) & b
            test((not (left | right)) == (i == j), "extensionality", cols)


def fixes(cols, p, subsets):
    return all(cols[p[i]] == subsets[a] for i, a in enumerate(cols))


def relations(n):
    # For E(i,j), both M;E <= M and complement(M);E <= complement(M)
    # are required. Test every ordered pair of possible columns.
    masks = range(1 << n)
    for a, b in product(masks, repeat=2):
        left_ok = a & ~b == 0
        right_ok = b & ~a == 0
        test((left_ok and right_ok) == (a == b), "equal columns")
    # U;E=U demands nonempty columns. The diagonal is the only option.
    for i in range(n):
        test([m for m in masks if m and not (m & ~(1 << i))] == [1 << i], "E")
    for m in (False, True):
        possible = [t for t in (False, True)
                    if not (t and not m) and not (not t and m)]
        test(possible == [m], "transpose bit")
    operation_maps = {p: tuple(move(b, p) for b in masks) for p in candidates(n)}
    test(len(operation_maps) == factorial(n), "permutations")
    counts = {p: fixed_count(p, s) for p, s in operation_maps.items()}
    ext = perm(1 << n, n)
    test(counts[tuple(range(n))] == ext, "labelled count")
    if n <= 4:
        brute = Counter()
        for cols in permutations(masks, n):
            term_check(cols)
            for p, s in operation_maps.items():
                if fixes(cols, p, s):
                    brute[p] += 1
        test(dict(brute) == counts, "enumeration", n)
    wf = 0
    for cols in triangular(n):
        term_check(cols)
        test(sum(fixes(cols, p, s) for p, s in operation_maps.items()) == 1,
             "well-founded rigidity", cols)
        wf += 1
    total = sum(counts.values())
    test(total % factorial(n) == 0, "orbit count")
    print(f"n={n} functions={n**n} operation_maps={len(operation_maps)} extensional={ext} "
          f"fixed_pairs={total} nonidentity_pairs={total-ext} acyclic_classes={wf} "
          "identity_failures=0 transpose_failures=0")
    return ext, total, wf


# Small ordinary subspaces are represented by their full sets of vectors.
@cache
def spaces(n):
    result = []
    for mask in range(1, 1 << (1 << n), 2):
        x = frozenset(bits(mask))
        if all(a ^ b in x for a in x for b in x):
            result.append(x)
    test(len(result) == (1, 2, 5, 16, 67)[n], "binary subspaces", n)
    return tuple(result)


@cache
def join(x, y):
    return frozenset(a ^ b for a in x for b in y)


@cache
def dim(x):
    r = len(x).bit_length() - 1
    test(len(x) == 1 << r, "dimension", x)
    return r


@cache
def dist(x, y):
    return dim(join(x, y)) - dim(x & y)


@cache
def doubled(n, x):
    return frozenset(a | (b << n) for a in x for b in x)


def linear(rows, a):
    return sum(((r & a).bit_count() % 2) << j for j, r in enumerate(rows))


def matrix_tests(m, n, rows):
    source, target = spaces(m), spaces(n)
    f = tuple(linear(rows, a) for a in range(1 << m))
    image = {x: frozenset(f[a] for a in x) for x in source}
    pre = {y: frozenset(a for a, b in enumerate(f) if b in y) for y in target}
    k = pre[frozenset({0})]
    h = image[source[-1]]
    # Two copies with the same matrix on each component.
    ff = tuple(f[a] | (f[b] << n) for b in range(1 << m) for a in range(1 << m))
    for x in source:
        u = image[x]
        test(u in target and pre[u] == join(x, k), "direct image")
        test(dim(x) == dim(x & k) + dim(u), "exactness")
        test(frozenset(ff[a] for a in doubled(m, x)) == doubled(n, u), "double image")
        for z in source:
            gap = dim(u & image[z]) - dim(image[x & z])
            test(gap >= 0 and dist(x, z) - dist(u, image[z]) ==
                 dist(x & k, z & k) + 2*gap, "image defect")
    for y in target:
        v = pre[y]
        test(v in source and image[v] == y & h, "inverse image")
        test(dim(v) == dim(k) + dim(y & h), "preimage rank")
        yy = doubled(n, y)
        test(frozenset(a for a, b in enumerate(ff) if b in yy) == doubled(m, v),
             "double preimage")
        for w in target:
            test(dist(v, pre[w]) <= dist(y, w), "inverse contraction")
    operations = {}
    for x, y in product(source, target):
        test((image[x] <= y) == (x <= pre[y]), "adjunction")
        u, v = join(image[x], y), x & pre[y]
        test(dim(u) + dim(v) == dim(x) + dim(y), "conservation")
        operations[x, y] = u, v
    if max(m, n) <= 2:
        for (x, y), (z, w) in product(operations, repeat=2):
            u, v = operations[x, y]
            a, b = operations[z, w]
            p, q = operations[x & z, y & w]
            loss = dist(x, z) + dist(y, w) - dist(u, a) - dist(v, b)
            test(q == v & b and p <= u & a and loss == 2*(dim(u & a)-dim(p)),
                 "joint contraction")
        return len(operations)**2
    return 0


def grid(x, y):
    # Both arities are two. Rows carry y, columns carry x.
    return frozenset(a | (b << 2) for a, b in product(y, repeat=2)
                     if all(((a >> j) & 1) | (((b >> j) & 1) << 1) in x for j in (0, 1)))


def ranked():
    maps = joint = 0
    for m in range(4):
        s = spaces(m)
        test(dim(s[0]) == 0 and dim(s[-1]) == m, "normalisation")
        for x, y in product(s, repeat=2):
            test((not x < y or dim(x) < dim(y)) and join(x, y) in s and x & y in s,
                 "rank and closure")
            test(dim(join(x, y)) + dim(x & y) == dim(x) + dim(y), "modularity")
            test((dist(x, y) == 0) == (x == y) and dist(x, y) == dist(y, x), "metric")
            for z in s:
                test(dist(x, z) <= dist(x, y) + dist(y, z), "triangle")
            a, b = doubled(m, x), doubled(m, y)
            test(doubled(m, x & y) == a & b and doubled(m, join(x, y)) == join(a, b)
                 and Q(dist(a, b), 2) == dist(x, y), "doubling embedding")
        for n in range(4):
            for rows in product(range(1 << m), repeat=n):
                joint += matrix_tests(m, n, rows)
                maps += 1
    for x, y in product(spaces(2), repeat=2):
        g = grid(x, y)
        test(g in spaces(4) and dim(g) == dim(x)*dim(y), "grid")
        for a, b in product(spaces(2), repeat=2):
            test(dist(g, grid(a, b)) <= 2*dist(x, a) + 2*dist(y, b), "grid continuity")
    print(f"Binary spaces: 1,2,5,16 in arities 0 to 3; {maps} matrices, "
          f"{joint} joint defects (arities 0 to 2), 25 grids, doubling isometric.")


def field():
    # F4 = F2[t]/(t^2 + t + 1), low bit constant. Store a pair with
    # both constant bits first, so doubled spaces are scalar extensions.
    def mul(x, y):
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return (a*c ^ b*d) | ((a*d ^ b*c ^ b*d) << 1)

    def pack(x, y):
        return (x & 1) | ((y & 1) << 1) | ((x & 2) << 1) | ((y & 2) << 2)

    pairs = {pack(x, y): (x, y) for x, y in product(range(4), repeat=2)}
    planes = {s for s in spaces(4) if all(pack(mul(2, x), mul(2, y)) in s
                                           for x, y in map(pairs.get, s))}
    test(len(planes) == 7, "F4 subspaces")
    graphs = {a: frozenset((x, mul(a, x)) for x in range(4)) for a in range(4)}
    recognised = set()
    fixed = set()
    for s in planes:
        g = frozenset(pairs[i] for i in s)
        if {x for x, _ in g} == set(range(4)) and {y for x, y in g if x == 0} == {0}:
            recognised.add(g)
        conjugate = frozenset(pack(mul(x, x), mul(y, y)) for x, y in g)
        test(conjugate in planes and dim(s) == dim(conjugate), "Frobenius")
        if conjugate == s:
            fixed.add(s)
    test(recognised == set(graphs.values()), "graph recovery")
    test(fixed == {doubled(2, x) for x in spaces(2)}, "descent")
    for a, b in product(range(4), repeat=2):
        sub = {(x, y ^ z) for x, y in graphs[a] for u, z in graphs[b] if x == u}
        comp = {(x, z) for x, y in graphs[b] for u, z in graphs[a] if y == u}
        test(sub == graphs[a ^ b] and comp == graphs[mul(a, b)], "scalar ring")
    print("F4 plane: 7 subspaces, 4 scalar graphs, 5 Frobenius-fixed spaces from F2.")


# In the binary slice example ambient dimension is 32. Use reduced
# binary bases instead of enumerating every element of a subspace.
def basis(rows):
    reduced = {}
    for v in rows:
        for pivot, row in reduced.items():
            if v & pivot:
                v ^= row
        if v:
            high = 1 << (v.bit_length()-1)
            for pivot, row in reduced.items():
                if row & high:
                    reduced[pivot] ^= v
            reduced[high] = v
    return tuple(sorted(reduced.values()))


@cache
def perpendicular(rows):
    pivots = [1 << (v.bit_length()-1) for v in rows]
    return basis((1 << i) | sum(p for p, v in zip(pivots, rows) if v & (1 << i))
                 for i in range(32) if (1 << i) not in pivots)


def meet(a, b):
    return perpendicular(basis(perpendicular(a) + perpendicular(b)))


def rank(a):
    return Q(len(a), 32)


def metric(a, b):
    return Q(2*len(basis(a+b)) - len(a) - len(b), 32)


@cache
def slice_space(names, x):
    """X_names(x) with binary inputs on five sites and output in F2."""
    occupied = sum(1 << i for i in names)
    lifted = tuple(move(b, names) for b in range(1 << len(names)))
    rows = basis(x)
    expanded = basis(sum(1 << (a | lifted[i]) for i in bits(v))
                     for a in range(32) if not a & occupied for v in rows)
    test(rank(expanded) == Q(dim(x), 1 << len(names)), "slice rank")
    return expanded


def smooth():
    # Supports up to size two leave spare names. A full finite permutation
    # group by itself does not have the infinite support intersection law.
    omega = tuple(range(5))
    perms = tuple(permutations(omega))
    small = [tuple(bits(i)) for i in range(32) if i.bit_count() <= 2]
    descriptions = {}
    for s in small:
        for x in spaces(1 << len(s)):
            a = slice_space(s, x)
            descriptions.setdefault(a, []).append((s, x))
    objects = list(descriptions)
    index = {a: i for i, a in enumerate(objects)}
    test(len(objects) == 607, "slice count")
    transpositions = [p for p in perms if sum(i != j for i, j in enumerate(p)) == 2]
    induced = {p: tuple(move(i, p) for i in range(32)) for p in transpositions}
    action = {p: [] for p in perms}
    for a in objects:
        forms = descriptions[a]
        chosen, _ = forms[0]
        test(all(set(chosen) <= set(s) for s, _ in forms), "least slice set")
        test(perpendicular(perpendicular(a)) == a, "annihilator")
        restrictions = {}
        for p in perms:
            moved = {slice_space(tuple(p[i] for i in s), x) for s, x in forms}
            test(len(moved) == 1, "enlargement and relabelling")
            b = moved.pop()
            if p in induced:
                check = basis(move(v, induced[p]) for v in a)
                test(check == b, "direct action on functions")
            key = tuple(p[i] for i in chosen)
            test(restrictions.setdefault(key, b) == b, "extension independence")
            test(rank(b) == rank(a), "rank invariance")
            action[p].append(index[b])
    for p in perms:
        test(sorted(action[p]) == list(range(len(objects))), "permutation action")
        for t in transpositions:
            composite = tuple(t[p[i]] for i in omega)
            test([action[t][i] for i in action[p]] == action[composite], "action law")
    for s in small:
        stabiliser = [action[p] for p in perms if all(p[i] == i for i in s)]
        fixed = {a for j, a in enumerate(objects) if all(f[j] == j for f in stabiliser)}
        test(fixed == {slice_space(s, x) for x in spaces(1 << len(s))},
             "fixed points and slice reduction")
    print("Five sites: 120 permutations on 607 unary slice spaces, supports up to size 2.")


def probes():
    # Binary arity one: tensor is intersection. Test every local space
    # on two named pairs, together with their normalised rank product.
    def local(s):
        return [slice_space(s, x) for x in spaces(4)]

    xs = local((0, 1))
    for a, b in product(xs, local((2, 3))):
        c = meet(a, b)
        test(rank(c) == rank(a)*rank(b) and rank(c) == rank(a)+rank(b)-rank(basis(a+b)),
             "disjoint rank product")
    half = [slice_space((i,), frozenset({0, 1})) for i in range(5)]
    other = slice_space((0,), frozenset({0, 3}))
    zero = ()
    test(rank(half[0]) == Q(1, 2) and metric(half[0], half[1]) == Q(1, 2), "half")
    test(meet(half[0], half[0]) == half[0] and meet(half[0], other) == zero,
         "overlap controls")
    test(rank(meet(half[0], half[1])) == Q(1, 4), "quarter")
    probes_by_space = {a: (meet(a, half[2]), meet(a, half[3])) for a in xs}

    def weighted(a, b):
        x, y = probes_by_space[a]
        z, w = probes_by_space[b]
        return metric(x, z) + 2*metric(y, w)

    for a, b in product(xs, repeat=2):
        d = metric(a, b)
        cost = weighted(a, b)
        test(cost == Q(3, 2)*d, "fresh probes")
        test(a == b or (d >= Q(1, 4) and cost >= Q(3, 8)), "local separation")
    test(weighted(half[0], zero) == Q(3, 4), "weighted half")
    test(weighted(meet(half[0], half[1]), zero) == Q(3, 8), "sharp floor")
    print("Binary slices: 4489 disjoint products, 4489 weighted distances; "
          "half cost 3/4, floor 3/8 attained, complementary overlap 0.")


def reduction():
    # Lines given by primitive integer vectors (1,a) are already saturated.
    # Their reductions and all depth shadows can be computed by projection.
    x, z = (Q(1), Q(0)), (Q(1), Q(2))
    determinant = x[0]*z[1] - x[1]*z[0]
    test(determinant == 2, "rational independence")
    before = 2 if determinant else 0

    def shadow(v, n):
        modulus = 1 << n
        return {(j, (j*v[1].numerator) % modulus) for j in range(modulus)}

    for n in range(1, 7):
        a, b = shadow(x, n), shadow(z, n)
        test(len(a) == len(b) == 1 << n and len(a & b) == 2, "depth shadows")
        test(len({v for _, v in b}) == 1 << (n-1), "second projection index")
    after = 0 if shadow(x, 1) == shadow(z, 1) else 2
    charge = 3*(before-after)
    test(before == 2 and after == 0 and charge == 6, "specialisation")
    print("Q lines (1,0),(1,2): depths 1 to 6, distance 2 to 0 modulo 2, charge 6.")


def main():
    small_boolean()
    counts = [relations(n) for n in range(1, 7)]
    test([wf for _, _, wf in counts] == [1, 1, 2, 9, 88, 1802], "acyclic counts")
    ranked()
    field()
    smooth()
    probes()
    reduction()
    print("PASS")


if __name__ == "__main__":
    main()
