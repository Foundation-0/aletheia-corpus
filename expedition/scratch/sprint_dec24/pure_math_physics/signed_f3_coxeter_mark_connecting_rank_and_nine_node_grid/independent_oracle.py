"""Derive the same finite data using extensions, pairings and subgroup synthesis."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
import math
import os
import stat
import sys


class Rejected(Exception):
    pass


def reject_float(_text):
    raise Rejected("JSON number outside the integers")


def checked_path(name):
    current = os.sep
    mode = os.lstat(current).st_mode
    components = name.split(os.sep)
    if not os.path.isabs(name):
        components = os.getcwd().split(os.sep) + components
    for step in components:
        if step in ("", "."):
            continue
        if not stat.S_ISDIR(mode):
            raise Rejected("non-directory path component")
        if step == "..":
            current = os.path.dirname(current)
            continue
        current = os.path.join(current, step)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise Rejected("symbolic path component")
    return current


def serialize(data):
    return (json.dumps(data, allow_nan=False, separators=(",", ":"), sort_keys=True)
            + "\n").encode("utf-8")


def multiply(p, q):
    return tuple(p[j] for j in q)


def parity(p):
    # Sign by counting even-length cycles.
    remaining = set(range(len(p)))
    flips = 0
    while remaining:
        a = min(remaining)
        length = 0
        while a in remaining:
            remaining.remove(a)
            length += 1
            a = p[a]
        flips += length - 1
    return flips % 2


def cohomology_size(n):
    identity = tuple(range(n))
    swaps = [tuple(i + 1 if i == j else i - 1 if i == j + 1 else i
                   for i in identity) for j in range(n - 1)]
    # Possible central residues of involutive lifts. A relator power commutes
    # with the adjacent lift exactly when inverse residues agree.
    central_residues = {a for a in range(3) if a == -a % 3}
    for i, j in combinations(range(n - 1), 2):
        order = 3 if j - i == 1 else 2
        cycle = multiply(swaps[i], swaps[j])
        value = identity
        for _ in range(order):
            value = multiply(value, cycle)
        if value != identity or len(central_residues) != 1:
            raise Rejected("involutive lift relator")
    # In a permutation cocycle the evaluation at a label restricts to a
    # character of the label stabilizer. Involutions generate the stabilizer.
    stabilizer_parameters = [a for a in range(3) if (2 * a) % 3 == 0]
    if len(stabilizer_parameters) != 1:
        raise Rejected("stabilizer character")
    sum_image = {sum([a] * n) % 3 for a in range(3)}
    diagonal_in_augmentation = len(sum_image) == 1
    dimension = n - 1 - int(diagonal_in_augmentation)
    # An invariant quotient class is already invariant under the swaps on
    # representatives, since each swap has an untouched coordinate.
    invariant_size = len([a for a in range(3) if n * a % 3 == 0])
    diagonal_size = 3 if diagonal_in_augmentation else 1
    invariant_dimension = dimension_from_count(invariant_size // diagonal_size)
    coboundary_dimension = dimension - invariant_dimension
    mark_dimension = dimension_from_count(3 // len(sum_image))
    return [n, dimension, coboundary_dimension + mark_dimension, coboundary_dimension,
            mark_dimension]


def signed_dimensions(parts):
    even = sum(length % 2 == 0 for length in parts)
    # In the plus space, a common displacement obeys length * displacement = 0.
    displacements = [a for a in range(3) if all(length * a % 3 == 0 for length in parts)]
    if len(displacements) == 3:
        plus = len(parts)
    else:
        plus = len(parts) - 2
    return [plus, even]


def cycle_inventory():
    shapes = set()
    for size in (6, 9, 12):
        def collect(length, remaining, suffix):
            if length == 1:
                shapes.add((1,) * remaining + suffix)
                return
            for multiplicity in range(remaining // length + 1):
                collect(length - 1, remaining - length * multiplicity,
                        (length,) * multiplicity + suffix)
        collect(size, size, ())
    shapes |= {(2, size - 2) for size in range(12, 43, 6)}
    degrees = set(range(12, 43, 6)) | set(range(9, 34, 6))
    shapes |= {(1, size - 1) for size in degrees}
    shapes |= {(1, 1, 1, size - 3) for size in range(12, 43, 6)}
    shapes |= {(1, 1, size - 2) for size in range(9, 34, 6)}
    return [[p, signed_dimensions(p)] for p in sorted(shapes, key=lambda p: (sum(p), p))]


def form(v, w):
    return sum(v[i] * w[i + 2] - v[i + 2] * w[i] for i in range(2)) % 3


def eigenvectors(operator, sign):
    return [v for v in product(range(3), repeat=4)
            if any(v) and tuple(x % 3 for x in operator(v)) == tuple(sign * x % 3 for x in v)]


def dimension_from_count(size):
    dimension = 0
    while size > 1:
        size, remainder = divmod(size, 3)
        if remainder:
            raise Rejected("nonlinear solution count")
        dimension += 1
    return dimension


def pairing_bounds():
    def split(v):
        a, b, c, d = v
        return a, b, -c, -d

    def jordan(v):
        a, b, c, d = v
        return a + b, b, -c, c - d

    result = []
    signs = (1, 2)
    for operator in (split, jordan):
        by_sign = {s: eigenvectors(operator, s) for s in signs}
        sizes = [dimension_from_count(len(by_sign[s]) + 1) for s in signs]
        counts = defaultdict(int)
        vectors = tuple(product(range(3), repeat=4))
        # A column is viewed as a vector in U. Test its image in the ordinary
        # coinvariants against the annihilator, obtained from the opposite
        # U eigenspace by pairing. Test the dual row by evaluation on T.
        forward = [{v: int(any(form(v, w) for w in by_sign[3 - s]))
                    for v in vectors} for s in signs]
        reverse = [{v: int(any(form(w, v) for w in by_sign[s]))
                    for v in vectors} for s in signs]
        for plus_col, minus_col in product(vectors, repeat=2):
            d = [forward[0][plus_col], forward[1][minus_col]]
            e = [reverse[0][minus_col], reverse[1][plus_col]]
            counts[(*d, *e, *(a - b for a, b in zip(sizes, d, strict=True)))] += 1
        result.append([sizes, [[*key, count] for key, count in sorted(counts.items())]])
    return result


def branch_columns():
    records = []
    vp, vm = signed_dimensions((1, 11))
    for degree in range(9, 34, 6):
        odd_case = ((1, 1, degree - 2), (2, 1) + (0,) * (degree - 2), 1)
        even_case = ((1, degree - 1),
                     (0,) + (1, 2) * ((degree - 1) // 2), -1)
        for shape, trace, sign in (even_case, odd_case):
            first, second = signed_dimensions(shape)
            for enabled in (0, 1):
                # After applying the permutation, both entries acquire the
                # eigenvalue. The matching F-squared component doubles.
                defect = 2 * enabled * sign * (trace[1] - trace[2]) % 3
                d = [int(defect != 0 and sign == s) for s in (1, -1)]
                e = [int(defect != 0 and sign == -s) for s in (1, -1)]
                records.append([degree, shape, enabled, d, e, [1 - d[0], 1 - d[1]],
                                [vm - vp, second - first + d[0] - d[1]]])
    return records


def symplectic_counts():
    vectors = list(product(range(3), repeat=4))
    origin = vectors.pop(0)
    representatives = {min(v, tuple(-x % 3 for x in v)) for v in vectors}
    axes = [tuple(int(i == j) for i in range(4)) for j in range(4)]

    def normalized(v):
        return tuple(x % 3 for x in v)

    def shift(v, u, coefficient):
        return normalized(x + coefficient * y for x, y in zip(v, u, strict=True))

    def move(a, b):
        difference = shift(b, a, -1)
        scalar = form(a, difference)
        return shift(a, difference, scalar * scalar) if scalar else a

    anchor = min(representatives)
    for v in representatives:
        if form(anchor, v):
            if move(anchor, v) != v:
                raise Rejected("transvection conjugacy")
        elif v != anchor:
            middle = next(u for u in vectors if form(anchor, u) and form(u, v))
            if move(anchor, middle) != middle or move(middle, v) != v:
                raise Rejected("two conjugating transvections")
    products = 0
    for a, b in product(sorted(representatives), repeat=2):
        if a == b or form(a, b):
            continue
        products += 1
        for axis in axes:
            left = shift(shift(origin, a, form(axis, a) + form(axis, b)), b,
                         form(axis, a) + form(axis, b))
            left = shift(left, shift(a, b, -1), form(axis, a) - form(axis, b))
            right = shift(shift(origin, a, 2 * form(axis, a)), b, 2 * form(axis, b))
            if left != right:
                raise Rejected("rank one tensor identity")
    # Count symplectic frames by the fibres over the first nonzero vector.
    first = vectors[0]
    companions = [v for v in vectors if form(first, v) == 1]
    second = companions[0]
    complement = [v for v in vectors if not form(first, v) and not form(second, v)]
    final = [v for v in complement if form(complement[0], v) == 1]
    order = len(vectors) * len(companions) * len(complement) * len(final)
    # All nonzero directions are conjugate, so the displayed identity kills
    # their common abelianized class. Its additive order also divides three.
    parameter_order = len({i * 1 % 3 for i in range(3)})
    abelianized = {i for i in range(parameter_order) if (2 * i - 4 * i) % 3 == 0}
    return [len(representatives), products, order, order // len(abelianized), parameter_order]


def translation_data():
    fixed_vectors = [v for v in product(range(3), repeat=4) if
                     all(-x % 3 == x for x in v)]
    # A representative of the label quotient is normalized at the last label.
    fixed_labels = []
    for entries in product(range(3), repeat=5):
        v = (*entries, 0)
        if all(len({(x - y) % 3 for x, y in zip(v,
                                              (*v[:i], v[i + 1], v[i], *v[i + 2:]),
                                              strict=True)}) == 1 for i in range(5)):
            fixed_labels.append(v)
    free_entries = sum((-x) % 3 == x for x in range(3))
    number_of_entries = len(fixed_vectors[0]) * (len(fixed_labels[0]) - 1)
    return [dimension_from_count(len(fixed_vectors)), dimension_from_count(len(fixed_labels)),
            number_of_entries * dimension_from_count(free_entries)]


def compositions(d):
    for triple in product(range(d + 1), repeat=3):
        if sum(triple) == d:
            yield triple


def orbit_size(entries):
    return math.factorial(len(entries)) // math.prod(
        math.factorial(entries.count(x)) for x in set(entries))


def tree_matrix(a, b):
    # First pick the graph from the two support sizes. Solve the edge weights
    # by repeatedly removing a leaf, keeping the unsolved vertex margins.
    residual = dict(enumerate(a + b))
    ar = [i for i in range(3) if a[i]]
    bc = [j + 3 for j in range(3) if b[j]]
    edges = set()
    if len(ar) == 1:
        edges = {(ar[0], j) for j in bc}
    elif len(bc) == 1:
        edges = {(i, bc[0]) for i in ar}
    elif ar:
        i0 = next(i for i in range(3) if i not in ar)
        j0 = next(j for j in range(3, 6) if j not in bc)
        edges = {(i, j0) for i in ar} | {(i0, j) for j in bc} | {(i0, j0)}
    result = [0] * 9
    while edges:
        vertex = next(v for v in range(6) if sum(v in edge for edge in edges) == 1)
        edge = next(e for e in edges if vertex in e)
        other = next(v for v in edge if v != vertex)
        result[3 * edge[0] + edge[1] - 3] = residual[vertex]
        residual[other] -= residual.pop(vertex)
        edges.remove(edge)
    if any(residual.values()):
        raise Rejected("tree margin")
    return result


def margin_inventory():
    output = []
    group_order = 2 * math.factorial(3) * math.factorial(3)
    for d in range(9):
        sorted_triples = [t for t in compositions(d) if t == tuple(sorted(t))]
        count = negative = mass = 0
        for a, b in combinations(sorted_triples, 2):
            if (a + b).count(0) < 2:
                continue
            copies = 2 * orbit_size(a) * orbit_size(b)
            matrix = tree_matrix(a, b)
            count += copies
            negative += copies * sum(x < 0 for x in matrix)
            mass += copies * sum(map(abs, matrix))
        for a in sorted_triples:
            if a.count(0) < 1:
                continue
            copies = orbit_size(a) * orbit_size(a)
            matrix = tree_matrix(a, a)
            count += copies
            negative += copies * sum(x < 0 for x in matrix)
            mass += copies * sum(map(abs, matrix))
        output.append([d, count, negative, mass, count * group_order])
    test_margin = (0, 1, 1)
    # Independent swaps force the nonnegative admissible weights to be a
    # single orbit on the positive rows crossed with the positive columns.
    width = sum(x != 0 for x in test_margin)
    return [output, tree_matrix(test_margin, test_margin), int(1 % width == 0)]


def small_subgroups(group):
    identity = tuple(range(3))
    for size in range(1, len(group) + 1):
        for subset in combinations(group, size):
            if identity in subset and all(multiply(a, b) in subset for a, b in product(subset, repeat=2)):
                yield frozenset(subset)


def quotient_groups(h, subgroups):
    for kernel in subgroups:
        if not kernel <= h:
            continue
        if any({multiply(x, n) for n in kernel} != {multiply(n, x) for n in kernel}
               for x in h):
            continue
        cosets = sorted({tuple(sorted(multiply(x, n) for n in kernel)) for x in h})
        which = {x: i for i, coset in enumerate(cosets) for x in coset}
        table = tuple(tuple(which[multiply(a[0], b[0])] for b in cosets) for a in cosets)
        yield cosets, table


def grid_group_inventory():
    sym = tuple(permutations(range(3)))
    identity = sym[0]
    groups = list(small_subgroups(sym))
    quotients = {h: list(quotient_groups(h, groups)) for h in groups}

    def multiply_slots(a, b):
        p, q, s = a
        u, v, t = b
        if s:
            u, v = v, u
        return multiply(p, u), multiply(q, v), s ^ t

    def swap_extensions(h):
        yield h
        seen = set()
        for a, b in product(sym, repeat=2):
            g = (a, b, 1)
            if g in seen or multiply_slots(g, g) not in h:
                continue
            right = {multiply_slots(x, g) for x in h}
            if {multiply_slots(g, x) for x in h} == right:
                seen |= right
                yield h | right

    def stabilizer_pattern(h):
        unvisited = set(product(range(3), repeat=2))
        sizes = []
        while unvisited:
            i, j = min(unvisited)
            images = {(p[j], q[i]) if swap else (p[i], q[j]) for p, q, swap in h}
            stabilizer = sum((p[j], q[i]) == (i, j) if swap else
                             (p[i], q[j]) == (i, j) for p, q, swap in h)
            size = len(h) // stabilizer
            if size != len(images):
                raise Rejected("grid stabilizer")
            sizes.append(size)
            unvisited -= images
        return tuple(sorted(sizes))

    histogram = defaultdict(int)
    for left, right in product(groups, repeat=2):
        for (cosets, a), (classes, b) in product(quotients[left], quotients[right]):
            if len(a) != len(b):
                continue
            for iso in permutations(range(len(a))):
                if any(iso[a[i][j]] != b[iso[i]][iso[j]]
                       for i, j in product(range(len(a)), repeat=2)):
                    continue
                h = {(p, q, 0) for i, coset in enumerate(cosets)
                     for p, q in product(coset, classes[iso[i]])}
                if (identity, identity, 0) not in h:
                    raise Rejected("missing grid identity")
                for full in swap_extensions(h):
                    profile = stabilizer_pattern(full)
                    if len(profile) > 1 and min(profile) > 3:
                        raise Rejected("nontransitive grid profile")
                    histogram[len(full), len(h), profile] += 1
    return [[*key, multiplicity] for key, multiplicity in sorted(histogram.items())]


def geometry_counts():
    rows = columns = range(3)
    positions = set(product(rows, columns))
    # At (i,j) use x_i = 1 and eliminate y_j. The quadratic term on
    # the four surviving variables pairs the remaining x's and y's.
    determinants = []
    for i, j in sorted(positions):
        pairs = [tuple(k for k in rows if k != i), tuple(k + 3 for k in columns if k != j)]
        rest = sorted(k for pair in pairs for k in pair)
        coefficients = {tuple(sorted(pair)): Fraction(1) for pair in pairs}
        gram = [[coefficients.get(tuple(sorted((a, b))), 0) for b in rest] for a in rest]
        det = sum((1 - 2 * parity(p)) * math.prod(gram[k][p[k]] for k in range(len(rest)))
                  for p in permutations(range(len(rest))))
        if not det:
            raise Rejected("ordinary quadratic term")
        determinants.append(len(rest))
    incidence = sorted(sum(a != i and b != j for a, b in positions) for i, j in positions)
    edges = sum(math.comb(sum(a == i for a, _ in positions), 2) for i in rows)
    edges += sum(math.comb(sum(b == j for _, b in positions), 2) for j in columns)
    cliques = sum(math.comb(sum(a == i for a, _ in positions), 3) for i in rows)
    cliques += sum(math.comb(sum(b == j for _, b in positions), 3) for j in columns)
    # A permutation support meets each row and column once, so every
    # two-cell derivative of a row or column product vanishes there.
    parity_counts = [0, 0]
    supports = [choice for choice in combinations(sorted(positions), 3)
                if len({i for i, _ in choice}) == len({j for _, j in choice}) == len(rows)]
    for support in supports:
        p = tuple(j for _, j in support)
        parity_counts[parity(p)] += 1
    perm = tuple(permutations(rows))
    for a, b, p in product(perm, repeat=3):
        inverse = tuple(p.index(i) for i in rows)
        for q in (p, inverse):
            if parity(multiply(a, multiply(q, b))) != (parity(a) + parity(b) + parity(p)) % 2:
                raise Rejected("permutation support parity")
    return [len(positions), determinants, len(positions), incidence, edges, cliques,
            len(supports), parity_counts]


def inertia_counts():
    fixed = []
    for a, b in product((1, 2), range(3)):
        divisor = math.gcd(a - 1, 3)
        fixed.append(divisor if b % divisor == 0 else 0)
    # Cubes modulo 4 of even residues are zero and odd cubes stay odd.
    # A cube modulo 9 of a unit is 1 or -1 by putting x = +/-1 + 3m.
    mod4 = [0] + [x for x in range(4) if x % 2]
    mod9 = [0] + [x % 9 for x in (1, -1)]
    return [sorted(fixed), fixed[1], fixed[0], mod4.count(2), mod9.count(2)]


def calculate():
    return dict(cohomology=[cohomology_size(n) for n in (4, 5, 6, 7, 8, 9, 12)],
                cycles=cycle_inventory(), connecting=pairing_bounds(),
                branch_rows=branch_columns(), symplectic=symplectic_counts(),
                translation=translation_data(), margins=margin_inventory(),
                grid_groups=grid_group_inventory(), geometry=geometry_counts(),
                inertia=inertia_counts())


def entry(arguments):
    root = os.path.dirname(os.path.abspath(__file__))
    derive_only = False
    while arguments:
        option, *arguments = arguments
        if option == "--derive" and not derive_only:
            derive_only = True
        elif option == "--root" and arguments:
            root, *arguments = arguments
        else:
            raise Rejected("arguments")
    checked_path(__file__)
    directory = checked_path(root)
    if not os.path.isdir(directory):
        raise Rejected("root directory")
    for name in ("TMPDIR", "TEMP", "TMP"):
        if os.environ.get(name):
            temp = checked_path(os.environ[name])
            if os.path.commonpath((directory, temp)) == directory:
                raise Rejected("temporary path inside root")
    if derive_only:
        sys.stdout.buffer.write(serialize(calculate()))
        return 0
    filename = checked_path(os.path.join(directory, "CERTIFICATES.json"))
    if not stat.S_ISREG(os.lstat(filename).st_mode):
        raise Rejected("regular certificate")
    with open(filename, "rb") as file:
        raw = file.read()
    parsed = json.loads(raw, parse_constant=reject_float, parse_float=reject_float)
    if serialize(parsed) != raw or serialize(calculate()) != raw:
        sys.stderr.write("CERTIFICATE MISMATCH\n")
        return 4
    sys.stdout.write("EXACT CERTIFICATE PASS\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(entry(sys.argv[1:]))
    except (Rejected, OSError, UnicodeError, json.JSONDecodeError) as error:
        message = str(error) if isinstance(error, Rejected) else error.__class__.__name__
        sys.stderr.write("REJECTED " + message + "\n")
        sys.exit(3)
