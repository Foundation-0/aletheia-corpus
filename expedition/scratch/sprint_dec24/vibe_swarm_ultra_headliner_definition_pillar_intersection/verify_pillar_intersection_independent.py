"""Exact finite checks of separation, scale synchronisation and energy loss.

Only the mathematical specifications are inputs. No files or external data are
read. A cell is (rank, floor, aggregated energy, budget), in that order.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def require(condition, label):
    if not condition:
        raise ValueError(label)


def faults(prefix, period, different):
    """All natural scales, represented by a finite prefix then a nonempty loop."""
    require(period, "empty period")
    bad = set()
    if different and not any(row[0] for row in period):
        bad.add(1)
    for rank, floor, energy, budget in prefix + period:
        require(type(rank) is int and rank >= 0, "invalid rank")
        require(all(type(z) in (int, Q) for z in (floor, energy, budget)),
                "inexact cell")
        if rank and floor > energy:
            bad.add(2)
        if rank and energy > budget:
            bad.add(3)
    if different and any(f <= b for _, f, _, b in period):
        bad.add(4)
    return frozenset(bad)


def independence():
    # Both points are admissible. Test the complete ordered square each time.
    for missing, row in enumerate(((0, 1, 0, 0), (1, 1, 0, 0),
                                   (1, 1, 1, 0), (1, 1, 1, 1)), 1):
        for a, b in product((False, True), repeat=2):
            actual = row if a != b else (0, *row[1:])
            require(faults((), (actual,), a != b) == ({missing} if a != b else set()),
                    "wrong deletion witness")
    cells = tuple(product(range(2), repeat=4))
    tally = Counter(faults((initial,), (even, odd), True)
                    for initial, even, odd in product(cells, repeat=3))
    require(tally[frozenset()] == 0, "a distinct pair survived")
    counts = tuple(tally[frozenset([i])] for i in range(1, 5))
    # A good prefix has 8 inactive or 4 ordered active cells. If one
    # comparison is omitted this becomes 8 + 6. Count compatible loops.
    require(counts == (12 * 4, 14 * (9 - 4), 14 * (9 - 4), 12 * (144 - 64)),
            "wrong single-failure census")
    live, gap = (1, 2, 2, 2), (0, 2, 0, 1)
    require(faults((), (live, gap), True) == {4}, "alternating supports")
    require(faults((live,), (gap,), True) == {1}, "early detection only")
    require(faults(((1, 1, 1, 1),), ((0, 1, 1, 0),), True) == {1},
            "single detection witness")
    require(faults(((1, 3, 1, 1),), (gap,), True) == {1, 2},
            "discarded a prefix comparison")
    return counts


def order_test():
    # A bad constant active cell on three labels is exactly a missing
    # composite. Reflexivity, antisymmetry and totality play no part.
    edges = tuple(product(range(3), repeat=2))
    good = 0
    for bits in product(range(2), repeat=len(edges)):
        rel = {edge for edge, on in zip(edges, bits) if on}
        square = {(a, d) for a, b in rel for c, d in rel if b == c}
        surviving = any((a, b) in rel and (b, c) in rel and (a, c) not in rel
                        for a, b, c in product(range(3), repeat=3))
        require(surviving == bool(square - rel), "transitivity detector")
        good += int(not surviving)
    require(good == 171, "three-label relations")
    return good


def screen(points, accepts, measure):
    """Compare the independently specified equations with the four tests.

    On the ambient set we expect every distinct pair to fail comparison
    with the budget. The equations must entail that comparison on solutions.
    """
    survivors = tuple(p for p in points if accepts(p))
    rejected = 0
    for x, y in product(points, repeat=2):
        cell = measure(x, y)
        bad = faults((), (cell,), x != y)
        if accepts(x) and accepts(y):
            require(not bad, "equation failed to supply a hypothesis")
        if x != y:
            require(bad == {3}, "an ambient alternative escaped separation")
            rejected += 1
        else:
            require(not bad, "self comparison")
    require(rejected and len(survivors) == 1, "empty or ambiguous fixture")
    return survivors[0], rejected


def height_bounds():
    # A finite excess over a threshold for a height and a radical.
    # The two local losses sum to (d - 3000) * excess. With d = 6144,
    # the threshold for d*(height - radical) <= 3000*height is 256/131
    # when radical = 1. Here equality is the boundary, not a strict bound.
    d = 512 * (9 + 3)
    threshold = Q(d, d - 3000)
    require(threshold == Q(256, 131), "slope rearrangement")
    heights_grid = tuple(threshold + Q(i, 17) for i in range(7))

    def losses(x, y):
        h = abs(x - y)
        terms = (Q(2, 7) * (d - 3000) * h, Q(5, 7) * (d - 3000) * h)
        return int(h > 0), (d - 3000) * h, sum(terms), 0

    sol, rejected = screen(heights_grid, lambda h: d * (h - 1) <= 3000 * h, losses)
    require(sol == threshold, "slope boundary")
    # Linear sections a+b*t. Two evaluations separate all sections, one
    # does not. They model a local height test, with no geometric deduction.
    grid = tuple(product((Q(-1, 3), Q(0), Q(1, 3)), repeat=2))

    def readings(p):
        a, b = p
        return a - b, a + b

    def local(x, y):
        u, v = (s - t for s, t in zip(readings(x), readings(y)))
        mass = sum(abs(s - t) for s, t in zip(x, y))
        return int(u != 0) + int(v != 0), mass, abs(u) + abs(v), 0

    section, count = screen(grid, lambda p: readings(p) == (0, 0), local)
    require(section == (0, 0) and sum(readings(p)[0] == 0 for p in grid) == 3,
            "missing local observation")
    # Fixed additive loss versus proportional error under amplification.
    for h in heights_grid[1:]:
        excess = h - threshold
        n = 1 + Q(1) // excess
        require((n - 1) * excess <= 1 < n * excess, "wrong first crossing")
        require(faults((), ((1, excess, excess, excess),), True) == {4},
                "proportional error")
    return rejected + count


def geometric_limits():
    # Removing the truncated count is valid only with the local comparison.
    values = (Q(0), Q(2, 5), Q(4, 5), Q(6, 5))
    strict = 0
    violations = 0
    for proximity, count, divisor, canonical, allowance in product(values, repeat=5):
        if canonical + divisor <= count + allowance:
            if proximity + count <= divisor:
                require(proximity + canonical <= allowance, "truncation direction")
                strict += int(proximity + canonical < allowance)
            elif proximity + canonical > allowance:
                violations += 1
    require(strict > 0 and violations > 0, "inadequate truncation sample")
    # The polar part of a two by two determinant is affine in t when
    # the residue is an outer product. An invertible residue defeats this.
    def polar(t, a, b, c, d):
        return (1 + t * a) * (1 + t * d) - t * t * b * c

    for u, v, s, t in product(values, repeat=4):
        row = (u * s, u * t, v * s, v * t)
        require(polar(2, *row) - 2 * polar(1, *row) + polar(0, *row) == 0,
                "double pole from rank one")
    require(polar(2, 1, 0, 0, 1) - 2 * polar(1, 1, 0, 0, 1) + 1 == 2,
            "missing double pole")
    # A finite closure system, with dimension equal to cardinality minus one.
    # Optimality tests every proper enlargement inside the designated set.
    whole = frozenset(range(4))
    top = whole - {3}
    special = (frozenset(), frozenset([0]), frozenset([1]), whole)
    sets = [frozenset(w) for n in range(1, 4) for w in combinations(sorted(top), n)]
    defect = {w: len(whole.intersection(*(t for t in special if w <= t))) - len(w)
              for w in sets}
    optimal = {w for w in sets if all(defect[w] < defect[v] for v in sets if w < v)}
    require(optimal == {special[1], special[2], top}, "optimality is not uniqueness")
    return len(optimal)


def restricted_energies():
    grid = tuple(product((Q(-2, 5), Q(0), Q(1, 2)), repeat=2))

    def ambient(v):
        return sum(c * c for c in v) - sum(v) ** 2

    def primitive(p, q):
        a, b = (s - t for s, t in zip(p, q))
        v = (a, b, -a - b)
        floor = a * a + b * b
        energy = ambient(v)
        require(energy - floor == (a + b) ** 2, "primitive minor")
        return int(bool(floor)), floor, energy, floor / 3

    def unrestricted(t, a, b):
        return -3 * t * t + 2 * t * (2 * a + b) + (a + b) ** 2 + b * b

    def schur(p, q):
        a, b = (s - t for s, t in zip(p, q))
        # Eliminate a negative direction by imposing -3*t + 2*a + b = 0.
        t = (2 * a + b) / 3
        energy = unrestricted(t, a, b)
        require(unrestricted(t + 1, a, b) == energy - 3, "wrong pivot sign")
        norm = a * a + b * b
        floor = Q(2, 3) * norm
        require(energy - floor == Q(5, 3) * (a + b) ** 2, "Schur residual")
        return int(bool(norm)), floor, energy, norm / 2

    def solution(p):
        a, b = p
        return 2 * a + b == 0 and a + 2 * b == 0

    def constrained(p):
        a, b = p
        t = (2 * a + b) / 3
        return 2 * t + a + b == 0 and t + a + 2 * b == 0

    require(ambient((1, 1, 1)) < 0, "lost the negative direction")
    require(unrestricted(1, 0, 0) < 0, "ungauged negative direction")
    p, first = screen(grid, solution, primitive)
    q, second = screen(grid, constrained, schur)
    require(p == q == (0, 0), "unexpected kernel")
    # The ambient form is nonsingular, but the restriction to span(e1)
    # is zero. Ambient nondegeneracy cannot replace complementary tests.
    require(ambient((1, 0, 0)) == 0 and ambient((1, 1, 0)) != 0,
            "isotropic subspace")
    return first + second


def ball():
    # Frozen derivative Newton step for f(x)=x-x^2/2-15/128 at zero.
    radius = Q(1, 4)
    offset = Q(15, 128)

    def step(x):
        return offset + x * x / 2

    require(step(radius) == Q(19, 128) < radius < 1, "ball bound")
    grid = tuple(Q(i, 32) for i in range(-8, 9))

    def distance(x, y):
        d = abs(x - y)
        b = abs(step(x) - step(y))
        require(b == d * abs(x + y) / 2 and b <= radius * d, "secant bound")
        return int(d > 0), d, d, b

    root, count = screen(grid, lambda x: step(x) == x, distance)
    other = Q(15, 8)
    require(root == Q(1, 8) and step(other) == other > radius, "local scope")
    require(faults((), ((1, other - root, other - root, step(other) - step(root)),),
                   True) == {4}, "extension outside the ball")
    return count


def dissipation():
    # Two input states and a three-state target. Allow all target maps,
    # including non-bijections, and every encoding, including collisions.
    src = (0, 1)
    dst = (0, 1, 2)
    seen = Counter()
    inverse_tests = Counter()
    for s in product(src, repeat=2):
        if s[1] >= 1:
            continue
        for u, j, value in product(product(dst, repeat=3), product(dst, repeat=2),
                                   product(src, repeat=3)):
            laws = (all(j[s[x]] == u[j[x]] for x in src),
                    all(value[j[x]] == x for x in src),
                    all(value[u[z]] == value[z] for z in dst))
            seen[laws] += 1
            if laws[0] and laws[1]:
                for undo in product(dst, repeat=3):
                    left = all(undo[u[j[x]]] == j[x] for x in src)
                    bounded = all(value[undo[z]] <= value[z] for z in dst)
                    inverse_tests[left, bounded] += 1
    require(sum(seen.values()) == 3888 and not seen[(True, True, True)],
            "strict loss transferred")
    for missing in range(3):
        require(seen[tuple(i != missing for i in range(3))] > 0, "unnecessary transfer law")
    require(not inverse_tests[True, True] and inverse_tests[True, False] > 0
            and inverse_tests[False, True] > 0, "left inverse obstruction")
    # Multiplication by 1/2 is invertible over the rationals. Its inverse
    # expands distances. A reversible lift can also forget the energy law.
    grid = tuple(Q(i, 11) for i in range(-4, 5))
    for x, y in product(grid, repeat=2):
        sx, sy = x / 2, y / 2
        require((2 * sx, 2 * sy) == (x, y), "left inverse")
        require(((2 * x) / 2, (2 * y) / 2) == (x, y), "right inverse")
        if x != 0:
            require(sx ** 2 < x ** 2 == (2 * sx) ** 2, "energy loss")
        if x != y:
            require(abs(sx - sy) < abs(x - y) == abs(-x + y), "isometry")
    for k in range(1, 10):
        weight = Q(1, 2 ** (k * k))
        require(0 < weight < 1 and 1 / weight >= 2 ** k, "shear multiplier")
    return sum(seen.values()), sum(inverse_tests.values())


def main():
    print("Single failures in 4096 scale streams:", *independence())
    print("Transitive relations among 512:", order_test())
    print("Distinct ordered pairs excluded by height and evaluation tests:", height_bounds())
    print("Truncation and pole checks passed. Optimal subsets:", geometric_limits())
    print("Distinct ordered pairs excluded by primitive and Schur tests:", restricted_energies())
    print("Distinct ordered pairs excluded within the Newton ball:", ball())
    lifts, reverse = dissipation()
    print("Strict loss tests for conserved lifts and bounded left inverses:", lifts, reverse)
    print("PASS: exact finite examples and obstructions only")


if __name__ == "__main__":
    main()
