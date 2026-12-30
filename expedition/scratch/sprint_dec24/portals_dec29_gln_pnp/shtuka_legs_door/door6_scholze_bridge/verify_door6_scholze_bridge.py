"""Finite, exact tests for Door 6. No numerical logarithms or complex floats."""
from fractions import Fraction as Q
from itertools import combinations, product
from bisect import bisect_left, bisect_right


def check(ok, message, *witness):
    if not ok:
        raise ArithmeticError((message, witness))


GRID = (Q(-5, 3), Q(-1), Q(-1, 4), Q(0), Q(2, 5), Q(1), Q(7, 3))


# A noncommutative test group. a+b is a character on upper unitriangular
# matrices with entries (a,b,c) at (12,23,13). These are formal shifts.
def compose(g, h):
    a, b, c = g
    x, y, z = h
    return (a + x, b + y, c + z + a * y)


def inverse(g):
    a, b, c = g
    return (-a, -b, a * b - c)


def v(g):
    return g[0] + g[1]


def shift(d, x):
    return None if x is None else x + d


def first(x):
    return lambda r: x


def second(x):
    return lambda r: shift(r, x)


def act(g, section):
    return lambda r: section(r + v(g))


def flow(t, section):
    return lambda r: shift(t, section(r))


def hecke():
    points = [None, *GRID]
    group = list(product((Q(-1, 2), Q(0), Q(2, 3)), repeat=3))
    unit = (Q(0),) * 3
    identity_cases = 0
    for x, y in product(points, repeat=2):
        for leg in (first, second):
            check((leg(x)(0) == leg(y)(0)) == (x == y), "injective", x, y)
        for r in GRID:
            check((first(x)(r) == second(x)(r)) == (x is None or r == 0),
                  "same-input meeting", x, r)
        if x is not None and y is not None:
            g = (x - y, Q(0), Q(0))
            check(first(x)(0) == act(g, second(y))(0), "unguarded landing", x, y)
    noncommuting = 0
    section = lambda r: r * r + 3 * r - Q(1, 7)
    for g in group:
        check(compose(g, inverse(g)) == compose(inverse(g), g) == unit, "inverse", g)
        for h in group:
            gh = compose(g, h)
            noncommuting += int(gh != compose(h, g))
            check(v(gh) == v(g) + v(h), "cocycle", g, h)
            for r in GRID:
                check(act(gh, section)(r) == act(g, act(h, section))(r)
                      == act(h, act(g, section))(r), "factored composition", g, h, r)
        for r, x in product(GRID, points):
            check(act(g, first(x))(r) == first(x)(r), "first", g, r, x)
            check(act(g, second(x))(r) == second(shift(v(g), x))(r), "second", g, r, x)
            check(act(inverse(g), act(g, section))(r) == section(r), "undo", g, r)
            for t in GRID:
                for leg in (first, second):
                    check(flow(t, leg(x))(r) == leg(shift(t, x))(r), "flow", x, t, r)
                check(flow(t, act(g, section))(r) == act(g, flow(t, section))(r),
                      "commutation", t, r, g)
                identity_cases += 1
    check(noncommuting > 0, "group test too weak")
    print("Hecke OK", identity_cases, "flow cases,", noncommuting, "noncommuting pairs")


def can_move(cuts, c, d):
    return c in cuts and all((not x < c or x < d) and (not c < x or d < x)
                             for x in cuts)


def moved_value(cuts, labels, c, d, r):
    # First update on (c,d], then on (d,c]. Values at cuts are left values.
    a = labels[bisect_left(cuts, c)]
    b = labels[bisect_right(cuts, c)]
    old = labels[bisect_left(cuts, r)]
    updated = a if c < r <= d else old
    return b if d < r <= c else updated


def bands():
    legal = landing = crossing = paths = 0
    for k in range(2, 5):
        labels = (0, *range(1, k), 0)
        for cuts in combinations(GRID, k):
            for c, d in product(cuts, GRID):
                moved = tuple(d if x == c else x for x in cuts)
                ok = can_move(cuts, c, d)
                check(ok == all(x < y for x, y in zip(moved, moved[1:])),
                      "strict order iff guard", cuts, c, d)
                if not ok:
                    if d in cuts:
                        landing += 1
                    else:
                        crossing += 1
                    continue
                legal += 1
                check(len(set(moved)) == k, "lost jump", cuts, c, d)
                endpoints = sorted(set(cuts + moved))
                probes = [endpoints[0] - 1, *endpoints, endpoints[-1] + 1]
                probes.extend((a+b)/2 for a, b in zip(endpoints, endpoints[1:]))
                for r in probes:
                    observed = moved_value(cuts, labels, c, d, r)
                    check(observed == labels[bisect_left(moved, r)], "update", cuts, c, d, r)
                for a, b in product(moved, GRID):
                    if can_move(moved, a, b):
                        final = tuple(b if x == a else x for x in moved)
                        check(final == tuple(sorted(set(final))), "second move", moved, a, b)
                        paths += 1
    check(min(legal, landing, crossing, paths) > 0, "missing guard case")
    print("Bands OK", legal, "legal,", landing, "blocked landings,", crossing,
          "blocked crossings,", paths, "two-step paths")


def neg(x):
    return tuple(-a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def cmul(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def conj(a):
    return (a[0], -a[1])


def turn(x):
    a, b, c, d = x
    return (-b, a, -d, c)


def jmap(x):
    return (*neg(conj(x[2:])), *conj(x[:2]))


def height(x):
    return sum((a*a for a in x), Q(0))


def polar(x, y):
    return (height(add(x, y)) - height(add(x, neg(y)))) / 4


def herm(x, y):
    return (polar(x, y), polar(x, turn(y)))


def linear_algebra():
    vectors = list(product((Q(-2, 3), Q(0), Q(3, 5)), repeat=4))
    pairs = 0
    for x in vectors:
        j = jmap(x)
        check(jmap(j) == neg(x) and jmap(turn(x)) == neg(turn(j)), "J laws", x)
        det = add(cmul(x[:2], j[2:]), neg(cmul(x[2:], j[:2])))
        check(det == (height(x), 0) and ((det == (0, 0)) == (not any(x))), "pair", x)
        check(herm(x, x) == (height(x), 0), "diagonal", x)
        for y in vectors:
            z = herm(x, y)
            check(herm(y, x) == conj(z) and herm(turn(x), y) == (-z[1], z[0]),
                  "Hermitian", x, y)
            check(polar(x, y) == sum(a*b for a, b in zip(x, y, strict=True)), "dot", x, y)
            pairs += 1
    print("Algebra OK", len(vectors), "quaternionic vectors,", pairs, "polarizations")


if __name__ == "__main__":
    hecke()
    bands()
    linear_algebra()
