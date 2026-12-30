"""Exact standalone cross-check of Door 14. Indices in this program start at zero."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def check(truth, message):
    if not truth:
        raise ArithmeticError(message)


I = tuple(range(7))
TRIPLES = tuple(combinations(I, 3))
SPLIT = {(0, 1, 2): 1, (4, 5, 6): 2, (0, 3, 4): 1, (1, 3, 5): 1, (2, 3, 6): 1}
FANO = {(0, 1, 2): 1, (0, 3, 4): 1, (0, 5, 6): 1, (1, 3, 5): 1,
        (1, 4, 6): -1, (2, 3, 6): -1, (2, 4, 5): -1}
WT = ((1, 0), (0, 1), (-1, -1), (0, 0), (-1, 0), (0, -1), (1, 1))
QUERY = ((0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 6), (0, 2, 3),
         (0, 2, 4), (0, 2, 6), (0, 3, 4), (0, 3, 6), (1, 2, 6),
         (1, 3, 6), (1, 5, 6), (2, 3, 6), (2, 5, 6), (3, 5, 6))
E = tuple(tuple(int(i == j) for j in I) for i in I)


def parity(seq):
    return (-1) ** sum(a > b for n, a in enumerate(seq) for b in seq[n + 1:])


def coeff(form, t):
    return parity(t) * form.get(tuple(sorted(t)), 0)


def metric(form):
    # Contract the first and second factors separately in ascending index order.
    # Accumulate disjoint 2+2+3 shuffles. There is no pair factorial here.
    contractions = [[] for _ in I]
    for t, c in form.items():
        for n, i in enumerate(t):
            contractions[i].append((t[:n] + t[n + 1:], (-1) ** n * c))
    def entry(i, j):
        num = 0
        for u, a in contractions[i]:
            for v, b in contractions[j]:
                w = tuple(k for k in I if k not in u and k not in v)
                if w in form:
                    num += a * b * form[w] * parity(u + v + w)
        return Q(num, 6)
    return tuple(tuple(entry(i, j) for j in I) for i in I)


def transpose(m):
    return tuple(zip(*m))


def mm(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col))
                       for col in transpose(b)) for row in a)


def scale(c, m):
    return tuple(tuple(c * x for x in row) for row in m)


def diagonal(xs):
    return tuple(tuple(x * e for e in row) for x, row in zip(xs, E))


def eliminate(m):
    """Reduced row echelon form, pivot columns and signed pivot product."""
    a = [list(map(Q, row)) for row in m]
    pivots, factor = [], Q(1)
    for col in range(len(a[0])):
        i = len(pivots)
        k = next((r for r in range(i, len(a)) if a[r][col]), None)
        if k is None:
            continue
        if k != i:
            a[i], a[k] = a[k], a[i]
            factor = -factor
        h = a[i][col]
        factor *= h
        a[i] = [v / h for v in a[i]]
        for r, row in enumerate(a):
            if r != i and row[col]:
                a[r] = [x - row[col] * y for x, y in zip(row, a[i])]
        pivots.append(col)
    return a, pivots, factor


def det(m):
    _, pivots, d = eliminate(m)
    return d if len(pivots) == len(m) else Q(0)


def pull(m, form):
    result = {}
    for t in TRIPLES:
        c = sum(v * det([[m[i][j] for j in t] for i in s]) for s, v in form.items())
        if c:
            result[t] = c
    return result


def torus(a, b):
    a, b = Q(a), Q(b)
    return (a, b, 1 / (a * b), Q(1), 1 / a, 1 / b, a * b)


def split_checks():
    j = metric(SPLIT)
    check(j == (E[4], E[5], E[6], tuple(-x for x in E[3]), E[0], E[1], E[2]), 'Witt')
    check(transpose(j) == j and det(j) == 1 and mm(j, j) == E, 'determinant')
    change = [list(row) for row in E]
    for i in range(3):
        change[i][i + 4] = change[i + 4][i] = 1
        change[i + 4][i + 4] = -1
    check(det(change) == -8 and mm(mm(transpose(change), j), change) ==
          diagonal((2, 2, 2, -1, -2, -2, -2)), 'signature')
    check(metric(FANO) == E, 'Euclidean convention')
    for a, b in product((Q(-2, 3), Q(1), Q(7, 5)), repeat=2):
        p = diagonal(torus(a, b))
        check(pull(p, SPLIT) == SPLIT and det(p) == 1, 'split torus')
        check(mm(mm(transpose(p), j), p) == j, 'SO')
    for c in (Q(-3, 2), Q(2), Q(0), Q(1)):
        p = [list(row) for row in E]
        p[0][0] = c
        for n in range(23):
            i, k = n % 7, (n + 1 + n % 6) % 7
            p[i] = [x + Q(1 + n % 3, 2) * y for x, y in zip(p[i], p[k])]
        check(det(p) == c, 'shear determinant')
        for f in (SPLIT, FANO):
            check(metric(pull(p, f)) == scale(c, mm(mm(transpose(p), metric(f)), p)),
                  'naturality on rational matrices')
    print('split metric det=1 inertia=(3,4) compact metric=I7 covariance=8/8')


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def lin(form):
    return [[int(i in t) for i in I] for t in form]


def lift(x):
    return tuple(a * x[0] + b * x[1] for a, b in WT)


def root_checks():
    # Compute the 35 x 49 first variation directly, with no preloaded Lie basis.
    entries = tuple(product(I, repeat=2))
    jac = []
    for t in TRIPLES:
        jac.append([sum(coeff(SPLIT, t[:n] + (r,) + t[n + 1:])
                        for n, v in enumerate(t) if v == c) for r, c in entries])
    degrees = [difference(WT[i], WT[j]) for i, j in entries]
    reduced, pivots, _ = eliminate(jac)
    free = sorted(set(range(49)) - set(pivots))
    check(len(pivots) == 35 and len(free) == 14, 'Lie dimension')
    short = set(WT) - {(0, 0)}
    long = {(1, -1), (-1, 1), (2, 1), (-2, -1), (1, 2), (-1, -2)}
    check(Counter(degrees[i] for i in free) == Counter([*short, *long, (0, 0), (0, 0)]),
          'adjoint weights')
    for k in free:
        v = [Q(int(m == k)) for m in range(49)]
        for row, pivot in zip(reduced, pivots):
            v[pivot] = -row[k]
        check(all(not x or degrees[m] == degrees[k] for m, x in enumerate(v)), 'homogeneity')
        check(all(sum(x * y for x, y in zip(v, row)) == 0 for row in jac), 'first variation')
    def inner(u, v):
        return 2 * (u[0] * v[0] + u[1] * v[1]) - u[0] * v[1] - u[1] * v[0]
    def cor(u, v):
        return Q(2 * inner(u, v), inner(v, v))
    simple = ((1, 0), (-1, 1))
    cartan = tuple(tuple(cor(u, v) for v in simple) for u in simple)
    check(cartan == ((2, -1), (-3, 2)), 'Cartan convention')
    roots = short | long
    check(all(inner(u, u) == (2 if u in short else 6) for u in roots), 'lengths')
    def reflect(v):
        return tuple(tuple(u[i] - cor(u, v) * v[i] for i in range(2))
                     for u in ((1, 0), (0, 1)))
    ident = ((1, 0), (0, 1))
    s, h = map(reflect, simple)
    rotation = mm(s, h)
    power, group = ident, set()
    for _ in range(6):
        group.update((power, mm(power, s)))
        power = mm(power, rotation)
    check(power == ident and len(group) == 12 and mm(s, s) == mm(h, h) == ident, 'D6')
    check(all(reflect(v) in group for v in roots), 'all reflections')
    check(all({mm((v,), g)[0] for v in roots} == roots for g in group), 'root action')
    print('Lie rank(Jacobian)=35 nullity=14 weights=2+6+6 Cartan=[[2,-1],[-3,2]] Weyl=12')


def leg_checks():
    check([len(eliminate(lin(f))[1]) for f in (SPLIT, FANO)] == [5, 7], 'diagonal ranks')
    check(len(eliminate(lin(SPLIT) + [[1] * 7])[1]) == 5, 'trace redundancy')
    for a, b in product(range(-4, 5), repeat=2):
        x = lift((a, b))
        check(sum(x) == 0 and all(sum(x[i] for i in t) == 0 for t in SPLIT), 'weights')
        check(tuple(Q(-3, 2) ** k for k in x) == torus(Q(-3, 2) ** a, Q(-3, 2) ** b),
              'Laurent cocharacter')
    bad = (1, -1, 0, 0, 0, 0, 0)
    check(sum(bad) == 0 and pull(diagonal(tuple(Q(2) ** k for k in bad)), SPLIT) != SPLIT,
          'SL7 separation')
    for legs in (((1, 0), (0, 1), (-1, -1)), ((2, -1), (-1, 2), (-1, -1))):
        check(tuple(map(sum, zip(*map(lift, legs)))) == (0,) * 7, 'seven balances')
        for cuts in ((0, 1, 2), (Q(-3, 2), Q(1, 4), Q(9, 2))):
            def band(x):
                return tuple(sum(v[j] for u, v in zip(cuts, legs) if u < x) for j in (0, 1))
            for h in (Q(1, 2), Q(1, 3)):
                walls = sorted({u - d for u in cuts for d in (0, h)})
                probes = walls + [(a + b) / Q(2) for a, b in zip(walls, walls[1:])]
                for x in probes + [walls[0] - 1, walls[-1] + 1]:
                    hit = [v for u, v in zip(cuts, legs) if x <= u < x + h]
                    check(len(hit) <= 1 and difference(band(x + h), band(x)) ==
                          (hit[0] if hit else (0, 0)), 'half-open windows')
    print('diagonal ranks compact=0 split=2 codimension in SL7=4 closed triangles=2')


def orbit_checks():
    sectors = {1: Counter(), -1: Counter()}
    masks = tuple(product((-1, 1), repeat=7))
    signs = [prod(s) for s in masks]
    factors = {t: tuple(prod(s[i] for i in t) for s in masks) for t in TRIPLES}
    stabilizer = Counter()
    for p in permutations(I):
        eps = parity(p)
        data = [(t, coeff(FANO, tuple(p[i] for i in t))) for t in TRIPLES]
        line = [(t, c) for t, c in data if c]
        support = tuple(t for t, _ in line)
        columns = [tuple(c * a for a in factors[t]) for t, c in line]
        for d, values in zip(signs, zip(*columns)):
            sectors[eps * d][support, values] += 1
            if support == tuple(FANO) and values == tuple(FANO.values()):
                check(eps * d == 1, 'orientation of a stabilizer')
                stabilizer[p] += 1
    check(len(stabilizer) == 168 and set(stabilizer.values()) == {8}, 'signed stabilizers')
    check(not (sectors[1].keys() & sectors[-1].keys()), 'orientation disjointness')
    for d, counts in sectors.items():
        check(sum(counts.values()) == 322560 and len(counts) == 240 and
              set(counts.values()) == {1344}, 'sector multiplicities')
        for support, values in counts:
            check(metric(dict(zip(support, values))) == scale(d, E), 'metric per form')
    print('O signed=645120 orbit=480 SO signed=322560 orbit=240 stabilizer=168*8=1344')
    print('metrics +I7=240 -I7=240')
    by_support = defaultdict(list)
    words = set()
    for support, values in sectors[1]:
        f = dict(zip(support, values))
        word = tuple(f.get(t, 0) for t in QUERY)
        words.add(word)
        by_support[support].append(word)
    frequencies = Counter(t for s in by_support for t in s)
    check(len(by_support) == 30 and all(len(rows) == 8 for rows in by_support.values()), 'blocks')
    check(set(frequencies) == set(TRIPLES) and set(frequencies.values()) == {6}, 'incidences')
    check(len(words) == 240 and len(QUERY) == 15, 'tomography uniqueness')
    check(all(len(set(s) & set(QUERY)) == 3 for s in by_support), 'sharpness at each support')
    lower = sum((len(group) - 1).bit_length() for group in by_support.values())
    check(14 * max(frequencies.values()) < lower == 15 * 6, 'minimality')
    print('30 supports x 8 signs incidence=6 signature count=240 minimum fixed queries=15')
    print('one-based queries', ' '.join(''.join(str(i + 1) for i in t) for t in QUERY))


def bridge_checks():
    def gram(a, b, c, d):
        return (a * a + c * c, a * b + c * d, b * b + d * d, a * d - b * c)
    def kernel(a, b, c, d):
        return sum((a * x + b * y) % 5 == (c * x + d * y) % 5 == 0
                   for x, y in product(range(5), repeat=2))
    a, b = (5, 0, 0, 5), (3, -4, 4, 3)
    check(gram(*a) == gram(*b) and (kernel(*a), kernel(*b)) == (25, 5), 'Door 7')
    check({kernel(*m) for m in product(range(5), repeat=4)} == {1, 5, 25}, 'kernel range')
    check([coeff(FANO, t) * s for t, s in (((0, 3, 4), 1), ((0, 3, 4), -1),
                                           ((0, 1, 4), -1))] == [1, -1, 0], 'cubic readout')
    print('Door 7 kernel=25,5,1 cubic 145=+1,-1,0')


if __name__ == '__main__':
    split_checks()
    root_checks()
    leg_checks()
    orbit_checks()
    bridge_checks()
    print('PASS')
