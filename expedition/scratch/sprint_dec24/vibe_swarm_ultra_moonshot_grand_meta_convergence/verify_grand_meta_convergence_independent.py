#!/usr/bin/env python3
"""Independent finite witnesses. No files, local imports, or numerical solvers."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod


def demand(ok, clue):
    if not ok:
        raise ArithmeticError(clue)


def tr(a):
    width = len(a[0])
    demand(all(len(row) == width for row in a), "rectangular array")
    return tuple(tuple(row[j] for row in a) for j in range(width))


def dot(x, y):
    demand(len(x) == len(y), "dot product dimension")
    return sum(x[i]*y[i] for i in range(len(x)))


def act(a, x):
    return tuple(dot(row, x) for row in a)


def mul(a, b):
    return tr(tuple(act(a, x) for x in tr(b)))


def diag(*xs):
    return tuple(tuple(t if j == i else 0 for j, t in enumerate(xs)) for i in range(len(xs)))


def unit(n):
    return tuple((0,)*i + (1,) + (0,)*(n-i-1) for i in range(n))


def scale(c, a):
    return tuple(tuple(c * v for v in row) for row in a)


def sub(a, b):
    return tuple(tuple(s - t for s, t in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def beside(a, b):
    return tuple(u + v for u, v in zip(a, b, strict=True))


def gram(a):
    columns = tr(a)
    return tuple(tuple(dot(x, y) for y in columns) for x in columns)


def inertia(a):
    """Newton sums of det(t I + a). All roots real, so sign changes are exact."""
    demand(tr(a) == a, "symmetric input")
    traces = []
    coefficients = [1]
    power = unit(len(a))
    for k in range(1, len(a) + 1):
        power = mul(power, a)
        traces.append(sum(row[i] for i, row in enumerate(power)))
        coefficients.append(Q(sum((-1)**j * t * coefficients[k-1-j]
                                  for j, t in enumerate(traces)), k))
    signs = [v > 0 for v in coefficients if v]
    neg = sum(s != t for s, t in zip(signs, signs[1:]))
    null = 0
    while not coefficients[-1-null]:
        null += 1
    return neg, null, len(a) - neg - null


def rank(a, prime=0):
    """Column span by primitive integral relations, optionally modulo a prime."""
    basis = {}
    for col in tr(a):
        den = prod(Q(v).denominator for v in col)
        v = [int(t * den) for t in col]
        while True:
            if prime:
                v = [t % prime for t in v]
            start = next((i for i, t in enumerate(v) if t), None)
            if start is None:
                break
            if start not in basis:
                basis[start] = v
                break
            u = basis[start]
            v = [u[start] * x - v[start] * y for x, y in zip(v, u)]
            if not prime:
                divisor = gcd(*v) or 1
                v = [t // divisor for t in v]
    return len(basis)


def hidden(p, r):
    # Rank of r restricted to the invisible inputs, computed without a kernel basis.
    return rank(p + r) - rank(p)


def loss(p, r, a, d):
    e = sub(unit(len(p)), gram(a))
    f = sub(unit(len(r)), gram(tr(d)))
    return inertia(beside(mul(tr(p), mul(e, p)), tr(r)) + beside(r, f))[0]


def triangle(a, b, d):
    return beside(a, tuple((0,) * len(d[0]) for _ in a)) + beside(b, d)


def cap(t):
    return inertia(sub(unit(len(t[0])), gram(t)))


def interpolation():
    # Generate extremizers from independent scalar channels, then shear the
    # common input, rotate X and Y separately and compare the coupled form.
    eye = unit(2)
    zero = diag(0, 0)
    frozen = diag(1, 0)
    demand(loss(eye, eye, frozen, frozen) == 1, "singular lost coordinate")
    demand(loss(eye, diag(0, 1), frozen, frozen) == 0, "singular contact")
    demand(inertia(((0, 2), (2, 0))) == (1, 0, 1), "isotropic axes")
    v = ((Q(3, 5), Q(-4, 5)), (Q(4, 5), Q(3, 5)))
    w = tr(v)
    shear = ((1, 3), (2, 5))
    # Each entry describes p, target, a and d. Include both kinds of singularity.
    channels = ((1, 1, 1, 1), (1, 0, 1, 1), (0, 1, 0, 0), (0, 0, 0, 1),
                (2, 1, 0, 0), (1, -1, 0, 0), (1, 2, 0, 0),
                (25, 12, Q(3, 5), Q(4, 5)), (25, 13, Q(3, 5), Q(4, 5)),
                (1, 1, 1, 0), (1, 1, 0, 1))
    count = 0
    for pair in product(channels, repeat=2):
        p0, r0, a0, d0 = (diag(*col) for col in tr(pair))
        p, r = mul(v, mul(p0, shear)), mul(w, mul(r0, shear))
        a, d = mul(a0, tr(v)), mul(w, d0)
        viable = [i for i, (x, y, s, t) in enumerate(pair)
                  if y and y*y <= x*x*(1-s*s)*(1-t*t)]
        missing = loss(p, r, a, d)
        demand(missing == rank(r) - len(viable), ("inertia", pair))
        for budget in range(3):
            gains = [Q(y, x) if i in viable[:budget] else 0
                     for i, (x, y, _, _) in enumerate(pair)]
            b = mul(w, mul(diag(*gains), tr(v)))
            demand(rank(b) <= budget and cap(triangle(a, b, d))[0] == 0, "completion")
            achieved = rank(sub(r, mul(b, p)))
            demand(achieved == max(missing, rank(r)-budget), ("rank budget", pair, budget))
            count += 1
    # A mixed direction must be retained. Neither standard axis is safe.
    p = ((1, 1),)
    r = ((2, -2),)
    z = ((0,),)
    demand(loss(p, r, z, z) == hidden(p, r) == 1, "oblique")
    demand(act(r, (1, 1)) == (0,) and act(p, (1, -1)) == (0,), "subspaces")
    # Kernel recovery alone misses large gain. Append one unrestricted scalar.
    r = diag(2, 1)
    extra = ((2, 0),)
    demand(hidden(eye, r) == 0 and loss(eye, r, zero, zero) == 1, "gain only")
    demand(loss(eye + extra, r, diag(0, 0, 0), zero) == 0, "one new probe")
    demand(loss(eye + ((1, 0),), r, diag(0, 0, 0), zero) == 1, "weak probe")
    demand(loss(eye + ((0, 2),), r, diag(0, 0, 0), zero) == 1, "wrong direction")
    decoder = ((0, 0, 1), (0, 1, 0))
    demand(cap(decoder)[0] == 0 and mul(decoder, eye + extra) == r and rank(r) > 1,
           "rank shortage remains")
    demand(loss(eye, eye, eye, eye) == 2, "both defects vanish")
    for d, bad in ((((0, 1), (0, 0)), 1), (((0, 0), (1, 0)), 0)):
        demand(loss(eye, frozen, zero, d) == cap(triangle(zero, frozen, d))[0] == bad,
               "non-normal output block")
    # A rectangular D sees the output side. Even for a square D, using D*D
    # on that side gives the wrong decision for the same requested column.
    z = ((0,),)
    point = ((1,),)
    target = ((1,), (0,))
    d = ((0, 1), (0, 0))
    for residual, failures in ((d, 1), (tr(d), 0), (((0,), (1,)), 0)):
        demand(loss(point, target, z, residual) == failures and
               cap(triangle(z, target, residual))[0] == failures, "output orientation")
    # Hidden and amplified directions can both require repair. A single probe
    # leaves a nonzero kernel inside a negative definite two-plane.
    r = diag(1, 2)
    demand(hidden(diag(0, 1), r) == 1, "one hidden axis")
    demand(loss(diag(0, 1), r, zero, zero) == 2, "two missing probes")
    demand(loss(diag(0, 1) + r, r, diag(0, 0, 0, 0), zero) == 0, "two suffice")
    demand(cap(diag(2, 2))[0] == 2, "positive determinant can hide two losses")
    print(f"Interpolation | {count} rotated rank budgets, singular faces, scalar repair")


def common_decoder():
    shared = ((1, 1),)
    for target, missed in ((((1, 0),), 1), (shared, 0)):
        demand(hidden(shared, target) == loss(shared, target, ((0,),), ((0,),)) ==
               rank(sub(target, shared)) == missed, "rectangular interpolation")
    # Enumerate the common last product W and all 2-square coefficient tests.
    for field, labels, cost in ((2, (1, -1), 1), (3, (1, -1), 2), (3, (1, 1), 1)):
        matrices = [((a, b), (c, d)) for a, b, c, d in product(range(field), repeat=4)]
        ranks = {m: rank(m, field) for m in matrices}

        def shifted(x, y, t):
            return tuple(tuple((a + t*b) % field for a, b in zip(row, other))
                         for row, other in zip(x, y))

        best = min(max(ranks[shifted(m, unit(2), -t)] for t in (0,) + labels)
                   for m in matrices)
        demand(best == cost, ("common cost", labels, field))
        for x, y in product(matrices, repeat=2):
            source = ranks[x] + ranks[y] + ranks[shifted(x, y, 1)]
            demand(2*ranks[shifted(x, y, labels[1])] <= source, "coefficient bound")
    # Rational rank-one feasibility would require det W = det(W-I) =
    # det(W+I) = 0. The last two determinants sum to 2 + 2 det W.
    for u, v, s, t in product(range(-2, 3), repeat=4):
        poly = lambda a: (u-a)*(t-a) - v*s
        demand(poly(1) + poly(-1) - 2*poly(0) == 2, "three labels")
    # Concatenate the active columns of the two slices for one fixed encoder.
    encoder = ((1, 0), (1, 0), (0, 1))
    both = beside(mul(diag(1, 0, 1), encoder), mul(diag(0, 1, 1), encoder))
    demand(hidden(both, beside(unit(2), unit(2))) == 0, "coincident")
    demand(hidden(both, beside(unit(2), diag(-1, -1))) == 1, "incompatible")
    print("Curve I | common decoder, field collapse and coefficient controls")


def finite_flags():
    eye = unit(2)
    for tests, missed in ((((1, 0),), 1), (eye, 0)):
        for f in (eye, ((1, 2, 0), (0, 0, 1))):
            demand(hidden(mul(tests, f), f) == missed, "restricted image quotient")
    embed = ((1,), (0,))
    demand(hidden(mul(((1, 0),), embed), embed) == 0 and rank(embed) < 2,
           "surjectivity is separate")

    def counts(rows):
        balanced = valid = 0
        limit = sum(max(0, *row) for row in rows)
        box = tuple(product(range(limit+1), repeat=len(rows[0])))
        origin = box[0]
        observations = []
        for arrangement in product(*(set(permutations(row)) for row in rows)):
            columns = tr(arrangement)
            # Propagate the whole basis and observe the final origin coefficient.
            paths = dict(zip(box, box))
            for step in arrangement:
                paths = {start: tuple(x+y for x, y in zip(h, step))
                         for start, h in paths.items()}
                paths = {start: h for start, h in paths.items() if min(h) >= 0 and max(h) <= limit}
            demand(len(set(paths.values())) == len(paths), "partial injection")
            observations.append(tuple(int(paths.get(h) == origin) for h in box))
            if all(sum(c) == 0 for c in columns):
                balanced += 1
                valid += int(all(sum(c[:i]) >= 0 for c in columns for i in range(1, len(c))))
        # Independent assignment slots. Bad arrays must cost one rank each,
        # even when a different initial state can reach the origin.
        def direct_sum(blocks):
            return tuple(tuple(x if i == j else 0 for j in range(len(blocks)) for x in row)
                         for i, row in enumerate(blocks))

        targets = [tuple(int(h == origin) for h in box)] * len(observations)
        demand(sum(row[0] for row in observations) == valid, "vacuum coefficient")
        demand(hidden(direct_sum(observations), direct_sum(targets)) ==
               len(observations)-valid, "bad assignment count")
        return balanced, valid

    head = ((0, 2), (-1, 1))
    demand(counts(head + ((-2, 0),)) == (0, 0), "parity")
    demand(counts(head + ((-1, -1),)) == (2, 2), "repaired columns")
    total, valid = counts(((0, 1), (-2, 2), (-1, 1), (-1, 0)))
    demand(total > 0 == valid, "endpoint alone")
    demand(counts(((1,), (-1,))) == (1, 1) and counts(((-1,), (1,))) == (1, 0),
           "same total in reverse")
    demand(counts(((1,), (-2,), (1,), (-1,))) == (0, 0), "only a different state returns")
    demand(counts(((-1,), (1,), (-1,))) == (0, 0), "nonzero row misses the origin")
    print("Flags | image vs target, parity, prefix and closed columns")


def moments():
    probes = ((1, 1), (0, 1))
    demand(hidden(probes[:1], unit(2)) == 1 and hidden(probes, unit(2)) == 0,
           "zeroth moment only")
    for axis, v, masses in (((0, 0, 1), (1, 0, 0), (0, 1)),
                            ((Q(3, 5), 0, Q(4, 5)), (1, 0, 0), (Q(9, 25), Q(16, 25))),
                            ((1, 0, 0), (1, Q(1, 2), Q(1, 3)), (1, Q(13, 36))),
                            ((0, 1, 0), (1, Q(1, 2), Q(1, 3)), (Q(1, 4), Q(10, 9)))):
        a, b, c = axis
        j = ((0, -c, b), (c, 0, -a), (-b, a, 0))
        demand(dot(axis, axis) == 1 and tr(j) == scale(-1, j), "skew generator")
        demand(act(probes, masses) == (dot(v, v), dot(act(j, v), act(j, v))), "masses")
        y = v
        for k in range(9):
            demand(dot(y, y) == (sum(masses) if k == 0 else masses[1]), "speed squares")
            demand(dot(v, y) == (0 if k % 2 else (-1)**(k//2)*dot(v, v if k == 0
                   else act(gram(j), v))), "even moments")
            y = act(j, y)
    print("Marked skew actions | fixed speeds, two distinct mass pairs per experiment")


def graphs():
    # Test all seed subsets, ignoring orientation and diagonal loops. Compare
    # the incidence quotient with the dimension detected by binary cuts.
    for n in (3, 4):
        edges = tuple(combinations(range(n), 2))
        atoms = ((0, 1), (n-2, n-1))

        def color(i, j):
            pair = (min(i, j), max(i, j))
            return (0 if i == j else 1 if pair == atoms[0] else 2 if pair == atoms[1] else 3)

        def gradient(pairs):
            return tuple(tuple(int(v == i) - int(v == j) for v in range(n)) for i, j in pairs)

        maps = [g for g in product(range(n), repeat=n)
                if all(color(g[i], g[j]) & ~color(i, j) == 0 for i, j in edges)]
        demand(all(not color(i, k) & ~(color(i, j) | color(j, k))
                   for i, j, k in product(range(n), repeat=3)), "join triangle")
        bad = []
        for size in range(len(edges)+1):
            for seeds in combinations(edges, size):
                level = 0
                marked = {(0, 0)}
                for i, j in seeds:
                    level |= color(i, j)
                    marked.update((g[i], g[j]) for g in maps)
                required = [(0, 0)] + [(i, j) for i, j in edges if not color(i, j) & ~level]
                deficiency = hidden(gradient(sorted(marked)), gradient(required))
                cuts = [x for x in product((0, 1), repeat=n) if all(x[i] == x[j] for i, j in marked)]
                good = [x for x in cuts if all(x[i] == x[j] for i, j in required)]
                demand(len(cuts) == len(good) * (2**deficiency), "gradient quotient")
                if deficiency:
                    bad.append((seeds, deficiency))
        demand(bad == ([] if n == 3 else [(atoms, 1)]), "Boolean seed sets")
        print(f"Graph {n} | {len(maps)} placements, {2**len(edges)} seed sets, {len(bad)} failures")
    p = ((1, -1, 0), (0, 1, -1))
    r = ((1, 0, -1),)
    demand(hidden(p, r) == 0 and mul(((1, 1),), p) == r, "path decoder")
    demand(sub(scale(2, gram(p)), gram(r)) == gram(((1, -2, 1),)), "path cap")
    for squared in (Q(199, 100), 2, Q(201, 100)):
        demand(inertia(sub(scale(squared, gram(p)), gram(r)))[0] == int(squared < 2),
               "path sharpness")


def choi():
    # Integer data of DimensionTenPair, unscaled symmetric coordinates.
    blocks = (
        ((6,0,0,0), (0,6,0,0), (0,0,6,0), (0,0,0,6), (0,0,0,0), (0,0,0,0)),
        ((-12,0,0,0), (0,-6,0,0), (0,0,6,0), (0,0,0,12), (-6,0,6,6), (-6,-6,6,0)),
        ((0,6,-2,0), (6,6,0,2), (-2,0,10,0), (0,2,0,24), (0,0,0,6), (0,-6,6,-6)),
        ((0,0,-4,-3), (0,-2,-3,-4), (-4,-3,11,6), (-3,-4,6,25), (6,6,0,0), (0,-6,6,6)))
    pairs = tuple(combinations(range(4), 2))
    sym = tuple(combinations_with_replacement(range(4), 2))

    def exterior(i, j, s, t):
        return tuple(blocks[i][s][a]*blocks[j][t][b] - blocks[i][s][b]*blocks[j][t][a]
                     for a, b in pairs)

    # Polarize exterior coordinates, then take the complementary pairing
    # by permutation sign. Each matrix is stored as ten six-vectors.
    matrices = [tuple(tuple(sum(entries) for entries in zip(*(exterior(i, j, s, t)
                      for i, j in set(permutations(ij))))) for ij in sym)
                for s, t in combinations(range(6), 2)]
    h = tuple(tuple((-1)**(i+j-1) if {i, j}.isdisjoint(kl) else 0 for kl in pairs)
              for i, j in pairs)
    demand(mul(h, h) == unit(6) and tr(h) == h, "complement")
    for middle, wanted in ((h, 80), (unit(6), 100)):
        left = [mul(x, middle) for x in matrices]
        table = tuple(tuple(dot(a, b) for a in x for b in y)
                      for x, y in product(left, matrices))
        demand(rank(table, 5) == rank(table) == wanted, "Choi span")
    print("Choi | 225 by 100, rational and mod 5 ranks 80 vs 100")


def probes():
    def row(t):
        return tuple(t**j for j in range(10))

    def polynomial(roots):
        co = (1,)
        for z in roots:
            co = tuple(a - z*b for a, b in zip((0,) + co, co + (0,)))
        return co

    # A real full-spark model. For fixed u, rows scaled by u(t) test v.
    u = polynomial(range(1, 10))
    v = polynomial(range(10, 19))
    for nodes, free in ((tuple(range(1, 19)), 1), (tuple(range(1, 20)), 0),
                        (tuple(range(1, 19)) + (18,), 1)):
        p = tuple(tuple(dot(row(t), u)*z for z in row(t)) for t in nodes)
        demand(hidden(p, unit(10)) == free, "slice dimension")
        demand((not any(act(p, v))) == bool(free), "complement factor")
    # Enumerate ordered zero sets on the first 18 nodes. Neither ninth-degree
    # factor can also vanish at 19. Every ordered pair occurs exactly once.
    nodes = frozenset(range(1, 19))
    count = 0
    for left in combinations(sorted(nodes), 9):
        right = nodes.difference(left)
        demand(len(right) == 9 and prod(19-i for i in left)*prod(19-i for i in right)
               == factorial(18), "nineteenth test")
        count += 1
    # The aligned moment curve has only 19 independent quadratic products.
    tests = tuple(tuple(a*b for a in row(t) for b in row(t)) for t in range(1, 21))
    demand(rank(tests) == 19 and count == comb(18, 9) == 48620, "line count vs span")
    print("Bilinear probes | 48620 ordered covers, 19 excludes, duplicate fails")


def word_rank():
    eye = unit(2)
    half = scale(Q(1, 2), eye)
    for a, b, bad in ((diag(3, Q(1, 2)), diag(Q(1, 2), 3), 2), (half, half, 0)):
        t = mul(b, a)
        forward = (eye, a, t)
        backward = (eye, tr(b), tr(t))
        counts = []
        for steps in (forward, backward):
            forms = [gram(s) for s in steps]
            normalized = tuple(tuple(sum(Q(g[i][j], 2**(k+1)) for k, g in enumerate(forms))
                                     for j in range(2)) for i in range(2))
            counts.append(inertia(sub(eye, normalized))[0])
            if bad:
                demand(sorted((normalized[0][0], normalized[1][1])) ==
                       [Q(27, 32), Q(97, 32)], "two exceptional directions")
            else:
                demand(normalized == diag(Q(73, 128), Q(73, 128)), "uniform word")
        cutoff = Q(4, 3)
        demand(sum(counts) == inertia(sub(scale(cutoff**2, eye), gram(t)))[0] == bad,
               "prefix and suffix counts are additive in this example")
    print("Word | two exceptional singular values above 4/3 vs zero")


def schedules():
    z = Q(3, 4)
    damping = diag(z, z**3)
    x = (3, 2)
    for s in (1, 2):
        u = ((1, s), (0, 1))
        inverse = ((1, -s), (0, 1))
        one = mul(inverse, mul(damping, u))
        two = mul(one, damping)
        y = act(one, x)
        demand(dot(y, y) == (Q(13725, 1024) if s == 2 else Q(9378, 1024)), "one-pass energy")
        y2 = act(two, x)
        expected = Q(21599541, 4194304) if s == 2 else Q(8357985, 2097152)
        demand(dot(y2, y2) == expected < dot(x, x) == 13, "two-pass energy vs input")
        demand((dot(y, y) > dot(x, x)) == (s == 2), "shattered pass count")
        demand(cap(one)[0] == int(s == 2) and cap(two) == (0, 0, 2), "dwell cap")
        demand(cap(one) == (loss(unit(1), ((one[0][1],),),
                               ((one[1][1],),), ((one[0][0],),)), 0, 2-int(s == 2)),
               "triangular interpolation")
    # With y=z^2 and p=1,q=3 divide the two determinants by (1-y)^2.
    # Their constant-in-s terms are geometric convolutions. Substitute
    # y=1/(1+w), clear denominators. Nonnegative coefficients at the critical
    # s^2 prove the inequality for every w>0. The constant changes sign beyond.
    for passes, threshold, exponent in ((1, 3, 1), (2, 12, 4)):
        terms = [i+j for i in range(passes) for j in range(3*passes)]
        degree = max(terms)
        for price in (threshold-1, threshold, threshold+1):
            co = [sum(comb(degree-k, j) for k in terms) - price*comb(degree-exponent, j)
                  for j in range(degree+1)]
            demand(co[0] == threshold-price and (min(co) >= 0) == (price <= threshold),
                   "continuous sharpness")
            if price == threshold:
                demand(co[-1] == 1, "strict positive time")
        demand(4*threshold == (2*passes)**2 * 1 * 3, "first-order generator test")
    checked = 0
    for p, gap, s, j in product(range(1, 5), range(1, 5), range(9), range(1, 16)):
        q = p+gap
        z = Q(j, 16)
        d = diag(z**p, z**q)
        first = mul(((1, -s), (0, 1)), mul(d, ((1, s), (0, 1))))
        for passes, candidate in enumerate((first, mul(first, d)), start=1):
            good = cap(candidate)[0] == 0
            a, b = candidate[0]
            c = candidate[1][1]
            demand(good == ((1-a*a)*(1-c*c) >= b*b), "dwell determinant")
            demand(good or s*s*gap*gap > (2*passes)**2*p*q, "all-time inequality")
            checked += 1
    demand(checked == 4320, "dwell grid")
    print("Dwell | squared thresholds 3 vs 12, one-pass gain at z=3/4")


def log_bounds(x):
    # Integrate 1/(1-u) from 0 to 1-1/x. Bound the omitted positive tail
    # by replacing every denominator by that of the first omitted term.
    demand(x >= 1, "log domain")
    t = 1-Q(1, x)
    partial = sum(Q(t**j, j) for j in range(1, 61))
    return partial, partial + Q(t**61, 61*(1-t))


def entropy():
    lo, hi = log_bounds(2)
    inv_lo = sum(Q((-1)**k, factorial(k)) for k in range(10))
    inv_hi = inv_lo + Q(1, factorial(10))
    demand(Q(693, 1000) < lo < hi < Q(694, 1000) and
           Q(367, 1000) < inv_lo < inv_hi < Q(368, 1000), "log and inverse e")
    a = Q(7, 20)
    b = 3*lo/4
    demand(a*a < Q(1, 8) < Q(9, 25)**2 and 3*a > 1, "heavy counts")
    demand(2*b > hi and hi < 2*inv_lo, "no shallow branch")
    demand(1-2*a < inv_lo and (1-2*a)*log_bounds(Q(10, 3))[1] < 2*b*a, "two shallow")
    demand(b*(a+Q(4, 8)) > inv_hi, "two second-level")
    demand(17*lo/32 > inv_hi and 3*hi/4 < 1, "remaining retry")
    r, s, u = Q(33, 64), Q(31, 64), Q(3, 5)
    law = (r, s*r, s*s*u, s*s*(1-u))
    demand(sum(law) == 1 and min(law) > 0, "four-way law")
    # Integer cylinder counts. For every conditional retry, scan *all*
    # non-selected prefixes down to the leaf, including depths > 1.
    den = 5*64**2
    weights = tuple(int(den*x) for x in law)
    demand(tuple(Q(w, den) for w in weights) == law, "integer masses")
    mass = {}
    for leaf in product(range(4), repeat=6):
        m = prod(weights[i] for i in leaf)
        for k in range(7):
            name = leaf[:k]
            mass[name] = mass.get(name, 0) + m
    demand(mass[()] == den**6, "root")
    leaves = set()

    def follow(prefix):
        if len(prefix) == 6:
            # At a terminal leaf uniform mass 4^-h is below 2^-h.
            leaves.add(prefix)
            return
        available = mass[prefix]
        for i in range(4):
            first = prefix + (i,)
            demand(2*mass[first] > available, "first remaining child")
            for j in range(i+1, 4):
                for h in range(1, 7-len(prefix)):
                    for tail in product(range(4), repeat=h-1):
                        node = prefix + (j,) + tail
                        demand((mass[node] << h) <= available, ("missed descendant", node))
            follow(first)
            available -= mass[first]
        demand(available == 0, "residual")

    follow(())
    demand(len(leaves) == 4096 and sum(mass[l] for l in leaves) == den**6, "terminal law")
    lower_h = sum(p*log_bounds(1/p)[0] for p in law)
    demand(6*(2*hi-lower_h) < Q(5, 4) < Q(4, 3) < 3*lo-2*inv_hi, "KL contradiction")
    demand(s < Q(1, 2) and s*r**2 > Q(1, 8) >= (1-u)*r**2, "spoiled retry")
    print("Entropy | four dimension-three cases, 4096 depth-six leaves, retry control")


def quartic():
    # The sole change in w is -(lambda e)^2. A new prime detects that
    # polynomial coefficient, although every unmarked graph still has one
    # point above every free tuple.
    cutoff = 8
    delay = 2*cutoff+1
    level = 2*3*5
    demand(all((level**2) % p == 0 for p in (2, 3, 5)) and level**2 % 7 != 0, "prime probes")
    demand(1+Q(21+2*22, 3)-24 == Q(-4, 3), "dyadic tail exponent")
    for m, t, e, h in product(range(1, cutoff+1), range(1, cutoff+1),
                              range(1, cutoff), range(1, cutoff+1)):
        # Bound the positive part by t(t-1) and drop all other negative squares.
        demand(1-(h-1-e*(m-delay))**2+t*(t-1) < 1, "height exclusion")
    differences = []
    for m in range(1, 83):
        # Count choices independently from equations on t=1. The auxiliary
        # variables b, z, v are forced by a and n.
        supplementary = sum(1 <= m+1-a <= m for a in range(1, m+1))
        for lam in (0, level):
            total = 0
            for e, r in product(range(2), repeat=2):
                if e*r or lam*e or not (1 <= 1+e*(m-delay) <= m):
                    continue
                pairs = prod(sum(r*(a-1-int(i == 1)) == 0 and (i == 1 or e*(a-1) == 0)
                                 for a in range(1, m+1)) for i in range(1, 5))
                triple = sum((1-e)*(n-1) == 0 and n*n <= m and 1 <= m+1-(n*n)**2 <= m
                             for n in range(1, m+1))
                total += pairs*triple**3*supplementary**22
            base = (m**4 + int(m >= 2))*m**22
            extra = Q(total-base, m**24)
            root = next(n for n in range(1, m+2) if n**4 > m)-1
            demand(extra == (Q(root**3, m) if not lam and m >= delay else 0), "shell")
            if not lam and extra:
                differences.append((m, extra))
    demand(differences[0] == (17, Q(8, 17)) and differences[-1] == (82, Q(27, 82)),
           "first delayed shell and fourth-power transition")
    for bound in range(1, 33):
        start = 2*bound+1
        demand((start-bound)**2 > bound*(bound-1), "prefix for varied cutoff")
        for primes, next_prime in (((2, 3, 5), 7), ((2, 3, 5, 7), 11)):
            marker = prod(primes)
            demand(all(marker**2 % p == 0 for p in primes) and marker**2 % next_prime != 0,
                   "extra embedded probe")
            heights = [m for m in range(1, start+1) if 1 <= m-start+1 <= m]
            demand(heights == [start], "first additional height")
            triples = sum(i**4 <= start for i in range(1, start+1))
            demand(triples**4 <= start < (triples+1)**4 and
                   Q(start**23*triples**3, start**24) == Q(triples**3, start), "first mass")
    print("Quartic | equal height prefix through 8, first tagged gap 8/17, coefficient mod 7")


def growth():
    old = Q(1023, 1024)
    active = Q(1, 64)
    half = Q(1, 2)
    omit = ((1, 0, 0), (0, 1, 0))
    for c, e, failures in ((active, 0, 0), (active, active, 0),
                           (2*active, 2*active, 1), (active, 4*active, 1)):
        big = ((old, 0, 0), (c, half, 0), (e, 0, half))
        base = ((old, 0), (c, half))
        demand(mul(omit, big) == mul(base, omit), "matched old row")
        demand(cap(big)[0] == loss(((1,),), ((c,), (e,)), ((old,),), diag(half, half))
               == failures, "active birth")
        demand(((c*c + e*e)*1024**2 > Q(3*2047, 4)) == bool(failures), "joint cost")
        if c == e == Q(1, 32):
            x = (48, 1, 1)
            y = act(big, x)
            demand(dot(y, y) > dot(x, x) and cap(base) == (0, 0, 2), "simultaneous clash")
    demand(Q(128-129, 2) != Q(128-129, 3) and 128-129 < 0 < 128-129+2, "shared logic")
    a = Q(3, 4)
    center = ((a, 0), (Q(3, 8), Q(45, 64)))
    radius = Q(5, 64)
    normal = (Q(4, 5), Q(3, 5))
    demand(dot(normal, normal) == 1, "unit normal")
    eps = Q(1, 2**40)
    for step, expected in ((radius-eps, (0, 0, 2)), (radius, (0, 1, 1)),
                           (radius+eps, (1, 0, 1))):
        row = tuple(x+step*y for x, y in zip(center[1], normal))
        demand(cap((center[0], row)) == expected, "nearest boundary")
    # Check the quadratic identity on an unisolvent grid of row offsets.
    c, lam = 1-a*a, Q(1, 16)
    for h, k in product((-1, 0, 1), repeat=2):
        dsq = (c+h-center[1][0])**2+(a+k-center[1][1])**2
        error = (c+h)**2/c + (a+k)**2 - 1
        demand(dsq-radius**2-lam*error == (1-lam/c)*h*h+(1-lam)*k*k, "distance identity")
    demand(0 < lam < c < 1, "positive remainder")
    for i, j in ((0, 0), (0, 1), (1, 0)):
        perturbed = tuple(tuple(x + eps*int((s, t) == (i, j)) for t, x in enumerate(row))
                          for s, row in enumerate(center))
        demand(cap(perturbed) == (0, 0, 2) and (perturbed[0] != center[0]) == (i == 0),
               "strict contraction with or without changed output")
    demand(16*63*(96+16) == 112896 and 640*639//2 == 204480, "receipt accounting")
    demand(2**638 < 639*1056**62*64 and 1057**62*65 < 2**629, "record bounds")
    checks = [1 << i for i in range(10)]
    columns = checks + [j for j in range(1, 640) if j not in checks] + [0]
    locations = {col: i for i, col in enumerate(columns)}
    demand(len(locations) == 640 and all(locations[c] == i for i, c in enumerate(columns)),
           "single syndrome")
    demand(sum((x ^ y) != 0 for x, y in combinations(columns, 2)) == 204480, "even pairs")
    demand(columns[0] ^ columns[1] ^ columns[10] == columns[-1], "triple masquerades")
    demand(62*1056+64 == 65536 and 65535 % 65521 == 14, "path geometry")
    print("Expansion | matched projection, joint budget, leakage and 5/64 open radius")


def stein(t, q):
    # For T = I/2 + N with N^n=0, 4^k (T^k)* T^k is polynomial of
    # degree at most 2n-2. Newton forward differences give its full sum.
    n = len(t)
    eye = unit(n)
    power = eye
    values = []
    for _ in range(2*n):
        values.append(gram(power))
        power = mul(scale(2, t), power)
    ratio = q/4
    result = scale(0, eye)
    for j in range(2*n-1):
        result = sub(result, scale(-ratio**j/(1-ratio)**(j+1), values[0]))
        values = [sub(v, u) for u, v in zip(values, values[1:])]
    demand(values[0] == scale(0, eye), "vanishing higher difference")
    demand(sub(result, scale(q, mul(tr(t), mul(result, t)))) == eye, "Stein equation")
    demand(inertia(result) == (0, 0, n), "positive solution")
    return scale(1-q, result)


def stacks():
    r = Q(1, 2)
    for b in (Q(2, 3), r):
        t = ((r, 0, 0), (b, r, 0), (0, b, r))
        demand(cap(((r, 0), (b, r))) == (0, 0, 2), "adjacent gates")
        x = (1, 1, 0)
        y = act(t, x)
        demand(dot(y, y) == (Q(74, 36) if b > r else Q(3, 2)), "three layers")
        demand(cap(t)[0] == int(b > r), "full defect")
        for n, q in product(range(2, 9), (Q(1, 3), Q(2, 3))):
            chain = tuple(tuple(r if i == j else b if i == j+1 else 0 for j in range(n))
                          for i in range(n))
            p, h = stein(chain, q), stein(tr(chain), q)
            demand(h == tuple(row[::-1] for row in p[::-1]), "forward and reverse")
            for g in (p, h):
                if n == 3 or b == r:
                    demand(inertia(sub(unit(n), g))[0] == int(b > r and q == Q(1, 3)),
                           "discount false negative")
        col = [1]
        for n in range(1, 49):
            col = [r*s+b*u for s, u in zip(col+[0], [0]+col)]
            demand(sum(col) == (r+b)**n and (n+1)*dot(col, col) >= (r+b)**(2*n),
                   "non-normal column")
        demand((dot(col, col) > 1) == (b > r), "long transient")
    print("Depth | adjacent strict, 74/36 vs 3/2, both Stein orientations at 1/3 and 2/3")


def deconvolution():
    shear = Q(3, 2)
    h = ((1, 0), (shear, 1))
    inverse = ((1, 0), (-shear, 1))
    eye = unit(2)
    demand(mul(inverse, h) == eye and hidden(h, eye) == 0, "algebraic recovery")
    for price, neg in ((2, 0), (Q(199, 100), 1)):
        demand(loss(scale(price, h), eye, diag(0, 0), diag(0, 0)) == neg, "inverse cap")
    demand(cap(scale(Q(1, 2), inverse)) == (0, 1, 1), "attained gain")

    def risk(k, theta):
        # Sum squared responses to a basis for each identity covariance shape.
        signal = sub(mul(k, h), eye)
        return sum(theta*dot(a, a) + dot(b, b) for a, b in zip(tr(signal), tr(k)))

    for theta in (Q(9, 10), 1, 2, Q(17, 8), Q(9, 4)):
        inv = risk(inverse, theta)
        raw = risk(eye, theta)
        graph = risk(diag(0, 0), theta)
        demand(inv == Q(17, 4) and raw-inv == Q(9, 4)*(theta-1)
               and graph-inv == 2*(theta-Q(17, 8)), "two risk ties")
        demand((inv < min(raw, graph)) == (theta > Q(17, 8)), "competing baseline")
    print("Shear | inverse gain 2, raw and graph ties 1 and 17/8")


def main():
    interpolation()
    common_decoder()
    finite_flags()
    moments()
    graphs()
    choi()
    probes()
    word_rank()
    schedules()
    entropy()
    quartic()
    growth()
    stacks()
    deconvolution()
    print("PASS | exact finite witnesses and controls")


if __name__ == "__main__":
    main()
