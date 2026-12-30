#!/usr/bin/env python3
"""Door 1. Offline finite models over Q. All checks survive python -O.

The graph and Koszul complexes below are toy constructions. The two-stage
selection and the final complement squeeze are separate mathematical steps.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import comb


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def rank(rows):
    """Rank over Q by pivot elimination. Rows are vectors, possibly dependent."""
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return 0
    check(all(len(v) == len(a[0]) for v in a), 'ragged matrix')
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        d = a[i][j]
        a[i] = [v / d for v in a[i]]
        for k in range(i+1, len(a)):
            c = a[k][j]
            a[k] = [x - c*y for x, y in zip(a[k], a[i])]
        i += 1
    return i


# (a) Coordinate subobjects of Q^(Omega x I). An event is a bit mask on Omega.
def bit(event, i):
    return (event >> i) & 1


def on(event, sites, n):
    """Depends only on 'sites', tested one excluded bit at a time."""
    return all(bit(event, w) == bit(event, w ^ (1 << j))
               for j in range(n) if not bit(sites, j) for w in range(1 << n))


def permute(event, p):
    def move(w):
        return sum(bit(w, i) << j for i, j in enumerate(p))
    return sum(bit(event, w) << move(w) for w in range(1 << len(p)))


def tens(x, y):
    # Lift each column and row restriction, then intersect.
    return tuple(a & b for a in x for b in y)


def degree(x, d, size):
    check(len(x) == len(d), 'degree arity')
    return sum(a.bit_count() * w for a, w in zip(x, d)) / Q(size)


def slope(x0, x, weights):
    check(all(a & b == a for a, b in zip(x0, x)), 'subobject')
    return max((w for a, b, w in zip(x0, x, weights) if a != b), default=None)


def test_world():
    n, size = 3, 8
    top = (1 << size) - 1
    events, cuts = range(top+1), range(1 << n)
    masses = [Q(x.bit_count(), size) for x in events]
    families = [[x for x in events if on(x, s, n)] for s in cuts]
    for p in permutations(range(n)):
        for x in events:
            y = permute(x, p)
            check(masses[x] == masses[y], 'perm rank')
            for s in cuts:
                sp = sum(bit(s, i) << j for i, j in enumerate(p))
                check((x in families[s]) == (y in families[sp]), 'perm support')
    for x, y in product(events, repeat=2):
        check(masses[x | y] + masses[x & y] == masses[x] + masses[y], 'valuation')
        if x != y and (x & y) == x:
            check(masses[x] < masses[y], 'strict')
    # Actual stabilizers on a five-site window, with one spare on each side.
    lifted = [x * 0x01010101 for x in events]
    for s in cuts:
        fixed = s | (1 << n)
        for side, mask in ((s, fixed), (7 ^ s, 31 ^ fixed)):
            perms = [p for p in permutations(range(5))
                     if all(p[i] == i for i in range(5) if bit(mask, i))]
            for x in events:
                invariant = all(permute(lifted[x], p) == lifted[x] for p in perms)
                check(invariant == (x in families[side]), 'stabilizer', s, side, x)
    count = slopes = assoc = 0
    d, e = (Q(-1, 2), Q(4, 3)), (Q(5, 4), Q(-1, 3))
    weights = tuple(a+b for a in d for b in e)
    for s in cuts:
        for x, y in product(families[s], families[7 ^ s]):
            check(masses[x & y] == masses[x]*masses[y], 'rank product')
            a, b = (x, top ^ x), (y, top ^ y)
            check(tens(a, (top,)) == a == tens((top,), a), 'unit')
            check(tens(a, b) == tuple(tens(b, a)[i] for i in (0, 2, 1, 3)), 'symmetry')
            # Vary the second coordinate to include non-unit ranks.
            a, b = (x, x | (top if x & 1 else 0)), (y, y ^ top if y & 1 else y)
            ra, rb = sum(masses[t] for t in a), sum(masses[t] for t in b)
            check(degree(tens(a, b), weights, size) ==
                  rb*degree(a, d, size) + ra*degree(b, e, size), 'Leibniz')
            count += 1
            a0, b0 = (0, a[1]), (b[0], 0)
            u, v = tens(a0, b), tens(a, b0)
            base = tuple(i | j for i, j in zip(u, v))
            check(tuple(i & j for i, j in zip(u, v)) == tens(a0, b0), 'corner')
            check(degree(base, weights, size) + degree(tens(a0, b0), weights, size)
                  == degree(u, weights, size) + degree(v, weights, size), 'degrees')
            c = slope(base, tens(a, b), weights)
            if c is not None:
                check(c <= slope(a0, a, d) + slope(b0, b, e), 'quotient slope')
                slopes += 1
    for x, y, z in product(families[1], families[2], families[4]):
        a, b, c = [(t, top ^ t) for t in (x, y, z)]
        check(tens(tens(a, b), c) == tens(a, tens(b, c)), 'associator')
        assoc += 1
    # e0 R tensor_R e1 R, R = Q x Q. Mod out by the balancing relations
    # (u r) tensor v - u tensor (r v) for the two idempotent generators r.
    def balanced_dim(i, j):
        return 1 - rank([[int(i == k) - int(j == k)] for k in range(2)])
    check(balanced_dim(0, 1) == 0 and balanced_dim(0, 0) == 1, 'ring tensor')
    x, y = 0x55, 0xcc
    check(masses[x & y] == Q(1, 4) and masses[x & x] == Q(1, 2), 'overlap')
    # No rank k/8 can serve as the source of a three-way packing.
    pack = [m for m in range(1, 10) if any(m*r == 1 for r in masses)]
    check(pack == [1, 2, 4, 8], 'grid packing')
    print(f'world events=256 valuations=65536 cuts=8 disjoint={count} '
          f'nonempty_slopes={slopes} associators={assoc} grid8_pack={pack}')
    print('ring balanced_dim(0,1)=0 separate_rank=1/4 reused_rank=1/2')


def test_fibre():
    # Exact specialization on the finite Boolean fragment. Reductions are
    # rotations. Testing every resulting element covers the inf/sup formulas.
    n = 3
    masks = range(1 << n)
    m = [Q(x.bit_count(), n) for x in masks]
    for i, c, x, y in product(range(n), (Q(1, 4), Q(1, 2), Q(1)), masks, masks):
        p = tuple((j + i + int(c*4)) % n for j in range(n))
        def red(event):
            return sum(bit(event, j) << k for j, k in enumerate(p))
        u, v = red(x), red(y)
        check(red(x | y) == u | v and red(x & y) == u & v, 'formula')
        check(m[u & v] == m[x & y], 'constant hence antitone')
        left = {(a, b) for a, b in product(range(n), repeat=2) if bit(u, a)}
        right = {(a, b) for a, b in product(range(n), repeat=2) if bit(v, b)}
        check(Q(len(left & right), n*n) == m[u]*m[v], 'exact product')
    # Pairings of flags in a common apartment are ordinary weighted products.
    a, b = (Q(1, 2), Q(-1), Q(1, 2)), (Q(1), Q(-2), Q(1))
    pair = sum(x*y for x, y in zip(a, b))/n
    for i in range(n):
        check(sum(a[j-i]*b[j-i] for j in range(n))/n == pair, 'reduced pairing')
    print(f'fibre reductions=9 formula_pairs=576 product_error=0 flag_pair={pair}')


# (b) A finite version of the two uses of exists_extreme in Cube/Volumes/Main.
def submod(f):
    return all(f[x & y]+f[x | y] <= f[x]+f[y]
               for x, y in product(range(len(f)), repeat=2))


def monotone(f):
    return all(f[x] <= f[y] for x in range(len(f)) for y in range(len(f)) if x & y == x)


def triangle(f):
    return all(f[x ^ y] <= f[x]+f[y] for x, y in product(range(len(f)), repeat=2))


def gaps(f):
    return tuple(v + f[~z] - f[-1] for z, v in enumerate(f))


@dataclass(frozen=True)
class Volume:
    short: tuple
    full: tuple

    @property
    def delta(self):
        # Two unit intervals for the finite merge-row integral, zero elsewhere.
        return tuple(a+b for a, b in zip(self.short[::2], self.short[1::2]))


def volume(n, k, j, b):
    # A scaled mixture of free and uniform matroid ranks, with two splittings.
    row = []
    for z in range(1 << n):
        size = z.bit_count()
        v = Q(3, 4)*(size + min(k, size))
        row.extend((v*j/4, v*(4-j)/4))
    return Volume(tuple(row), tuple(row)+(Q(b, 3), Q(3-b, 3)))


def extreme(candidates, key):
    # Lexicographic optimization on the finite coordinate image.
    x = max(candidates, key=key)
    return x, [v for v in candidates if key(v) == key(x)]


def mean_rigidity(candidates, x, key):
    fx = key(x)
    # The conclusion is symmetric in the places. Test all multisets of size 2,3.
    total = hits = 0
    for r in (2, 3):
        for ys in combinations_with_replacement(candidates, r):
            vals = [key(y) for y in ys]
            total += 1
            if all(sum(v[i] for v in vals) >= r*w for i, w in enumerate(fx)):
                hits += 1
                check(all(v == fx for v in vals), 'failed rigidity', r)
    check(hits >= 2, 'empty dominance test')
    return total, hits


def projected_chain(f, order):
    """A separate greedy test, projected setwise to the box [0,f(A)]."""
    a, w = 0, {}
    for i in order:
        b = a | (1 << i)
        w[i] = f[b] - f[a]
        a = b
    return tuple(max(Q(0), min(v, sum((w[i] for i in order if bit(z, i)), Q(0))))
                 for z, v in enumerate(f))


def test_cube(n):
    d = Q(3, 2)
    sets = range(1 << n)
    cap = tuple(d*z.bit_count() for z in sets)
    pool = [volume(n, k, j, b) for k, j, b in product(range(1, n+1), (1, 2, 3), (0, 1, 2))]
    controls = 0
    for f in dict.fromkeys(v.delta for v in pool):
        check(f[0] == 0 and submod(f) and monotone(f) and triangle(f), 'volume hypotheses')
        check(all(a <= b for a, b in zip(f, cap)), 'upper bound')
        for order in permutations(range(n)):
            g = projected_chain(f, order)
            check(g[-1] == f[-1] and not any(gaps(g)), 'chain modularization')
            controls += 1
    long = [v for v in pool if v.delta[-1] >= n*d]
    x1, fixed = extreme(long, lambda v: v.short)
    x, last = extreme(fixed, lambda v: v.full)
    check(len(pool) > len(long) > len(fixed) > len(last) == 1, 'two strict refinements')
    check(x.short == x1.short and x.full != x1.full, 'second stage active')
    # Check the stronger implications over the original pool, including non-long rows.
    tuples, short = mean_rigidity(pool, x, lambda v: v.short)
    total, full = mean_rigidity(pool, x, lambda v: v.full)
    check(total == tuples and short == 16 and full == 2, 'dominance counts')
    for v in long:
        f = v.delta
        for z in sets:
            c = (len(f)-1) ^ z
            check(n*d <= f[-1] <= f[z]+f[c] <= cap[z]+cap[c] == n*d, 'squeeze')
            check(f[z] == cap[z] and gaps(f)[z] == 0, 'saturation')
    f = x.delta
    check(all(f[a]+f[b] == f[a | b]+f[a & b] for a, b in product(sets, repeat=2)),
          'full modular identity')
    # The extreme point of a singleton can still have a strict complement gap.
    weak, _ = extreme([volume(n, n-1, 1, 0)], lambda v: v.full)
    check(gaps(weak.delta)[1] == Q(3, 4), 'missing sharp total')
    eps = Q(1, 7)
    bad = tuple(t - eps*(z == 1) for z, t in enumerate(cap))
    check(monotone(bad) and not submod(bad) and not triangle(bad), 'broken triangle')
    check(bad[-1] == d*n and all(a <= b for a, b in zip(bad, cap))
          and gaps(bad)[1] == -eps, 'cap alone insufficient')
    nonmono = tuple(Q(z != 0) - eps*(z == len(cap)-1) for z in sets)
    check(submod(nonmono) and not monotone(nonmono) and min(nonmono) == 0, 'last drop')
    a = projected_chain(bad, tuple(reversed(range(n))))
    b = projected_chain(nonmono, tuple(range(n)))
    check(gaps(a)[1] == -eps and gaps(b)[1 << (n-1)] == eps, 'box projection')
    # Sharpness for this example holds at every positive rational perturbation < 1.
    print(f'cube n={n} pool={len(pool)} long={len(long)} short={len(fixed)} full={len(last)} '
          f'means/stage={tuples} dominating={short}/{full} top={f[-1]} '
          f'complements={len(f)} max_abs_gap={max(map(abs, gaps(f)))} chains={controls}')
    print(f'controls n={n} no_long=+3/4 no_triangle=-1/7 '
          'projected_chain(no_submod,no_mono)=(-1/7,+1/7)')


# (c1) Literal jet positions from MainClauses.ShtukasOverIntegers.
# A filtration is a tuple of row bases, including W^0 and its terminal zero.
def jet_size(a):
    return sum(rank(w) for w in a[1:])


def position(a, b):
    d = [[rank(u)+rank(v)-rank(u+v) for v in b] for u in a]
    out = []
    for i, j in product(range(len(a)-1), range(len(b)-1)):
        m = d[i][j]-d[i+1][j]-d[i][j+1]+d[i+1][j+1]
        check(m >= 0, 'negative jet multiplicity')
        out.extend([j-i]*m)
    check(len(out) == d[0][0] and sum(out) == jet_size(b)-jet_size(a), 'jet degree')
    return tuple(sorted(out))


def test_jets():
    space = ((1, 0), (0, 1))
    u, v = ((1, 0),), ((1, 1),)
    zero, left, right = (space, ()), (space, u, ()), (space, v, ())
    flags = (zero, left, right, (space, space, ()), (space, space, u, ()), (space, v, v, ()))
    for a in flags:
        check(a[0] == space and a[-1] == (), 'endpoints')
        for x, y in zip(a, a[1:]):
            check(rank(x+y) == rank(x), 'decreasing filtration')
    for a, b in product(flags, repeat=2):
        check(position(b, a) == tuple(sorted(-w for w in position(a, b))), 'opposite position')
    check(position(flags[4], zero) == (-2, -1), 'order two')
    legs = tuple(map(Q, (1, 2, 4)))
    values = (zero, left, right, zero)
    jumps = tuple(position(a, b) for a, b in zip(values, values[1:]))
    check(jumps == ((0, 1), (-1, 1), (-1, 0)), 'prescribed types')
    shifts = tuple(map(sum, jumps))
    check(sum(shifts) == 0 and all(any(jump) for jump in jumps), 'closed nontrivial chain')

    def jet(mu):
        return values[sum(a < mu for a in legs)]

    # For 1<t<2 the six breakpoints always have the same strict order.
    checked = 0
    for t in (Q(101, 100), Q(3, 2), Q(199, 100)):
        points = [p for a in legs for p in (a, a*t)]
        check(all(x < y for x, y in zip(points, points[1:])), 'window collision')
        probes = points + [(x+y)/2 for x, y in zip([Q(0)]+points, points+[2*points[-1]])]
        for mu in probes:
            active = [i for i, a in enumerate(legs) if a < mu <= t*a]
            x, y = jet(mu/t), jet(mu)
            if active:
                check(len(active) == 1 and position(x, y) == jumps[active[0]], 'wrong jump')
            else:
                check(x == y, 'outside leg')
            checked += 1
    # Negative controls. The open left endpoint matters. At t>2 windows can overlap.
    check(position(jet(Q(1)/Q(3, 2)), jet(Q(1))) != jumps[0], 'closed left endpoint')
    mu, t = Q(9, 4), Q(5, 2)
    check(1 < mu <= t and 2 < mu <= 2*t and position(jet(mu/t), jet(mu)) != jumps[1],
          'unrestricted dilation')
    print(f'jets pairs=36 cells={checked} types={jumps} shifts={shifts} '
          'sum=0 endpoint_and_overlap_faults=detected')
    return shifts


# (c2) Directed cycle with q distinctly labelled parallel edges at each step.
# A label lifts as a permutation of the k sheets. F is the deck shift +1.
K, R, DEG = 3, 3, 9
OFFSETS = (0, 1, 2, 0, 1, 2, 0, 0, 0)


def shift(a):
    return tuple((i+a) % K for i in range(K))


@dataclass(frozen=True)
class Lift:
    mark: int
    perm: tuple
    mult: int = 1


def modify(a):
    return tuple(Lift(d+a, shift(d+a)) for d in OFFSETS)


def graph_laws(graph):
    # Marks are integer lifts of the images of the distinguished sheet.
    for layer in graph:
        check(len(layer) == DEG, 'label count')
        for edge in layer:
            check(sorted(edge.perm) == list(range(K)) and edge.perm[0] == edge.mark % K,
                  'lift is not a marked bijection')
    local = all(len({e.mark-d for e, d in zip(layer, OFFSETS)}) == 1 for layer in graph)
    conserved = all(sum(layer[j].mark-d for layer in graph) == 0
                    for j, d in enumerate(OFFSETS))
    degree_ok = all(e.mult == 1 for layer in graph for e in layer)
    twist_ok = all(e.perm[(i+1) % K] == (e.perm[i]+1) % K
                   for layer in graph for e in layer for i in range(K))
    return local and conserved, degree_ok, twist_ok


def transfer(layer):
    return tuple(tuple(sum(e.mult for e in layer if e.perm[i] == j)
                       for j in range(K)) for i in range(K))


def compose(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def paths(graph, h):
    m = tuple(tuple(int(i == j) for j in range(K)) for i in range(K))
    for j in range(h):
        m = compose(m, transfer(graph[j % len(graph)]))
    return m


def intersection(m, z):
    """Count the path correspondence on the graph of F^z with multiplicity."""
    return sum(m[i][j] for i, j in enumerate(shift(z)))


def direct_count(graph, z):
    # Independent enumeration of labelled lifts over one lap, including errors.
    total = 0
    for start in range(K):
        for walk in product(*graph):
            i, weight = start, 1
            for e in walk:
                i, weight = e.perm[i], weight*e.mult
            if i == (start+z) % K:
                total += weight
    return total


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def dist2(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def cone_test(m, h, z):
    # Subtract the uniform correspondences, then take Frobenius inner products.
    a = tuple(Q(x)-Q(DEG**h, K) for row in m for x in row)
    b = tuple(Q(int(j == (i+z) % K))-Q(1, K) for i, j in product(range(K), repeat=2))
    cross = dot(a, b)
    check(cross == intersection(m, z)-DEG**h, 'centered graph intersection')
    check(dot(a, a) == (K-1)*DEG**h and dot(b, b) == K-1, 'self pairing')
    check(dot(a, a)*dot(b, b) >= cross**2, 'Gram determinant')
    w = tuple(Q(i-4, 7) for i in range(K*K))
    mid = tuple((x+y)/2 for x, y in zip(a, b))
    check(4*dist2(w, mid) == 2*(dist2(w, a)+dist2(w, b))-dist2(a, b), 'CAT midpoint')
    check(2*cross == dot(a, a)+dot(b, b)-dist2(a, b), 'polarization')
    check(dot(tuple(Q(2, 3)*x for x in a), b) == Q(2, 3)*cross, 'scaling')


def slack(m, h, z, f):
    check(len(f) == K and min(f) >= 0 and max(f) > 0, 'test weight')
    mass = sum(f)
    c = K*max(f) - mass
    observed = sum(w*intersection(m, z+u) for u, w in enumerate(f))
    return DEG**h * mass + c * R**h - observed


def test_graph(jet_shifts):
    check(DEG == R**2 and len(OFFSETS) == DEG, 'square degree')
    # Orbits of F and F^3 give the finite cyclic periods and degree sums.
    for z in range(1, 7):
        seen, lengths = set(), []
        for i in range(K):
            if i in seen:
                continue
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j, length = (j+z) % K, length+1
            check(j == i, 'cycle')
            lengths.append(length)
        check(sum(lengths) == K and lengths == ([1]*K if z % K == 0 else [3]), 'cycles')
    weights = ((Q(1), Q(0), Q(0)), (Q(1, 2), Q(1, 3), Q(0)), (Q(1),)*K)
    values = []
    models = pairs = 0
    for legs in product(range(-2, 3), repeat=3):
        if sum(legs):
            continue
        graph = tuple(map(modify, legs))
        check(all(graph_laws(graph)), 'cover axioms')
        models += 1
        for h in range(1, 7):
            m = paths(graph, h)
            phase = sum(legs[j % 3] for j in range(h))
            check(all(sum(row) == DEG**h for row in (*m, *zip(*m))), 'bidegree')
            for z in range(K):
                hit = intersection(m, z)
                if h == 3:
                    check(hit == direct_count(graph, z), 'path enumeration')
                check(hit == DEG**h + R**h*(K*int((phase-z) % K == 0)-1), 'trace')
                cone_test(m, h, z)
                pairs += 1
                for f in weights:
                    s = slack(m, h, z, f)
                    check(s == K*R**h*(max(f)-f[(phase-z) % K]) and s >= 0, 'graph bound')
                    values.append(s)
    check(min(values) == 0 < max(values), 'non-vacuity')
    print(f'cover sheets={K} degree={DEG} models={models} centered_pairs={pairs} '
          f'slacks={len(values)} zero={values.count(0)} positive={len(values)-values.count(0)} '
          f'max={max(values)}')
    graph = tuple(map(modify, jet_shifts))
    f = weights[0]
    check([intersection(paths(graph, 3), z) for z in range(K)] == [783, 702, 702], 'baseline')
    check(slack(paths(graph, 3), 3, 0, f) == 0, 'sharp')
    print('one_lap legs=(1,0,-1) intersections=(783,702,702) cap=783 slacks=(0,81,81)')
    a, b = graph[0][:2]
    # Change just one label on the first leg. The observer and cap stay fixed.
    faults = [
        ('balance', 1, a, (False, True, True), -27),
        ('degree', 0, replace(a, mult=2), (True, False, True), -99),
        ('twist', 1, replace(b, perm=tuple(a.perm[j] for j in (1, 0, 2))),
         (True, True, False), -9),
    ]
    for name, j, e, expected, target in faults:
        first = list(graph[0])
        first[j] = e
        damaged = (tuple(first), *graph[1:])
        check(graph_laws(damaged) == expected, 'fault isolation', name)
        m = paths(damaged, 3)
        obs = intersection(m, 0)
        s = slack(m, 3, 0, f)
        check(obs == direct_count(damaged, 0) and s == target < 0, 'fault sign', name)
        print(f'fault {name} observed={obs} cap=783 slack={s}')
    # A uniform but globally unbalanced translation changes phase only.
    control = tuple(map(modify, (1, 0, 0)))
    check(graph_laws(control) == (False, True, True), 'unbalanced control')
    ctrl = [slack(paths(control, 3), 3, z, f) for z in range(K)]
    check(ctrl == [81, 0, 81], 'global imbalance need not violate the bound')
    print('uniform_unbalanced legs=(1,0,0) slacks=(81,0,81)')


# (d) Two GL2 elementary modifications on a formal disc. Test the support
# condition and a separate top class in a finite Koszul complex over Q.
def cup(a, b):
    """Q[h1,h2]/(h1^2,h2^2), basis 1,h1,h2,h1*h2, indexed by subsets."""
    out = [Q(0)]*4
    for i, j in product(range(4), repeat=2):
        if i & j == 0:
            out[i | j] += a[i]*b[j]
    return tuple(out)


def class_survives(coeff, cycle):
    # Boundary matrix of contraction by the section on the free degree-one part.
    rows = [tuple(c*int(i == j) for j in range(4)) for c in coeff for i in range(4)]
    return rank(rows + [cycle]) > rank(rows)


def local_data(x, chain):
    # phi(t)=t^3 E12, u=t-x. Conjugating by diag(u^a,u^b) shifts
    # the upper right Laurent series by b-a. Check every intermediate lattice.
    weight = 0
    poles = []
    for step in (0, *chain):
        weight += step
        expansion = {j+weight: Q(comb(3, j))*x**(3-j) for j in range(4)}
        poles.extend(c for power, c in expansion.items() if power < 0)
    return poles, expansion.get(0, Q(0))


def test_moving():
    h1, h2 = (0, 1, 0, 0), (0, 0, 1, 0)
    h = tuple(a+b for a, b in zip(h1, h2))
    c2 = cup(h, tuple(-x for x in h))
    check(c2 == (0, 0, 0, -2) and cup(h1, h1) == (0,)*4, 'diagonal coefficient')
    results = {}
    for x in map(Q, (0, 1, 2, -1)):
        counts = [0]*4
        for chain in product((-1, 1), repeat=2):
            poles, section = local_data(x, chain)
            supported = class_survives(poles, (1, 0, 0, 0))
            survives = class_survives([*poles, section], c2)
            check(supported == (not any(poles)), 'principal part test')
            check(survives == (supported and section == 0), 'Koszul test')
            check(not class_survives([*poles, section], cup(h1, h1)), 'lost diagonal')
            counts[0] += int(not supported)
            counts[1] += int(supported and section != 0)
            counts[2] += int(supported and section == 0)
            counts[3] += int(survives)
            results[x, chain] = survives
        check(counts == ([0, 0, 4, 4] if x == 0 else [2, 1, 1, 1]), 'moving strata')
        print(f'move x0={x} irregular={counts[0]} regular_nonzero={counts[1]} '
              f'regular_zero={counts[2]} survivors={counts[3]}/4')
    check(results[0, (1, -1)] and not results[1, (1, -1)] and results[1, (1, 1)],
          'a move can kill or preserve the class')
    # Fix a positive step at x0. Move the negative one from 0 to x0.
    # At distinct sites the omitted local factors are units. At collision
    # the two ordered steps must be evaluated in the SAME local lattice.
    for x0 in map(Q, (1, 2, -1)):
        away, _ = local_data(Q(0), (-1,))
        fixed, value = local_data(x0, (1,))
        separate = class_survives([*away, *fixed, value], c2)
        together = results[x0, (1, -1)]
        check(separate and not together, 'moving one leg to the diagonal', x0)
    print('fixed + at x0, moving - from 0 to x0: separate=survives collision=killed (3/3)')
    print('diagonal=-2 (+,-) killed_on_regular (-,+) excluded_by_pole (+,+) survives')


def main():
    print('Door1 exact-Q finite witnesses')
    test_world()
    test_fibre()
    for n in (3, 4, 5):
        test_cube(n)
    test_graph(test_jets())
    test_moving()
    print('PASS finite models only')


if __name__ == '__main__':
    main()
