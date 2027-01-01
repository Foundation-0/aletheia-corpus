#!/usr/bin/env python3
"""Independent exact audit. Run with python3 -I -B. Output is a Markdown table.

All vectors are tuples. A field modulus of zero means Q. The elimination
routine stores a sparse basis keyed by the *first* nonzero coordinate.
No imports from the claim, third-party packages, data files or floating point.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement as pairs, product
from random import Random


def axes(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def add(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def scale(c, v):
    return tuple(c * x for x in v)


def minus(v, w):
    return add(v, scale(-1, w))


def mod(v, p):
    return tuple(x % p for x in v) if p else v


def dot(v, w):
    return sum(a * b for a, b in zip(v, w, strict=True))


class Span:
    def __init__(self, vectors=(), p=0):
        self.p = p
        self.pivots = {}
        for v in vectors:
            self.insert(v)

    def __len__(self):
        return len(self.pivots)

    def reduce(self, v):
        p = self.p
        r = {j: x for j, x in enumerate(mod(v, p)) if x}
        for i in sorted(self.pivots):
            if i in r:
                c = r[i]
                for j, b in self.pivots[i].items():
                    y = r.get(j, 0) - c * b
                    if p:
                        y %= p
                    if y:
                        r[j] = y
                    else:
                        r.pop(j, None)
        return r

    def insert(self, v):
        r = self.reduce(v)
        if not r:
            return False
        i = min(r)
        if self.p:
            inv = pow(r[i], -1, self.p)
            self.pivots[i] = {k: x * inv % self.p for k, x in r.items()}
        else:
            self.pivots[i] = {k: Q(x, r[i]) for k, x in r.items()}
        return True

    def gain(self, vectors):
        enlarged = Span(p=self.p)
        enlarged.pivots.update(self.pivots)
        return sum(enlarged.insert(x) for x in vectors)


def relations(parts, d, p=0):
    """Intersect the graph {(sum u_i, coefficients)} with the tag space."""
    cols = sum(parts, ())
    graph = Span((v + tag for v, tag in zip(cols, axes(len(cols)))), p)
    for i, r in graph.pivots.items():
        if i < d:
            continue
        components = []
        offset = d
        for block in parts:
            v = (0,) * d
            for x in block:
                v = add(v, scale(r.get(offset, 0), x))
                offset += 1
            components.append(mod(v, p))
        assert not any(mod(add(*components), p))
        yield tuple(components)


def meet(a, b, d, p):
    return tuple(x for x, _ in relations((a, b), d, p))


def sym(a, b):
    """Coefficients of the product of two linear polynomials, ordered by max index."""
    out = [0] * (len(a) * (len(a) + 1) // 2)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = max(i, j)
                    out[k * (k + 1) // 2 + min(i, j)] += x * y
    return tuple(out)


def internal(parts, B=sym):
    return [B(x, y) for block in parts for x, y in pairs(block, 2)]


def carry(u, B=sym):
    return add(*(B(a, b) for a, b in combinations(u, 2)))


def wedge(u, v, B=sym):
    return minus(B(u[0], v[1]), B(u[1], v[0]))


def inspect(parts, d, p=0, B=sym):
    """Compute both homology and inclusion-exclusion, testing descent on all generators."""
    assert all(len(Span(a, p)) == len(a) for a in parts)
    z = list(relations(parts, d, p))
    edges = {}
    boundaries = []
    strong = True
    intra = Span(internal(parts, B), p)
    for i, j in combinations(range(3), 2):
        edges[i, j] = meet(parts[i], parts[j], d, p)
        for x in edges[i, j]:
            b = [(0,) * d] * 3
            b[i], b[j] = x, mod(scale(-1, x), p)
            boundaries.append(tuple(b))
            strong &= all(not intra.reduce(B(x, y)) for y in parts[3-i-j])
    quotient = Span((sum(b, ()) for b in boundaries), p)
    h = [u for u in z if quotient.insert(sum(u, ()))]
    assert len(quotient) == len(z)
    m = (len(Span(sum(parts, ()), p)) - sum(map(len, parts))
         + sum(map(len, edges.values())) - len(meet(edges[0, 1], parts[2], d, p)))
    assert m == -len(h)
    for u, v in product(boundaries, z):
        assert not intra.reduce(B(u[0], v[1]))
        assert not intra.reduce(wedge(u, v, B))
    for u in z:
        assert not any(mod(wedge(u, u, B), p))
        assert not intra.reduce(minus(carry(u, B), B(u[0], u[1])))
        assert not intra.reduce(scale(2, carry(u, B)))
        for v in z:
            w = wedge(u, v, B)
            assert not any(mod(minus(w, wedge(u[1:]+u[:1], v[1:]+v[:1], B)), p))
            assert not intra.reduce(minus(w, scale(2, B(u[0], v[1]))))
            s = tuple(add(x, y) for x, y in zip(u, v))
            assert not intra.reduce(minus(carry(s, B), add(carry(u, B), carry(v, B))))
    xi = intra.gain(carry(u, B) for u in h)
    omega = intra.gain(wedge(u, v, B) for u, v in combinations(h, 2))
    if B is sym:
        assert xi == (len(h) if p == 2 else 0)
        assert omega == (0 if p == 2 else len(h) * (len(h)-1) // 2)
    return h, m, len(intra), xi, omega, strong


def row(label, *values):
    print('|', label, '|', ' · '.join('`' + str(x).replace(' ', '') + '`' for x in values), '|')


def check_descent():
    a, c, b, d, x, z = axes(6)
    bad = ((a, c, x), (b, d, x), (add(a, b), add(c, d), z))
    for p in (0, 2, 3):
        h, m, size, xi, omega, strong = inspect(bad, 6, p)
        assert (m, size, strong) == (-2, 17 if p != 2 else 15, False)
        assert Span(internal(bad), p).reduce(sym(x, z))
        if not p:
            row('Failed inclusion over Q, (t, dim S, rk Ω)', (len(h), size, omega))
    # Every subspace of F_p^3 is zero, a line, the kernel of a line, or the whole space.
    for p in (2, 3):
        lines = [v for v in product(range(p), repeat=3) if next(filter(bool, v), 0) == 1]
        spaces = [(), axes(3)] + [(v,) for v in lines]
        for normal in lines:
            basis = Span(p=p)
            spaces.append(tuple(v for v in lines if dot(v, normal) % p == 0 and basis.insert(v)))
        assert len(spaces) == 2*(p*p+p+1)+2
        assert len({tuple(i for i,v in enumerate(lines) if not Span(U,p).reduce(v))
                    for U in spaces}) == len(spaces)
        total = failures = 0
        for triad in pairs(spaces, 3):
            *_, strong = inspect(triad, 3, p)
            failures += int(not strong)
            total += 1
        row(f'Unordered triples in F{p}³ (tested, failed inclusion, failed descent)', (total, failures, 0))

    # Over Z[1/2] the two projections have a single 3-torsion direction.
    a, b, c, d = axes(4)
    blocks = ((a, c), (b, d), (add(a, b), add(c, d), scale(3, c)))
    def torsion(v, w):
        return ((v[0]*w[3]+v[3]*w[0]-v[2]*w[1]-v[1]*w[2]) % 3,)
    u = (a, b, scale(-1, add(a, b)))
    v = (c, d, scale(-1, add(c, d)))
    assert all(x == (0,) for x in internal(blocks, torsion))
    test = -inspect(blocks, 4)[1], wedge(u, v, torsion)[0] % 3
    assert test == (1, 2)
    row('Z[1/2] (generic rank H, Ω mod 3)', test)


def split(t):
    n = max(2, t)
    e = axes(3*n-t)
    x, y = e[:n], e[n:2*n]
    return x, y, tuple(map(add, x, y[:t]+e[2*n:]))


def scrambling():
    rng = Random(19403)
    for trial in range(30):
        t = 1 + trial % 3
        u = split(t)
        d = len(u[0][0])
        change = list(axes(d))
        for _ in range(2*d):
            i, j = rng.sample(range(d), 2)
            change[i], change[j] = change[j], add(change[i], scale(rng.choice((-3, 1, 2)), change[j]))
        altered = tuple(tuple(apply(change, x) for x in block) for block in u)
        for p in (0, 2):
            assert inspect(u, d, p)[1:] == inspect(altered, d, p)[1:]
    row('Unimodular changes preserving t, m, dim S, rk Ξ, rk Ω over Q and F2', '30/30')


def apply(A, x):
    return tuple(dot(r, x) for r in A)


def gram(rows, bias):
    cols = tuple(zip(*rows))
    return tuple(tuple(dot(x, y) + bias*(i == j) for j, y in enumerate(cols))
                 for i, x in enumerate(cols))


def certify_spd(A):
    assert tuple(zip(*A)) == A
    while A:
        first, *rest = A
        assert first[0] > 0
        A = tuple(minus(r[1:], scale(Q(r[0], first[0]), first[1:])) for r in rest)


def scalar(A):
    return lambda x, y: (dot(x, apply(A, y)),)


def raw(A, h):
    B = scalar(A)
    K = tuple(tuple(wedge(u, v, B)[0] for v in h) for u in h)
    assert all(K[i][j] == -K[j][i] for i in range(len(K)) for j in range(len(K)))
    return K


def flux(A, u):
    x, y, z = u
    def w(a, b):
        return dot(a, apply(A, b)) - dot(apply(A, a), b)
    assert w(x, y) == w(y, z) == w(z, x)
    return w(x, y)


def hilbert(d):
    return tuple(tuple(Q(1, i+j+1) for i in range(d)) for j in range(d))


def stress(K, d, n):
    """Build the doubled form explicitly and pad the unused coordinates."""
    A = [[0]*d for _ in range(d)]
    for i, r in enumerate(K):
        for j, x in enumerate(r):
            A[i][j+n] = A[j+n][i] = x
    return tuple(map(tuple, A))


def metric_tests():
    rng = Random(20270102)  # Input convention for the five Onsager Gram matrices.
    summary, scalar_ranks, self_flux = [], [], []
    for t in range(1, 6):
        blocks = split(t)
        n, d = len(blocks[0]), len(blocks[0][0])
        h, m, s, xi, omega, _ = inspect(blocks, d)
        all_cross = [sym(x, y) for a, b in combinations(blocks, 2) for x, y in product(a, b)]
        assert len(h) == t
        # Signal fixture, feature (i,j) at 1-based row i, 0-based column j.
        M = gram([tuple((i*(i+j)+1) % 11 - 5 for j in range(d)) for i in range(1, d+1)], 1)
        D = gram([tuple(rng.randrange(7)-3 for _ in range(d)) for _ in range(d)], 2)
        I, H = axes(d), hilbert(d)
        ranks = []
        quotient_ranks = []
        for A in (M, D, I, H):
            certify_spd(A)
            ranks.append(len(Span(raw(A, h))))
            assert all(flux(A, u) == 0 for u in h)
            # The scalar intra-span exhausts Q. Compute the quotient independently.
            sub = Span(internal(blocks, scalar(A)))
            assert len(sub) == 1
            quotient_ranks.append(sub.gain(wedge(u, v, scalar(A)) for u, v in combinations(h, 2)))
        assert max(quotient_ranks) == 0
        scalar_ranks.append(max(quotient_ranks))
        self_flux.append(int(max(abs(flux(D, u)) for u in h)))
        G = stress(raw(M, h), d, n)
        assert not any(q[0] for q in internal(blocks, scalar(G)))
        assert len(Span(G)) == 2*ranks[0]
        summary.append((m, xi, omega, d*(d+1)//2-s, len(Span(all_cross)), *ranks, len(Span(G))))
        if t == 1:
            # Same symmetric part, two different skew perturbations.
            values = []
            for j in (n, 1):
                E = list(map(list, D))
                E[0][j] += 1
                E[j][0] -= 1
                values.append(flux(E, h[0]))
            assert values == [2, 0]
        if t in (2, 3):
            x, y, _ = blocks
            twisted = (x, y, tuple(map(add, x, (y[1], y[0])+y[2:])))
            reps = inspect(twisted, d)[0]
            K = raw(H, reps)
            assert len(Span(K)) == 2 and abs(K[0][1]) == Q(1, n+1)-Q(1, n+3)
            row(f'Hilbert, swapped matching t={t} (absolute K12, rank)', str(abs(K[0][1])), 2)
    m, xi, omega, quotient, full, signal, onsager, identity, hankel, doubled = map(list, zip(*summary))
    assert (xi, omega, quotient, full) == ([0]*5, [0,1,3,6,10], [6,1,3,6,10], [12,10,21,36,55])
    assert signal == onsager == [0,2,2,4,4] and identity == hankel == [0]*5
    row('W5 m, rk Ξ, rk Ω, dim W̄, span of all raw cross products', m, xi, omega, quotient, full)
    row('Raw K ranks for M, D, identity, Hilbert', signal, onsager, identity, hankel)
    row('Raw D nullities, scalar quotient ranks (all SPD), doubled ranks from M',
        [t-r for t, r in enumerate(onsager, 1)], scalar_ranks, doubled)
    row('D self-flux, t=1 skew perturbations on (1,3) and (1,2)', self_flux, list(map(int, values)))
    # W is evaluated on relations. A boundary can have nonzero W.
    a, b = axes(2)
    blocks = (axes(2),)*3
    test = -inspect(blocks, 2)[1], flux(((0,1),(0,0)), (a,b,(-1,-1)))
    assert test == (0, 1)
    row('All three spaces equal Q², (t, W on a boundary)', test)

    # Rank-five form on the entire t=1 ambient space, basis (x,p,y,q,r=p+e5).
    r = list(axes(5))
    r[1] = minus(r[1], r[4])  # standard coordinates -> coordinates in this basis
    def five_cycle(a, b):
        u, v = apply(r, a), apply(r, b)
        return (sum(c*(u[i]*v[j]+u[j]*v[i]) for i,j,c in
                    [(0,3,1), (0,4,1), (2,4,-1), (1,2,1), (1,3,1)]),)
    assert all(q == (0,) for q in internal(split(1), five_cycle))
    large = Span(tuple(five_cycle(x, y)[0] for y in axes(5)) for x in axes(5))
    assert len(large) == 5
    row('t=1 full ambient form killing all intra-products, rank', len(large))


def field_tests():
    for p in (2, 3, 5, 7, 11):
        tuples = []
        for t in (1, 2, 3):
            parts = split(t)
            basis, _, size, xi, omega, _ = inspect(parts, len(parts[0][0]), p)
            assert len(basis) == t
            tuples.append((size, xi, omega))
        assert [x[0] for x in tuples] == ([8,7,15] if p == 2 else [9,9,18])
        row(f'F{p} (dim S, rk Ξ, rk Ω) for t=1,2,3', *tuples)

    # Three independent intra columns over Z, with an even mixed product.
    a, b = axes(2)
    lines = ((a,), (b,), (add(a, b),))
    def even_cross(u, v):
        x, y, z = sym(u, v)
        return x, z, 2*y
    # Binary columns spanning a sublattice of index two.
    a, b, c, d, e = axes(5)
    binary = ((a, add(c,d)), (b, add(d,e)), (add(a,b), add(c,e)))
    for parts, B in ((lines, even_cross), (binary, sym)):
        dim = len(parts[0][0])
        results = []
        for p in (0, 2, 3, 5, 7, 11):
            z, _, s, xi, _, _ = inspect(parts, dim, p, B)
            assert all(not meet(u, v, dim, p) for u, v in combinations(parts, 2))
            results.append((len(z), s, xi))
        assert all(r == results[0] for r in results[2:])
        assert results[:2] == ([(1,3,0),(1,2,0)] if B is even_cross else [(1,9,0),(2,7,2)])
        row(('Even mixed B' if B is even_cross else 'Binary nonsaturated sum') +
            ' (t, dim S, rk Ξ) over Q then F2', *results[:2])

    # Integral certificate. Nonmembership after reduction implies nonmembership in S_Z.
    parts = split(1)
    a, b = parts[0][0], parts[1][0]
    u = (a, b, scale(-1, add(a, b)))
    squares = add(*(sym(v, v) for v in u))
    C = carry(u)
    assert not any(add(*u)) and any(squares) and scale(-2, C) == squares
    cols = internal(parts)
    nullities = [len(cols)-len(Span(cols, p)) for p in (0, 2)]
    assert nullities == [0, 1]
    assert Span(internal(parts), 2).gain([C]) == 1
    assert all(z % 2 == 0 for z in squares)
    row('W4 order of [Ξ] over Z, intra kernel dimensions over Q and F2', (2,*nullities))


def pump():
    counts, products, slower = [], [], []
    a, b = axes(2)
    for e in (Q(1,10), Q(1,100), Q(1,1000), Q(1,10000), Q(3,10)):
        # On this chamber the invariant fourth entry determines a fixed shear.
        # Certify first passage by exact inequalities on the two adjacent iterates.
        w = flux(((1, e), (0, 1)), (a, b, (-1,-1)))
        assert w == e
        start = (1, 0, e-1, -e)
        step = scale(min(start[-1], 0), (1, -1, 0, 0))
        n = -(-1 // (-step[0]))
        previous, last = (add(start, scale(i, step)) for i in (n-1, n))
        assert previous[0] > 0 >= last[0] and sum(last) == 0 and add(previous, step) == last
        k = -(-1 // (w*w))
        assert (k-1)*w*w < 1 <= k*w*w
        counts.append(n)
        products.append(str(n*e))
        slower.append(k)
    row('W1 N, εN, N for increment W² (ε=10⁻¹…10⁻⁴,3/10)', counts, ','.join(products), slower)


def poly_mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def radical_degree(f):
    def trim(g):
        while g and not g[-1]:
            g = g[:-1]
        return g
    def gcd(a, b):
        while b:
            while len(a) >= len(b):
                r = scale(Q(a[-1], b[-1]), b)
                a = trim(minus(a, (0,)*(len(a)-len(b))+r))
            a, b = b, a
        return a
    f = trim(f)
    return len(f) - len(gcd(f, tuple(i*f[i] for i in range(1, len(f)))))


def polynomials():
    def deriv(a):
        return tuple(i*a[i] for i in range(1,len(a))) + (0,)
    def wr(a, b):
        return minus(poly_mul(a, deriv(b)), poly_mul(deriv(a), b))
    for f, g, expected in (((0,0,-3,1), (4,0,0,0), (0,24,-12)),
                           ((0,0,1), (0,1,0), (0,0,-1))):
        h = scale(-1, add(f, g))
        w = wr(f, g)
        assert w == wr(g, h) == wr(h, f) == expected + (0,)*(len(w)-3)
        r = radical_degree(poly_mul(poly_mul(f,g),h))
        deg = len(f)-1
        if deg == 3:
            assert not any(mod(w, 3)) and r == deg+1
            row('W3 W low to high, W mod 3, (max degree, radical degree)', expected, 0, (deg,r))
        else:
            assert deg == r
            row('W3 common factor, W low to high, (max degree, radical degree)', expected, (deg,r))


def part_control():
    for support in (4, 3):
        a, b, c, d, e, f, g = axes(7)
        parts = ((a, b), (c, d), (e, f), (add(a, c, e), g)) if support == 4 else (
            (a, b), (c, d), (add(a, c), f), (e, g))
        assert all(not meet(x, y, 7, 0) for x, y in combinations(parts, 2))
        u, = relations(parts, 7)
        assert sum(map(any, u)) == support
        S = Span(internal(parts))
        images = [sym(x, y) for x, y in combinations(u, 2)]
        dims = (S.gain(images[:1]), S.gain(images), 28-len(S))
        assert dims == ((1,2,16) if support == 4 else (0,0,16))
        row(f'k=4 support {support} (pair 12, all pairs, dim W̄)', dims)


def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    print('| Independent test | Exact result |')
    print('|---|---|')
    check_descent()
    metric_tests()
    field_tests()
    pump()
    polynomials()
    scrambling()
    part_control()


if __name__ == '__main__':
    main()
