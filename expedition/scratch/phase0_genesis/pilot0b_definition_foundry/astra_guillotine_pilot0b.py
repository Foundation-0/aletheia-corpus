#!/usr/bin/env python3
"""Independent exact checks for LPI-490. Run with python3 -I -B, assertions on.

Only the Python standard library is used. No files, subprocesses, or imported
oracles. All ranks are computed over Q or F_p, including cyclotomic ranks
obtained by restriction of scalars. An assertion failure signals disagreement
with a result of this audit, including the expected counterexamples.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, lcm, prod
from random import Random


def integers(v):
    """Clear denominators by a single positive factor."""
    den = lcm(*(x.denominator for x in v))
    return [x.numerator * (den // x.denominator) for x in v]


def rank(rows, p=0):
    """Incremental elimination with primitive integer rows or prime residues."""
    pivots = {}
    for values in rows:
        v = [x % p for x in values] if p else list(values)
        for j in range(len(v)):
            x = v[j]
            if not x:
                continue
            if j not in pivots:
                if p:
                    c = pow(x, -1, p)
                    v = [a * c % p for a in v]
                else:
                    g = gcd(*v)
                    if g > 1:
                        v = [a // g for a in v]
                pivots[j] = v
                break
            u = pivots[j]
            if p:
                for i in range(j, len(v)):
                    v[i] = (v[i] - x * u[i]) % p
            else:
                a = u[j]
                g = gcd(a, x)
                a, b = a // g, x // g
                for i in range(j, len(v)):
                    v[i] = a * v[i] - b * u[i]
                g = gcd(*v)
                if g > 1:
                    v = [t // g for t in v]
    return len(pivots)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def prefix_hulls(matrix, dims, p=0):
    h = [d - rank((row[:d] for row in matrix[:d]), p) for d in dims]
    for i in range(1, len(dims)):
        assert abs(h[i] - h[i - 1]) <= dims[i] - dims[i - 1]
    return tuple(h)


def product_dims(probes, depth, p=0):
    # Keep all positive-degree monomials, with no adjoined constant.
    values = []
    dims = []
    for d in range(1, depth + 1):
        for factors in combinations_with_replacement(probes, d):
            row = [1] * len(probes[0])
            for factor in factors:
                row = [a * b for a, b in zip(row, factor)]
            values.append(row)
        dims.append(rank(values, p))
    return tuple(dims)


def units(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def test_lifts():
    # Symmetric, upper triangular coordinates. Compute the *actual* differential
    # and enumerate all 8^2 unsigned lifts of this fixed binary factorization.
    I = units(3)
    factors = [add(I[0], v) for v in I[1:]]
    pairs = list(combinations_with_replacement(range(3), 2))

    def square(u):
        return tuple(u[i] * u[j] for i, j in pairs)

    base = list(map(square, factors))
    target = tuple(x % 2 for x in add(*base))
    carry = tuple(x // 2 for x in add(*base))
    tangent = [tuple(u[i]*v[j] + u[j]*v[i] for i, j in pairs)
               for u in factors for v in I]
    P = tangent + base
    assert rank(tangent, 2) == 3 and product_dims(P, 2, 2) == (5, 6)
    witness = [int(i == j) for i, j in pairs]
    assert all(dot(witness, v) % 2 == 0 for v in P) and dot(witness, carry) % 2
    lifts = [[square(add(u, shift)) for shift in product((0, 2), repeat=3)]
             for u in factors]
    outputs = {tuple(x % 4 for x in add(a, b)) for a, b in product(*lifts)}
    assert target not in outputs and add(*base) in outputs

    # Augmenting the tangent by the two summands can give a false positive.
    # No scalar weights are permitted in the unsigned square map.
    pairs = list(combinations_with_replacement(range(2), 2))
    a, b = (1, 0), (1, 1)
    augmented = [square(a), square(b), (0, 1, 0)]
    assert rank(augmented, 2) == 3
    canonical = tuple(x % 2 for x in add(square(a), square(b)))
    assert canonical == (0, 1, 1)
    all_squares = list(map(square, product(range(4), repeat=2)))
    assert all(tuple(t % 4 for t in add(x, y)) != canonical
               for x, y in product(all_squares, repeat=2))
    print("W1 unsigned 2x2 augmented quotient zero, 0 of 256 lifts")

    # Two *bilinear* decompositions with the very same tangent hyperplane.
    I = units(4)
    left = [add(I[0], v) for v in I[1:]]

    def outer(a, b):
        return tuple(x*y for x in a for y in b)

    results = []
    for right in (left, [add(I[j], I[j+1]) for j in range(3)]):
        terms = [outer(a, b) for a, b in zip(left, right)]
        Q = [outer(x, b) for b in right for x in I] + [outer(a, y) for a in left for y in I]
        assert all(sum(v) % 2 == 0 for v in Q)
        assert product_dims(Q, 2, 2) == (15, 16)
        defect = [sum(col) // 2 % 2 for col in zip(*terms)]
        # Test span membership by exact Gaussian elimination.
        results.append((sum(defect), rank(Q + [defect], 2) == 15))
    assert results == [(1, False), (2, True)]
    print("W1 tangent/augmented/degree2 3/5/6, 0 of 64 canonical lifts, "
          "same bilinear P (carry weight, liftable)", results)


def test_curl():
    # Curl of (x.x-1)(Ax+b) has degree <=2. These 15 nodes interpolate
    # constants, pure x_i, x_i^2, and mixed x_i x_j separately over Q.
    I = units(4)
    edges = list(combinations(range(4), 2))
    nodes = [(0,)*4] + I + [tuple(-a for a in e) for e in I]
    nodes += [add(I[i], I[j]) for i, j in edges]
    assert rank([[1, *x, *(x[i]*x[j] for i, j in
                           combinations_with_replacement(range(4), 2))] for x in nodes]) == 15

    def column(a, b):
        # One nonzero component a with coefficient x_b (b=4 means 1).
        return tuple(2 * (x[i]*(j == a) - x[j]*(i == a)) * (*x, 1)[b]
                     + (dot(x, x)-1) * ((j == a and i == b) - (i == a and j == b))
                     for x in nodes for i, j in edges)

    linear = {(i, j): column(i, j) for i, j in product(range(4), repeat=2)}
    diag = [linear[i, i] for i in range(4)]
    sym = diag + [add(linear[i, j], linear[j, i]) for i, j in edges]
    affine = list(linear.values()) + [column(i, 4) for i in range(4)]
    assert all(sum(v) == 0 for v in zip(*diag)) and all(any(v) for v in linear.values())
    assert (rank(linear.values()), rank(sym), rank(affine)) == (15, 9, 19)
    assert rank(diag) == 3 and rank(diag[:3] + [sym[4]]) == 4
    # Same on/off dimensions, different saturated dimensions in Q^64.
    I = units(64)
    closed = [tuple([1]*6 + [0]*58)] + I[6:]
    generating = [tuple(range(1, 65))] + I[6:]
    assert rank(closed[:55]) == rank(generating[:55]) == 55
    assert product_dims(closed, 2) == (59, 59)
    assert rank(generating) == 59
    assert rank([[t**k for t in range(1, 65)] for k in range(1, 65)]) == 64
    print("W5 curl ranks linear/symmetric/affine 15/9/19, "
          "four-plane kernels 1 vs 0, d_infty 59 vs 64")


def walls():
    for bits in product(range(2), repeat=10):
        B = [[0]*4 for _ in range(4)]
        for (i, j), v in zip(combinations_with_replacement(range(4), 2), bits):
            B[i][j] = B[j][i] = v
        prefix_hulls(B, range(5), 2)
    print("T1 all 1024 symmetric 4x4 forms over F2")
    test_lifts()
    grid = list(product(range(-1, 2), repeat=2))
    d = product_dims([(1,)*9, *zip(*grid)], 3)
    eps = tuple(min(9, comb(2+k, k)) - s for k, s in enumerate(d, 1))
    assert d == (3, 6, 8) and eps == (0, 0, 1)
    print("W2 d, epsilon, cubic polynomial/left nullities", d, eps, 10-d[2], 9-d[2])
    plus, minus = (0, 4, 5), (1, 2, 6)
    moments = tuple(sum((F(3, 2)+x)**j for x in plus)
                    - sum((F(3, 2)+x)**j for x in minus) for j in range(4))
    assert moments == (0, 0, 0, -36)
    assert product_dims([(1,)*6, plus+minus], 3) == (2, 3, 4)
    print("W3a shifted moments through degree 3", *moments)
    I = units(5)
    G = [[sum((3-5*s[0]*s[1])*s[i]*s[j] for s in product((-1, 1), repeat=5))
          for j in range(5)] for i in range(5)]  # 96 G
    assert G == [[96*(i == j)-160*({i,j} == {0,1}) for j in range(5)] for i in range(5)]
    det = F(G[0][0]*G[1][1]-G[0][1]**2, 96**2)
    H = [[G[i][j]-G[4][j]-G[i][4]+G[4][4] for j in range(4)] for i in range(4)]
    u = (-3, -3, 2, 2, 2)  # twice the isotropic normal
    assert det == F(-16, 9) and rank(H) == 3
    assert sum(u) == 0 and all(dot(row, u) == 192 for row in G)

    def distances(y):
        return tuple(dot(v, [dot(row, v) for row in G])
                     for v in (add(y, tuple(-a for a in e)) for e in I))

    for y in (I[0], (0,)*5):
        assert (distances(y) == distances(add(y, u))) == (sum(y) == 1)
    print("W3b det, hull, line at sum(y)=1 only", det, 4-rank(H))
    w = (3, 5, 4, 6)
    chi = (1, -1, -1, 1)
    psi = (1, 2, -1, -2)
    twists = [product_dims(q, 3) for q in ([chi], [chi, psi], [chi, chi])]
    assert dot(w, chi) == 0 and sum(w) == 18 and twists == [(1,2,2), (2,4,4), (1,2,2)]
    print("W4 signed/unsigned 0/18, untwisted, separating and repeated probes", twists)
    test_curl()


def walsh(v):
    """All character sums by the butterfly transform, no division."""
    arr = list(v)
    half = 1
    while half < len(arr):
        for start in range(0, len(arr), 2*half):
            for i in range(start, start+half):
                a, b = arr[i], arr[i+half]
                arr[i], arr[i+half] = a+b, a-b
        half *= 2
    return arr


@cache
def flag(n):
    m = n.bit_length()-1
    assert n == 2**m
    idx = sorted(range(n), key=int.bit_count)
    return idx, [sum(i.bit_count() <= k for i in idx) for k in range(m+1)]


def cube(w, p=0):
    idx, dims = flag(len(w))
    moments = walsh(w)
    # Compute ALL ranks directly, even when a complementary dimension is smaller.
    gram = [[moments[i ^ j] for i in idx] for j in idx]
    return prefix_hulls(gram, dims, p)


def reciprocal(w, p):
    if p:
        return [pow(x, -1, p) for x in w]
    return integers([F(1, x) for x in w])


def dual_test(w, p=0):
    h = cube(w, p)
    v = reciprocal(w, p)
    hv = cube(v, p)
    assert h[-1] == hv[-1] == 0 and h[:-1] == hv[-2::-1]
    assert h[-2] == int((sum(v) % p if p else sum(v)) == 0)
    if len(w) == 16:
        # test the stronger characterization of h2 = 5, independently of rank
        f = [(-1)**i.bit_count() * a for i, a in enumerate(v)]
        coeff = walsh(f)
        affine = all((c % p if p else c) == 0 for i, c in enumerate(coeff)
                     if i.bit_count() >= 2)
        assert (h[2] == 5) == affine
        for z in (h, hv):
            assert z[1] or z[2] <= 4
    return h, hv


def cube_examples():
    # vertex i has minus signs on its set bits
    Z = [(-1)**i.bit_count() for i in range(16)]
    g = [3+2*i.bit_count()+16*(i == 0) for i in range(16)]
    w0 = [F(z, t) for z, t in zip(Z, g)]
    normalized = [x / sum(w0) for x in w0]
    assert sum(normalized) == 1
    h, hv = dual_test(integers(normalized))
    assert h == (0,0,4,0,0) and hv == (0,4,0,0,0)
    print("Cube m=4 PEC mass before normalization", sum(w0), "h, inverse h", h, hv)
    # A second sharp family, in every characteristic other than 2 and 3.
    # Direct evaluation avoids Walsh butterflies in the determinant test.
    alt = [F(z, 2*i.bit_count()+(i == 0)) for i, z in enumerate(Z)]
    B = [[1]+[1-2*((x >> j) & 1) for j in range(4)] for x in range(16)]
    M = [[sum(c*v[i]*v[j] for c,v in zip(alt,B)) for j in range(5)] for i in range(5)]
    det = sum((-1)**sum(a > b for j,a in enumerate(s) for b in s[j+1:]) *
              prod(M[i][j] for i,j in enumerate(s)) for s in permutations(range(5)))
    assert det == F(2,27) and sum(alt) == F(-1,24)
    for p in (0, 5, 7, 11):
        assert dual_test(integers(alt), p) == (h, hv)
    print("Alternate spike det G1", det, "same profiles Q, F5, F7, F11")
    harmonic = reciprocal([1]*10 + [-1]*5 + [-5], 0)
    hh = dual_test(harmonic)[0]
    assert sum(harmonic) and hh[3] == 1
    print("Cube m=4 harmonic h", hh, "rank at k=3", 15-hh[3])
    assert dual_test(list(range(1,17)))[0] == (0,)*5
    # Test a full-support family dropping h1=0 and a support dropping Frobenius.
    linear = [z*(1+2*i.bit_count()) for i, z in enumerate(Z)]
    singular = dual_test(reciprocal(linear, 0))[0]
    frame = [int(i.bit_count() <= 1) for i in range(16)]
    sparse = cube(frame)
    assert sum(reciprocal(linear, 0)) and singular[1] and singular[2] == 5
    assert sparse[1:3] == (0,6)
    print("Cube m=4 affine denominator, frame alone", singular, sparse)

    # Arbitrary nondegenerate symmetric control in Walsh coordinates.
    # Pair five quadratics with all five modes of higher degree.
    order, dims = flag(16)
    partner = list(range(16))
    for j in range(5):
        partner[5+j], partner[11+j] = 11+j, 5+j
    gram = [units(16)[j] for j in partner]
    nonf = prefix_hulls(gram, dims)
    assert nonf == (0,0,5,1,0)
    assert gram[5][5] != gram[0][0] and order[5] ^ order[5] == 0
    print("Cube arbitrary symmetric control", nonf)
    bad = dual_test([7]*7 + [-1])[0]
    assert bad == (0,0,1,0)
    print("T2 counterexample m=3", bad)
    for m in (5, 6):
        w = [(-1)**i.bit_count()+2*(i.bit_count() <= 1) for i in range(1 << m)]
        h = dual_test(w)[0]
        assert sum(w) == 2*(m+1) and sum(F(1, x) for x in w) == 2*m-F(2, 3)
        assert h[2] == comb(m, 2) and h[:2]+h[-2:] == (0,)*4
        print("General conjecture m", m, "h", h)


def mask_orbits():
    """Partition all 2^16 Boolean masks under cube automorphisms only.

    Four sign flips and adjacent coordinate transpositions generate the group.
    Each permutes evaluations and sends each Walsh mode to a signed same-degree
    mode. It preserves ranks, degree in Boolean ANF, and bentness.
    """
    generators = [[x ^ (1 << j) for x in range(16)] for j in range(4)]
    for j in range(3):
        generators.append([x ^ ((3 << j) if ((x ^ (x >> 1)) >> j) & 1 else 0)
                           for x in range(16)])
    tables = []
    for perm in generators:
        assert sorted(perm) == list(range(16))
        images = [0]
        for i in perm:
            images += [val | (1 << i) for val in images]
        tables.append(images)
    seen = bytearray(65536)
    for mask in range(65536):
        if seen[mask]:
            continue
        orbit = [mask]
        seen[mask] = 1
        for a in orbit:
            for table in tables:
                b = table[a]
                if not seen[b]:
                    seen[b] = 1
                    orbit.append(b)
        yield mask, len(orbit)
    assert all(seen)


def stress():
    # Generate RM(2,4) truth tables independently of the signed Walsh tests.
    rm = {0}
    for subset in range(16):
        if subset.bit_count() <= 2:
            monomial = sum(1 << x for x in range(16) if x & subset == subset)
            rm |= {word ^ monomial for word in rm}
    assert len(rm) == 2048
    fields = (0, 3, 5, 7)
    counts = {p: Counter() for p in fields}
    norbits = total = nrm = bent = 0
    for mask, size in mask_orbits():
        norbits += 1
        total += size
        supp = [(mask >> i) & 1 for i in range(16)]
        signs = [1-2*b for b in supp]
        nrm += size * (mask in rm)
        bent += size * all(abs(s) == 4 for s in walsh(signs))
        for p in fields:
            h, _ = dual_test(signs, p)
            hs = cube(supp, p)
            counts[p]["signs", h[1], h[2]] += size
            counts[p]["supports", hs[1], hs[2]] += size
    assert (total, nrm, bent) == (65536, 2048, 896)
    print("All 65536 masks, orbits, RM(2,4), bent", norbits, nrm, bent)
    rng = Random(490)
    for p, freq in counts.items():
        print("Field", p or "Q", end=" ")
        for tag in ("signs", "supports"):
            dist = Counter({b: n for (t,a,b), n in freq.items() if t == tag and a == 0})
            assert sum(n for (t,_,_), n in freq.items() if t == tag) == total
            assert max(dist) <= (4 if tag == "signs" else 6)
            print(tag, "h1=0 by h2", sorted(dist.items()), end=" ")
        print()
        # Rational/finite-field weights with more than two levels, including
        # exact harmonic sums and signed supports of varying sizes.
        full = sparse = 0
        for trial in range(256):
            w = ([rng.randrange(1, p) for _ in range(16)] if p else
                 integers([F(rng.choice((-1, 1))*rng.randint(1, 11), rng.randint(1, 9))
                           for _ in range(16)]))
            if trial % 2:
                if p:
                    w[-1] = -sum(w[:-1]) % p
                else:
                    w[-1] = -sum(w[:-1])
                if w[-1]:
                    w = reciprocal(w, p)
                else:
                    w[-1] = 1
            h = dual_test(w, p)[0]
            full += h[1] == 0
            for i in rng.sample(range(16), 1+trial%15):
                w[i] = 0
            hs = cube(w, p)
            if hs[1] == 0:
                assert hs[2] <= 6
                sparse += 1
        print("  256 dense + 256 masked, h1=0 counts", full, sparse)


@cache
def cyclotomic(n):
    # Ascending coefficients. Divide X^n-1 by all proper cyclotomic factors.
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        divisor = cyclotomic(d)
        q = [0]*(len(f)-len(divisor)+1)
        for j in reversed(range(len(q))):
            q[j] = f[j+len(divisor)-1]
            for i, a in enumerate(divisor):
                f[j+i] -= q[j]*a
        assert not any(f)
        f = q
    return tuple(f)


def cycle_hulls(w):
    """Expand each entry of the bilinear Fourier Gram over the power basis."""
    n = len(w)
    poly = cyclotomic(n)
    D = len(poly)-1
    assert D == sum(gcd(i, n) == 1 for i in range(n))
    powers = [units(D)[0]]
    for i in range(n):
        u = powers[-1]
        powers.append(tuple((u[j-1] if j else 0) - u[-1]*poly[j] for j in range(D)))
    assert powers[-1] == powers[0] and len(set(powers)) == n
    # The j-th column of block s is zeta^j * sum_t w[t] zeta^(s*t).
    blocks = [[[sum(c*powers[(s*t+j) % n][i] for t, c in enumerate(w))
                for j in range(D)] for i in range(D)] for s in range(n)]
    # Zero mode, then opposite pairs, with the Nyquist mode included once.
    modes = sorted(range(n), key=lambda x: min(x, n-x))
    M = [[entry for b in modes for entry in blocks[(a+b) % n][i]]
         for a in modes for i in range(D)]
    dims = [D*min(n, 2*k+1) for k in range(1, n//2+1)]
    h = prefix_hulls(M, dims)
    assert all(x % D == 0 for x in h) and h[-1] == 0
    return tuple(x//D for x in h)


def rings():
    print("Ring r, staggered, doubled edge, linear ramp")
    for r in range(2, 10):
        n = 2*r
        amp = [[1]*n, [1+int(t in (0, n-1)) for t in range(n)],
               [1+min(t, n-1-t) for t in range(n)]]
        result = []
        for a in amp:
            w = [(-1)**t*c for t, c in enumerate(a)]
            assert all(w[t] == -w[n-1-t] != 0 for t in range(n))
            result.append(cycle_hulls(w))
        uniform = tuple(min(2*k+1, max(0, n-1-2*k)) for k in range(1, r+1))
        assert result[0] == uniform
        assert result[1] == tuple(max(1, h-2) if h else 0 for h in uniform)
        assert result[2] == (1,)*(r-1)+(0,)
        assert result[1] != uniform or r == 2
        print(r, *result)


def graph(which):
    rook = which == "Rook"
    points = list(product(range(4), repeat=2))
    steps = {(1,0), (3,0), (0,1), (0,3), (1,1), (3,3)}

    def joined(a, b):
        x, y = a
        u, v = b
        if rook:
            return (x == u) != (y == v)
        return ((x-u) % 4, (y-v) % 4) in steps

    A = [[int(joined(a, b)) for b in points] for a in points]
    V = range(16)
    N = [{j for j in V if A[i][j]} for i in V]
    assert all(len(v) == 6 for v in N)
    assert all(len(N[i] & N[j]) == 2 for i, j in combinations(V, 2))
    mult = tuple(16-rank([[A[i][j]-lam*(i == j) for j in V] for i in V])
                 for lam in (6, 2, -2))
    assert mult == (1, 6, 9)
    # Joint pair-color histograms are constant per atomic type and agree.
    def color(i, j):
        return 2 if i == j else A[i][j]

    hist = {}
    for i, j in product(V, repeat=2):
        sig = sorted((color(i,t), color(t,j)) for t in V)
        assert hist.setdefault(color(i,j), sig) == sig
    triangles = [(i,j,k) for i in V for j in N[i] for k in N[i] & N[j]]
    fourth = {len(N[i] & N[j] & N[k]) for i, j, k in triangles}
    local = {sum({i,j,k} <= nbr for i,j,k in triangles) for nbr in N}
    assert len(triangles) == 192 and fourth == {int(rook)} and local == {12*int(rook)}
    # Projector onto E_2 is (A+2I-J/2)/4. Contract two diagonal tensors.
    proj8 = [[2*A[i][j]+4*(i == j)-1 for j in V] for i in V]
    assert rank(proj8) == 6
    norm = F(sum(x**3 for row in proj8 for x in row), 8**3)
    assert norm == F(3, 4)

    # Construct a full eigenbasis from character exponents in Z/4. Evaluate
    # real and imaginary parts separately, so even the complex split is exact.
    def phases(f):
        if rook:  # both coordinates encoded by two binary digits
            return [2*((x & f).bit_count() % 2) for x in V]
        a, b = points[f]
        return [(a*x+b*y) % 4 for x, y in points]

    all_chars = [phases(f) for f in V]
    assert len(set(map(tuple, all_chars))) == 16

    def parts(c):
        return [[v[t] for t in c] for v in ((1,0,-1,0), (0,1,0,-1))]

    chars = [c for c in all_chars if all(dot(row,v) == 2*e for v in parts(c)
                                        for row, e in zip(A,v))]
    assert len(chars) == 6
    conjugates = [chars.index([(-a)%4 for a in c]) for c in chars]
    real_basis = []
    for c in chars:
        for v in parts(c):
            if rank(real_basis+[v]) > len(real_basis):
                real_basis.append(v)
    assert len(real_basis) == 6
    # Test the entire nonzero pattern, including repeated indices.
    support = set()
    for i,j,k in product(range(6), repeat=3):
        phases3 = [(a+b+c)%4 for a,b,c in zip(chars[i], chars[j], chars[k])]
        val = tuple(map(sum, parts(phases3)))
        assert val in ((0,0), (16,0))
        if val[0]:
            support.add((i,j,k))
    blocks = {tuple(sorted(t)) for t in support}
    assert len(blocks) == 2 and len(support) == 12
    assert set.union(*map(set, blocks)) == set(range(6))
    assert support == {t for b in blocks for t in permutations(b)}
    assert F(len(support), 16) == norm
    first, second = sorted(blocks)
    if rook:
        assert conjugates == list(range(6))
    else:
        assert {conjugates[i] for i in first} == set(second)

    def cubic(a,b,c):
        return sum(x*y*z for x,y,z in zip(a,b,c))

    scale = 8 if rook else 4
    for a,b,c in product(real_basis, repeat=3):
        tri = sum(a[i]*b[j]*c[k] for i,j,k in triangles)
        assert tri == scale*cubic(a,b,c)
    # Each nonzero block slice contains [[0,t],[t,0]] for a nonzero
    # coefficient t. Conjugation determines how many blocks must be active.
    # A rational character or its real part attains this lower bound.
    active = {tuple(sorted(conjugates[i] for i in first)), first}
    bound = 2*len(active)
    z = parts(chars[first[0]])[0]
    slice_rank = rank([[cubic(z,u,v) for v in real_basis] for u in real_basis])
    assert slice_rank == bound
    print(which, "multiplicities", mult, "norm^2", norm, "blocks", sorted(blocks),
          "minimum Q,R", slice_rank, "C", 2, "triangle factor", scale,
          "common fourth", *fourth, "local tr A^3", *local)
    return hist


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep the exact checks enabled")
    walls()
    cube_examples()
    stress()
    rings()
    rook = graph("Rook")
    shrikhande = graph("Shrikhande")
    assert rook == shrikhande
    print("All audit checks passed, including reproduction of the counterexamples.")


if __name__ == "__main__":
    main()
