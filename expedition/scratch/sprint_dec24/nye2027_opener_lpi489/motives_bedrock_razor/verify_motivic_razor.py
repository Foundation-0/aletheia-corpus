#!/usr/bin/env python3
"""Exact checks for MOTIVES_BEDROCK_RAZOR_REPORT.md. Run python3 -I -B.

Subspaces over F2 are bit sets containing all NONZERO vectors.
Elsewhere vectors are tuples of coefficients (constant coefficient first).
No external dependencies. All search spaces and loop orders are deterministic.
"""
from functools import cache
from fractions import Fraction
from itertools import (combinations, combinations_with_replacement, permutations,
                       product)
from math import comb


def ones(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def extend(space, v):
    if (space >> v) & 1:
        return space
    return space | (1 << v) | sum(1 << (w ^ v) for w in ones(space))


def span(basis):
    s = 0
    for v in basis:
        s = extend(s, v)
    return s


@cache
def plus(x, y):
    for v in ones(y):
        x = extend(x, v)
    return x


def dim(x):
    return x.bit_count().bit_length()


def rank2(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def coordinate(basis):
    return tuple(span(basis[i:]) for i in range(len(basis) + 1))


def binary_flags(n, partial):
    # List every subspace by spanning independent subsets, then all chains.
    spaces = sorted({span(b) for k in range(n + 1)
                     for b in combinations(range(1, 1 << n), k)})
    def chains(x):
        if not x:
            yield (0,)
        for y in spaces:
            if y < x and x & y == y and (partial or dim(y) + 1 == dim(x)):
                for tail in chains(y):
                    yield (x,) + tail
    return list(chains(spaces[-1]))


def brute_bases(n):
    # Independent splitting test. Each set is one Boolean subspace lattice.
    return [frozenset(span(c) for r in range(n + 1) for c in combinations(b, r))
            for b in combinations(range(1, 1 << n), n) if rank2(b) == n]


def grid(P, Q, R):
    return {(i, j, k): dim(x & y & z)
            for i, x in enumerate(P) for j, y in enumerate(Q)
            for k, z in enumerate(R)}


def local_checks(P, Q, R, n):
    d = grid(P, Q, R)
    lifts = []
    H = neg = 0
    for i, j, k in product(*(range(len(f)-1) for f in (P, Q, R))):
        u = P[i] & Q[j] & R[k]
        if not u:
            continue
        a, b, c = u & P[i+1], u & Q[j+1], u & R[k+1]
        h = dim(plus(a, b) & c) - dim(plus(a & c, b & c))
        s = plus(plus(a, b), c)
        m = sum((-1)**(x+y+z) * d[i+x, j+y, k+z]
                for x, y, z in product(range(2), repeat=3))
        g = dim(u) - dim(s)
        assert m == g - h and h >= 0
        assert g + h <= dim(u) - max(map(dim, (a, b, c)))
        H += h
        neg += max(0, -m)
        while s != u:
            v = next(ones(u ^ s))
            s = extend(s, v)
            lifts.append(v)
    assert len(lifts) == n + H and neg <= H <= comb(n, 2)
    if max(map(len, (P, Q, R))) == n + 1:
        assert H == neg
    for flag in (P, Q, R):
        for sub in flag:
            assert span(v for v in lifts if (sub >> v) & 1) == sub
    # Compute X and XX^t, independently rank both over F2.
    X = [sum(v << (n * j) for j in ones(v)) for v in lifts]
    gram = [0] * (n*n)
    for row in X:
        for i in ones(row):
            gram[i] ^= row
    assert rank2(X) == rank2(gram) == len(lifts)
    return H, neg


def test_partial():
    total = hidden = split = 0
    for n in range(1, 4):
        bases = brute_bases(n)
        flags = binary_flags(n, True)
        for P, Q, R in combinations_with_replacement(flags, 3):
            h, neg = local_checks(P, Q, R, n)
            is_split = any(set(P + Q + R) <= b for b in bases)
            assert is_split == (h == 0)
            total += 1
            hidden += int(h > 0 and neg == 0)
            split += int(is_split)
            if n <= 2:
                assert not h or neg > 0
    lines = lambda v: (254, 1 << v, 0)
    dep = tuple(map(lines, (1, 2, 3)))
    ind = tuple(map(lines, (1, 2, 4)))
    assert grid(*dep) == grid(*ind)
    assert local_checks(*dep, 3) == (1, 0) and local_checks(*ind, 3) == (0, 0)
    print(f"F2 partial n<=3 unordered={total} split={split} hidden={hidden}")


@cache
def slice_ranks(flag):
    # Realize this complete flag by an actual sequence of jet rows.
    n = len(flag) - 1
    rows = []
    for x, y in zip(flag, flag[1:]):
        rows.append(next(r for r in range(1, 1 << n)
                         if sum(1 << v for v in ones(x) if (r & v).bit_count()%2 == 0) == y))
    ranks = {}
    for v in ones(flag[0]):
        jv = sum(((v & r).bit_count() % 2) << i for i, r in enumerate(rows))
        ranks[v] = rank2([(jv << i) & ((1 << n) - 1) for i in range(n)])
    return ranks


def complete_checks(P, Q, R, check_tensor):
    n = len(P) - 1
    d = grid(P, Q, R)
    # Pair-pivot supports on all P-levels, including the terminal empty set.
    T = [{(j, k) for j in range(n) for k in range(n)
          if d[i,j,k] + d[i,j+1,k+1] - d[i,j+1,k] - d[i,j,k+1] == 1}
         for i in range(n+1)]
    assert all(len(t) == n-i for i, t in enumerate(T))
    loss = sum(len(x & y) for x, y in zip(T, T[1:]))
    H = sum(len(y - x) for x, y in zip(T, T[1:]))
    assert H + loss == comb(n, 2)
    if check_tensor:
        assert local_checks(P, Q, R, n) == (H, H)
    g = max(sum(index) for index, value in d.items() if value) - (n-1)
    ranks = tuple(map(slice_ranks, (P, Q, R)))
    mu = min(sum(r[v] for r in ranks) for v in ones(P[0]))
    assert mu == 2*n + 1 - g
    assert 0 <= g <= 2*n-2 and loss >= min(g, n-1)
    assert (loss == 0) == (g == 0) == all(
        v == max(0, n-sum(z)) for z, v in d.items())
    return g, loss


def extremizer(n, g):
    # Over F2 the consecutive differences in a hyperplane are XORs.
    std = [1 << i for i in range(n)]
    v = std[-1]
    Q = coordinate(std)
    common = g >= n-1
    R = coordinate(std[:-1][::-1] + [v] if common else std[::-1])
    keep = g - n + 1 if common else g
    def cut(b):
        return [x ^ y for x, y in zip(b, b[1:])]
    b = std[:-1]
    P = [span(std)]
    for _ in range(keep):
        b = cut(b)
        P.append(span(b + [v]))
    if common:
        P.append(span(b))
    else:
        b += [v]
    while b:
        b = cut(b)
        P.append(span(b))
    return tuple(P), Q, R


def test_complete():
    total = 0
    for n in range(1, 5):
        std = tuple(1 << i for i in range(n))
        P = coordinate(std)
        flags = binary_flags(n, False)
        best = [10**6] * (2*n-1)
        # A simultaneous basis sends P,Q to two permutations of the axes.
        for b in permutations(std):
            for R in flags:
                g, loss = complete_checks(P, coordinate(b), R, True)
                best[g] = min(best[g], loss)
                total += 1
        assert best == [min(g, n-1) for g in range(2*n-1)]
    for n in range(1, 10):
        for g in range(2*n-1):
            assert complete_checks(*extremizer(n, g), True) == (g, min(g, n-1))
    print(f"F2 complete n<=4 cases={total} minLoss(n=4)={best} extremizers(n<=9)=81")


def rank(rows, p):
    # Row echelon reduction. p=0 means Q.
    basis = {}
    for row in rows:
        w = [x % p for x in row] if p else list(map(Fraction, row))
        for j in range(len(w)):
            a = w[j]
            if not a:
                continue
            if j not in basis:
                if p:
                    inv = pow(a, -1, p)
                    basis[j] = [(x*inv) % p for x in w]
                else:
                    basis[j] = [x/a for x in w]
                break
            v = basis[j]
            if p:
                w = [(x-a*y) % p for x, y in zip(w, v)]
            else:
                w = [x-a*y for x, y in zip(w, v)]
    return len(basis)


def mono(n, i):
    return tuple(int(j == i) for j in range(n))


def mul(x, y, p):
    return tuple(sum(x[i] * y[j-i] for i in range(j+1)) % p for j in range(len(x)))


def powers(t, n, p):
    values = [mono(len(t), 0)]
    for _ in range(1, n):
        values.append(mul(values[-1], t, p))
    return tuple(values)


def products(F, p):
    return tuple(mul(a, b, p) for a, b in combinations_with_replacement(F, 2))


def product_dim(*arrays, p):
    return rank([sum(row, ()) for row in zip(*[products(x, p) for x in arrays])], p)


def endpoints(n, p):
    # All normalized columns A_i with order i and A_0=1.
    choices = [[(0,)*j + (c,) + rest for c in range(1, p)
                for rest in product(range(p), repeat=n-1-j)] for j in range(1, n)]
    for tail in product(*choices):
        yield (mono(n, 0),) + tail


def third(n, p, m):
    # All normalized columns C_i with constant term one and C_0=1.
    for tail in product(tuple(product(range(p), repeat=m-1)), repeat=n-1):
        if rank(tail, p) == m-1:
            yield (mono(m, 0),) + tuple((1,) + col for col in tail)


def coordinates(x, A, p):
    # Triangular solve in an order-adapted basis of the truncated ring.
    z = []
    for i in range(len(A)):
        t = x[i] - sum(z[j]*A[j][i] for j in range(i))
        z.append(t * pow(A[i][i], -1, p) % p)
    return tuple(z)


def endpoint_data(A, p, reverse=False):
    rows = products(A[::-1] if reverse else A, p)
    coeff = [coordinates(x, A, p) for x in rows]
    return rows, coeff, A == powers(A[1], len(A), p)


def test_rigidity():
    counts = [0, 0]
    gaps = {}
    for n, p in ((2, 2), (2, 3), (3, 2), (3, 3), (4, 2)):
        AA = [endpoint_data(A, p) for A in endpoints(n, p)]
        BB = [endpoint_data(B, p, True) for B in endpoints(n, p)]
        for m in (1, n):
            for C in third(n, p, m):
                cc = products(C, p)
                c_ok = C == powers(C[1], n, p)
                CN = [mul(C[-1], w, p) for w in C[::-1]]
                for (aa, A, a_ok), (bb, B, b_ok) in product(AA, BB):
                    gap = rank([a+b+c for a,b,c in zip(aa,bb,cc)], p) - (2*n-1)
                    assert gap >= 0 and (gap == 0) == (a_ok and b_ok and c_ok), (n,p,m,gap,aa,bb,C,a_ok,b_ok,c_ok)
                    # Independent residual pencil check. Normalization makes A0=BN=C0=1.
                    residuals = []
                    for x, y, z in zip(A, B, cc):
                        err = tuple((z[t]+x[-1]*C[-1][t] -
                                     sum(x[i]*C[i][t] + y[i]*CN[i][t] for i in range(n))) % p
                                    for t in range(m))
                        residuals.append((x[-1]-y[-1],) + err)
                    assert rank(residuals, p) == gap
                    counts[0] += 1
                    counts[1] += gap == 0
                    gaps[gap] = gaps.get(gap, 0) + 1
    print(f"normalized jets cases={counts[0]} rigid={counts[1]} gaps={sorted(gaps.items())}")


def jet_grid(A, B, C, p):
    n = len(A)
    rows = [list(zip(*M)) for M in (A, B, C)]
    return {(i,j,k): n-rank(rows[0][:i] + rows[1][:j] + rows[2][:k], p)
            for i,j,k in product(range(n+1), repeat=3)}


def test_jet_collisions():
    A = tuple(mono(3, i) for i in range(3))
    B = A[::-1]
    C = powers((1,1,0), 3, 3)
    Cs = [C, C[:2] + ((1,0,1),), C[:2] + ((1,2,2),)]
    grids = [jet_grid(A,B,W,3) for W in Cs]
    assert all(v == max(0, 3-sum(u)) for d in grids for u,v in d.items())
    assert Cs[0][2][:2] == Cs[2][2][:2] and Cs[0][2][1] != Cs[1][2][1]
    ranks = [product_dim(A,B,W,p=3) for W in Cs]
    assert ranks == [5,6,6]
    # Without the third point a minimal product space can fail to be geometric.
    A4 = ((1,0,0,0),(0,2,0,0),(0,0,1,0),(0,0,0,1))
    B4 = ((0,0,0,1),(0,0,1,0),(0,2,0,0),(1,0,0,0))
    assert product_dim(A4,B4,p=3) == 7
    assert all(product_dim(A4,B4,tuple((z,) for z in c),p=3) > 7
               for c in product((1,2),repeat=4))
    print(f"F3 n=3 identical d, product ranks={ranks} two-leg n=4 rank=7 extensions=0/16")


def test_trace_and_pencil():
    def moment(weighted):
        return [sum(w*x**(3-i)*y**i for w,x,y in weighted) for i in range(4)]
    u = moment([(3,1,0),(3,0,1),(6,1,1)])
    assert u == moment([(1,2,1),(1,1,2)]) and rank([u[:3],u[1:]], 0) == 2
    # F2, n=2. Slices in ordinary multiplication coordinates, N=e1 e2^t.
    M = [2,0,4,8,16,32]
    L = [1,2,8,0,48,32]
    Z = [10,0,10,0,16,0]
    xor = lambda a,b: [x^y for x,y in zip(a,b)]
    lower = sum(rank2(x) for x in (M,L,xor(M,L)))
    upper = [rank2(x) for x in (Z,xor(M,Z),xor(L,Z))]
    assert lower == 15 and upper == [2,3,3] and (lower+1)//2 == sum(upper)
    print(f"Q cubic rank=2 vs quartic=3 | F2 pencil sum={lower} witness={upper} rank=8")


def test_sparse():
    # Compare raw Hasse prefix ranks with a test using only exponent differences.
    def vp(x, p):
        assert x > 0
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    @cache
    def minor(a, p):
        return rank([[comb(x, j) for x in a] for j in range(len(a))], p)

    total = good = false_pos = 0
    for p in (2, 3, 5, 7):
        for n in range(1, 13):
            for a in combinations(range(12), n):
                full = minor(a, p) == n
                good_windows = all(minor(a[i:j], p) == j-i for i in range(n)
                                   for j in range(i+1, n+1))
                isometry = all(vp(a[j]-a[i], p) == vp(j-i, p)
                               for i, j in combinations(range(n), 2))
                assert good_windows == isometry
                total += 1
                good += good_windows
                false_pos += full and not good_windows
    assert minor((0, 2, 3), 2) == 3 and minor((0, 2), 2) == 1
    print(f"Hasse sparse={total} allWindows={good} fullOnlyFalsePos={false_pos}")


def test_odd_flags():
    # Every complete R in dimension 3 over two odd fields, no transversality assumed.
    total = 0
    for p in (3, 5):
        def lines():
            for i in range(3):
                for tail in product(range(p), repeat=2-i):
                    yield (0,)*i + (1,) + tail
        H = list(lines())
        def dot(x, y):
            return sum(a*b for a,b in zip(x,y)) % p
        A = tuple(mono(3, i) for i in range(3))
        count = 0
        for a, v in product(H, repeat=2):
            if dot(a, v):
                continue
            b = next(b for b in H if b != a and not dot(b, v))
            c = next(c for c in A if dot(c, v))
            C = tuple(zip(a, b, c))
            for B in permutations(A):
                d = jet_grid(A, B, C, p)
                g = max(sum(t) for t in d if d[t]) - 2
                h = 0
                for i,j,k in product(range(3), repeat=3):
                    m = sum((-1)**(x+y+z) * d[i+x,j+y,k+z]
                            for x,y,z in product(range(2), repeat=3))
                    assert abs(m) <= 1
                    h += m < 0
                assert 3-h >= min(g,2) and (g == 0) == (h == 3)
                # Independent valuation check via projective points.
                orders = [sum(next(i for i,r in enumerate(zip(*W)) if dot(r,u))
                              for W in (A,B,C)) for u in H]
                assert max(orders) == 2+g
                assert sum(9-x for x in orders) == 3*sum(
                    (p**3-p**j)//(p-1) for j in range(3))
                count += 1
        assert count == 6 * (p*p+p+1) * (p+1)
        total += count
    print(f"F3,F5 complete n=3 cases={total} stability+sliceSum=OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions. Run without -O.")
    test_partial()
    test_complete()
    test_odd_flags()
    test_sparse()
    test_rigidity()
    test_jet_collisions()
    test_trace_and_pencil()
    print("PASS")
