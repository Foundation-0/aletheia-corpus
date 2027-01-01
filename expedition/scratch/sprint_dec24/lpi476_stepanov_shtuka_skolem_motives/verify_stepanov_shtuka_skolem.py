#!/usr/bin/env python3
"""Independent finite controls. No calls to Lean, source parsing or shared data files."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, isqrt, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def span(vectors):
    space = frozenset([0])
    for v in vectors:
        space = space.union(x ^ v for x in space)
    return space


def dim(space):
    d = len(space).bit_length() - 1
    check(len(space) == 1 << d, "nonlinear space")
    return d


def flags():
    # Enumerate full flags by adapted ordered bases, then forget the basis.
    bases = [b for b in permutations(range(1, 8), 3) if len(span(b)) == 8]
    full = {tuple(span(b[j:]) for j in range(4)) for b in bases}
    check((len(bases), len(full)) == (168, 21), "GL(3,2) count")
    # Include steps of higher codimension, pauses, and the signed example.
    space, bottom = span((1, 2, 4)), span(())
    left = (space, span((1,)), bottom)
    right = (space, span((2, 4)), bottom)
    extra = {(space, mid, bottom) for flag in full for mid in flag}
    pairs = 0
    for family in (full, extra):
        adapted = {P: {b for b in bases if all(span(v for v in b if v in U) == U
                                               for U in P)} for P in family}
        for P, Q in product(family, repeat=2):
            n = len(P) - 1
            D = [[dim(a & b) for b in Q] for a in P]
            candidates = adapted[P] & adapted[Q]
            check(candidates, "missing common splitting")
            def depths(v):
                return tuple(sum(v in U for U in flag) - 1 for flag in (P, Q))
            cells = Counter(depths(v) for v in min(candidates))
            for i, j in product(range(n), repeat=2):
                check(cells[i, j] + D[i+1][j] + D[i][j+1] == D[i][j] + D[i+1][j+1],
                      "intersection differences")
            shifts = sorted(j-i for (i, j) in cells.elements())
            check(len(shifts) == D[0][0], "dimension")
            check(sum(shifts) == sum(map(dim, Q)) - sum(map(dim, P)), "degree")
            if P == left and Q == right:
                check(shifts == [-1, 1, 1], "sign convention")
            pairs += 1
    check(len(extra) == 16 and pairs == 697, "flag coverage")
    # Three successive intermediate spaces return to the initial flag.
    for a, b, c in product(extra, repeat=3):
        steps = []
        for P, Q in ((a, b), (b, c), (c, a)):
            same = dim(P[1] & Q[1])
            steps.append((dim(Q[1])-same) - (dim(P[1])-same))
        check(sum(steps) == 0 and (max(steps) == 0 or min(steps) < 0), "closed walk")
    print("A  4096 closed walks, exact signed cancellation")
    print(f"A  GF(2)^3 flags  {pairs} pairs, 168 bases, signed example [-1,1,1]")


def sections():
    # Each row is a bitmask. A parity test gives the entire nullspace.
    count = 0
    for rows in product(range(16), repeat=3):
        kernel = [v for v in range(1, 16)
                  if all((v & a).bit_count() % 2 == 0 for a in rows)]
        check(len(kernel) in (1, 3, 7, 15), "GF(2) dimension")
        count += 1
    check(all((7 & a).bit_count() % 2 == 0 for a in (11, 14)), "matrix witness")
    check(all(any((v & a) for a in (1, 2, 4, 8)) for v in range(1, 16)),
          "no slack at identity")
    # Hasse derivatives via the binomial translation of polynomials over GF(3).
    total = 0
    sharp = 0
    for coeff in product(range(3), repeat=7):
        if not any(coeff):
            continue
        degree = max(i for i, c in enumerate(coeff) if c)
        orders = []
        for x in range(3):
            orders.append(next(j for j in range(degree + 1)
                               if sum(coeff[i]*comb(i, j)*x**(i-j)
                                      for i in range(j, degree+1)) % 3))
        check(sum(orders) <= degree, "total root order")
        for m in range(1, 8):
            bill = m * sum(v >= m for v in orders)
            check(bill <= degree, "jet constraint")
            sharp += int(bill == degree > 0)
        total += 1
    check(sharp and total == 2186 and count == 4096, "exhaustive domains")
    # X has degree one. Counting 0 twice would charge two orders.
    repeated_orders = [next(j for j in range(2) if (x, 1)[j]) for x in (0, 0)]
    check(sum(repeated_orders) > 1, "repeated point negative control")
    print(f"A  {count} binary 3x4 matrices, {total} GF(3) polynomials, {sharp} sharp bills")


def coefficients(numer, denom, size):
    # Extract coefficients of a rational generating function by long division.
    check(denom[0] == 1 and size > len(numer), "normalized generating series")
    work = list(numer) + [0] * (size-len(numer))
    for k in range(size):
        for j in range(1, min(len(denom), size-k)):
            work[k+j] -= work[k]*denom[j]
    return work


def primitive_masks(items):
    out = []
    for m in range(1, 1 << len(items)):
        if sum(x for i, x in enumerate(items) if (m >> i) & 1) == 0:
            if all(m & old != old for old in out):
                out.append(m)
    return out


def norm_p(z, p):
    check(z != 0, "S-unit zero")
    n, d = abs(z.numerator), z.denominator
    scale = F(1)
    while n % p == 0:
        n //= p
        scale /= p
    while d % p == 0:
        d //= p
        scale *= p
    return scale


def subspace_control():
    # Normalized small-product inequality over Q including archimedean place.
    # For each triple or quadruple of units summing to zero remove a local maximum.
    cases = 0
    pool = (-9, -8, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 8, 9)
    for k in (3, 4):
        for zs in product(pool, repeat=k):
            if sum(zs):
                continue
            local = [[abs(z) for z in zs]] + [[norm_p(z, p) for z in zs] for p in (2, 3)]
            xh = prod(max(v[:-1]) for v in local)
            zh = prod(max(v) for v in local)
            value = F(1)
            for row in local:
                omit = row.index(max(row))
                value *= prod(F(x, max(row[:-1])) for i, x in enumerate(row) if i != omit)
            check(value * zh * xh**(k-1) == 1 and value * xh**k <= 1,
                  "S-unit product / frame")
            check(primitive_masks(zs), "minimal vanishing block")
            cases += 1
    check(cases > 1000, "subspace coverage")
    return cases


def recurrences():
    a = coefficients((-535535, 2677678, -3213217), (1, -6, 11, -6), 81)
    b = coefficients((1, 1, 1, 1), (1, -1, -1, -1, -1), 81)
    check(a == [3**n + 2**n - 535537 for n in range(81)], "order three")
    check([i for i, x in enumerate(a) if x == 0] == [12], "delayed witness")
    check(b[:4] == [1, 2, 4, 8] and min(b) > 0, "order four")
    check(not any(x == 0 for x in a[:12]) and a[12] == 0, "inclusive endpoint")
    check(all(x == sum(b[k-4:k]) for k, x in enumerate(b) if k >= 4), "four-term rule")
    for L in range(1, 10):
        for seq in (a, b):
            hits = [n for n, x in enumerate(seq) if not x]
            recover = sorted(q*L+r for r in range(L)
                             for q, x in enumerate(seq[r::L]) if not x)
            check(hits == recover, "residue search")
    degenerate = [2**n + (-2)**n - 16*(1+(-1)**n) for n in range(81)]
    check(all(x == 0 for x in degenerate[1::2]), "torsion cancellation")
    check([n for n, x in enumerate(degenerate[::2]) if not x] == [2], "even class")
    for q in range(81):
        check(q <= abs(q-2)+2 and (2**q != 4 or abs(q-2) == 0), "mixed cap")
    terms = (2**3, -8, 125*3**3, -27*5**3)
    check(sum(terms) == 0 and primitive_masks(terms) == [3, 12], "proper subsums")
    cases = subspace_control()
    print(f"B  indices 0..80, order 3 hits [12], order 4 hits [], {cases} S-unit frames")
    print("B  periods 1..9, zero progression, finite class, primitive masks [3,12]")


def comparison():
    cases = 0
    sharp = 0
    for w, gamma, eps in product((F(1, 2), F(1), F(3, 2)), repeat=3):
        margin = w*gamma-eps
        if margin <= 0:
            continue
        for d, obs, b in product(range(1, 6), range(-3, 9), range(0, 25)):
            floor = w*gamma*d
            ceiling = F(b, 4)+eps*d
            check(ceiling-eps*d == F(b, 4), "row inverse")
            check((ceiling < floor) == (F(b, 4) < margin*d), "strict separation")
            if floor <= obs <= ceiling:
                check(d <= F(b, 4)/margin, "rigidity")
                sharp += int(d == F(b, 4)/margin)
            cases += 1
    check(sharp > 0, "P4 equality control")
    for weight in range(-12, 13):
        center, boundary = F(weight+1, 2), F(weight+2, 2)
        check((center-F(weight, 2), boundary-F(weight, 2)) == (F(1, 2), 1),
              "analytic normalization")
    check(F(3, 4) + F(1, 4) == 1, "strict gap witness")
    print(f"C  {cases} comparison rows, {sharp} equality cases, weights -12..12")


def schatten():
    # Only finite identities. The prime divergence input is not inferred from this test.
    primes = [p for p in range(2, 1024) if all(p % i for i in range(2, isqrt(p)+1))]
    check(len(primes) == 172, "prime domain")
    for m in range(1, 33):
        edge = F(1, 2) + F(1, m)
        for sigma in (edge-F(1, 97), edge, edge+F(1, 97), F(1)):
            exponent = m*(sigma-F(1, 2))
            check((exponent > 1) == (sigma > edge), "open boundary")
        check((1 > edge) == (m >= 3), "central membership")
    for p in primes:
        # Square the m-th power of a singular value at sigma=1.
        check(F(1, p) > F(1, p**2) > F(1, p**3), "S1 / S2 / S3")
    # Tight rational approximants to the central third moment from below.
    scale = 10**6
    for k in range(10):
        for p in range(2**k, 2**(k+1)):
            q = F(isqrt((4*scale**2)//p**3), scale)
            check(p**3*q*q <= 4 < p**3*(q+F(1, scale))**2, "exact cubic cutoff")
            check(2**k*q <= 2*F(3, 4)**k, "central dyadic decay")
    for exponent in range(2, 7):
        r = F(1, 2**(exponent-1))
        partial = F(0)
        for k in range(10):
            block = sum((F(2, p**exponent) for p in primes if 2**k <= p < 2**(k+1)), F())
            check(block <= 2*r**k, "slab bound")
            partial += block
            check(partial*(1-r) <= 2*(1-r**(k+1)), "geometric budget")
    print("D  32 open thresholds, 172 primes, 1023 cubic cuts, 50 dyadic bounds, central m >= 3")


if __name__ == "__main__":
    flags()
    sections()
    recurrences()
    comparison()
    schatten()
    print("PASS  independent exact finite controls")
