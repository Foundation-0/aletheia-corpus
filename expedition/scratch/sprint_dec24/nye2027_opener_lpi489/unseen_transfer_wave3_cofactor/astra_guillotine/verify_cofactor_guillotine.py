#!/usr/bin/env python3
"""Deterministic, self-contained cofactor audit. p=0 selects Q.

A modular minor witnesses a characteristic-zero lower bound. The atlas uses
separate geometric upper bounds. A shortfall at one point proves nothing
about generic dependence. P denotes C on the parabola, H is tested freely.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, prod

PRIMES = (1000003, 2147483647)
FIELDS = (0,) + PRIMES


def same(actual, wanted, *where):
    if actual != wanted:
        raise ArithmeticError((where, actual, "expected", wanted))


def pair(n):
    return n * (n - 1) // 2 if n > 1 else 0


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def rank(rows, p=0):
    """Eliminate with a pivot dictionary. Use primitive integer rows in Q."""
    pivots = {}
    width = None
    for entries in rows:
        v = list(entries)
        if width is None:
            width = len(v)
        same(len(v), width, "ragged matrix")
        start = 0
        while v:
            for j, x in enumerate(v):
                if (x % p if p else x):
                    break
            else:
                break
            start += j
            v = v[j:]
            u = pivots.get(start)
            if u is None:
                if p:
                    s = pow(v[0], -1, p)
                    v = [x * s % p for x in v]
                else:
                    g = gcd(*v)
                    v = [x // g for x in v]
                pivots[start] = v
                break
            if p:
                # Delay reduction until a row or multiplier becomes a pivot.
                s = v[0] % p
                v = [x - s*y for x, y in zip(v[1:], u[1:])]
            else:
                g = gcd(v[0], u[0])
                s, t = u[0] // g, v[0] // g
                v = [s*x - t*y for x, y in zip(v[1:], u[1:])]
                g = gcd(*v)
                if g > 1:
                    v = [x // g for x in v]
            start += 1
    return len(pivots)


def numbers(seed):
    x = seed
    while True:
        x = (x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield x >> 22


def planar(n, seed, bound):
    # Distinct abscissas and no three collinear over Q.
    source = numbers(seed)
    pts = []
    for i in range(n):
        for _ in range(10000):
            h = next(source) % bound - bound // 2
            if all((i-j)*(h-y) != (i-k)*(h-x)
                   for (j, x), (k, y) in combinations(pts, 2)):
                pts.append((i, h))
                break
        else:
            raise ArithmeticError("point construction failed")
    return pts


def edge_count(parts):
    return pair(sum(parts)) - sum(map(pair, parts))


def maxwell(d, n):
    return d*n - pair(d+1) if n >= d else pair(n)


def graph(parts, remove=None):
    labels = [i for i, a in enumerate(parts) for _ in range(a)]
    cut = None
    if remove is not None:  # pair of part indices
        cut = tuple(labels.index(i) for i in remove)
    edges = [(i, j) for i, j in combinations(range(len(labels)), 2)
             if labels[i] != labels[j] and (i, j) != cut]
    same(len(edges), edge_count(parts) - int(cut is not None), "graph", parts)
    return edges


def rows(n, edges, kind, pts, d):
    for i, j in edges:
        a, b = pts[i], pts[j]
        if kind == "H":
            left, right = b, a
        elif kind == "R":
            left = right = [x-y for x, y in zip(a, b)]
        else:
            dx, dy = a[0]-b[0], a[1]-b[1]
            left = right = [dx**(d-1-r)*dy**r for r in range(d)]
        row = [0]*(n*d)
        row[d*i:d*i+d] = left
        row[d*j:d*j+d] = [-x for x in right]
        yield row


def direct(n, edges, d, kind, p, attempt=0):
    seed = n + 67*d + 513*ord(kind) + p + 1234567*attempt
    source = numbers(seed)
    bound = p or 53
    if kind == "C":
        pts = planar(n, seed, bound)
    elif kind in ("H", "R"):
        pts = [[next(source) % bound - bound//2 for _ in range(d)] for _ in range(n)]
    elif kind == "P":
        xs = sorted({next(source) % (p or 151) for _ in range(3*n)})
        same(len(xs) >= n, True, "curve")
        pts = [(x, x*x) for x in xs[:n]]
    else:
        raise ValueError(kind)
    return rank(rows(n, edges, kind, pts, d), p)


def nonedges(parts):
    i = 0
    for a in parts:
        yield from combinations(range(i, i+a), 2)
        i += a


def gale_rank_q(parts, d, kind):
    """Q dual. Rescale Gale rows by a nowhere-zero linear dependency
    to realize a configuration whose affine coordinates include ones.
    This rescales each pair tensor and hence preserves its rank.
    """
    n = sum(parts)
    m = n-d-int(kind == "R")
    source = numbers(80341 + n*m)
    vectors = [[int(i == j) for j in range(m)] for i in range(m)]
    vectors += [[next(source) % 61 - 30 for _ in range(m)] for i in range(n-m)]
    same(any(all(sum(u[i]*t**j for j, u in enumerate(vectors[m:])) != 0
                 for i in range(m)) for t in range(1, n*m+2)), True, "Gale")
    sym = kind == "R"
    coords = [(i, j) for i in range(m) for j in range(i+1-int(sym), m)]

    def products():
        for a, b in nonedges(parts):
            u, v = vectors[a], vectors[b]
            yield [u[i]*v[j]+(1 if sym else -1)*u[j]*v[i] for i, j in coords]
    return edge_count(parts) - len(coords) + rank(products())


def dual_c_q(parts, d, conic=False):
    """Q elimination in the line arrangement. Eliminate the first star
    using the line-product basis. Homogenize to clear denominators.
    """
    n, a = sum(parts), parts[0]
    h = n-d-2
    w = h-a+1
    if w < 0:
        return edge_count(parts)
    pts = ([(x, x*x) for x in range(n)] if conic else planar(n, 1427, 97))

    def evaluations():
        for i, j in nonedges(parts):
            if i < a:
                continue
            x, y = pts[i]
            u, v = pts[j]
            X, Y, Z = y-v, x*v-u*y, x-u
            factors = [Y+b*X-c*Z for b, c in pts[:a]]
            full = prod(factors)
            same(full != 0, True, "concurrency", i, j)
            # X,Z restrict freely on each line Y+bX-cZ=0.
            out = [full // f * X**l * Z**(w-l) for f in factors for l in range(w+1)]
            out.extend(full * X**r * Y**s * Z**(w-1-r-s)
                       for r in range(w) for s in range(w-r))
            same(len(out), pair(n-d) - pair(a), "dual basis")
            yield out
    return edge_count(parts) - pair(n-d) + pair(a) + rank(evaluations())


def matrix_check(parts, d, p, wanted, kinds="PHRC", remove=None):
    n = sum(parts)
    edges = graph(parts, remove)
    result = []
    for kind, target in zip(kinds, wanted, strict=True):
        if not p and n > 20 and remove is None:
            r = (dual_c_q(parts, d, kind == "P") if kind in "PC"
                 else gale_rank_q(parts, d, kind))
        else:
            for attempt in range(3):
                r = direct(n, edges, d, kind, p, attempt)
                if r >= target:
                    break
        same(r, target, d, parts, p, kind, remove)
        result.append(r)
    return tuple(result)


def partitions(n, largest):
    if not n:
        yield ()
    for a in range(min(n, largest), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest


def gale_bounds(parts, d):
    """Transfer pair-intersection tensors in the Gale space.

    The kernel of summing symmetric tensors supported within parts gives
    row relations on missing edges after zeroing the diagonal coefficients.
    Each used part costs at most its size. A star has independent transfers.
    On a triangle subtract the symmetric square of the triple intersection.
    For alternating tensors there is no diagonal cost. The H upper bound
    below uses only a star, which suffices for the named gap certificates.
    """
    n, a = sum(parts), parts[0]
    f, e = maxwell(d, n), edge_count(parts)
    m = n-d-1
    if m < a:
        return e, e, None, None
    star = -a + sum(max(0, pair(a+x-m+1)-x) for x in parts[1:])
    triangle = None
    if len(parts) >= 3:
        v = parts[:3]
        triangle = (sum(pair(x+y-m+1) for x, y in combinations(v, 2))
                    - pair(sum(v)-2*m+1) - sum(v))
    deficiency = max(0, f-e, star, triangle or 0)
    exterior = sum(pair(a+x-m-1) for x in parts[1:])
    return min(e, f-exterior), f-deficiency, star, triangle


def targets(parts, d):
    # Only use this H upper bound where equality is separately witnessed.
    h, r, _, _ = gale_bounds(parts, d)
    return h, h, r, min(edge_count(parts), maxwell(d, sum(parts)))


def predecessors(parts):
    for i, a in enumerate(parts):
        if i and parts[i-1] == a:
            continue
        smaller = parts[:i] + parts[i+1:] + ((a-1,) if a > 1 else ())
        yield tuple(sorted(smaller, reverse=True))


def census():
    """Finite all-N proof. For N >= B and minimum degree > d, grouping
    parts gives a spanning bipartite subgraph with both sides >= d+1.
    Test its B-vertex seeds. Smaller N use stripping or a rigid predecessor
    with d incident independent rows. All remaining ranks get direct minors.
    """
    gaps = {}
    for d in range(3, 7):
        B = pair(d+2)
        bases = [(B-u, u) for u in range(d+1, B//2+1)]
        for t in bases:
            for p in PRIMES:
                matrix_check(t, d, p, (maxwell(d, B),)*2, "RC")
        rigid = set()
        found = {}
        count = peeled = extended = tested = 0
        for n in range(d, B):
            f = maxwell(d, n)
            for parts in partitions(n, n-1):
                count += 1
                e = edge_count(parts)
                c = min(f, e)
                _, r, _, _ = gale_bounds(parts, d)
                if n-parts[0] <= d:
                    same((r, c), (e, e), "peel", d, parts)
                    peeled += 1
                elif any(t in rigid for t in predecessors(parts)):
                    same((r, c), (f, f), "extend", d, parts)
                    extended += 1
                else:
                    for p in PRIMES:
                        matrix_check(parts, d, p, (r, c), "RC")
                    tested += 1
                if r == f:
                    rigid.add(parts)
                if r < c:
                    found[parts] = c-r
                    values = targets(parts, d)
                    for p in FIELDS:
                        matrix_check(parts, d, p, values)
        same(count, peeled + extended + tested, "exhaustion")
        cones = {t[:-1]: v for t, v in found.items() if t[-1] == 1}
        same(cones, gaps.get(d-1, {}), "cone classification", d)
        bip = {t: v for t, v in found.items() if len(t) == 2}
        same(len(bip), (0, 4, 16, 42)[d-3], "bipartite count")
        other = {t: v for t, v in found.items() if len(t) > 2 and t[-1] > 1}
        same(other, {(7, 6, 2): 1, (7, 7, 2): 1, (8, 6, 2): 1} if d == 6 else {},
             "noncones", d)
        gaps[d] = found
        print("census d", d, "N <", B, "partitions", count, "peeled", peeled,
              "extended", extended, "direct", tested, "boundary", len(bases),
              "gaps (bip,cone,other)", (len(bip), len(cones), len(other)))
    same(gaps[4], {(6, 6): 1, (7, 6): 2, (8, 6): 1, (7, 7): 1}, "atlas d4")
    same(gaps[6][10, 10], 8, "K10,10")
    return gaps


def small_graphs():
    # Direct tests include every small d=3 profile, regardless of pruning.
    count = 0
    for n in range(3, 11):
        for parts in partitions(n, n-1):
            c = min(edge_count(parts), 3*n-6)
            for p in FIELDS:
                matrix_check(parts, 3, p, (c, c), "RC")
            count += 1
    same(gale_bounds((2, 2, 2), 3)[-1], 0, "theta counterexample")
    same(gale_bounds((3, 3, 1), 3)[-1], 0, "theta counterexample")
    for p in FIELDS:
        matrix_check((4, 4), 3, p, (15, 15, 16, 16))
        matrix_check((4, 6), 3, p, (21, 21, 24, 24))
    # Double banana = two K5 minus their common hinge edge.
    banana = [e for z in (2, 5) for e in combinations((0, 1, z, z+1, z+2), 2)
              if e != (0, 1)]
    for p in FIELDS:
        for k in "PHRC":
            same(direct(8, banana, 3, k, p), 17, "banana", k, p)
    print("d3 direct R,C profiles through N=10", count,
          "banana 17, theta=0, K4,4 rank 16 < 18")

    # Smaller noncones in every dimension. For d>=N-1 even K_N is independent.
    runs = 0
    separated = []
    for n in range(6, 16):
        for parts in partitions(n, n-1):
            if len(parts) < 3 or parts[-1] < 2:
                continue
            for d in range(2, n-1):
                if n-parts[0] <= d:
                    continue
                _, r, _, _ = gale_bounds(parts, d)
                c = min(edge_count(parts), maxwell(d, n))
                for p in PRIMES:
                    matrix_check(parts, d, p, (r, c), "RC")
                runs += 1
                if r != c:
                    separated.append((d, parts))
    same(separated, [(6, (7, 6, 2))], "minimality")
    print("noncone k>=3, N<=15, min degree>d", runs, "sole gap", separated)


def moment_operator(a, d, parameters, roots):
    """Compute the true quotient algebra before or after collision.
    For each moment m, lift its functional linearly to higher powers
    by the monic recurrence. Keep the nontrivial r,j equations.
    """
    same(len(roots), a, "root count")
    poly = [1]
    for x in roots:
        poly = [v-x*u for v, u in zip([0]+poly, poly+[0])]
    q = a-d
    lift = [[int(j == d+m) for m in range(q)] for j in range(a)]
    for r in range(d-1):
        lift.append([-sum(poly[i]*lift[r+i][m] for i in range(a)) for m in range(q)])
    powers = []
    for alpha, beta in parameters:
        coeffs = [[1]]
        for j in range(1, d):
            v = coeffs[-1]
            coeffs.append([alpha*x-beta*y for x, y in zip(v+[0], [0]+v)])
        powers.append(coeffs)
    out = []
    for r in range(a):
        for j in range(d):
            if r+j >= d:
                out.append([sum(c*lift[r+i][m] for i, c in enumerate(v[j]) if c)
                            for v in powers for m in range(q)])
    same(len(out), a*d-pair(d+1), "moment count")
    return out


def line_trial(a, b, d):
    """Fraction entry checks at separated roots. t/s,1/s are rational.
    The r-th weighted sum on the left is invertible in the left vertices.
    Check rank equality with the original cofactor matrix over Q.
    """
    left = list(range(-a, 0))
    right = [(z*z+3, z+2) for z in range(1, b+1)]
    raw = list(rows(a+b, graph((a, b)), "C", [(x, 0) for x in left]+right, d))
    # Reversing components swaps dx and dy powers. Both end signs matter.
    pars = []
    for v, (t, s) in enumerate(right):
        pars.append((Fraction(t, s), Fraction(1, s)))
        for u, x in enumerate(left):
            for j in range(d):
                coeff = (pars[-1][0]-x*pars[-1][1])**j
                row = raw[u*b+v]
                same(Fraction(row[d*u+d-1-j], (-s)**(d-1)), coeff, "left sign")
                same(Fraction(row[d*(a+v)+d-1-j], (-s)**(d-1)), -coeff, "right sign")
    # Clear each point's nonzero cofactor weight s^(d-1) before integer elimination.
    mat = moment_operator(a, d, pars, left)
    integers = []
    for row in mat:
        vals = [x*right[i//(a-d)][1]**(d-1) for i, x in enumerate(row)]
        same(all(y.denominator == 1 for y in vals), True, "clearing")
        integers.append([int(y) for y in vals])
    same(rank(raw), d*b+rank(integers), "pre-collision", a, b, d)


def vandermonde_trial(d, q, b, fields):
    a = q + d
    idx = [(r, j) for r in range(a) for j in range(d) if r+j >= d]
    zs = range(1, b+1)
    params = [(z, -z**(d+1)) for z in zs]
    table = moment_operator(a, d, params, [0]*a)
    # Shift all Laurent powers by d(q-1) so that the test stays in Z.
    factors = [z**(d*(q-1-m)) for z in zs for m in range(q)]
    seen = set()
    product = []
    for (r, j), row in zip(idx, table, strict=True):
        e = j+d*(d-r)
        seen.add(e)
        compressed = [choose(j, m+d-r)*z**(e+d*(q-1)) for z in zs for m in range(q)]
        same([v*x for v, x in zip(row, factors)], compressed, "product", d, q, b, r, j)
        product.append(compressed)
    same(len(seen), len(idx), "exponent collision")
    split = [(z, 0) for z in range(1, d+1)]+[(0, z) for z in range(1, b-d+1)]
    block = moment_operator(a, d, split, [0]*a)
    for (r, j), row in zip(idx, block, strict=True):
        same(row, [x**j * int(r == d+m) if y == 0 else (-y)**j * int(r+j == d+m)
                   for x, y in split for m in range(q)], "zero split", d, q, b)
    block_rank = q*d + sum(min(b-d, d-1-m) for m in range(min(q, d-1)))
    if a+b <= 3*d:
        same(block_rank, q*b, "independent block")
    if min(a, b) >= 2*d-1:
        same(block_rank, len(idx), "spanning block")
    for p in fields:
        same(rank(block, p), block_rank, "Vandermonde", d, a, b, p)
        same(rank(product if p else table, p), min(len(idx), q*b), "monomial", d, a, b, p)
    return block_rank


def abs_det(rows):
    """Fraction-free elimination with row pivoting."""
    a = [row[:] for row in rows]
    previous = 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(value, previous)
                same(rem, 0, "Bareiss")
        previous = a[k][k]
    return abs(a[-1][-1])


def jet_check():
    """Closure with d=a, slice width w, reversed columns and shifted s."""
    runs = windows = 0
    for a in range(2, 13):
        for q in range(8):
            w, h = q+1, q+a-1
            indices = [(j, l) for j in range(a) for l in range(j+w)]
            factors = [[choose(j, l-m) for m in range(w)] for j, l in indices]
            for i in range(len(indices)-w+1):
                j, r = indices[i]
                # Telescope MacMahon's third product for a single level.
                num = den = 1
                if indices[i+w-1][0] == j:
                    for u in range(1, w+1):
                        for v in range(1, r+1):
                            num *= u+v+j-r-1
                            den *= u+v-1
                same(abs_det(factors[i:i+w])*den, num, "slice", w, a, i)
                windows += 1
            k = len(indices) % w
            if k:
                same(abs_det([row[-k:] for row in factors[-k:]]), 1, "tail", w, a)
            for p in (FIELDS if h <= 8 else PRIMES):
                def coefficients(j, l):
                    e = (h+1)*j+l
                    return [choose(j, l-m)*(pow(z, e, p) if p else z**e)
                            for z in range(1, a+1) for m in range(w)]
                same(rank((coefficients(j, l) for j, l in indices[:a*w]), p),
                     a*w, "Taylor", q, a, p)
                runs += 1
    print("Closure prefixes", runs, "maximal matrices, integer slice determinants", windows)


def operators():
    for d in range(2, 7):
        for q in range(1, 4):
            line_trial(d+q, d+2, d)
    runs = exact = 0
    for d in range(2, 10):
        for q in range(1, d+2):
            for extra in range(1, d+2):
                fields = FIELDS if d <= 5 or (d <= 7 and q+extra == d) else PRIMES
                got = vandermonde_trial(d, q, d+extra, fields)
                if (d, q, extra) == (4, 2, 3):
                    same(got, 13, "split alone falls short of 14")
                runs += 1
                exact += int(0 in fields)
    for d, q, b in ((10, 5, 15), (10, 9, 19), (12, 10, 22), (14, 7, 21),
                    (14, 13, 27), (12, 1, 78), (8, 2, 22)):
        vandermonde_trial(d, q, b, PRIMES)
        runs += 1
    print("separated-root Q reductions 15, monomial + split dual-prime triples",
          runs, "also Q", exact)
    jet_check()


def quick_replay():
    """Recompute the bipartite counts, using the prior noncone census."""
    total = 0
    for d in range(3, 7):
        bound = pair(d+2)
        bip = {(a, b): min((a-d-1)*(b-d-1), bound-a-b)
               for b in range(d+2, bound//2+1) for a in range(b, bound-b)}
        same(len(bip), (0, 4, 16, 42)[d-3], "bip", d)
        if d == 4:
            same(bip, {(6, 6): 1, (7, 6): 2, (8, 6): 1, (7, 7): 1}, "d4")
        other = ((7, 6, 2), (7, 7, 2), (8, 6, 2)) if d == 6 else ()
        total += len(bip) + len(other)  # Singleton parts lift previous gaps.
        same(total, (0, 4, 20, 65)[d-3], "atlas", d)
        print("d", d, "bip", len(bip), "prior noncones k>=3", len(other), "total", total)
    cases = [(4, (6, 6), (32, 35, 36)), (4, (7, 6), (36, 40, 42)),
             (4, (8, 6), (40, 45, 46)), (4, (7, 7), (40, 45, 46)),
             (6, (7, 6, 2), (63, 67, 68)), (6, (7, 7, 2), (69, 74, 75)),
             (6, (8, 6, 2), (69, 74, 75)), (14, (13, 8, 8, 2), (317, 328, 329))]
    for d, parts, (h, r, c) in cases:
        expected = (h, h, r, c)
        same(targets(parts, d), expected, "bounds", d, parts)
        for p in FIELDS:
            matrix_check(parts, d, p, expected)
        print("Q and both primes", d, parts, expected)
    for d, parts, cut, rc in (
            (4, (6, 6), (0, 1), (35, 35)), (4, (7, 6), (0, 1), (40, 41)),
            (5, (8, 8), (0, 1), (60, 63)), (6, (7, 6, 2), (1, 2), (67, 67)),
            (8, (10, 6, 3), (1, 2), (107, 107)), (10, (12, 7, 6), (1, 2), (195, 195))):
        for p in PRIMES:
            matrix_check(parts, d, p, rc, "RC", cut)
    for d, q, b in ((3, 1, 4), (4, 2, 6), (4, 2, 7), (5, 4, 9)):
        line_trial(d+q, b, d)
        split = vandermonde_trial(d, q, b, FIELDS)
        if (d, q, b) == (4, 2, 7):
            same(split, 13, "split vs 14")
    jet_check()
    print("PASS")


if __name__ == "__main__":
    quick_replay()
