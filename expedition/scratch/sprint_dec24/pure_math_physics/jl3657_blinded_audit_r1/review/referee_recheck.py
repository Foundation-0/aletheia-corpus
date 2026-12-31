"""Independent check for problem 3657. Run with python3 -I -B.

No files or candidate modules are read. Vertices are numbered by increasing
part size. The SHAKE stream specifies integer coordinates, never probabilities.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256, shake_256
from itertools import combinations, product
from math import comb, gcd, isqrt


def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def choose2(x):
    return x * (x - 1) // 2


def bound(d):
    return max(7, comb(d+2, 2))


def cost(parts):
    return sum(choose2(a) for a in parts)


def budget(d, n):
    return n*d - choose2(d+1)


def shapes(limit, smallest=2, max_length=None):
    """Preorder traversal of the tree obtained by dropping the largest part."""
    stack = [((), 0, 0)]
    while stack:
        t, n, c = stack.pop()
        if t:
            yield t, n, c
        if max_length is None or len(t) < max_length:
            for a in range(limit-n, (t[-1] if t else smallest)-1, -1):
                stack.append((t + (a,), n+a, c+choose2(a)))


def series(limit):
    """Coefficient table of product_s (1 - x^s y^C(s,2))^(-1)."""
    counts = [Counter() for _ in range(limit+1)]
    counts[0][0] = 1
    for size in range(2, limit+1):
        for n in range(size, limit+1):
            for e, multiplicity in counts[n-size].items():
                counts[n][e+comb(size, 2)] += multiplicity
    return counts


def pair_tests(d, t):
    n = sum(t)
    for a, b in combinations(t, 2):
        dimension = d - (n-a-b)
        if dimension >= 2:
            yield (a, b, dimension, comb(dimension+2, 2),
                   min(a, b) > dimension and a+b >= comb(dimension+2, 2))


def overlap_excess(m, sub):
    # For <=3 subspaces the ordered formula simplifies to inclusion-exclusion.
    sizes = [min(m, x) for x in sub]
    upper = sum(comb(a+1, 2) for a in sizes)
    for a, b in combinations(sizes, 2):
        upper -= comb(1+max(0, a+b-m), 2)
    if len(sub) == 3:
        upper += comb(1+max(0, sum(sizes)-2*m), 2)
    return cost(sub) - min(upper, comb(m+1, 2))


def split_sizes(t):
    # Bit i is set exactly for a sum of whole parts.
    bits = 1
    for a in t:
        bits |= bits << a
    return [i for i in range(1, sum(t)//2+1) if bits & (1 << i)]


def split_stresses(d, t):
    n = sum(t)
    return max([0]+[(i-d-1)*(n-i-d-1) for i in split_sizes(t) if i >= d+2])


def field_tests():
    for p in PRIMES:
        require(p > 1 and all(p % i for i in range(2, isqrt(p)+1)), p)
    # Also check both primes in the report by Lucas-Lehmer.
    for exponent in (31, 61):
        require(all(exponent % i for i in range(2, isqrt(exponent)+1)), exponent)
        v = 4
        for _ in range(exponent-2):
            v = (v*v-2) % (2**exponent-1)
        require(v == 0, exponent)


PRIMES = (1000003, 1000033)


def locations(d, t, sample):
    payload = repr(("referee-3657", d, t, sample)).encode("ascii")
    raw = shake_256(payload).digest(sum(t)*d)
    return [tuple(x-128 for x in raw[j:j+d]) for j in range(0, len(raw), d)]


def cross_edges(t):
    offset = 0
    for block in t:
        for v in range(offset, offset+block):
            for u in range(offset):
                yield u, v
        offset += block


def primal(X, edges):
    d = len(X[0])
    for u, v in edges:
        row = [0]*(d*len(X))
        for a in range(d):
            dist = X[u][a] - X[v][a]
            row[u*d+a] = dist
            row[v*d+a] = -dist
        yield row


def integer_rank(rows):
    """Gaussian elimination in Q with primitive integer representatives.

    Leading subtractions use a nonzero multiple of the incoming row.
    Dividing by content preserves the row span over Q. No modular shortcuts.
    """
    leaders = {}
    for input_row in rows:
        v = input_row[:]
        j = 0
        while j < len(v):
            if not v[j]:
                j += 1
                continue
            if j not in leaders:
                leaders[j] = v[j:]
                break
            w = leaders[j]
            factor = gcd(w[0], v[j])
            a, b = w[0]//factor, v[j]//factor
            tail = [a*x-b*y for x, y in zip(v[j+1:], w[1:], strict=True)]
            content = gcd(*tail)
            if content > 1:
                tail = [x//content for x in tail]
            j += 1
            v[j:] = tail
    return len(leaders)


def field_rank(rows, prime):
    # Independent column-pivot sweep, keeping only the unpivoted rectangle.
    A = [[x % prime for x in row] for row in rows]
    rank = 0
    for j in range(len(A[0])):
        pick = next((i for i in range(rank, len(A)) if A[i][j]), None)
        if pick is None:
            continue
        A[rank], A[pick] = A[pick], A[rank]
        multiplier = pow(A[rank][j], -1, prime)
        unit = [(x*multiplier) % prime for x in A[rank][j+1:]]
        rank += 1
        for r in A[rank:]:
            val = r[j]
            if val:
                r[j+1:] = [(x-val*y) % prime for x, y in zip(r[j+1:], unit, strict=True)]
    return rank


def null_vectors(matrix):
    """Rational RREF nullspace, with one vector for each free column."""
    A = [list(map(Fraction, row)) for row in matrix]
    piv = []
    width = len(A[0])
    for col in range(width):
        i = len(piv)
        sel = next((j for j in range(i, len(A)) if A[j][col]), None)
        if sel is None:
            continue
        A[sel], A[i] = A[i], A[sel]
        A[i] = [x / A[i][col] for x in A[i]]
        for k, row in enumerate(A):
            if k != i and row[col]:
                A[k] = [x-row[col]*y for x, y in zip(row, A[i], strict=True)]
        piv.append(col)
    result = []
    for k in range(width):
        if k not in piv:
            vec = [Fraction(int(k == j)) for j in range(width)]
            for i, j in enumerate(piv):
                vec[j] = -A[i][k]
            result.append(vec)
    return result


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def quadric(X, t, edges):
    """Construct the whole split stress subspace using actual Gale coordinates."""
    n, d = len(X), len(X[0])
    m = n-d-1
    P = [x+(1,) for x in X]
    kernel = null_vectors(zip(*P, strict=True))
    require(len(kernel) == m, 'affine span', t)
    Z = list(zip(*kernel, strict=True))
    labels = [i for i, a in enumerate(t) for _ in range(a)]
    # For the listed examples one entire side is the largest part.
    cut = n-t[-1]
    require(max(cut, n-cut) < m, t, cut)
    L, H = null_vectors(Z[:cut]), null_vectors(Z[cut:])
    require(len(L) == m-cut and len(H) == m-n+cut, t, 'codimensions')
    stress_rows = []
    for l, h in product(L, H):
        S = [[a*y+b*x for x, y in zip(l, h, strict=True)]
             for a, b in zip(l, h, strict=True)]
        require(any(any(r) for r in S), 'zero S')
        ZS = [[dot(z, r) for r in S] for z in Z]
        omega = [[dot(row, z) for z in Z] for row in ZS]
        for u, row in enumerate(omega):
            require(not any(row[v] for v in range(n) if labels[u] == labels[v]),
                    'forbidden entry', u)
            require(not any(dot(row, column) for column in zip(*P, strict=True)),
                    'Omega P', u)
        weights = [-omega[u][v] for u, v in edges]
        require(any(weights), 'zero stress')
        balance = [0]*(d*n)
        for value, r in zip(weights, primal(X, edges), strict=True):
            for i, x in enumerate(r):
                if x:
                    balance[i] += value*x
        require(not any(balance), 'left kernel')
        stress_rows.append(weights)
    require(len(null_vectors(zip(*stress_rows, strict=True))) == 0, 'dependent stresses')
    return len(stress_rows)


def witness(d, t, sample, rational=False, negative=False):
    X = locations(d, t, sample)
    edges = list(cross_edges(t))
    target = budget(d, len(X))
    require(len(edges) == comb(sum(t), 2)-cost(t) == len(set(edges)), 'edges', t)
    require(integer_rank([list(x)+[1] for x in X]) == d+1, 'span', t)
    products = missing = 0
    if negative:
        require(rational and len(edges) >= target, 'Maxwell', t)
        products = quadric(X, t, edges)
        require(products == split_stresses(d, t) > 0, t)
        missing = max(products-(len(edges)-target), max(overlap_excess(len(X)-d-1, sub)
                                    for sub in combinations(t, 3)))
    if rational:
        r = integer_rank(primal(X, edges))
        require(r == target-missing, 'Q rank', d, t, sample, r, target, missing)
    else:
        r = target
    for p in PRIMES:
        require(field_rank(primal(X, edges), p) == r, 'field', d, t, sample, p, r)
    if rational:
        print("Q-rank", d, t, sample, "edges", len(edges), "target", target,
              "rank", r, "right", d*len(X)-r, "left", len(edges)-r,
              "split products", products, "coordinates", sha256(repr(X).encode()).hexdigest())
    return r


EXAMPLES = [(8, (4, 6, 10)), (9, (5, 6, 12)), (10, (5, 7, 15)),
            (11, (7, 7, 13)), (12, (6, 8, 21)), (12, (2, 6, 6, 15))]


def check_examples():
    for d, t in EXAMPLES:
        n = sum(t)
        m = n-d-1
        require(cost(t) == comb(m+1, 2), t, 'nonedge count')
        tests = list(pair_tests(d, t))
        require(all(r[-1] for r in tests), 'pair test', d, t)
        excess = [max(overlap_excess(m, sub) for sub in combinations(t, k))
                  for k in (2, 3)]
        require(excess[0] <= 0 and (len(t) != 3 or excess[1] > 0), 'O', t)
        print("example", d, t, "m,c", m, cost(t), "pairs", tests,
              "max O excess (two,three)", excess)
        for seed in range(3 if d == 8 else 1):
            witness(d, t, seed, rational=True, negative=True)


def small_split_search():
    # e >= (d+2)(n-d-2) for a split, while tightness gives e = dn-C(d+1,2).
    nonsingle = []
    for d in range(2, 17):
        highest = ((d+2)**2-comb(d+1, 2))//2
        hits = []
        for t, n, c in shapes(highest, 1, 4):
            if len(t) < 3 or n < 2*(d+2) or c != comb(n-d, 2):
                continue
            if split_stresses(d, t) and all(r[-1] for r in pair_tests(d, t)):
                hits.append(t)
                if t[0] >= 2 and d <= 12:
                    nonsingle.append((d, t))
        print('split audit', d, 'N<=', highest, 'no singles', [t for t in hits if t[0] >= 2],
              'with singles', [t for t in hits if t[0] == 1])
    require(set(nonsingle) == set(EXAMPLES), nonsingle)


def window(d, histogram):
    """Count before pruning, then sort by vertex count and part count."""
    cap = bound(d)-1
    observed = [Counter() for _ in range(cap+1)]
    layers = defaultdict(list)
    for t, n, c in shapes(cap):
        observed[n][c] += 1
        if n >= d+2 and n*(n-1)-2*c >= 2*budget(d, n):
            layers[n, len(t)].append(t)
    require(observed[1:] == histogram[1:cap+1], 'generating series', d)
    count = sum(v for n in range(d+2, cap+1) for c, v in histogram[n].items()
                if c <= comb(n-d, 2))
    require(sum(map(len, layers.values())) == count, 'window', d)
    all_count = sum(row.total() for row in observed)
    too_small = sum(row.total() for row in observed[:d+2])
    print('inventory', d, 'all', all_count, 'small', too_small, 'Maxwell rejects',
          all_count-too_small-count, 'retained', count)
    return layers


def big_merge(d, t):
    n = sum(t)
    require(n >= bound(d) and t[0] >= 2, d, t)
    if cost(t) > comb(n-d, 2):
        return False
    a = 0
    for size in reversed(t):
        a += size
        if a > d:
            break
    require(min(a, n-a) >= d+1 and n >= comb(d+2, 2), d, t, a)
    return True


def deletion(d, t, rigid):
    """Try each different part. The singleton case descends in dimension."""
    for i, size in enumerate(t):
        if i and t[i-1] == size:
            continue
        require(sum(t)-size >= d+1, d, t, 'degree')
        if size == 2:
            lower = t[1:]
            n = sum(lower)
            if d == 2:
                ok = n <= 1 or len(lower) >= 2
            elif n >= bound(d-1):
                ok = big_merge(d-1, lower)
            else:
                ok = lower in rigid[d-1]
            if ok:
                return "cone"
        elif t[:i]+(size-1,)+t[i+1:] in rigid[d]:
            return "add"
    return None


def merger(d, t, rigid):
    for i, j in combinations(range(len(t)), 2):
        old = t[:i]+t[i+1:j]+t[j+1:]+(t[i]+t[j],)
        merged = tuple(sorted(old))
        if merged in rigid[d]:
            print("merge", d, t, "<-", merged)
            return True
    return False


def obstruction(d, t):
    n = sum(t)
    m = n-d-1
    require(t[-1] <= m, 'side', d, t)
    # For a fixed d,N the hardest pair has largest sum: the gap
    # C(delta+2,2) - (a+b) increases strictly when delta >= 1.
    a, b = t[-2:]
    delta = a+b-m-1
    if delta >= 2 and comb(delta+2, 2) > a+b:
        require(any(not test[-1] for test in pair_tests(d, t)), d, t)
        require(overlap_excess(m, (a, b)) > 0, 'O two', d, t)
        return "P"
    slack = comb(m+1, 2)-cost(t)
    # If x+y=n-2d-2, then xy <= floor((n-2d-2)^2/4).
    if n >= 2*d+4 and slack < (n-2*d-2)**2//4:
        forced = split_stresses(d, t)
        if forced > slack:
            print("split exception", d, t, "forced", forced, "slack", slack)
            return "Q" if not slack else "split"
    return None


def formula(d, t):
    # Literal test on a window. Check separately from induction.
    n = sum(t)
    if d == 8 and t == (4, 6, 10):
        return False
    for a, b in combinations(t, 2):
        deg = d+a+b-n
        if deg > 0 and (a+b)*2 < (deg+1)*(deg+2):
            return False
    return True


def solve(d, rigid, histogram):
    layers = window(d, histogram)
    tally = Counter()
    flex = []
    new_bases = []
    fingerprint = sha256()
    for layer in sorted(layers):
        for t in layers[layer]:
            verdict = obstruction(d, t)
            if verdict:
                flex.append(t)
                if verdict != "P":
                    require(all(test[-1] for test in pair_tests(d, t)), d, t)
                    print("non-pair", d, t, "O3 excess",
                          max(overlap_excess(sum(t)-d-1, s) for s in combinations(t, 3)))
            else:
                verdict = deletion(d, t, rigid)
                if not verdict:
                    if merger(d, t, rigid):
                        verdict = 'merge'
                    else:
                        verdict = 'base'
                        witness(d, t, 100)
                        new_bases.append(t)
                require(t not in rigid[d], 'duplicate', d, t)
                rigid[d].add(t)
            tally[verdict] += 1
            require((t in rigid[d]) == (formula(d, t) and not (d == 9 and t in NINE)),
                    d, t, verdict)
            fingerprint.update(repr((d, t, verdict)).encode('ascii')+b'\n')
    require(len(set(flex))+len(rigid[d]) == tally.total(), 'table cardinality', d)
    print("certificates", d, tally.total(), sorted(tally.items()), "rigid", len(rigid[d]),
          "flex", len(flex), "flex k>=3", sum(len(t)>2 for t in flex), fingerprint.hexdigest())
    print("bases", d, new_bases)
    print("flex", d, flex)
    # Deterministic samples from the entire rigid set in this dimension.
    pool = sorted(rigid[d], key=lambda t: sha256(repr((d, t, 'check')).encode()).digest())
    for t in pool[:3]:
        witness(d, t, 200)
    print('spot tests', d, pool[:3])
    return tally


NINE = ((5, 6, 12), (5, 6, 13), (4, 7, 14), (4, 7, 15))


def extra_checks():
    for t in NINE[1:]:
        witness(9, t, 500, rational=True, negative=True)
    cone = (1, 4, 6, 10)
    require(all(r[-1] for r in pair_tests(9, cone)) and cost(cone) == comb(12, 2), cone)
    X = locations(9, cone, 501)
    rank = integer_rank(primal(X, cross_edges(cone)))
    require(integer_rank([list(x)+[1] for x in X]) == 10 and rank == budget(9, 21)-1, cone)
    print('cone example', cone, 'rank', rank, 'target', budget(9, 21))
    for d in range(2, 10):
        small, bip = 0, 0
        for t, n, c in shapes(d+1, 1):
            remains = t
            e = d
            while remains and remains[0] == 1 and e > 1:
                e -= 1
                remains = remains[1:]
            test = (len(remains) > 1 or sum(remains) <= 1) if e == 1 else not remains
            require(test == (c == 0), 'small graph', d, t)
            small += 1
        for t, n, c in shapes(bound(d)+2, 2, 2):
            if len(t) == 2:
                jl = t[0] > d and n >= comb(d+2, 2)
                by_test = n >= d+2 and c <= comb(n-d, 2) and formula(d, t)
                require(jl == by_test, 'bipartite', d, t)
                bip += 1
        print('edge cases', d, 'small', small, 'bipartite', bip)


def boundary_tests():
    for d in range(2, 10):
        t = (d+1, comb(d+1, 2))
        witness(d, t, 300, rational=(d <= 8))
        cases = 0
        for parts, n, c in shapes(bound(d)+2):
            if n >= bound(d) and c <= comb(n-d, 2):
                require(big_merge(d, parts), 'boundary', d, parts)
                cases += 1
        print("boundary", d, t, "large merges", cases)
    for d, t in [(2, (2, 2, 2)), (3, (2, 2, 2)), (8, (2, 2, 7, 8)), (8, (4, 7, 8))]:
        witness(d, t, 400, rational=True)


def main():
    field_tests()
    print('fields', PRIMES, 'plus Lucas-Lehmer 31,61')
    check_examples()
    small_split_search()
    histogram = series(bound(9)-1)
    rigid = defaultdict(set)
    counts = [solve(d, rigid, histogram) for d in range(2, 10)]
    require([c.total() for c in counts[:-1]] == [2, 9, 78, 503, 2744, 14386, 74255],
            'wrong sizes')
    print("through 8", sum(c.total() for c in counts[:-1]), sum(counts[:-1], Counter()))
    print("d=9", counts[-1])
    extra_checks()
    boundary_tests()
    print("REFEREE PASS")


if __name__ == "__main__":
    main()
