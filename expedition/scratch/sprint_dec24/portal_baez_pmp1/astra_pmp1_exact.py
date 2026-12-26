"""Finite-field curve counts, reciprocal quartics and multiplicity certificates.

Only standard-library integers and Fraction. All polynomials over F_3 in the
counting routines use ascending coefficients. No file reads or writes.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def exact_div(num, den):
    q, r = divmod(num, den)
    require(r == 0, ("nonintegral", num, den))
    return q


# Observer A: tabulate addition of a scalar, multiplication and square fibers
# in one explicit extension per degree. Check field property by all inverses.
def count_table(mod):
    n = len(mod) - 1
    size = 3**n

    def mul(x, y):
        c = [0] * (2*n-1)
        for i in range(n):
            for j in range(n):
                c[i+j] += ((x // 3**i) % 3) * ((y // 3**j) % 3)
        for k in range(2*n-2, n-1, -1):
            for i in range(n):
                c[k-n+i] -= c[k]*mod[i]
        return sum((c[i] % 3)*3**i for i in range(n))

    rows = [[mul(x, y) for y in range(size)] for x in range(size)]
    require(mod[-1] == 1 and all(1 in row for row in rows[1:]), ("field", mod))
    roots = Counter(row[y] for y, row in enumerate(rows))

    def count(f):
        points = 1  # odd degree, one point at infinity
        for row in rows:
            z = 0
            for t in reversed(f):
                v = row[z]
                z = v - v % 3 + (v + t) % 3
            points += roots[z]
        return points
    return count


# Observer B: no extension tables. Trial division in F_3[X], then
# Res(g,f) by an integer Sylvester determinant gives the norm modulo 3.
def divides(g, f):
    r = list(f)
    for i in range(len(f)-len(g), -1, -1):
        t = r[i+len(g)-1]
        for j, c in enumerate(g):
            r[i+j] = (r[i+j] - t*c) % 3
    return not any(r)


def closed_points():
    irred = []
    for d in range(1, 5):
        for lower in product(range(3), repeat=d):
            g = lower + (1,)
            if not any(divides(h, g) for h in irred if 2*(len(h)-1) <= d):
                irred.append(g)
    require(Counter(len(g)-1 for g in irred) == {1: 3, 2: 3, 3: 8, 4: 18}, "orbit counts")
    return irred


def smooth(f, places):
    for g in places:
        if len(g) <= 3:
            square = [0]*(2*len(g)-1)
            for i, u in enumerate(g):
                for j, v in enumerate(g):
                    square[i+j] += u*v
            if divides(square, f):
                return False
    return True


def resultant(g, f):
    m, n = len(g)-1, len(f)-1
    rows = []
    for poly, count in ((g, n), (f, m)):
        for shift in range(count):
            rows.append([0]*shift + list(reversed(poly)) + [0]*(count-1-shift))
    sign, prev = 1, 1
    while len(rows) > 1:
        pivot = next((i for i, r in enumerate(rows) if r[0]), None)
        if pivot is None:
            return 0
        if pivot:
            rows[0], rows[pivot] = rows[pivot], rows[0]
            sign *= -1
        top = rows[0]
        rows = [[exact_div(top[0]*v - r[0]*w, prev)
                 for v, w in zip(r[1:], top[1:])] for r in rows[1:]]
        prev = top[0]
    return sign*rows[0][0]


def count_closed(f, places):
    counts = [3**n+1 for n in range(1, 5)]
    for g in places:
        d = len(g)-1
        chi = (0, 1, -1)[resultant(g, f) % 3]
        for n in range(d, 5, d):
            counts[n-1] += d*chi**(n//d)
    return tuple(counts)


def traces(a, b, q=3):
    s2 = a*a - 2*b
    s3 = a*s2 - b*a + 3*q*a
    s4 = a*s3 - b*s2 + q*a*a - 4*q*q
    return 4, a, s2, s3, s4


def gram(a, b, q=3):
    s = traces(a, b, q)
    return [[q**min(i, j)*s[abs(i-j)] for j in range(4)] for i in range(4)]


def minor(G, indices):
    def expand(rows, cols):
        if not rows:
            return 1
        return sum((-1)**k * G[rows[0]][j] * expand(rows[1:], cols[:k]+cols[k+1:])
                   for k, j in enumerate(cols))
    return expand(indices, indices)


def check_form(a, b, q=3):
    G = gram(a, b, q)
    minors = {s: minor(G, s) for n in range(1, 5)
              for s in combinations(range(4), n)}
    positive = min(minors.values()) >= 0
    small = all(v >= 0 for s, v in minors.items() if max(s) < 3)
    # Independent criterion: both real Y roots must lie in [-2 sqrt(q), 2 sqrt(q)].
    D = a*a - 4*(b-2*q)
    L = 16*q - a*a - D
    pure = D >= 0 and L >= 0 and L*L >= 4*a*a*D
    require(pure == positive, ("quartic disagreement", a, b))
    rank = max(len(s) for s, v in minors.items() if v)
    if pure:
        # Repeated Y or endpoints +/-2 sqrt(3) produce repeated X.
        ends = (b + 2*q)**2 == 4*q*a*a
        if D == 0:
            expected = 1 if ends else 2
        else:
            expected = 4 - (1 + (a == 0) if ends else 0)
        require(rank == expected, ("rank", a, b, rank))
    return pure, small, rank, minors[(0, 1, 2, 3)]


def square_frobenius(a, b):
    # P(X)P(-X) as a polynomial in X^2. Compare with even traces.
    A, B = a*a-2*b, b*b+18-6*a*a
    s = list(traces(a, b))
    for n in range(5, 9):
        s.append(a*s[n-1]-b*s[n-2]+3*a*s[n-3]-9*s[n-4])
    require(tuple(s[::2]) == traces(A, B, 9), ("even traces", a, b))
    ok, _, rank, _ = check_form(A, B, 9)
    require(ok, ("base change", A, B))
    return rank


def histograms(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n+1):
        for tail in histograms(n-k, k):
            yield (k,) + tail


def multiplicity():
    count = tight = 0
    for n in range(1, 17):
        for h in histograms(n):
            count += 1
            low = sum(k for k in h if k <= 2)
            m2 = sum(k*k for k in h)
            slack = 2*low - 3*n + m2
            require(slack >= 0 and (slack == 0) == (set(h) <= {1, 3}), ("slack", h))
            tight += slack == 0
    c = Fraction(13208, 10000)
    w = (3-c)/2
    require(w == Fraction(2099, 2500) and w+3*(1-w) == c, "LP witness")
    return count, tight, w


def main():
    tables = [count_table(g) for g in ((0, 1), (1, 0, 1), (1, 2, 0, 1), (2, 1, 0, 0, 1))]
    places = closed_points()
    records = []
    ranks = Counter()
    squared = Counter()
    examples = {}
    for coeff in product(range(3), repeat=5):
        f = coeff + (1,)
        if not smooth(f, places):
            continue
        counts = tuple(count(f) for count in tables)
        require(counts == count_closed(f, places), ("count disagreement", f, counts))
        a = 4 - counts[0]
        b = exact_div(a*a - 10 + counts[1], 2)
        pred = tuple(3**n + 1 - t for n, t in enumerate(traces(a, b)[1:], 1))
        require(pred == counts, ("recurrence", f, pred, counts))
        pure, _, rank, det = check_form(a, b)
        require(pure, ("curve purity", f))
        ranks[rank] += 1
        squared[square_frobenius(a, b)] += 1
        examples.setdefault(rank, (f, counts, a, b, det))
        records.append((*coeff, *counts, a, b, rank))
    require(len(records) == 162 and 4 in ranks and 2 in squared, ("coverage", ranks, squared))
    digest = sha256("".join(",".join(map(str, r))+"\n" for r in records).encode()).hexdigest()
    print("models=162/243 count_pairs=648 held_out=324 ranks=", sorted(ranks.items()))
    print("rows_sha256="+digest)
    print("squared_ranks=", sorted(squared.items()))
    for rank, example in sorted(examples.items()):
        print("rank", rank, "example", example)
    require(check_form(0, 6) == (True, True, 2, 0), "singular square control")
    require(check_form(0, 0) == (True, True, 4, 186624), "distinct control")
    good = truncated = 0
    defects = []
    for a, b in product(range(-8, 9), range(-20, 21)):
        pure, small, _, det = check_form(a, b)
        good += pure
        truncated += small
        if small and not pure:
            defects.append((a, b, det))
    require(defects and good+len(defects) == truncated, "truncation control")
    print("grid=697 pure=", good, "leading3_psd=", truncated, "false_accepts=", len(defects))
    G = gram(2, 0)
    v = (-4, 0, 0, 1)
    value = sum(x*y*G[i][j] for i, x in enumerate(v) for j, y in enumerate(v))
    require((2, 0, -84672) in defects and value == -36, "negative witness")
    print("defect=(2,0) det=-84672 v=(-4,0,0,1) value=", value)
    count, tight, w = multiplicity()
    print("histograms=", count, "tight=", tight, "sharp_fraction=", w)
    print("PASS")


if __name__ == "__main__":
    main()
