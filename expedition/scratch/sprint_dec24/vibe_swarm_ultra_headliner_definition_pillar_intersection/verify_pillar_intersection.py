"""Standalone exact finite tests. No source files, network or floating point."""
from fractions import Fraction as Q
from itertools import product

L, QO, O = "LOAD_BEARING", "QUOTIENT_ONLY", "OBSTRUCTED / NO_FORCED_LINK"
ROWS = ("abc", "ERH", "Vojta", "Zilber-Pink", "Shtukas", "Flow", "Motives")
MATRIX = (
    (L, L, L, L, O, QO),
    (L, L, L, L, QO, O),
    (L, L, L, L, O, QO),
    (L, L, L, L, O, QO),
    (QO, QO, QO, QO, QO, QO),
    (L, L, L, L, O, L),
    (QO, QO, QO, QO, O, O),
)


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def matrix_check():
    # Independent column descriptions of the atlas coding, NOT evidence of history.
    general = {"abc", "ERH", "Vojta", "Zilber-Pink", "Flow"}
    partial = {"Shtukas", "Motives"}
    cols = [(general, partial)] * 4 + [
        (set(), {"ERH", "Shtukas"}),
        ({"Flow"}, {"abc", "Vojta", "Zilber-Pink", "Shtukas"}),
    ]
    require(len(MATRIX) == len(set(ROWS)) == len(ROWS) == 7, "rows")
    for name, cells in zip(ROWS, MATRIX):
        require(len(cells) == 6, name)
        for cell, (full, restricted) in zip(cells, cols):
            require(not full & restricted and (full | restricted) <= set(ROWS), "partition")
            expected = L if name in full else QO if name in restricted else O
            require(cell == expected, (name, cell))
    print("Incidence 7 x 6", *(sum(row.count(t) for row in MATRIX) for t in (L, QO, O)))


def guards(prefix, cycle):
    # n ranges over ALL naturals. Positive rank recurs iff it occurs in a period.
    require(bool(cycle), "empty period")
    return (any(r > 0 for r, f, e, b in cycle),
            all(not r or f <= e for r, f, e, b in prefix + cycle),
            all(not r or e <= b for r, f, e, b in prefix + cycle),
            all(f > b for r, f, e, b in cycle))


def countermodels():
    witnesses = [(0, 1, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1)]
    for i, row in enumerate(witnesses):
        for x, y in product((0, 1), repeat=2):
            if x != y:
                require(guards([], [row]) == tuple(i != j for j in range(4)), "drop")
            else:
                require(all(guards([], [(0, *row[1:])])[1:3]), "diagonal")
    alphabet = list(product((0, 1), repeat=4))
    count = 0
    for prefix, a, b in product(alphabet, repeat=3):
        test = guards([prefix], [a, b])
        require(not all(test), "distinct pair survived")
        count += 1
    # A single early extraction, or just infinitely many gaps, is insufficient.
    require(guards([witnesses[3]], [witnesses[0]]) == (False, True, True, True), "prefix")
    require(guards([], [witnesses[0], witnesses[3]]) == (True, True, True, False), "parity")
    bad = {(0, 1), (1, 2)}
    require((0, 2) not in bad and all(a in bad for a in [(0, 1), (1, 2)]), "transitivity")
    print("Four independent drops and", count, "infinite binary streams passed")


def compare(name, cases):
    # Constant scales. On test vectors, a failure of P3 must exclude the vector.
    # The admissibility predicate is supplied by each separate mathematical test.
    accepted = rejected = 0
    for nonzero, floor, terms, budget, admissible in cases:
        total = sum(terms, Q())
        if nonzero:
            require(floor <= total and floor > budget, (name, "lower or gap"))
            require(not admissible or total <= budget, (name, "aggregate"))
            require(not all(guards([], [(1, floor, total, budget)])), name)
            rejected += 1
        else:
            require(admissible and total <= budget, (name, "base"))
            accepted += 1
    require(accepted and rejected, name)
    print(name, "base", accepted, "excluded", rejected)


def heights():
    # Finite valuations of 18 and a lost depth.
    def index(p, a, n):
        require(a > 0 and p >= 2, "index domain")
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        return min(e, n)

    require([(index(2, 18, n), index(3, 18, n)) for n in range(4)]
            == [(0, 0), (1, 1), (1, 2), (1, 2)], "two places")
    # A four-cycle distance gap, with the same test failing on the equilateral star.
    for d, yes in [(2, True), (1, False)]:
        sums = (2, 2*d, 2)
        require((sums[1] > max(sums[0], sums[2])) == yes, "wire metric")
    require(Q(93, 16) > Q(2900, 512), "count ratio")
    r = 512 * (9 + 3)
    require(Q(2900 + 96, r) <= Q(1, 2), "slope")
    cases = []
    for h in map(Q, range(1, 25)):
        weights = [Q(2), Q(3), Q(2)]
        radical = sum(weights)
        bad = h > 2*radical
        # A violation requires r(h-R) > r*h/2. The slope law charges < 3000 h.
        terms = [r*h, *(-r*w for w in weights)]
        slope = sum(terms) < 3000*h
        if bad or slope:
            cases.append((bad, r*h/2, terms, 3000*h, slope))
    compare("abc", cases)

    # Logarithmic determinant in two coordinates. A + U/t has no double pole
    # when U has rank one. Independent residues give a double pole.
    det = lambda a, b, c, d: a*d-b*c
    for a, b, c, d in product(range(-2, 3), repeat=4):
        u, v, w, z = a*c, a*d, b*c, b*d
        require(det(u, v, w, z) == 0, "polar rank")
        for t in (Q(1, 3), Q(1, 5)):
            require(det(1+u/t, v/t, w/t, 1+z/t) == 1+(u+z)/t, "simple pole")
    require(det(1, 0, 0, 1) == 1, "two residues")
    cases = []
    for m, a, b, k in product(range(4), range(1, 4), range(1, 4), range(-8, 5)):
        # Proximity m, multiplicities a,b off S, unit prices 1 and 3/2.
        hd, trunc = m+a+Q(3*b, 2), 1+Q(3, 2)
        cap = Q(1, 2) + Q(1, 4)*6 + 1
        admissible = k+hd <= trunc+cap
        bad = k + m > cap
        if bad or admissible:
            cases.append((bad, k+m, (k, hd, -trunc), cap, admissible))
    compare("Vojta", cases)
    bound = lambda n: 8*n.bit_length()
    require(tuple(map(bound, (32, 64, 128))) == (48, 56, 64), "orbit boundary")
    require(all(n > bound(n) for n in range(64, 4097)), "orbit count")
    print("Rank-one pole, wire gap, slope and dyadic orbit tests passed")


def bareiss(matrix):
    a = [list(row) for row in matrix]
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        require(pivot != 0, "pivot")
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                num = pivot*a[i][j]-a[i][k]*a[k][j]
                q, rem = divmod(num, prev)
                require(rem == 0, "nonintegral division")
                a[i][j] = q
        prev = pivot
    return a[-1][-1]


def forms():
    grid = range(-3, 4)
    weil, hodge, schur = [], [], []
    require(bareiss([[2, 3], [3, 10]]) == 11, "Weil minor")
    require(bareiss([[2, 5], [5, 10]]) == -5, "off circle")
    def pair(a, b):
        return a[0]*b[0] - a[1]*b[1]
    for x, y in product(grid, repeat=2):
        norm = x*x+y*y
        terms = [2*x*x, 6*x*y, 10*y*y]
        require(sum(terms)-norm == (x+3*y)**2, "Weil square")
        weil.append((bool(norm), norm, terms, 0, 2*x+3*y == 3*x+10*y == 0))
        # h,e signed complementary tests give +1,+1 after the primitive sign.
        hodge.append((bool(norm), norm, (pair((x, y), (x, 0)), pair((x, y), (0, -y))),
                      0, all(pair((x, y), b) == 0 for b in [(1, 0), (0, 1)])))
    compare("Weil", weil)
    compare("Hodge", hodge)
    # In degree two, he has coefficients (0,1) in the basis h^2, he.
    require(all(pair((0, 1), (x, 0)) == pair((0, 0), (x, 0)) for x in grid) and
            pair((0, 1), (0, 1)) == -1 != pair((0, 0), (0, 1)), "missing primitive")
    require([bareiss([row[:j] for row in [[3, 1, 0], [1, 3, 0], [0, 0, 2]][:j]])
             for j in (1, 2, 3)] == [3, 8, 16], "positive minors")
    # Free coordinate f, pivot -2, row (2,-2,0).
    for f, x, y, z in product(grid, repeat=4):
        raw = -2*f*f + 4*f*(x-y) + x*x+6*x*y+y*y+2*z*z
        terms = (3*x*x, 2*x*y, 3*y*y, 2*z*z)
        s = sum(terms)
        norm = x*x+y*y+z*z
        require(raw == -2*(f-x+y)**2+s and s-2*norm == (x+y)**2, "Schur")
        if f == x-y:
            schur.append((bool(norm), 2*norm, terms, 0, 3*x+y == x+3*y == 2*z == 0))
    compare("Stage 13", schur)


def arithmetic():
    base, k, length, w, big = 4, 3, 3, 6, 15
    require(length*(base-1)**2 < 2**(w-1) and
            length*(base**k-1)**2 < 2**(big-1), "signed widths")
    def digit(x, i):
        return (-1 if x < 0 else 1)*(abs(x)//base**i % base)
    def lift(x, width):
        h = 2**(width-1)
        return (x+h) % (2*h) - h
    vectors = [(63, -63, 0), (38, -49, 5), (-63,)*3, (63,)*3]
    for xs, ys in product(vectors, repeat=2):
        total = 0
        for i, j in product(range(k), repeat=2):
            dot = sum(digit(x, i)*digit(y, j) for x, y in zip(xs, ys))
            require(lift(dot, w) == dot, "limb")
            total += dot*base**(i+j)
        require(lift(total, big) == sum(x*y for x, y in zip(xs, ys)), "recombination")
    require(lift(27, 5) == -5 and lift(3*63**2, 14) != 3*63**2, "overflow")
    print("Exact signed dot products and two failed width guards passed")


def contraction():
    r, c = Q(1, 4), Q(7, 64)
    q = 2*r
    H = lambda x: c+x*x
    require(c+q*r <= r and q < 1 and H(Q(7, 8)) == Q(7, 8) > r, "ball")
    require(Q(3, 16)+q*r > r, "rejected radius test")
    grid = [Q(i, 64) for i in range(-16, 17)]
    pairs = []
    for x, y in product(grid, repeat=2):
        d = abs(x-y)
        require(abs(H(x)) <= r and abs(H(x)-H(y)) <= q*d, "contraction")
        if d or H(x) == x:
            pairs.append((bool(d), d, (abs(x-y),), q*d, H(x) == x and H(y) == y))
    compare("Newton ball", pairs)
    for j in range(1, 13):
        decay = Q(1, 2**(j*j))
        require(decay**2 < 1 and (1/decay)*decay == 1 and 1/decay >= 2**j, "shear")
    print("Dissipation with algebraic reversal and growing inverse passed")


if __name__ == "__main__":
    matrix_check()
    countermodels()
    heights()
    forms()
    arithmetic()
    contraction()
    print("PASS")
