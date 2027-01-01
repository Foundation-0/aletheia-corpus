#!/usr/bin/env python3
"""Exact finite certificates for the operator theorem and its stated boundaries."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Matrices are lists of rows. The elimination and congruence routines use Q.
def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def zeros(n, m):
    return [[0] * m for _ in range(n)]


def diag(*a):
    return [[x * int(i == j) for j in range(len(a))] for i, x in enumerate(a)]


def tr(a):
    return [list(col) for col in zip(*a, strict=True)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(a, *rest):
    for b in rest:
        cols = tr(b)
        a = [[dot(row, col) for col in cols] for row in a]
    return a


def scale(a, s):
    return [[s*x for x in row] for row in a]


def add(a, b, s=1):
    return [[x+s*y for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def join(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def block(a, b, c, d):
    return join(a, b) + join(c, d)


def gram(a):
    return mul(tr(a), a)


def defect(a, cap=1):
    return add(scale(eye(len(a[0])), cap**2), gram(a), -1)


def rref(a):
    b = [list(map(F, row)) for row in a]
    piv = []
    for j in range(len(a[0])):
        h = len(piv)
        k = next((i for i in range(h, len(b)) if b[i][j]), None)
        if k is None:
            continue
        b[k], b[h] = b[h], b[k]
        b[h] = [x / b[h][j] for x in b[h]]
        for i in range(len(b)):
            if i != h and b[i][j]:
                b[i] = [x-b[i][j]*y for x, y in zip(b[i], b[h], strict=True)]
        piv.append(j)
    return b, piv


def rank(a):
    return len(rref(a)[1]) if a else 0


def null(a):
    b, piv = rref(a)
    basis = []
    for j, v in enumerate(eye(len(a[0]))):
        if j not in piv:
            for i, k in enumerate(piv):
                v[k] = -b[i][j]
            basis.append(v)
    return basis


def inverse(a):
    n = len(a)
    b, piv = rref(join(a, eye(n)))
    check(piv == list(range(n)), "inverse domain")
    return [v[n:] for v in b]


def split(h):
    """H-orthogonal basis. A zero diagonal with off-diagonal mass needs a shear."""
    check(h == tr(h), "symmetric form")
    v = eye(len(h))
    pos, neg = [], []
    while v:
        g = mul(v, h, tr(v))
        i = next((i for i in range(len(g)) if g[i][i]), None)
        if i is None:
            pair = next(((i, j) for i, j in combinations(range(len(g)), 2)
                         if g[i][j]), None)
            if pair is None:
                break
            a, b = pair
            v[a] = add([v[a]], [v[b]])[0]
            continue
        w = v.pop(i)
        (pos if g[i][i] > 0 else neg).append(w)
        cov = mul([w], h)[0]
        v = [add([z], [w], -F(dot(z, cov), g[i][i]))[0] for z in v]
    return pos, neg, v


def index(h):
    return len(split(h)[1])


def strict(h):
    return len(split(h)[0]) == len(h)


def interpolation(p, t, a, d, r):
    """Construct an optimal coupling, including singular contact and rank limits."""
    n, m = len(t[0]), len(t)
    e, f = defect(a), defect(tr(d))
    check(index(e) == index(f) == 0, "diagonal hypotheses")
    h = block(mul(tr(p), e, p), tr(t), t, f)
    pos, neg, rad = split(h)
    ker = null(t)
    fixed = [x+[0]*m for x in ker] + [[0]*n+y for y in eye(m)]
    ext = []
    if pos:
        coefs = null(mul(fixed, h, tr(pos)))
        ext = mul(coefs, pos) if coefs else []
    candidates = ker + [v[:n] for v in rad+ext]
    piv = rref(tr(candidates))[1] if candidates else []
    full = [candidates[j] for j in piv]
    check(len(full) == n-len(neg), "maximal domain")
    w = full[:len(ker)+r]
    b = zeros(m, len(p))
    if w:
        wp = mul(p, tr(w))
        useful = rref(mul(e, wp))[1]
        if useful:
            l = tr([w[i] for i in useful])
            z = mul(p, l)
            dual = mul(tr(z), e)
            b = mul(t, l, inverse(mul(dual, z)), dual)
        check(rank(mul(add(t, mul(b, p), -1), tr(w))) == 0, "agreement")
    actual = block(a, zeros(len(a), len(d[0])), b, d)
    check(index(defect(actual)) == 0 and rank(b) <= r, "legal interpolant")
    loss = rank(add(t, mul(b, p), -1))
    check(loss == max(len(neg), rank(t)-r), "attained lower bound")
    return loss


def master():
    i, z = eye(2), zeros(2, 2)
    sat = diag(1, 0)
    check(interpolation(i, i, sat, sat, 2) == 1, "spent channel")
    check(interpolation(i, diag(0, 1), sat, sat, 2) == 0, "free channel")
    check(interpolation(i, i, i, i, 2) == 2, "off diagonal pivots")
    check(interpolation([[1, 1]], [[1, 0]], [[0]], [[0]], 1) == 1,
          "rectangular collision")
    check(interpolation([[1, 1]], [[1, 1]], [[0]], [[0]], 1) == 0,
          "rectangular equality")
    # Non-normal D spends e1 on the output even though D*D spends e2.
    d = [[0, 1], [0, 0]]
    check(interpolation(i, sat, z, d, 2) == 1, "output orientation")
    check(interpolation(i, sat, z, tr(d), 2) == 0, "orientation control")
    menu = [i, z, sat, d, [[F(3, 5), F(4, 5)], [0, 0]]]
    data = [i, sat, [[1, 1], [1, 2]], [[1, -1], [0, 0]]]
    trials = 0
    for a, d, p, t in product(menu, menu, data, data):
        losses = [interpolation(p, t, a, d, r) for r in range(3)]
        check(losses[0] == rank(t) and losses == sorted(losses, reverse=True),
              "rank monotonicity")
        trials += len(losses)
    # Rank-one observation repair. Too little gain and a wrong direction both fail.
    h = add(gram(i), gram(diag(2, 1)), -1)
    check(index(h) == 1, "missing direction")
    for row, need in [([2, 0], 0), ([1, 0], 1), ([0, 2], 1)]:
        check(index(add(h, gram([row]))) == need, "probe control")
    check(interpolation(i+[[2, 0]], diag(2, 1), [[0, 0, 0]], z, 2) == 0,
          "repaired observation")
    check(interpolation(i+[[2, 0]], diag(2, 1), [[0, 0, 0]], z, 1) == 1,
          "decoder rank still binds")
    print(f"Interpolation | {trials} grid optimizers + singular, rectangular and probe controls")


def hidden(p, t):
    return rank(p+t)-rank(p)


def common_and_moments():
    for t, loss in [([[1, 0]], 1), ([[1, 1]], 0)]:
        check(hidden([[1, 1]], t) == loss, "common decoder")
    # Source projectors diag(E_ii,1) with a common right factor.
    s = [diag(1, 0, 1), diag(0, 1, 1)]
    a = [[0, 1], [0, 1], [1, 0]]
    b = [[0, 0, 1], [1, 1, 0]]
    p = join(*(mul(x, a) for x in s))
    check(mul(b, p) == join(eye(2), eye(2)), "coalesced labels")
    check(hidden(p, join(eye(2), diag(-1, -1))) > 0, "fixed encoder fails")
    for labels, optimum in [((1, -1), 2), ((1, 1), 1)]:
        t = len(set((0,)+labels))
        check(2-2//t == optimum, "direct sum lower bound")
        w = zeros(2, 2) if optimum == 2 else diag(1, 0)
        check(max(rank(w), *(rank(add(diag(c, c), w, -1))
                              for c in labels)) == optimum, "common block costs")
    # Test matrix coefficients, including cancellations.
    choices = [list(map(list, (v[:2], v[2:]))) for v in product((-1, 0, 1), repeat=4)]
    for x, y in product(choices, repeat=2):
        check(2*rank(add(x, y, -1)) <= rank(x)+rank(y)+rank(add(x, y)),
              "amplified rank inequality")
    check([hidden(p, eye(2)) for p in ([[1, 0]], eye(2))] == [1, 0], "paired tests")
    marks = []
    for x, z in [(0, 1), (F(3, 5), F(4, 5))]:
        j = [[0, -z, 0], [z, 0, -x], [0, x, 0]]
        q = add(eye(3), mul(j, j))
        check(mul(q, q) == q and mul(j, q) == zeros(3, 3), "stationary projection")
        marks.append([q[0][0], gram(j)[0][0]])
    check(marks == [[0, 1], [F(9, 25), F(16, 25)]], "marked spectra")
    h = [[1, 1], [0, 1]]
    check(mul(h, tr(marks))[0] == [1, 1] and hidden(h[:1], eye(2)) == 1
          and hidden(h, eye(2)) == 0, "Vandermonde cutoff")
    print("Common maps | 6561 matrix tests, joint cost 2 vs 1, moment loss 1 -> 0")


def legs():
    cases = [(((0, 2), (-1, 1), (-2, 0)), 0),
             (((0, 2), (-1, 1), (-1, -1)), 2),
             (((-1,), (1,)), 0), (((1,), (-1,)), 1),
             (((0, 1), (-2, 2), (-1, 1), (-1, 0)), 0),
             (((-1,), (1,), (-1,)), 0)]
    for rows, expected in cases:
        n = len(rows[0])
        cap = sum(max(0, max(row)) for row in rows)
        origin = (0,)*n
        box = list(product(range(cap+1), repeat=n))
        observed, target = [], []
        count = 0
        for perm in product(*(sorted(set(permutations(row))) for row in rows)):
            states = dict(zip(box, box, strict=True))
            for b in perm:
                states = {h: tuple(x+y for x, y in zip(v, b, strict=True))
                          for h, v in states.items()}
                states = {h: v for h, v in states.items() if min(v) >= 0 and max(v) <= cap}
            row = [int(states.get(h) == origin) for h in box]
            demand = [int(h == origin) for h in box]
            check(sum(row) <= 1, "partial injection")
            survives = int(all(sum(b[j] for b in perm) == 0 and
                               all(sum(b[j] for b in perm[:k]) >= 0
                                   for k in range(1, len(perm))) for j in range(n)))
            check(row[0] == survives and hidden([row], [demand]) == 1-survives,
                  "full box observation")
            if rows == ((-1,), (1,), (-1,)):
                check(row == [0, 1], "wrong incoming height")
            observed.append(row)
            target.append(demand)
            count += survives
        def direct_sum(rows):
            width = len(box)
            return [[0]*(j*width)+v+[0]*((len(rows)-1-j)*width) for j, v in enumerate(rows)]

        lost = hidden(direct_sum(observed), direct_sum(target))
        negative = sum(x < y for p, t in zip(observed, target, strict=True)
                       for x, y in zip(p, t, strict=True))
        check(lost == negative == len(observed)-expected, "direct sum negative index")
        check(count == expected, "leg count")
    print("Legs | full-box returns 0,2,0,1,0,0 and direct sums")


def graph():
    for n, seeds, miss in [(3, [(0, 1), (1, 2)], 0), (4, [(0, 1), (2, 3)], 1)]:
        def color(i, j):
            if i == j:
                return 0
            edge = tuple(sorted((i, j)))
            return 1 << seeds.index(edge) if edge in seeds else 3

        def diff(i, j):
            return [int(k == i)-int(k == j) for k in range(n)]

        pairs = list(combinations(range(n), 2))
        images = set()
        for g in product(range(n), repeat=n):
            if all(color(g[i], g[j]) & ~color(i, j) == 0 for i, j in pairs):
                images.update(tuple(sorted((g[i], g[j]))) for i, j in seeds)
        p = [diff(i, j) for i, j in sorted(images)]
        t = [diff(i, j) for i, j in pairs]
        check(hidden(p, t) == miss, "graph closure")
        if miss:
            check(all(dot(v, [1, 1, 0, 0]) == 0 for v in p)
                  and dot(diff(0, 2), [1, 1, 0, 0]) == 1, "component separator")
        else:
            a = [diff(*edge) for edge in seeds]
            b = [diff(0, 2)]
            check(mul([[1, 1]], a) == b, "signed path")
            check(index(add(scale(gram(a), 2), gram(b), -1)) == 0
                  and index(add(gram(a), gram(b), -1)) == 1, "gain vs kernel")
    print("Graph | Boolean seed loss 0 vs 1, two-edge squared gain 2")


def modrank(rows, prime):
    piv = {}
    for v in rows:
        row = [x % prime for x in v]
        for j in range(len(row)):
            c = row[j]
            if c == 0:
                continue
            if j not in piv:
                piv[j] = [x * pow(c, -1, prime) % prime for x in row]
                break
            row = [(x-c*y) % prime for x, y in zip(row, piv[j], strict=True)]
    return len(piv)


def choi():
    # The four integer arrays are input data from DimensionTenPair, blocksZ.
    b = [
        [[6,0,0,0],[0,6,0,0],[0,0,6,0],[0,0,0,6],[0,0,0,0],[0,0,0,0]],
        [[-12,0,0,0],[0,-6,0,0],[0,0,6,0],[0,0,0,12],[-6,0,6,6],[-6,-6,6,0]],
        [[0,6,-2,0],[6,6,0,2],[-2,0,10,0],[0,2,0,24],[0,0,0,6],[0,-6,6,-6]],
        [[0,0,-4,-3],[0,-2,-3,-4],[-4,-3,11,6],[-3,-4,6,25],[6,6,0,0],[0,-6,6,6]]]
    matrices = []
    for a, c in combinations(range(6), 2):
        cols = []
        for i in range(4):
            for j in range(i, 4):
                cols.append([sum(b[k][a][u]*b[l][c][v]-b[k][a][v]*b[l][c][u]
                                 for k, l in sorted({(i, j), (j, i)}))
                             for u, v in combinations(range(4), 2)])
        matrices.append(tr(cols))
    h = [row[::-1] for row in diag(1, -1, 1, 1, -1, 1)]
    for form, target in [(h, 80), (eye(6), 100)]:
        rows = [sum(mul(tr(x), form, y), []) for x, y in product(matrices, repeat=2)]
        check(modrank(rows, 5) == target, "Kraus span mod 5")

    def vanishing(nodes):
        v = [1]
        for a in nodes:
            v = add([[0]+v], [v+[0]], -a)[0]
        return v

    q = [[j**k for k in range(10)] for j in range(1, 20)]
    u = vanishing(range(1, 10))
    v = vanishing(range(10, 19))
    p = [[dot(u, row)*x for x in row] for row in q]
    check([dot(row, v) for row in p] == [0]*18+[factorial(18)], "slice separator")
    check([hidden(rows, eye(10)) for rows in [p[:18], p, p[:18]+[p[17]]]]
          == [1, 0, 1], "fixed product factor")
    check(all(row[0]*row[1]-row[1]*row[0] == 0 for row in q), "alternating control")
    # For any complementary nine-sets, products are monic with the same 18 roots.
    full = set(range(1, 19))
    count = 0
    for left in combinations(range(1, 19), 9):
        right = full.difference(left)
        check(prod(19-i for i in left)*prod(19-j for j in right) == factorial(18),
              "nineteenth node")
        count += 1
    check(count == comb(18, 9) == 48620, "ordered covers")
    print("Product slices | mod 5 spans 80/100, 48620 covers, 19th node detects all")


def log_bounds(x):
    check(x >= 1, "log series domain")
    t = F(x-1, x+1)
    lo = 2*sum(t**i / i for i in range(1, 25, 2))
    return lo, lo + 2*t**25 / (25*(1-t*t))


def entropy():
    lo, hi = log_bounds(2)
    e0 = sum(F(1, factorial(j)) for j in range(9))
    e1 = e0+F(10, 9*factorial(9))
    check(F(693, 1000) < lo < hi < F(694, 1000)
          and F(367, 1000) < 1/e1 < 1/e0 < F(368, 1000), "constants")
    a = F(7, 20)
    check(a*a < F(1, 8) < F(9, 25)**2 and 3*a > 1, "heavy cutoff")
    b = 3*lo/4
    check(2*b > hi, "no first-level heavy")
    check(F(3, 10) < 1/e1 and F(3, 10)*log_bounds(F(10, 3))[1] < 2*b*a,
          "two first-level heavy")
    check(b*(a+F(1, 2)) > 1/e0, "two second-level heavy")
    check(F(17, 32)*lo > 1/e0 and 3*hi/4 < 1, "rare second level")
    r, s, u = F(33, 64), F(31, 64), F(3, 5)
    w = (r, s*r, s*s*u, s*s*(1-u))
    check(sum(w) == 1 and max(w) == r, "law")
    for k in range(4):
        tail = w[k:]
        cond = [x/sum(tail) for x in tail]
        check(cond[0] > F(1, 2), "one first heavy")
        for x in cond[1:]:
            check(x <= F(2, 5) and all(x*r**(h-1) <= F(1, 2**h)
                                        for h in range(1, 7)), "deep descendant")
    check(s*r*r > F(1, 8) and (1-u)*r*r <= F(1, 8), "changed last split")
    # Reconstruct every leaf mass and retry count using the conditional transitions.
    mass, depth, leaves = F(0), F(0), 0
    for path in product(range(4), repeat=6):
        probability = F(1)
        for k in path:
            for j in range(k):
                probability *= sum(w[j+1:])/sum(w[j:])
            probability *= w[k]/sum(w[k:])
        check(probability == prod(w[k] for k in path), "retry probability")
        mass += probability
        depth += len(path)*probability
        leaves += 1
    check((mass, depth, leaves) == (1, 6, 4096), "tree totals")

    def entropy_lower(x):
        return x*log_bounds(1/x)[0] + (1-x)*log_bounds(1/(1-x))[0]

    kl_upper = 6*(2*hi-(1+s)*entropy_lower(r)-s*s*entropy_lower(u))
    check(kl_upper < F(5, 4) < F(4, 3) < 3*lo-2/e0, "entropy contradiction")
    print("Entropy | four n=3 margins, 4096 leaves of depth 6, retry control")


def quartic():
    cutoff = 8
    start = 2*cutoff+1
    primes = (2, 3, 5)
    ell = prod(primes)
    check(all((ell*e)**2 % p == 0 for p in primes for e in range(p))
          and ell**2 % 7 == 4, "embedded reductions")
    check(1-(start-cutoff)**2+cutoff*(cutoff-1) < 1, "height exclusion")
    for m, h, e in product(range(1, 9), range(1, 9), range(1, 8)):
        check(h-1-e*(m-start) >= start-cutoff, "exterior tag")
    check(21+2*22 == 65 and 1+F(65, 3)-24 == -F(4, 3), "tail exponent")

    def count(m, lam, threshold):
        pair = sum(1 for a in range(1, m+1) if 1 <= m+1-a <= m)
        triple = sum(1 for n in range(1, m+1) if 1 <= m+1-n**4 <= m)
        total = 0
        for e, r in product(range(2), repeat=2):
            if e*r or lam*e or not 1 <= 1+e*(m-threshold) <= m:
                continue
            choices = prod(sum(1 for a in range(1, m+1)
                               if r*(a-1-int(i == 1)) == 0 and (i == 1 or e*(a-1) == 0))
                           for i in range(1, 5))
            total += choices * (triple if e else 1)**3
        return pair**22*total

    extra = []
    for m in range(1, 83):
        base = count(m, ell, start)
        check(base == (m**4+int(m >= 2))*m**22, "reserve stratum")
        diff = F(count(m, 0, start)-base, m**24)
        t = max(i for i in range(m+1) if i**4 <= m)
        check(diff == F(int(m >= start)*t**3, m), "tag stratum")
        extra.append(diff)
    check(next(i for i, x in enumerate(extra, 1) if x) == 17 and extra[16] == F(8, 17),
          "finite separation")
    # Witness the exact tagged point at m=17 in the 65-coordinate model.
    x = [17]+[1, 17]*4+[2, 1, 1]+[1, 1, 17]*3+[1, 17]*22
    check(len(x) == 65 and max(x) == 17 and 1-ell**2 < 1, "point control")
    for height in range(1, 33):
        m = 2*height+1
        for selected, outsider in [(primes, 7), (primes+(7,), 11)]:
            lam = prod(selected)
            check(all(lam**2 % p == 0 for p in selected) and lam**2 % outsider != 0,
                  "prime list")
            check(1-(m-height)**2+height*(height-1) < 1, "prefix bound")
            check(all(count(i, lam, m) == count(i, 0, m) for i in range(1, m)),
                  "pre-tag equality")
            roots = sum(j**4 <= m for j in range(1, m+1))
            check(count(m, 0, m)-count(m, lam, m) == m**23*roots**3 > 0, "first term")
    print("Quartic | 64 pairs, tagged difference 8/17, mod 7 separates")


def physical():
    def step(p, q, s, z, passes):
        u, v = z**p, z**q
        d = diag(u, v)
        shear = [[1, s], [0, 1]]
        w = mul([[1, -s], [0, 1]], d, shear)
        return w if passes == 1 else mul(w, d)

    t = step(1, 3, 2, F(3, 4), 1)
    y = mul(t, [[3], [2]])
    check(y == [[F(57, 16)], [F(27, 32)]] and gram(y)[0][0] == F(13725, 1024) > 13,
          "one-pass vector")
    check(index(defect(t)) == 1 and index(defect(step(1, 3, 2, F(3, 4), 2))) == 0,
          "schedule reversal")
    check(index(defect(step(1, 3, 1, F(3, 4), 1))) == 0, "shear control")
    trials = 0
    for p, gap, s, j, k in product(range(1, 5), range(1, 5), range(9),
                                    range(1, 16), (1, 2)):
        q, z = p+gap, F(j, 16)
        t = step(p, q, s, z, k)
        ok = index(defect(t)) == 0
        u, v = z**p, z**q
        check(ok == ((1-u**(2*k))*(1-v**(2*k)) >= (s*(u-v)*v**(k-1))**2),
              "determinant decision")
        if (s*gap)**2 <= 4*k*k*p*q:
            check(ok, "all-dwell sufficient condition")
        trials += 1
    check(trials == 4320, "grid")
    print("Damping | 4320 rational decisions, one-pass gain 13725/1024 from 13")


def growth():
    lam = F(1023, 1024)
    half = F(1, 2)
    projection = [[1, 0, 0], [0, 1, 0]]
    for c, e, legal in [(16, 16, True), (32, 0, True), (0, 32, True), (32, 32, False)]:
        l = [[lam, 0, 0], [F(c, 1024), half, 0], [F(e, 1024), 0, half]]
        old = [row[:2] for row in l[:2]]
        check(mul(projection, l) == mul(old, projection), "matched projection")
        check(strict(defect(l)) == legal == (4*(c*c+e*e) < 3*2047), "joint gate")
        a, d = [[lam]], diag(half, half)
        t = [[F(c, 1024)], [F(e, 1024)]]
        check(interpolation([[1]], t, a, d, 1) == int(not legal), "append cost")
        if not legal:
            v = [[48], [1], [1]]
            check(gram(mul(l, v))[0][0] > gram(v)[0][0], "joint gain witness")
    check(F(128-129, 2) != F(128-129, 3) and 128-129 < 0 < 128-129+2,
          "mean and branch leak")
    a = F(3, 4)
    c = 1-a*a
    center = [F(3, 8), F(45, 64)]
    radius = F(5, 64)
    eps = F(1, 2**40)
    for offset in (-eps, 0, eps):
        row = add([center], [[F(4, 5), F(3, 5)]], radius+offset)[0]
        h = defect([[a, 0], row])
        check(strict(h) == (offset < 0) and index(h) == int(offset > 0),
              "frozen radius")
        if offset == 0:
            check(row == [c, a], "nearest boundary")
    check(strict(defect([[a, eps], center])) and dot([a, eps], [0, 1]) == eps,
          "strict but unprotected")
    print("Expansion | matched old traces, joint clash, frozen 5/64 and leakage")


def stein(t, q):
    n = len(t)

    def flatten(m):
        return sum(m, [])

    def square(v):
        return [v[j:j+n] for j in range(0, n*n, n)]

    cols = [add([v], [flatten(mul(tr(t), square(v), t))], -q)[0] for v in eye(n*n)]
    x = square(mul([flatten(eye(n))], inverse(cols))[0])
    check(strict(x) and x == add(eye(n), mul(tr(t), x, t), q), "positive Stein solution")
    return scale(x, 1-q)


def word_test():
    for f, g, sharp in [(diag(3, F(1, 2)), diag(F(1, 2), 3), True),
                         (diag(F(1, 2), F(1, 2)), diag(F(1, 2), F(1, 2)), False)]:
        t, i, q = mul(g, f), eye(2), F(1, 2)
        p = scale(add(add(i, gram(f), q), gram(t), q*q), 1-q)
        s = scale(add(add(i, gram(tr(g)), q), gram(tr(t)), q*q), 1-q)
        cross = add(add(t, mul(g, f)), t)
        check(cross == scale(t, 3), "word cut identity")
        if sharp:
            check(p == diag(F(97, 32), F(27, 32)) and s == diag(F(27, 32), F(97, 32)),
                  "opposite obstructions")
        count = index(defect(t, F(4, 3)))
        check(count == index(add(i, p, -1))+index(add(i, s, -1)) == 2*int(sharp),
              "sharp word bound")
    print("Word rank | two opposite losses 1+1=2 at 4/3, control 0")


def depth():
    half = F(1, 2)
    for b, unsafe in [(F(2, 3), True), (half, False)]:
        t = [[half, 0, 0], [b, half, 0], [0, b, half]]
        check(all(strict(defect([row[j:j+2] for row in t[j:j+2]])) for j in (0, 1)),
              "adjacent strictness")
        check(index(defect(t)) == int(unsafe), "full gain")
        y = mul(t, [[1], [1], [0]])
        check(gram(y)[0][0] == (F(74, 36) if unsafe else F(3, 2)), "stack energy")
        for q in (F(1, 3), F(2, 3)):
            for v in (t, tr(t)):
                p = stein(v, q)
                check((index(add(eye(3), p, -1)) > 0) == (unsafe and q == F(1, 3)),
                      "discount control")
        for k in range(1, 13):
            col = [comb(k, j)*half**(k-j)*b**j for j in range(k+1)]
            check(sum(col) == (half+b)**k and sum(col)**2 <= (k+1)*dot(col, col),
                  "binomial bound")
    # Triangular recurrence for each orientation, checked by full multiplication.
    systems = 0
    for n, b, q, step in product(range(2, 9), (half, F(2, 3)), (F(1, 3), F(2, 3)), (1, -1)):
        t = [[half if i == j else b*int(i-j == step) for j in range(n)] for i in range(n)]
        order = range(n-1, -1, -1) if step == 1 else range(n)
        x = zeros(n, n)
        for i, j in product(order, repeat=2):
            u, v = i+step, j+step
            right = x[i][v] if v in order else 0
            down = x[u][j] if u in order else 0
            corner = x[u][v] if u in order and v in order else 0
            x[i][j] = (int(i == j)+q*(half*b*(right+down)+b*b*corner))/(1-q*half**2)
        check(strict(x) and x == add(eye(n), mul(tr(t), x, t), q), "grid Stein residual")
        if b == half:
            check(index(add(eye(n), x, q-1)) == 0, "grid good cap")
        if n == 3:
            check(scale(x, 1-q) == stein(t, q), "two eliminations")
        systems += 1
    check(systems == 56, "Stein system count")
    print("Depth | adjacent strict, 74/36 vs 3/2, 56 Stein systems")


def inverse_risk():
    h = [[1, 0], [F(3, 2), 1]]
    i = eye(2)
    inv = inverse(h)
    for cap, loss in [(2, 0), (F(199, 100), 1)]:
        check(index(defect(inv, cap)) == loss and hidden(h, i) == 0, "inverse cap")
        check(interpolation(scale(h, cap), i, zeros(2, 2), zeros(2, 2), 2) == loss,
              "capped decoder")

    def risk(k, theta):
        err = add(mul(k, h), i, -1)
        return theta*sum(dot(row, row) for row in err)+sum(dot(row, row) for row in k)

    for theta in (1, 2, F(17, 8), F(9, 4)):
        raw, exact, graph_only = [risk(k, theta) for k in (i, inv, zeros(2, 2))]
        check(exact == F(17, 4) and (exact < raw) == (theta > 1)
              and (exact < graph_only) == (theta > F(17, 8)), "conditional risks")
        check((exact == raw) == (theta == 1) and (exact == graph_only) == (theta == F(17, 8)),
              "risk ties")
    print("Inverse | cap 2, affine ties 1 and 17/8")


def main():
    master()
    common_and_moments()
    legs()
    graph()
    choi()
    word_test()
    physical()
    entropy()
    quartic()
    growth()
    depth()
    inverse_risk()
    print("PASS | finite certificates and matched controls")


if __name__ == "__main__":
    main()
