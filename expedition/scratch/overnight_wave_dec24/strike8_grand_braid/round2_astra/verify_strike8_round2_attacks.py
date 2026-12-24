#!/usr/bin/env python3
"""Independent exact arithmetic checks for the six Strike 8 attacks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
import os


class Rejected(Exception):
    pass


def check(condition, label):
    if not condition:
        raise Rejected(label)


def equal(actual, expected, label):
    check(actual == expected, f"{label} got {actual}, expected {expected}")


def sign(x):
    return (x > 0) - (x < 0)


def rotate(v):
    return v[1:] + v[:1]


def inverse(x, y):
    check(len(x) == len(y) and sum(x) == sum(y), "unbalanced")
    a = [0]
    for u, v in zip(x, y):
        a.append(a[-1] + v - u)
    equal(a.pop(), 0, "closing gauge")
    b = [u - i for u, i in zip(x, a)]
    equal([t + i for t, i in zip(b, rotate(a))], list(y), "inverse")
    return a, b


def gap(x, y, lam=0):
    return sum(max(0, i + lam) for i in x) - sum(max(0, i + lam) for i in y)


def ratio(x, y, q, lam=0):
    return prod(1 + Q(q)**(i + lam) for i in x) / prod(1 + Q(q)**(i + lam) for i in y)


def evaluate(edges, q):
    """Each directed edge holds two optional integer exponents."""
    check(q > 1 and len(edges) > 0, "base or length")
    peak, mass, correction = 0, Q(1), Q(1)
    for edge in edges:
        terms = [t for t in edge if t is not None]
        check(terms, "missing union edge")
        peak += max(terms)
        mass *= sum(Q(q)**t for t in terms)
        if len(terms) == 2:
            correction *= 1 + Q(q)**(-abs(terms[0] - terms[1]))
    equal(mass, Q(q)**peak * correction, "correction product")
    return peak, mass, correction


def sparse(f, r, q):
    check(len(f) == len(r), "support length")
    for u, v in zip(f, r):
        equal(tuple(x is None for x in u), tuple(y is None for y in v), "support symmetry")
    a, b, c = evaluate(f, q)
    d, e, h = evaluate(r, q)
    m = sum(None not in u for u in f)
    scale = Q(q)**(a-d)
    z = b / e
    equal(z, scale * c / h, "exact sparse ratio")
    if m:
        check(scale / 2**m < z < scale * 2**m, "strict overlap")
    else:
        equal(z, scale, "disjoint equality")
    check(scale / 2**len(f) < z < scale * 2**len(f), "strict union")
    return a-d, z


def attack1():
    # A has all finite exponents zero. B has vertex offsets 0,1,3.
    for mask in product((1, 2, 3), repeat=3):
        def side(offsets):
            return [(0 if k & 1 else None, t+i if k & 2 else None)
                    for k, t, i in zip(mask, (-1, 0, -4), offsets)]
        for q in (Q(3, 2), 2, 3):
            sparse(side([0, 1, 3]), side([1, 3, 0]), q)
    equal(sparse([(0, None), (None, 1), (0, 2)],
                 [(0, None), (None, 3), (0, -1)], 2), (0, Q(5, 6)), "one overlap")
    # Denominator clearing in base 4 via base 2, exponents in half units.
    equal(sparse([(0, None), (None, 1), (0, None)],
                 [(0, None), (None, 0), (0, None)], 2), (1, 2), "half unit")
    f = [(-1, None), (None, -1), (-3, -1)]
    r = [(-2, None), (None, -2), (-2, -2)]
    sparse(f, r, 2)
    equal(evaluate([f[0]], 2)[1], evaluate([r[2]], 2)[1], "sparse tie")
    f = [(-1, 0), (-4, 0), (-1, -5)]
    r = [(-2, -2), (-2, -2), (-2, -1)]
    for u, v in zip(zip(*f), zip(*r)):
        inverse(u, v)
    margins = []
    for u, v in zip(f, r[-1:] + r[:-1]):
        check(max(u) > max(v) and sum(Q(2)**x for x in u) > sum(Q(2)**x for x in v),
              "dense lift")
        margins.append(sum((Q(2)**i-Q(2)**j)/(1+Q(2)**i+Q(2)**j) for i, j in zip(u, v)))
    equal(margins[-1], Q(-8, 287), "separate normalization")
    print("A1 PASS 81 sparse instances, one-overlap 5/6, sparse tie, normalized margin -8/287")


def rref(rows):
    a = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        a[r] = [x/a[r][j] for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[r])]
        r += 1
    return tuple(map(tuple, a[:r]))


def equations(v, e, pi, width):
    rows = []
    for i, j in enumerate(pi):
        w = [0]*width
        w[v[i]] += 1
        w[e[i]] += 1
        w[v[(j+1) % len(v)]] -= 1
        w[e[j]] -= 1
        rows.append(w)
    return rows


def single(k, count, orbits):
    perms = list(permutations(range(k)))
    bases = {rref(equations(range(k), range(k, 2*k), p, 2*k)) for p in perms}
    check(len(bases) == count and all(len(b) == k-1 for b in bases), "single strata")
    reps = {min(tuple((p[(i-j) % k]+j) % k for i in range(k)) for j in range(k))
            for p in perms}
    equal(len(reps), orbits, "rotation orbits")


def coupled(k, expected):
    n = 2*k-2
    w = n+2*k-1
    vertices = [list(range(k)), [0, 1]+list(range(k, n))]
    edges = [list(range(n, n+k)), [n]+list(range(n+k, w))]
    perms = list(permutations(range(k)))
    rows = [{p: equations(v, e, p, w) for p in perms} for v, e in zip(vertices, edges)]
    hist, bases, maximal = Counter(), set(), set()
    for p, t in product(perms, repeat=2):
        b = rref(rows[0][p]+rows[1][t])
        equal(len(b), 2*k-2-int(p[0] == t[0] == 0), "joint rank")
        hist[w-len(b)] += 1
        bases.add(b)
        if (p[0] == 0) == (t[0] == 0):
            maximal.add(b)
    equal((dict(hist), len(bases), len(maximal)), expected, "coupled census")
    x = list(range(k))
    y, z = rotate(x), [1, 0]+x[2:]
    a, b = inverse(x, y)
    c, d = inverse(x, z)
    joint = a+c[2:]+b+d[1:]
    p, t = tuple(y.index(i) for i in x), tuple(z.index(i) for i in x)
    check(p != t, "distinct matchings")
    for row in rows[0][p]+rows[1][t]:
        equal(sum(i*j for i, j in zip(row, joint)), 0, "glued equations")
    outer = vertices[0][1:]+[0]+vertices[1][:1:-1]
    oe = edges[0][1:]+edges[1][:0:-1]
    def imbalance(vec):
        return Counter(vec[u]+vec[e] for u, e in zip(outer, oe)) - Counter(
            vec[u]+vec[e] for u, e in zip(rotate(outer), oe))
    equal(imbalance(joint), Counter(), "outer balance")
    joint[edges[1][1]] += 1
    check(imbalance(joint), "perturbed edge should spoil outer balance")
    print(f"A2 PASS k={k} dimensions {sorted(hist.items())} distinct={len(bases)} maximal={len(maximal)}")


def attack2():
    for k, count, orbits in [(3, 6, 4), (4, 24, 10), (5, 120, 28)]:
        single(k, count, orbits)
    coupled(3, ({6: 4, 5: 32}, 36, 20))
    coupled(4, ({8: 36, 7: 540}, 576, 360))


def matrix(n, fn):
    return [[fn(i, j) for j in range(n)] for i in range(n)]


def positive_symmetric(b):
    check(all(x > 0 and x == b[j][i] for i, row in enumerate(b)
              for j, x in enumerate(row)), "positive symmetric")


def free_pair(m):
    n = len(m)
    h = 1 + max(Q(m[i][j], m[j][i]) for i, j in product(range(n), repeat=2))
    u = [h**i for i in range(n)]
    v = [1/x for x in u]
    def solve(i, j):
        if i == j:
            return m[i][i]/(2*u[i]), m[i][i]/(2*v[i])
        det = u[i]*v[j]-v[i]*u[j]
        return ((m[i][j]*v[j]-v[i]*m[j][i])/det,
                (u[i]*m[j][i]-m[i][j]*u[j])/det)
    b, c = (matrix(n, lambda i, j: solve(i, j)[l]) for l in range(2))
    positive_symmetric(b)
    positive_symmetric(c)
    equal(matrix(n, lambda i, j: u[i]*b[i][j]+v[i]*c[i][j]), m, "free reconstruction")


def cycle_rows(f, r):
    """Realize prescribed two-sided cycle entries after division by a common scale."""
    n = len(f)
    check(prod(f) == prod(r) and n >= 3, "reversibility")
    d = [Q(1)]
    for u, v in zip(f, r):
        d.append(d[-1]*u/v)
    equal(d.pop(), 1, "gauge closure")
    b = matrix(n, lambda i, j: Q(1))
    for i in range(n):
        j = (i+1) % n
        b[i][j] = b[j][i] = d[i]*f[i]
    scale = max(Q(32), 1 + max(sum(row)/v for row, v in zip(b, d)))
    for i in range(n):
        b[i][i] += scale*d[i]-sum(b[i])
    positive_symmetric(b)
    for i in range(n):
        j = (i+1) % n
        equal(scale*b[i][j]/sum(b[i]), f[i], "forward")
        equal(scale*b[j][i]/sum(b[j]), r[i], "reverse")
    return scale


def rank_three(n):
    d = [100, 1000, 10000, 100][:n]
    b = matrix(n, lambda i, j: 1 if i != j else 0)
    b[0][1] = b[1][0] = 90
    b[1][2] = b[2][1] = 900
    for i, row in enumerate(b):
        row[i] = d[i]-sum(row)
    positive_symmetric(b)
    equal(list(map(sum, b)), d, "row sums")
    a = matrix(n, lambda i, j: Q(b[i][j], d[i]))
    def rot(i, s):
        return (i+s) % 3 if i < 3 else i
    m = matrix(n, lambda i, j: sum(a[rot(i, s)][rot(j, s)] for s in range(3))/3)
    equal(list(map(sum, m)), [1]*n, "stochastic")
    for i in range(3):
        j = (i+1) % 3
        equal((m[i][j], m[j][i]), (Q(18001, 30000), Q(19, 300)), "rank witness")
        check(2*(m[i][j]-m[j][i]) > 1, "two-term obstruction")
    free_pair(m)
    return m


def attack3():
    for n in (3, 4):
        rank_three(n)
        free_pair(matrix(n, lambda i, j: Q(1, 10**30) if (i-j) % n == 1 else Q(i+j+1)))
    for v in product((1, 2, 9), repeat=6):
        free_pair([[1, v[0], v[1]], [v[2], 1, v[3]], [v[4], v[5], 1]])
    print("A3 PASS 733 free-gauge pairs, convex rank 3 on K3 and K4, margin 5367/10000")


def coeffs(f, r):
    def elementary(v, i):
        return sum(prod(t) for t in combinations(v, i))
    return [elementary(f, i)-elementary(r, i) for i in range(len(f)+1)]


def check_roots(f, r, roots, probes, signs, lead):
    equal(cycle_rows([1]*len(f), [1]*len(f)), cycle_rows(f, r), "common scale")
    poly = coeffs(f, r)
    fact = [0, lead]
    for t in roots:
        fact = [a-t*b for a, b in zip([0]+fact, fact+[0])]
    equal(poly, fact+[0], "root factorization")
    def value(t):
        return prod(1+t*u for u in f)-prod(1+t*v for v in r)
    equal([value(t) for t in roots], [0]*len(roots), "roots")
    equal([sign(value(t)) for t in probes], signs, "flip signs")


def attack4():
    equal([sign(ratio([0, 3, 3, 7, 7], [1, 1, 5, 5, 8], 3, i)-1)
           for i in (-7, -5, -3, -1)], [-1, 1, -1, 1], "base three triple")
    check_roots([Q(3, 2), 4, Q(2, 3), Q(1, 4)], [Q(5, 2), 3, Q(2, 5), Q(1, 3)],
                [Q(1, 2), 2], [Q(1, 4), 1, 3], [1, -1, 1], Q(11, 60))
    check_roots([Q(4, 3), Q(5, 3), Q(9, 2), Q(2, 5), Q(1, 4)],
                [Q(5, 2), 4, Q(3, 4), Q(3, 5), Q(2, 9)],
                [Q(1, 2), 1, 2], [Q(1, 4), Q(3, 4), Q(3, 2), 3],
                [1, -1, 1, -1], Q(-7, 90))
    a, b = (3, 5, 6), (11, 3, 3)
    u, v = [i-1 for i in a], [i-1 for i in b]
    scales = [cycle_rows(u, v), cycle_rows(v, u), cycle_rows([1]*3, [1]*3)]
    equal(scales, [32]*3, "common scale")
    def cubic(s):
        actual = prod((1-s)*x+s*y for x, y in zip(a, b))-prod((1-s)*y+s*x for x, y in zip(a, b))
        equal(actual, 3*(4*s-1)*(2*s-1)*(4*s-3), "affine cubic")
        return sign(actual)
    equal([cubic(Q(i, 8)) for i in range(1, 8)], [-1, 0, 1, 0, -1, 0, 1], "affine flips")
    equal([cubic(4*s*(1-s)) for s in map(Q, [0, Q(1, 10), Q(1, 5), Q(1, 2),
                                                 Q(4, 5), Q(9, 10), 1])],
          [-1, 1, -1, 1, -1, 1, -1], "quadratic flips")
    for k in range(3, 16):
        knots = [0]+[2*i-1 for i in range(1, k)]+[2*k-2]
        x, y = [], []
        for i, t in enumerate(knots):
            (x if i % 2 == 0 else y).extend([t]*(1 if i in (0, k) else 2))
        inverse(x, y)
        for i in range(1, k):
            lam = -knots[i]
            equal(gap(x, y, lam), (-1)**(i+1), "alternating knots")
            equal(sign(ratio(x, y, 2**k, lam)-1), gap(x, y, lam), "lifted alternation")
    print(f"A4 PASS rational K4,K5 roots, affine 3 and quadratic 6 flips, common scale=32, k=3..15")


def fixed_bound(k, d, q):
    # Integer exponents. Minimize the zero-denominator-exponent corner.
    def balanced(n):
        z, r = divmod(d, n)
        return (1+q**(-z))**(n-r)*(1+q**(-z-1))**r
    return min((1+q**(-d))/2**(k-1),
               min(balanced(i)*balanced(k-i) for i in range(1, k))/2**k)


def attack5():
    x, y = [3, 3, -1], [5, 0, 0]
    equal(inverse(x, y), ([0, 2, -1], [3, 1, 0]), "base two witness")
    equal((gap(x, y), ratio(x, y, 2), ratio(x, y, 3)), (1, Q(81, 88), Q(196, 183)), "threshold")
    count = 0
    for k in (3, 4, 5):
        for q in map(Q, (Q(3, 2), 2, 3, 7, 15)):
            groups = {}
            for v in combinations_with_replacement(range(-3, 4), k):
                groups.setdefault(sum(v), []).append((v, gap(v, []), prod(1+q**i for i in v)))
            bounds = {d: fixed_bound(k, d, q) for d in range(1, 3*k+1)}
            for group in groups.values():
                for (x, a, u), (y, b, v) in product(group, repeat=2):
                    d = a-b
                    if d <= 0:
                        continue
                    check(u >= v*q**d*bounds[d], "fixed d optimum")
                    if q**d >= 2**(k-1)-1:
                        check(u > v, "sharp sign guarantee")
                    count += 1
            for d in (1, 2, 5):
                n = 32
                x = [n]*(k-1)+[-d]
                y = [(k-1)*n-d]+[0]*(k-1)
                inverse(x, y)
                equal(gap(x, y), d, "extremal gap")
                z = ratio(x, y, q)
                check(z > (q**d+1)/2**(k-1), "strict limiting family")
                if q**d < 2**(k-1)-1:
                    check(z < 1, "threshold failure below cutoff")
            x = [32]*(k-1)+[-32*(k-1)]
            y = [0]*k
            inverse(x, y)
            check(1 < 2**k*ratio(x, y, q)/q**gap(x, y) < Q(1001, 1000), "uniform sharpness")
    print(f"A5 PASS 81/88 at q=2, 196/183 at q=3, {count} fixed-gap comparisons")


def area(x, y):
    a, b = inverse(x, y)
    knots = sorted(set(-i for i in x+y))
    total = sum(Q(v-u, 2)*(gap(x, y, u)+gap(x, y, v)) for u, v in zip(knots, knots[1:]))
    equal(total, Q(sum(i*i for i in x)-sum(j*j for j in y), 2), "second moment")
    equal(total, sum(z*(i-j) for z, i, j in zip(b, a, rotate(a))), "signed area")
    return total


def profile_test():
    def edge(i, j):
        return tuple(sorted((i, j)))
    edges = list(combinations(range(4), 2))
    feasible = {tuple(tuple(sorted(set(range(4))-{i}, key=lambda j: order.index(edge(i, j))))
                      for i in range(4)) for order in permutations(edges)}
    equal(len(feasible), 426, "one kernel")
    hist = Counter()
    for profile in product(*(permutations(sorted(set(range(4))-{i})) for i in range(4))):
        m = matrix(4, lambda i, j: -profile[i].index(j)-1 if j != i else 0)
        b, c = matrix(4, lambda i, j: 0), matrix(4, lambda i, j: 0)
        for i, j in edges:
            slope = Q(m[j][i]-m[i][j], j-i)
            c[i][j] = c[j][i] = slope+10
            b[i][j] = b[j][i] = m[i][j]-(i+1)*slope+10
        for i in range(4):
            b[i][i] = 60*(i+1)-sum(b[i])
            c[i][i] = 60-sum(c[i])
        positive_symmetric(b)
        positive_symmetric(c)
        g = matrix(4, lambda i, j: (Q(b[i][j], sum(b[i]))+Q(c[i][j], sum(c[i])))/2)
        for i, row in enumerate(profile):
            for j in row:
                equal(120*(i+1)*g[i][j], m[i][j]+10*(i+2), "off-diagonal identity")
        cycles = 0
        for i, j, l in combinations(range(4), 3):
            signs = {sign(g[i][j]-g[i][l]), sign(g[j][l]-g[j][i]), sign(g[l][i]-g[l][j])}
            cycles += int(len(signs) == 1)
        check(profile not in feasible or cycles == 0, "one kernel obstruction")
        hist[cycles] += 1
    equal(hist, {0: 450, 1: 480, 2: 288, 3: 72, 4: 6}, "profile histogram")


def quotient(step):
    m = matrix(4, lambda i, j: -((j-i) % 4))
    p = [i*step for i in range(4)]
    s = matrix(4, lambda i, j: m[min(i, j)][max(i, j)]+min(p[i], p[j]))
    t = matrix(4, lambda i, j: m[max(i, j)][min(i, j)]-max(p[i], p[j]))
    equal(list(map(max, s)), p, "first gauge")
    equal(list(map(max, t)), [-i for i in p], "second gauge")
    phi = [v for i in p for v in (i, -i)]
    def score(u, v):
        if u % 2 != v % 2:
            return min(m[u//2][v//2]+phi[u], m[v//2][u//2]+phi[v])-1
        return (s, t)[u % 2][u//2][v//2]
    upstairs = matrix(8, lambda u, v: score(u, v)-phi[u])
    for u, v in product(range(8), repeat=2):
        equal(upstairs[u][v]-upstairs[v][u], phi[v]-phi[u], "upstairs skew")
    def collapse(offset):
        return matrix(4, lambda i, j: max(upstairs[2*i+r][2*j+l]+offset[2*i+r]
                                          for r, l in product(range(2), repeat=2)))
    equal(collapse([0]*8), m, "tropical reconstruction")
    adj = collapse(phi)
    for i, j in product(range(4), repeat=2):
        equal(adj[i][j], adj[j][i], "adjusted symmetry")
    for i, j, l in combinations(range(4), 3):
        equal(m[i][j]+m[j][l]+m[l][i]-m[j][i]-m[l][j]-m[i][l], 4, "skew obstruction")


def regressions():
    p, r = [Q(7, 6), Q(5, 8), Q(3, 2)], [3, Q(1, 3), 1]
    u = [a*b for a, b in zip(p, r)]
    v = [a*b for a, b in zip(rotate(p), r)]
    equal(prod(1+i for i in u)/prod(1+i for i in v), Q(435, 299), "P Q smooth")
    equal(prod(max(Q(1), i) for i in u)/prod(max(Q(1), i) for i in v), Q(12, 5), "P Q max")
    a, b = [-1, 0, 1], [1, -1, 0]
    equal(sorted(i+j for i, j in zip(a, b)), sorted(i+j for i, j in zip(rotate(a), b)), "R S")
    x, y = [0, 3, 3], [1, 1, 4]
    equal(area(x, y), 0, "triangle area")
    equal([ratio(x, y, 2, i) for i in (-4, -3, -2, -1, 0)],
          [Q(17, 18), Q(24, 25), 1, Q(25, 24), Q(18, 17)], "triangle ratios")
    x, y = [0, 3, 3, 8], [1, 1, 6, 6]
    area(x, y)
    equal(coeffs([4**i for i in x], [4**j for j in y]), [0, 57465, -8384400, 142479360, 0],
          "quadratic coefficients")
    equal([gap(x, y, i) for i in range(-8, 1)], [0, 1, 2, 1, 0, -1, 0, 1, 0], "square")
    equal(area([0, 2, 5, 5], [1, 1, 4, 6]), 0, "plateau")
    equal([gap([0, 2, 5, 5], [1, 1, 4, 6], i) for i in range(-5, 0)],
          [-1, 0, 0, 0, 1], "nonisolated zero")
    quotient(2)
    profile_test()
    print("GB regressions PASS area, square, 8 to 4, K4 profiles 426 and 1296")


def faults():
    def reject(label, fn):
        try:
            fn()
        except Rejected as error:
            check(str(error).startswith(label), "wrong rejection")
            return
        raise Rejected("undetected fault " + label)
    reject("missing union edge", lambda: sparse([(None, None)], [(None, None)], 2))
    reject("support symmetry", lambda: sparse([(None, 0)], [(0, 0)], 2))
    reject("unbalanced", lambda: inverse([1, 2, 3], [1, 2, 4]))
    reject("coupled census", lambda: coupled(3, ({5: 36}, 36, 36)))
    reject("positive symmetric", lambda: positive_symmetric([[1, 2], [3, 1]]))
    reject("reversibility", lambda: cycle_rows([2, 4, 5], [10, 2, 3]))
    reject("root factorization", lambda: check_roots([1, 8, 8], [2, 2, 16], [1], [], [], -3))
    reject("false lift", lambda: check(ratio([3, 3, -1], [5, 0, 0], 2) > 1, "false lift"))
    reject("tropical reconstruction", lambda: quotient(1))
    print("PLANTED FAULTS PASS 9/9")


if __name__ == "__main__":
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and os.environ.get("HF_HUB_OFFLINE") == "1",
          "expected CPU-only offline environment")
    attack1()
    attack2()
    attack3()
    attack4()
    attack5()
    regressions()
    faults()
    print("ROUND 2 PASS exact arithmetic A1-A5 and GB regressions. A6 is a source audit.")

