#!/usr/bin/env python3
"""Exact, standalone checks for the cubic audit. No tests depend on assert."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod

CG = (3, 4, 5, 6)
D = (1, 1, 1, 2)


def check(truth, label):
    if not truth:
        raise ArithmeticError(label)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(x, y, r=1):
    return tuple(a+r*b for a, b in zip(x, y, strict=True))


def scale(r, x):
    return tuple(r*a for a in x)


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def transpose(rows):
    return list(zip(*rows, strict=True))


def rank(rows, p=3):
    pivots = {}
    for row in rows:
        v = list(row) if p else list(map(Fraction, row))
        for j in range(len(v)):
            if p:
                v[j] %= p
            if not v[j]:
                continue
            if j not in pivots:
                c = pow(v[j], -1, p) if p else Fraction(1, v[j])
                pivots[j] = [(x*c) % p if p else x*c for x in v]
                break
            v = [x-v[j]*y for x, y in zip(v, pivots[j], strict=True)]
            if p:
                v = [x % p for x in v]
    return len(pivots)


def cubic(a, x):
    return dot(a, [u**3 for u in x])


def mixed(a, x, y):
    return 3*dot(a, [u*u*v for u, v in zip(x, y, strict=True)])


def hensel(a, p, precision):
    # Start with a genuinely approximate root, including a nonunit pivot at 3.
    h = int(p == 3)
    n = 2*h+1
    for v in product((0, 1, -1, 2, -2, 3, -3, 4, -4), repeat=4):
        f = cubic(a, v)
        pivots = [i for i in range(4) if (3*a[i]*v[i]**2) % p**(h+1)]
        if f and f % p**n == 0 and pivots and any(t % p for t in v):
            break
    else:
        raise ArithmeticError("seed")
    x, i = list(v), pivots[0]
    while n < precision:
        df = 3*a[i]*x[i]**2
        check(df % p**h == 0 and df % p**(h+1), "derivative valuation")
        digit = -(cubic(a, x)//p**n)*pow(df//p**h, -1, p) % p
        x[i] += digit*p**(n-h)
        n += 1
        check(cubic(a, x) % p**n == 0 and any(t % p for t in x), "primitive lift")
    print("lift", a, "p", p, "seed", v, "pivot", i, "v(df)", h, "mod", p**n, tuple(x))


def sections():
    for a in (CG, D):
        check(all(3*t for t in a), "smooth diagonal in characteristic zero")
        for p in (2, 3, 5, 7):
            hensel(a, p, 10)
    u, v = (1, 0, -7, 3), (0, 1, 5, -3)
    coeff = (cubic(D, u), mixed(D, u, v), mixed(D, v, u), cubic(D, v))
    check(coeff == scale(3, (-96, 191, -121, 24)), "line restriction")
    a, b, c, d = (t//3 for t in coeff)
    disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    check(disc == 55441 and isqrt(disc)**2 < disc, "discriminant")
    for p, num in [(2, 3), (3, 3), (5, 0)]:
        roots = int(a % p == 0)+sum((a*x**3+b*x*x+c*x+d) % p == 0 for x in range(p))
        check(disc % p and roots == num, "projective root counts")
    print("S3 section on D", (a, b, c, d), "disc", disc, "roots mod 2,3,5 = 3,3,0")
    # Two tangents from the same point, then a transverse secant.
    x = (1, -6, 7, -4)
    check(cubic(D, x) == 0, "start")
    residual = []
    for w in [(-36, 1, 0, 0), (-49, 0, 1, 0)]:
        check(not mixed(D, x, w) and mixed(D, w, x), "ordinary tangent")
        y = add(scale(cubic(D, w), x), w, -mixed(D, w, x))
        y = tuple(e//gcd(*y) for e in y)
        check(not cubic(D, y), "tangent residual")
        residual.append(y)
    y, z = residual
    A, B = mixed(D, y, z), mixed(D, z, y)
    t = add(scale(B, y), z, -A)
    check(A*B and not cubic(D, t) and any(t), "ordinary secant")
    # H-coordinate of the augmented secant, (4), lines 537-549.
    out = add(scale(mixed(D, t, z), z), t, -mixed(D, z, t))
    check(out == scale(-B**3, y), "polar square root")
    print("normalized tangent torsor evaluations vanish at", y, z, "and secant", t)


h, *E = [unit(7, i) for i in range(7)]
H = (3, -1, -1, -1, -1, -1, -1)
lines = E+[add(add(H, h, -1), e) for e in E]+[
    add(h, add(e, f), -1) for e, f in combinations(E, 2)]


def pair(x, y):
    return 2*x[0]*y[0]-dot(x, y)


def op(x, a, b):
    return add(scale(a*pair(x, H), H), x, b)


def lattice():
    roots = [add(E[i], E[i+1], -1) for i in range(5)]+[(1, -1, -1, -1, 0, 0, 0)]
    check(all(pair(x, x) == -1 and pair(x, H) == 1 for x in lines), "line classes")
    # Picard operator on the starting frame, and the different scaling cocharacter.
    cols = []
    for x in [h]+E:
        S = op(x, 1, -1)
        check(add(op(S, 1, -1), S, -1) == scale(2, x), "S(S-1)")
        y = x
        for _ in range(3):
            y = op(y, 3, -2)
        for _ in range(9):
            y = scale(2, op(y, 1, -1))
        cols.append(y)
    beta = 2*sum(7**j for j in range(3))*4**9
    check(rank(cols) == 7 and beta == 29884416 and beta % 3 == 0, "frame vs scaling")
    gens = [tuple(lines.index(add(x, r, pair(x, r))) for x in lines) for r in roots]
    group = {tuple(range(27)): 0}
    todo = list(group)
    for g in todo:
        for s in gens:
            t = tuple(g[j] for j in s)
            if t not in group:
                group[t] = 1-group[g]
                todo.append(t)
            check(group[t] != group[g], "reflection parity")
    check((len(group), sum(group.values()), len({g[0] for g in group})) ==
          (51840, 25920, 27), "W order and orbit")
    check(sum(add(add(x, y), z) == H for x, y, z in combinations(lines, 3)) == 45,
          "tritangent planes")
    def count_markings(pool, remaining):
        if remaining == 0:
            return 1
        return sum(count_markings([y for y in pool[i+1:] if pair(x, y) == 0], remaining-1)
                   for i, x in enumerate(pool) if len(pool)-i >= remaining)
    check(count_markings(lines, 6) == 72 and count_markings(lines, 7) == 0, "skew sixes")
    print("W(E6) 51840 even 25920 orbit 27 triples 45 frame rank mod 3 = 7 beta", beta)
    return group


def diagonal(a, weyl):
    # After X_i = cubert(a_i) x_i, each pair has X_i = -zeta^m X_j.
    # Disjoint matchings meet iff the phase sum around their four-cycle is zero.
    parts = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    labels = list(product(range(3), repeat=3))

    def meets(v, w):
        if v[0] == w[0]:
            return (v[1] == w[1]) != (v[2] == w[2])
        phase = {0: 0}
        for _ in range(4):
            for part, m, n in (v, w):
                for (i, j), b in zip(parts[part], (m, n), strict=True):
                    if i in phase:
                        if j in phase and (phase[i]-phase[j]-b) % 3:
                            return False
                        phase[j] = (phase[i]-b) % 3
                    elif j in phase:
                        phase[i] = (phase[j]+b) % 3
        return True

    adj = [{j for j, w in enumerate(labels) if meets(v, w)} for v in labels]
    # Mark a skew six, then identify every other line by its six incidence bits.
    def six(prefix, pool):
        if len(prefix) == 6:
            return prefix
        for i in sorted(pool):
            found = six(prefix+[i], {j for j in pool-adj[i] if j > i})
            if found:
                return found
        return None

    skew = six([], set(range(27)))
    mark = [next(i for i, x in enumerate(lines)
                 if all((pair(x, e) == 1) == (k in adj[j]) for e, j in zip(E, skew, strict=True))
                 and (k not in skew or x == E[skew.index(k)])) for k in range(27)]
    check(len(set(mark)) == 27 and all((j in adj[i]) == (pair(lines[mark[i]], lines[mark[j]]) == 1)
          for i in range(27) for j in range(27)), "marked incidence")

    def val(x, p):
        n = 0
        while x % p == 0:
            x //= p
            n += 1
        return n
    check(all(prod(p**val(x, p) for p in (2, 3, 5)) == x for x in a), "support")
    # Translation generators from the prime valuations, plus complex conjugation.
    generators = []
    for p in (2, 3, 5, 0):
        g = [None]*27
        for k, (part, m, n) in enumerate(labels):
            phases = tuple((b+val(a[j], p)-val(a[i], p)) % 3 if p else -b % 3
                           for (i, j), b in zip(parts[part], (m, n), strict=True))
            g[mark[k]] = mark[labels.index((part, *phases))]
        check(tuple(g) in weyl, "Galois in W")
        generators.append(g)
    group = {tuple(range(27))}
    queue = list(group)
    for g in queue:
        for s in generators:
            t = tuple(g[i] for i in s)
            if t not in group:
                group.add(t)
                queue.append(t)
    orbits = sorted({tuple(sorted({g[i] for g in group})) for i in range(27)})
    rows = []
    for g in generators:
        images = [lines[i] for i in g]
        columns = [add(add(images[12], images[0]), images[1])]+images[:6]
        check(all(tuple(dot(r, x) for r in transpose(columns)) == y
                  for x, y in zip(lines, images, strict=True)), "lattice reconstruction")
        rows.extend(transpose([add(x, y, -1) for x, y in zip(columns, [h]+E, strict=True)]))
    br3 = rank(rows, None)-rank(rows)
    result = len(group), sorted(map(len, orbits)), br3
    print("diagonal", a, "image, orbits, dim Br/Br0 [3]", result)
    return result


# Matrices in row notation over F_3.
def matmul(a, b):
    return [tuple(dot(row, col) % 3 for col in transpose(b)) for row in a]


def eye(n):
    return [unit(n, i) for i in range(n)]


def diff(A, r=1):
    return [add(row, unit(len(A), i), -r) for i, row in enumerate(A)]


def eig(A):
    return tuple(len(A)-rank(diff(A, s)) for s in (1, -1))


def perm(cycles):
    g = []
    for c in cycles:
        j = len(g)
        g.extend([*range(j+1, j+c), j])
    return g


def aug(g):
    n = len(g)
    check(n % 3 == 0, "constant belongs to augmentation")
    # Columns are lifts of basis vectors after permutation, before dividing by constants.
    cols = [add(unit(n, g[i]), unit(n, g[-2]), -1) for i in range(n-2)]
    return transpose([tuple((u-x[-1]) % 3 for u in x[:-2]) for x in cols]), cols


def coxeter(n):
    # Solve the cocycle equations on the adjacent generators, independently of (38).
    d, m = n-2, n-1
    mats = []
    for i in range(m):
        g = list(range(n))
        g[i], g[i+1] = g[i+1], g[i]
        mats.append(aug(g)[0])
    relations = []
    for i in range(m):
        for j in range(i, m):
            word = [i, i] if j == i else [i, j]*(3 if j == i+1 else 2)
            prefix = eye(d)
            r = [[0]*(m*d) for _ in range(d)]
            for idx in word:
                for k, row in enumerate(prefix):
                    for h0, value in enumerate(row):
                        r[k][idx*d+h0] += value
                prefix = matmul(prefix, mats[idx])
            check(prefix == eye(d), "Coxeter relation")
            relations.extend(r)
    cob = [r for A in mats for r in diff(A)]
    mark = [int(i == 0 and k == 1)-int(i == 0 and k == 0)
            for i in range(m) for k in range(d)]
    check(all(dot(r, mark) % 3 == 0 for r in relations), "mark is cocycle")
    check(rank([*transpose(cob), mark]) == rank(cob)+1 == m*d-rank(relations), "H1 generated by mark")


def inverse_transpose(A):
    n = len(A)
    rows = [list(a+b) for a, b in zip(A, eye(n), strict=True)]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j] % 3)
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [v*pow(rows[j][j], -1, 3) % 3 for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x % 3 for x in add(rows[i], rows[j], -rows[i][j])]
    dual = transpose([r[n:] for r in rows])
    check(matmul(transpose(A), dual) == eye(n), "contragredient")
    return dual


def connecting(F, k):
    # 0 -> k-dimensional subspace -> W -> quotient -> 0.
    # Compute the rank of the boundary on each signed quotient kernel by stacking
    # constraints with (F^2-1) on lifted vectors and eliminating the subspace.
    A, B = [r[:k] for r in F[:k]], [r[k:] for r in F[k:]]
    check(all(not any(r[:k]) for r in F[k:]), "filtration")
    upper = diff(matmul(F, F))
    ranks = []
    for sign in (1, -1):
        constraints = [(0,)*k + row for row in diff(B, sign)]
        e = rank(upper[:k]+constraints)-rank(constraints)-rank([r[:k] for r in upper[:k]])
        check(e == sum(len(X)-rank(diff(X, sign)) for X in (A, B))
              - (len(F)-rank(diff(F, sign))), "boundary rank")
        ranks.append(e)
    return tuple(ranks)


def joint():
    for n in (6, 9, 12):
        coxeter(n)
    for d in range(12, 43, 6):
        check([eig(aug(perm(t))[0]) for t in ((2, d-2), (1, d-1), (1, 1, 1, d-3))]
              == [(0, 2), (0, 0), (2, 0)], "first imbalance")
    check(eig(aug(perm((3, 3)))[0]) == (2, 0), "no fixed-label control")
    U = [(1, 0, 0, 0), (0, 2, 0, 0), (0, 0, 0, 1), (0, 0, 1, 2)]
    omega = [(0, 1, 0, 0), (2, 0, 0, 0), (0, 0, 0, 1), (0, 0, 2, 0)]
    check(matmul(transpose(U), matmul(omega, U)) ==
          [tuple(-v % 3 for v in row) for row in omega], "minus multiplier")
    check(eig(U) == (1, 1) and eig([r[2:] for r in U[2:]]) == (0, 0), "auxiliary pair")
    for n in (9, 15, 21, 27, 33):
        for kill in (0, 1):
            g = perm((1, n-1) if kill == 0 else (1, 1, n-2))
            T, lifts = aug(g)
            e = (kill, 1-kill)
            check(eig(T) == e, "second imbalance")
            for active in (0, 1):
                # b_1 = 0. Opposite translations at labels 2 and 3.
                trans = [scale(active*((i == 1)-(i == 2)), unit(4, 1-kill)) for i in range(n)]
                check(not any(map(sum, transpose(trans))) and not any(trans[0]), "sum and norm")
                cross = matmul(transpose(trans), transpose(lifts))
                F = [U[j]+cross[j] for j in range(4)]+[(0,)*4+r for r in T]
                dual = inverse_transpose(F)
                order = [*range(4, len(F)), *range(4)]
                Fdual = [tuple(dual[i][j] for j in order) for i in order]
                Dsign = connecting(F, 4)
                # Quotient on the dual side is U tensor epsilon.
                Esign = connecting(Fdual, n-2)[::-1]
                check(Dsign == scale(active, e) and Esign == Dsign[::-1], "signed D and E")
                if active:
                    check(sum(Dsign) == sum(e) and tuple(1-x for x in Dsign) == e[::-1],
                          "T fixed and only one U sign transverse")
                if n == 9:
                    print("kill", "+-"[kill], "translations", active, "D", Dsign, "E", Esign)
    # F^2 comparison and a concrete model of the collision at q=17, d=12.
    p = 17
    roots = list(range(1, 11))
    discr = 4*p*prod((i-j)**2 for i, j in combinations(roots, 2))*prod((i*i-p)**2 for i in roots)
    check(p % 3 == 2 and discr % p == 0 and discr % (p*p) and prod(roots) % p,
          "unique colliding pair")
    check(len({x**3 % p for x in range(p)}) == p, "inert residue cubes")
    check(len({(x, y) for x, y in product(range(p), repeat=2)
               if (y**3-prod(roots)*(x*x-1)) % p == 0}) == p, "elliptic tail affine count")
    print("Coxeter H1 marks n=6,9,12 | inert C changes 2,0,-2 T changes 1,-1 | collision q=17")


def split_frames():
    # A split Fermat surface. Each line is represented by two spanning vectors.
    a = (1,)*4
    parts = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for p, expected in [(7, 0), (13, 0), (19, 72)]:
        roots = [x for x in range(p) if (x**3+1) % p == 0]
        def vec(pair, t):
            i, j = pair
            return add(unit(4, j), unit(4, i), t)
        spans = [(vec(i, x), vec(j, y)) for i, j in parts for x, y in product(roots, repeat=2)]
        check(len(spans) == 27, "split lines")
        points = [(0,)*i+(1,)+t for i in range(4) for t in product(range(p), repeat=3-i)
                  if (1+sum(x**3 for x in t)) % p == 0]
        free = [v for v in points if not any((v[i]-x*v[j]) % p == (v[k]-y*v[l]) % p == 0
                for (i, j), (k, l) in parts for x, y in product(roots, repeat=2))]
        check(len(points) == p*p+7*p+1 and len(free) == expected, "off-line grid")
        print("split Fermat p", p, "points", len(points), "off all lines", len(free))
    def skew_six(picked, options):
        if len(picked) == 6:
            return picked
        for i, L in enumerate(options):
            s = skew_six(picked+[L], [M for M in options[i+1:] if rank(L+M, p) == 4])
            if s:
                return s
        return None
    six = skew_six([], spans)
    last = next(L for L in spans if [rank(L+M, p) for M in six] == [3, 3, 4, 4, 4, 4])
    basis = six+[last]
    # Coordinates of H in E_1,...,E_6,L_12.
    hh = (2, 2, -1, -1, -1, -1, 3)
    check(tuple(dot(row, hh) for row in transpose(E+[lines[12]])) == H, "frame basis")
    for x, y in combinations(free, 2):
        A, B = mixed(a, x, y) % p, mixed(a, y, x) % p
        if not A*B:
            continue
        z = tuple(t % p for t in add(scale(B, x), y, -A))
        if any(z) and tuple(t*pow(next(c for c in z if c), -1, p) % p for t in z) in free:
            break
    else:
        raise ArithmeticError("no transverse pair")
    check(cubic(a, z) % p == 0, "residual")
    def det(rows):
        return sum((-1)**sum(i > j for i, j in combinations(s, 2))*
                   prod(rows[i][s[i]] for i in range(4)) for s in permutations(range(4))) % p
    factors = [det((x, y)+L) for L in basis]
    check(all(factors), "Pluecker incidence")
    def chi(v):
        return prod(pow(t, k, p) for t, k in zip(v, hh, strict=True)) % p
    def times(r, s):
        return tuple(i*j % p for i, j in zip(r, s, strict=True))
    def lift(r, s):
        return tuple(k*chi(r)*chi(s)*pow(t, -1, p) % p
                     for k, t in zip(factors, times(r, s), strict=True))
    r, s = tuple(range(1, 8)), tuple(range(8, 15))
    for j in range(7):
        for scalar in range(1, p):
            w = add((1,)*7, unit(7, j), scalar-1)
            rho = tuple(chi(w)*pow(t, -1, p) % p for t in w)
            check(lift(times(r, w), s) == lift(r, times(s, w)) == times(lift(r, s), rho),
                  "split torsor equivariance")
    print("F19 frame secant", x, y, z, "Pluecker", factors, "lift", lift(r, s))


def controls():
    # y^3=t on a punctured formal disk. Cubic base change creates three
    # sections, on which parameter inertia acts by translation.
    check(all((i+1) % 3 != i for i in range(3)), "no fixed sheet")
    check({x**3 % 9 for x in range(9)} == {0, 1, 8} and 2**3 % 3 == 2, "wild 3")
    check(all((x**3-2) % 4 for x in range(4)), "2-adic obstruction")
    # (19) on a two-parameter test. g=z^4 u + u^2. A small substitution
    # exponent leaves a non-coordinate factor through the origin.
    for M in (3, 6):
        terms = [(4+M, 1), (2*M, 2)]
        i, j = map(min, transpose(terms))
        check(((i, j) in terms) == (M == 6), "unit after extraction")
    # Inertial homomorphisms Z/3 -> Z/3, followed by the injection into Z/9.
    check(all((3*x % 9 == 0) == (x == 0) for x in range(3)), "injective pushout")
    # All three-sheet affine inertia actions. A geometric fixed point need
    # not be rational when arithmetic acts independently.
    affine = [tuple((a*i+b) % 3 for i in range(3)) for a in (1, 2) for b in range(3)]
    check(sorted(sum(i == j for i, j in enumerate(g)) for g in affine) == [0, 0, 1, 1, 1, 3],
          "affine fixed sheets")
    # F=x^3+2y^3+4d^3. Minimum valuations differ mod 3. Primitive mod 8 certificate.
    check(not any((x**3+2*y**3+4*z**3) % 8 == 0 and (x | y | z) % 2
                  for x, y, z in product(range(8), repeat=3)), "omitted vertex")
    check(cubic((1, 2, 4, 0), (0, 0, 0, 1)) == 0, "vertex only at infinity")
    check(cubic((8, 8, 8), (Fraction(1, 2), 0, 0)) == 1 and
          all(cubic((8, 8, 8), v) % 2 == 0 for v in product(range(2), repeat=3)),
          "rational versus integral")
    # The rank changes without a 2nd sign constraint in Lemma 11.4.
    l = [(0, 1), (0, 0)]
    J = [(0, 1), (2, 0)]
    C = [(1, 0), (0, 2)]
    check(rank(l) == 1 and rank(matmul(l, l)) == 0 and
          rank([add(a, b) for a, b in zip(matmul(transpose(l), J), matmul(J, l), strict=True)]) == 0,
          "nilpotent skew control")
    check(matmul(transpose(C), matmul(J, C)) != J and
          rank([add(a, b) for a, b in zip(matmul(C, l), matmul(l, C), strict=True)]) == 0,
          "anti-isometry is insufficient")
    print("controls: root inertia 0 fixed | 2 noncube mod 4,9 | no primitive triple mod 8 | skew kernel 1")


def grid():
    def lift(a, b):
        d = sum(a)
        if not d:
            return (0,)*9
        if a.count(0) == 2:
            return tuple(y if x else 0 for x in a for y in b)
        if b.count(0) == 2:
            return tuple(x if y else 0 for x in a for y in b)
        return tuple(0 if x*y else x or y or -d for x in a for y in b)

    count = 0
    perms = list(permutations(range(3)))
    for d in range(9):
        triples = [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]
        for a, b in product(triples, repeat=2):
            if (a+b).count(0) < 2:
                continue
            m = lift(a, b)
            check(tuple(sum(m[i:i+3]) for i in (0, 3, 6)) == a and
                  tuple(sum(m[i::3]) for i in range(3)) == b, "margins")
            check(lift(b, a) == tuple(m[j+3*i] for j in range(3) for i in range(3)), "transpose")
            for p, q in product(perms, repeat=2):
                check(lift(tuple(a[i] for i in p), tuple(b[j] for j in q))
                      == tuple(m[3*i+j] for i in p for j in q), "grid equivariance")
            count += 1
    # x1 x2 x3 = y1 y2 y3 on sum x_i + sum y_j = 0. Nine singular points.
    ones = (1,)*6
    nodes = [add(unit(6, i), unit(6, j), -1) for i in range(3) for j in range(3, 6)]
    for v in nodes:
        check(sum(v) == 0 and prod(v[:3]) == prod(v[3:]) == 0, "grid point")
        H0 = [[0]*6 for _ in range(6)]
        for i, sign in [(0, 1), (3, -1)]:
            for r, s, t in permutations(range(i, i+3)):
                check(not v[r]*v[s], "gradient")
                H0[r][s] = sign*v[t]
        tangent = [add(unit(6, i), unit(6, 5), -1) for i in range(5)]
        check(rank([[dot(x, [dot(row, y) for row in H0]) for y in tangent] for x in tangent], None)
              == 4, "ordinary node")
    planes = [[ones, unit(6, i), unit(6, j)] for i in range(3) for j in range(3, 6)]
    check(all(sum(not any(dot(r, v) for r in plane) for v in nodes) == 4 for plane in planes),
          "four nodes per plane")
    check(sum(rank(a+b, None) == 4 for a, b in combinations(planes, 2)) == 18, "rook graph")
    for p in perms:
        mat = [unit(3, i) for i in p]
        check(all(not x*y for row in mat+transpose(mat) for x, y in combinations(row, 2)),
              "auxiliary singularity")
    check(count == 2173, "coverage")
    m = lift((0, 1, 1), (0, 1, 1))
    check(m == (-2, 1, 1, 1, 0, 0, 1, 0, 0) and
          not any(2*t == 1 for t in (0, 1)), "signed cross needed")
    print("grid 9 ordinary nodes 18 meeting pairs 6 auxiliary singularities, margin pairs", count)


if __name__ == "__main__":
    sections()
    W = lattice()
    check(diagonal(CG, W) == (54, [9, 9, 9], 1), "Cassels-Guy")
    check(diagonal(D, W) == (6, [3, 3, 3, 6, 6, 6], 1), "diagonal")
    split_frames()
    joint()
    controls()
    grid()
    print("PASS")
