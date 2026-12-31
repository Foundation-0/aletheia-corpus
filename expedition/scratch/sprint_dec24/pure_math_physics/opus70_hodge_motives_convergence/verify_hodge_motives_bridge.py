#!/usr/bin/env python3
"""Exact checks for MANUSCRIPT.md: cubic norms, the Hodge index theorem, relative position.

Integers and fractions only, standard library only. Usage:
    verify_hodge_motives_bridge.py [--jobs N] [--group NAME]      1 <= N <= 4
Exit codes: 0 all checks pass, 1 a check fails, 2 usage error.
"""
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd

HALF = Fraction(1, 2)


# ---------------------------------------------------------------- exact linear algebra
def echelon(rows):
    """Row echelon form over Q by sparse elimination: {pivot column: row as a dict}."""
    piv = {}
    for r in rows:
        v = {j: Fraction(x) for j, x in enumerate(r) if x}
        while v:
            j = min(v)
            if j not in piv:
                c = v[j]
                piv[j] = {k: Fraction(x, c) for k, x in v.items()}
                break
            c = v[j]
            for k, x in piv[j].items():
                y = v.get(k, 0) - c * x
                if y:
                    v[k] = y
                else:
                    v.pop(k, None)
    return piv


def rank(rows):
    return len(echelon(rows))


def sparse_meet(U1, U2, n):
    """Basis of the intersection of two row spaces in Q^n (Zassenhaus)."""
    piv = echelon([list(u) + list(u) for u in U1] + [list(w) + [0] * n for w in U2])
    return [[r.get(n + k, 0) for k in range(n)] for j, r in piv.items() if j >= n]


def nullspace(rows, n):
    """Basis of {x in Q^n : row.x = 0 for all rows}."""
    m = [[Fraction(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        t = m[r][c]
        m[r] = [Fraction(x, t) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    out = []
    for c in range(n):
        if c not in piv:
            v = [Fraction(0)] * n
            v[c] = Fraction(1)
            for i, p in enumerate(piv):
                v[p] = -m[i][c]
            out.append(v)
    return out


def inertia(mat):
    """(positive, negative, zero) inertia of a symmetric rational matrix (Sylvester)."""
    m = [[Fraction(x) for x in r] for r in mat]
    pos = neg = 0
    while m:
        n = len(m)
        p = next((i for i in range(n) if m[i][i]), None)
        if p is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if m[i][j]), None)
            if pair is None:
                return pos, neg, n
            i, j = pair                                  # basis change e_i -> e_i + e_j
            m[i] = [x + y for x, y in zip(m[i], m[j])]
            for row in m:
                row[i] += row[j]
            p = i
        d = m[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        keep = [i for i in range(n) if i != p]
        m = [[m[i][j] - Fraction(m[i][p] * m[p][j], d) for j in keep] for i in keep]
    return pos, neg, 0


def det(mat):
    m = [[Fraction(x) for x in r] for r in mat]
    n, out = len(m), Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for i in range(c + 1, n):
            f = Fraction(m[i][c], m[c][c])
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return out


def crank(vectors):
    """Complex rank of vectors given as (real part, imaginary part), by realification."""
    rows = []
    for a, b in vectors:
        rows.append(list(a) + list(b))
        rows.append([-x for x in b] + list(a))
    r = rank(rows)
    if r % 2:
        raise ValueError("odd real rank")
    return r // 2


# ---------------------------------------------------------------- octonions
def table_from_fano():
    """Structure constants from the oriented lines of the Fano plane."""
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)):
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y], t[y][x] = (1, z), (-1, z)
    return t


FANO = table_from_fano()


def omul(x, y):
    out = [0] * 8
    for i, a in enumerate(x):
        if a:
            row = FANO[i]
            for j, b in enumerate(y):
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out


def omul_c3(x, y):
    """The corpus law on C + C^3: (a,z)(b,w) = (ab - sum z conj w, a w + conj(b) z + conj(z x w))."""
    def cm(p, q):
        return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def cj(p):
        return (p[0], -p[1])

    def split(t):
        return (t[0], t[1]), [(t[2], t[3]), (t[4], t[5]), (t[6], -t[7])]
    (a, z), (b, w) = split(x), split(y)
    h = cm(a, b)
    for p, q in zip(z, w):
        u = cm(p, cj(q))
        h = (h[0] - u[0], h[1] - u[1])
    vec = []
    for k in range(3):
        p, q = (k + 1) % 3, (k + 2) % 3
        u, v = cm(z[p], w[q]), cm(z[q], w[p])
        cr = cj((u[0] - v[0], u[1] - v[1]))
        s, t = cm(a, w[k]), cm(cj(b), z[k])
        vec.append((s[0] + t[0] + cr[0], s[1] + t[1] + cr[1]))
    return [h[0], h[1], vec[0][0], vec[0][1], vec[1][0], vec[1][1], vec[2][0], -vec[2][1]]


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def unit(k):
    return [1 if i == k else 0 for i in range(8)]


# ---------------------------------------------------------------- the algebra J = J3(O): (d1,d2,d3,x1,x2,x3)
def mk(d, x1=None, x2=None, x3=None):
    z = [0] * 8
    return list(d) + list(x1 or z) + list(x2 or z) + list(x3 or z)


def slots(X):
    return X[:3], [X[3:11], X[11:19], X[19:27]]


ONE = mk((1, 1, 1))


def basis(a=8):
    """Coordinate basis of J3 of the composition algebra of dimension a = 1, 2, 4, 8."""
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        v = [0] * 27
        v[i] = 1
        out.append(v)
    return out


def add(*vs):
    return [sum(c) for c in zip(*vs)]


def scale(c, X):
    return [c * t for t in X]


def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def tr(X):
    return X[0] + X[1] + X[2]


def T(X, Y):
    """Trace form tr(X o Y)."""
    return sum(a * b for a, b in zip(X[:3], Y[:3])) + 2 * sum(a * b for a, b in zip(X[3:], Y[3:]))


def jordan(X, Y):
    """X o Y = (XY + YX)/2 from the matrix entries."""
    d, x = slots(X)
    e, y = slots(Y)
    diag = [d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
            for i in range(3)]
    out = list(diag)
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        u, v = oconj(omul(y[j], x[k])), oconj(omul(x[j], y[k]))
        out += [HALF * ((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t]) for t in range(8)]
    return out


def norm(X):
    """The cubic norm N = det."""
    d, x = slots(X)
    return (d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3))
            + 2 * omul(omul(x[0], x[1]), x[2])[0])


def sharp(X):
    """The adjoint X#, quadratic."""
    d, x = slots(X)
    out = [d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i]) for i in range(3)]
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        out += [u[t] - d[i] * x[i][t] for t in range(8)]
    return out


def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y#: the cup product H^2 x H^2 -> H^4 = dual of H^2."""
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    """The symmetric trilinear form with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)


def U(X, Y):
    XY = jordan(X, Y)
    return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))


def hess(E, bas):
    """Matrix of (X,Y) -> cup3(E,X,Y)."""
    cols = [cross(E, b) for b in bas]
    return [[T(c, b) for b in bas] for c in cols]


def rnd(rng, a=8, h=2):
    X = [0] * 27
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        X[i] = rng.randint(-h, h)
    return X


def invertible(rng, a=8):
    while True:
        X = rnd(rng, a, 1)
        if norm(X):
            return X


# ---------------------------------------------------------------- group cubic: Jordan product = cup product + inverse Lefschetz
def lefschetz_inverse(E, Z):
    """The class Y in H^2 with E x Y = Z, for Z in H^4. Here Y = T(Z,E)E/(2N) - U_E Z / N."""
    n = norm(E)
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))


def hodge_product(E, X, Y):
    """Product on H^2 built from cup products, integration and the inverse Lefschetz map of E only (Theorem 1)."""
    v = cup3(E, E, E)
    tx, ty = Fraction(3 * cup3(E, E, X), v), Fraction(3 * cup3(E, E, Y), v)
    star = lefschetz_inverse(E, cross(X, Y))
    c = Fraction(3 * cup3(E, X, Y), 2 * v)
    return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, E))


def g_cubic(ck):
    rng = random.Random(11)
    ck("octonion law from the Fano plane = law on C + C^3",
       [omul(unit(i), unit(j)) == omul_c3(unit(i), unit(j)) for i in range(8) for j in range(8)])
    prod = [[omul(unit(i), unit(j)) for j in range(8)] for i in range(8)]
    ck("composition law, polarised on the basis",
       [odot(prod[a][b], prod[c][d]) + odot(prod[a][d], prod[c][b]) == 2 * (a == c) * (b == d)
        for a, b, c, d in product(range(8), repeat=4)])
    S = [rnd(rng) for _ in range(6)]
    ck("adjoint identity X## = N(X) X", [sharp(sharp(X)) == scale(norm(X), X) for X in S])
    ck("T(X#,X) = 3N(X)", [T(sharp(X), X) == 3 * norm(X) for X in S])
    ck("cup cube is 6N", [cup3(X, X, X) == 6 * norm(X) for X in S])
    ck("U_X Y = T(X,Y)X - X# x Y",
       [U(X, Y) == sub(scale(T(X, Y), X), cross(sharp(X), Y)) for X, Y in zip(S, S[1:])])
    B = basis()
    ck("inverse Lefschetz at the unit, all basis classes", [cross(ONE, lefschetz_inverse(ONE, b)) == b for b in B])
    ck("Jordan product = cup product + inverse Lefschetz, all 378 basis pairs",
       [hodge_product(ONE, X, Y) == jordan(X, Y) for X, Y in combinations_with_replacement(B, 2)])
    P = invertible(rng)
    E = U(P, ONE)
    ck("inverse Lefschetz at a second polarisation", [cross(E, lefschetz_inverse(E, b)) == b for b in B])
    ck("second polarisation: the product is transported by U_P",
       [hodge_product(E, U(P, X), U(P, Y)) == U(P, jordan(X, Y)) for X, Y in ((S[0], S[1]), (S[2], S[3]), (S[4], S[4]))])


# ---------------------------------------------------------------- group index: signatures
def koecher(E, bas):
    """g_E = -D^2 log N at E, from the 2-jet of N."""
    n = norm(E)
    lin = [Fraction(T(sharp(E), b), n) for b in bas]
    h = hess(E, bas)
    return [[lin[i] * lin[j] - Fraction(h[i][j], n) for j in range(len(bas))] for i in range(len(bas))]


def split_hessian_at_one():
    """Hessian at 1 of the norm of J3(split octonions): diagonal part and minus twice the norm form of signature (4,4)."""
    m = [[0] * 27 for _ in range(27)]
    for i in range(3):
        for j in range(3):
            m[i][j] = int(i != j)
    for s in range(3):
        for k in range(8):
            m[3 + 8 * s + k][3 + 8 * s + k] = -2 if k < 4 else 2
    return m


def g_index(ck):
    rng = random.Random(12)
    dims = (1, 2, 4, 8)
    ck("Hodge index at the unit: (1, 2+3a)",
       [inertia(hess(ONE, basis(a))) == (1, 2 + 3 * a, 0) for a in dims])
    pts = [U(invertible(rng), ONE) for _ in range(2)]
    ck("Hodge index at points P^2 of the cone", [norm(E) > 0 and inertia(hess(E, basis())) == (1, 26, 0) for E in pts])
    D = {1: mk((3, 0, 0)), 2: mk((2, -5, 0)), 3: mk((1, 2, -3))}
    want = {1: lambda a: 2 + a, 2: lambda a: 2 + 2 * a, 3: lambda a: 3 + 3 * a}
    ck("rank of the Hessian at rank 1, 2, 3 elements",
       [rank(hess(D[r], basis(a))) == want[r](a) for r in D for a in dims])
    p = [rng.randint(-2, 2) for _ in range(8)]
    q = [rng.randint(-2, 2) for _ in range(8)]
    E1 = mk((1, odot(q, q), odot(p, p)), oconj(omul(p, q)), p, q)
    ck("dense rank-one element: E#=0 and Hessian rank 10",
       [sharp(E1) == [0] * 27, any(E1[3:]), rank(hess(E1, basis())) == 10])
    ck("the other component with N>0 has index (1+2a, 2+a)",
       [norm(mk((1, -1, -1))) > 0 and inertia(hess(mk((1, -1, -1)), basis(a))) == (1 + 2 * a, 2 + a, 0) for a in dims])
    ck("split form: index (13,14) at the unit", [inertia(split_hessian_at_one()) == (13, 14, 0)])
    P = invertible(rng)
    E, B = U(P, ONE), basis()
    Pi = scale(Fraction(1, norm(P)), sharp(P))
    img = [U(Pi, b) for b in B]
    g = koecher(E, B)
    ck("-D^2 log N at P^2 is the trace form pulled back by U_P^{-1}",
       [g[i][j] == T(img[i], img[j]) for i in range(27) for j in range(27)])
    ck("-D^2 log N: (27,0) on the cone, (11,16) at diag(1,-1,-1)",
       [inertia(koecher(ONE, B)) == (27, 0, 0), inertia(koecher(mk((1, -1, -1)), B)) == (11, 16, 0)])
    neg, real = mk((1, -1, -1)), basis(1)
    ck("J3(R) at diag(1,-1,-1): index (3,3), metric (4,2); on diagonal matrices the metric stays definite",
       [inertia(hess(neg, real)) == (3, 3, 0), inertia(koecher(neg, real)) == (4, 2, 0), inertia(koecher(neg, real[:3])) == (3, 0, 0)])


# ---------------------------------------------------------------- group glennie
def triple(X, Y, Z, mul):
    """{X,Y,Z} = 2((XoY)oZ + (ZoY)oX - (XoZ)oY)."""
    a, b, c = mul(mul(X, Y), Z), mul(mul(Z, Y), X), mul(mul(X, Z), Y)
    return scale(2, sub(add(a, b), c))


def H8(X, Y, Z, mul, quad):
    XY = mul(X, Y)
    return sub(triple(quad(X, quad(Y, Z)), Z, XY, mul), quad(X, quad(Y, quad(Z, XY))))


def G8(A, B, C, mul=jordan, quad=U):
    return sub(H8(A, B, C, mul, quad), H8(B, A, C, mul, quad))


def Q8(A, B, C):
    return T(G8(A, B, C), C) * Fraction(1, 3)


def word_mul(p, q):
    out = {}
    for u, a in p.items():
        for v, b in q.items():
            out[u + v] = out.get(u + v, 0) + a * b
    return {w: c for w, c in out.items() if c}


def word_lin(*terms):
    out = {}
    for c, p in terms:
        for w, x in p.items():
            out[w] = out.get(w, 0) + c * x
    return {w: x for w, x in out.items() if x}


def free_g8():
    """G8 and H8 in the free associative ring, from the same Jordan formulas."""
    def mul(p, q):
        return word_lin((HALF, word_mul(p, q)), (HALF, word_mul(q, p)))

    def quad(p, q):
        return word_mul(word_mul(p, q), p)

    def tri(p, q, r):
        return word_lin((1, word_mul(word_mul(p, q), r)), (1, word_mul(word_mul(r, q), p)))

    def h8(x, y, z):
        xy = mul(x, y)
        return word_lin((1, tri(quad(x, quad(y, z)), z, xy)), (-1, quad(x, quad(y, quad(z, xy)))))
    x, y, z = {"x": Fraction(1)}, {"y": Fraction(1)}, {"z": Fraction(1)}
    return h8(x, y, z), word_lin((1, h8(x, y, z)), (-1, h8(y, x, z)))


def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E alone."""
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v) for j in range(len(Xs))]
            for i in range(len(Xs))]


def glennie_bound(E, A, B, C):
    return det(hodge_gram(E, [A, B])) * det(hodge_gram(E, [A, B, C])) ** 2 * Fraction(1, 2592)


def isotope(E):
    """Product and U-operator of the isotope with unit E."""
    def quad(X, Y):
        return U(X, U(Ei, Y))
    Ei = scale(Fraction(1, norm(E)), sharp(E))
    return lambda X, Y: hodge_product(E, X, Y), quad


def g_glennie(ck):
    rng = random.Random(13)
    h, g = free_g8()
    ck("free ring: H8 = (xyzyxzxy + yxzxyzyx)/2 and G8 = 0",
       [h == {"xyzyxzxy": HALF, "yxzxyzyx": HALF}, g == {}])
    e = unit
    A, B, C = mk((0, 0, 0), e(0), e(0), e(1)), mk((0, 0, 0), e(2), e(4), e(7)), mk((1, 0, -1))
    G = G8(A, B, C)
    ck("exceptional triple: Q8 = -4 and |G8|^2 = 72", [Q8(A, B, C) == -4, T(G, G) == 72])
    minus = scale(-1, e(1))
    A2, B2 = mk((0, 0, 0), e(0), e(0), e(3)), mk((0, 0, 0), e(1), e(2), minus)
    ck("special triple in J3(H): G8 = 0", [G8(A2, B2, C) == [0] * 27])
    V, V2 = [ONE, A, B, C], [ONE, A2, B2, C]
    ck("the 20 intersection numbers of the two triples agree",
       [cup3(V[i], V[j], V[k]) == cup3(V2[i], V2[j], V2[k]) for i, j, k in combinations_with_replacement(range(4), 3)])
    ck("G8 vanishes on J3(H), not on J3(O), dense triples",
       [G8(rnd(rng, 4), rnd(rng, 4), rnd(rng, 4)) == [0] * 27, any(G8(rnd(rng), rnd(rng), rnd(rng)))])
    ck("Hodge form of the bound: equality at the unit", [glennie_bound(ONE, A, B, C) == 72])
    P = invertible(rng)
    E = U(P, ONE)
    mul, quad = isotope(E)
    tA, tB, tC = U(P, A), U(P, B), U(P, C)
    GE = G8(tA, tB, tC, mul, quad)
    n, h = norm(E), cup3
    size = Fraction(T(sharp(E), GE), n) ** 2 - Fraction(h(E, GE, GE), n)
    ck("second polarisation: |G8|^2 = 72 = bound, from the 2-jet of N", [size == 72, glennie_bound(E, tA, tB, tC) == 72])
    ck("the second polarisation is not proportional to the unit", [E != scale(E[0], ONE)])
    sam = [(rnd(rng), rnd(rng), rnd(rng)) for _ in range(3)]
    ck("the primitive Gram matrix ignores multiples of the polarisation",
       [hodge_gram(E, [add(X, scale(c, E)), Y]) == hodge_gram(E, [X, Y]) for (X, Y, _), c in zip(sam, (1, -2, 5))])
    ck("the bound on dense triples", [0 < T(G8(*s), G8(*s)) <= glennie_bound(ONE, *s) for s in sam])


# ---------------------------------------------------------------- group minimal: low-rank classes and nefness of K
def hess_poly(cub, E, n):
    """Second derivative matrix at E of a cubic given as {sorted index triple: value of the trilinear form}."""
    return [[sum(cub.get(tuple(sorted((i, j, k))), 0) * E[k] for k in range(n)) for j in range(n)] for i in range(n)]


def g_minimal(ck):
    rng = random.Random(14)
    res = []
    for _ in range(6):                                  # l*q at a zero E of l
        n = 5
        l = [1] + [rng.randint(-3, 3) for _ in range(n - 1)]
        q = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                q[i][j] = q[j][i] = rng.randint(-3, 3)
        E = [0] + [rng.randint(-3, 3) for _ in range(n - 1)]
        E[0] = -sum(a * b for a, b in zip(l[1:], E[1:]))
        lE = sum(a * b for a, b in zip(l, E))
        qE = [2 * sum(q[i][j] * E[j] for j in range(n)) for i in range(n)]
        H = [[l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j] for j in range(n)] for i in range(n)]
        res.append(lE == 0 and rank(H) <= 2)
    ck("a cubic l*q has Hessian rank <= 2 on l = 0", res)
    # blow-ups of P^3: basis h, e. Point: e^3 = 1. Line: h e^2 = -1, e^3 = -deg(normal bundle) = -2.
    pt, line = {(0, 0, 0): 1, (1, 1, 1): 1}, {(0, 0, 0): 1, (0, 1, 1): -1, (1, 1, 1): -2}
    ck("exceptional divisors have Hessian rank 1 and 2",
       [rank(hess_poly(pt, [0, 1], 2)) == 1, rank(hess_poly(line, [0, 1], 2)) == 2])
    # K = -4h + c e with c = 2 (point), 1 (line); -K^3 = 56 and 54
    K3 = [sum(cub.get(tuple(sorted(t)), 0) * K[t[0]] * K[t[1]] * K[t[2]] for t in product(range(2), repeat=3))
          for cub, K in ((pt, (-4, 2)), (line, (-4, 1)))]
    ck("controls: K^3 of the two blow-ups", [K3 == [-56, -54]])
    p13 = {(0, 1, 2): 1}
    ck("(P^1)^3: minimal rank 2, so the threshold 3 is sharp",
       [min(rank(hess_poly(p13, E, 3)) for E in product((-1, 0, 1, 2), repeat=3) if any(E)) == 2])
    ck("minimal Hessian rank on J3(K) is a+2 >= 3",
       [min(rank(hess(mk(d), basis(a))) for d in ((1, 0, 0), (0, 4, 0), (1, 1, 0), (0, 1, -1), (1, 1, 1), (1, 1, -1))) == a + 2
        and a + 2 >= 3 for a in (1, 2, 4, 8)])
    b2 = sum(1 for _ in combinations(range(6), 2))
    rho = {a: len(basis(a)) for a in (1, 2, 4, 8)}
    ck("Picard numbers 6, 9, 15 fit an abelian threefold, 27 exceeds b_2 = 15",
       [rho == {1: 6, 2: 9, 4: 15, 8: 27}, b2 == 15, rho[4] <= b2 < rho[8]])
    # numerical dimension of K = rank of the element: K^2 = 0 iff K# = 0
    ck("K, K^2, K^3 nonzero up to the Jordan rank",
       [[any(X), any(sharp(X)), norm(X) != 0] == [r > 0, r > 1, r > 2]
        for r, X in enumerate((mk((0, 0, 0)), mk((2, 0, 0)), mk((1, 3, 0)), mk((1, 2, 5))))])


def content(v):
    return gcd(*v)


def g_fibres(ck):
    """The quadratic families of rank-one classes used against a full nef cone (Theorem 4)."""
    rng = random.Random(19)
    P = mk((1, 1, 1), unit(1), [0] * 8, unit(4))         # moves the coordinate frame; norm -1
    res, dims, fam, cont, grow, pair, seen = [], [], [], [], [], [], set()
    for s, move in ((1, lambda X: X), (1, lambda X: [int(t) for t in U(P, X)]), (6, lambda X: X)):
        f1, f2 = scale(s, move(mk((1, 0, 0)))), move(mk((0, 1, 0)))
        B = basis()
        rows = [[cross(f, b)[r] for b in B] for f in (f1, f2) for r in range(27)]
        dims.append(len(nullspace(rows, 27)) == 8)
        e = cross(f1, f2)
        for _ in range(4):
            x = [rng.randint(-2, 2) for _ in range(7)] + [1]
            w, q = scale(s, move(mk((0, 0, 0), None, None, x))), s * odot(x, x)
            res.append(not any(cross(f1, w)) and not any(cross(f2, w)) and cross(w, w) == scale(-2 * q, e))
            c2 = [rng.randint(0, 9) for _ in range(27)]
            v1, v2 = odot(c2, f1), odot(c2, f2)
            # an integral form that is nonzero on f1 and zero on f2 and w
            form = next(l for l in nullspace([f2, w], 27) if odot(l, f1))
            den = 1
            for t in form:
                den = den * t.denominator // gcd(den, t.denominator)
            form = [int(t * den) for t in form]
            for m in (1, 2, 7, 30):
                fp, fm = add(f1, scale(m, w), scale(m * m * q, f2)), add(f1, scale(-m, w), scale(m * m * q, f2))
                fam.append(any(fp) and not any(sharp(fp)) and not any(sharp(fm)))
                cont.append(odot(form, fp) == odot(form, fm) == odot(form, f1) != 0 and odot(form, f1) % content(fp) == 0)
                seen.add(content(fp))
                grow.append(odot(c2, fp) + odot(c2, fm) == 2 * v1 + 2 * m * m * q * v2)
                pair.append(T(add(fp, fm), U(P, ONE)) > 0)
    ck("the classes killed by f1 and f2 form a space of dimension 8", dims)
    ck("f1 w = f2 w = 0 and w^2 = -2q(w) f1 f2", res)
    ck("f1 + m w + m^2 q f2 has square zero", fam)
    ck("its divisibility is bounded by an integral form", cont + [max(seen) >= 6])
    ck("a linear form grows quadratically along the family", grow)
    ck("the family stays on the side of the positive cone", pair)


# ---------------------------------------------------------------- group lines: equiangular lines and the Hodge index theorem
def mixed(mats, d):
    """D_1 ... D_d on NS(E^d) = Sym_d: polarisation of d! det, by inclusion-exclusion."""
    s = 0
    for r in range(1, d + 1):
        for c in combinations(range(d), r):
            m = [[sum(mats[k][i][j] for k in c) for j in range(d)] for i in range(d)]
            s += (-1) ** (d - r) * det(m)
    return s


def fact(n):
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


def outer(x):
    return [[a * b for b in x] for a in x]


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def index_det(n, d, a):
    """Gram determinant of L and F = sum f_i on E^d for n lines at cosine 1/a, up to the factor ((d-2)!)^2."""
    LL, LF = d * (d - 1), n * (d - 1)
    FF = n * (n - 1) * (1 - Fraction(1, a * a))
    return LL * FF - LF * LF


def relative_bound(d, a):
    return Fraction(d * (a * a - 1), a * a - d)


# Dimensions 14..40, cosine 1/7: upper bounds for the number of lines proved in the corpus report on equiangular lines.
CORPUS_UPPER = (18, 21, 23, 25, 27, 29, 32, 36, 38, 41, 45, 50, 53, 58, 64, 68, 74, 81, 89, 98, 108, 120, 131, 148, 164, 186, 212)


def g_lines(ck):
    rng = random.Random(15)
    res, res4 = [], []
    for d in (3, 4, 5):
        x, y = ([rng.randint(-3, 3) for _ in range(d)] for _ in range(2))
        gram = odot(x, x) * odot(y, y) - odot(x, y) ** 2
        res += [mixed([outer(x), outer(y)] + [eye(d)] * (d - 2), d) == fact(d - 2) * gram,
                mixed([outer(x)] + [eye(d)] * (d - 1), d) == fact(d - 1) * odot(x, x),
                mixed([outer(x), outer(x)] + [eye(d)] * (d - 2), d) == 0]
    ck("intersection numbers f_x f_y L^(d-2) and f_x L^(d-1) on E^d", res)
    for d in (4, 5):
        vs = [[rng.randint(-2, 2) for _ in range(d)] for _ in range(4)]
        res4.append(mixed([outer(v) for v in vs] + [eye(d)] * (d - 4), d) == fact(d - 4) * det([[odot(u, v) for v in vs] for u in vs]))
    ck("fourfold numbers are Gram determinants", res4)
    grid = [(n, d, a) for a in (3, 5, 7) for d in range(2, a * a) for n in range(2, 4 * a * a, 3)]
    ck("the index inequality is the relative bound",
       [(index_det(n, d, a) <= 0) == (n <= relative_bound(d, a)) for n, d, a in grid])
    ck("equality only at n = R", [(index_det(relative_bound(d, 7), d, 7) == 0) for d in range(14, 41)])
    gap = [d for d, u in zip(range(14, 41), CORPUS_UPPER) if relative_bound(d, 7) // 1 > u]
    ck("strict arithmetic gap in 16 dimensions, 75 against 74 at d = 30",
       [gap == [14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40], relative_bound(30, 7) // 1 == 75,
        CORPUS_UPPER[30 - 14] == 74, all(u <= relative_bound(d, 7) for d, u in zip(range(14, 41), CORPUS_UPPER))])
    # 28 lines in dimension 7 at cosine 1/3: permutations of (3,3,-1^6) in the hyperplane sum = 0 of R^8
    L28 = [[3 if k in p else -1 for k in range(8)] for p in combinations(range(8), 2)]
    F = [outer(v) for v in L28]
    tot = [[sum(m[i][j] for m in F) for j in range(8)] for i in range(8)]
    ck("28 lines at cosine 1/3: angles, independence, sum proportional to L",
       [all(odot(u, v) ** 2 == 64 and odot(u, u) == 24 for u, v in combinations(L28, 2)),
        rank([[x for r in m for x in r] for m in F]) == 28,
        tot == [[96 * (i == j) - 12 for j in range(8)] for i in range(8)], relative_bound(7, 3) == 28])
    # Hodge-Riemann kernel for a pointed polarisation L_z = I + s zz^T on E^4 is positive semidefinite
    d, z, ys = 4, [1, 2, 0, -1], [[rng.randint(-2, 2) for _ in range(4)] for _ in range(6)]
    Lz = [[int(i == j) + 2 * z[i] * z[j] for j in range(d)] for i in range(d)]
    top = mixed([Lz] * d, d)
    one = [mixed([outer(y)] + [Lz] * (d - 1), d) for y in ys]
    ker = [[one[i] * one[j] - top * mixed([outer(ys[i]), outer(ys[j]), Lz, Lz], d) for j in range(6)] for i in range(6)]
    ck("pointed Hodge-Riemann kernel is positive semidefinite", [inertia(ker)[1] == 0 and inertia(ker)[0] > 0])
    # reversed Cauchy-Schwarz, random classes
    rr = []
    for _ in range(5):
        S = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(3)]
        S = [[S[i][j] + S[j][i] for j in range(3)] for i in range(3)]
        rr.append(mixed([S, eye(3), eye(3)], 3) ** 2 >= mixed([S, S, eye(3)], 3) * mixed([eye(3)] * 3, 3))
    rr.append(mixed([eye(3)] * 3, 3) ** 2 == mixed([eye(3)] * 3, 3) * mixed([eye(3)] * 3, 3) == 36)
    ck("Hodge index inequality on E^3, random symmetric classes and equality at L", rr)


# ---------------------------------------------------------------- group pos: relative position of two filtrations
def meet_dim(U1, U2):
    return rank(U1) + rank(U2) - rank(U1 + U2)


def table(P, Q, dim=meet_dim):
    """m_ij = d_ij - d_(i+1)j - d_i(j+1) + d_(i+1)(j+1) for two decreasing filtrations (lists of spanning sets)."""
    P, Q = P + [[]], Q + [[]]
    d = [[dim(p, q) for q in Q] for p in P]
    return {(i, j): d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]
            for i in range(len(P) - 1) for j in range(len(Q) - 1)
            if d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]}


def pos(P, Q, dim=meet_dim):
    return sorted(j - i for (i, j), m in table(P, Q, dim).items() for _ in range(m))


def flag(vecs, wts):
    return [[v for v, w in zip(vecs, wts) if w >= j] for j in range(max(wts) + 1)]


def meet(U1, U2, n):
    """Basis of the intersection of two row spaces."""
    if not U1 or not U2:
        return []
    k = nullspace([[u[c] for u in U1] + [-u[c] for u in U2] for c in range(n)], len(U1) + len(U2))
    return [[sum(t[i] * U1[i][c] for i in range(len(U1))) for c in range(n)] for t in k]


def rand_basis(rng, n):
    while True:
        g = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(n)]
        if det(g):
            return g


def contained(U1, U2):
    return rank(U1 + U2) == rank(U2)


def cmeet(U1, U2):
    return crank(U1) + crank(U2) - crank(U1 + U2)


def g_pos(ck):
    rng = random.Random(16)
    n, gr, split, deg, anti, trans, hits = 4, [], [], [], [], [], set()
    for _ in range(25):
        P = flag(rand_basis(rng, n), [0] + [rng.randint(0, 3) for _ in range(n - 1)])
        Q = flag(rand_basis(rng, n), [0] + [rng.randint(0, 3) for _ in range(n - 1)])
        m = table(P, Q)
        for i in range(len(P)):
            for j in range(len(Q)):
                p1, q1 = (P + [[]])[i + 1], (Q + [[]])[j + 1]
                a = rank(meet(P[i], Q[j], n) + p1) - rank(meet(P[i], q1, n) + p1)
                gr.append(a == m.get((i, j), 0))
        w = pos(P, Q)
        deg.append(sum(w) == sum(rank(q) for q in Q[1:]) - sum(rank(p) for p in P[1:]))
        anti.append(pos(Q, P) == sorted(-x for x in w))
        for r in range(4):
            lhs = all(contained(P[j + r], Q[j]) for j in range(len(P) - r) if j < len(Q)) and len(P) - r <= len(Q)
            trans.append(lhs == (min(w) >= -r))
            hits.add(lhs)
    ck("m_ij = dim gr_P^i gr_Q^j", gr)
    ck("sum of pos = degree difference", deg)
    ck("pos(Q,P) = -pos(P,Q)", anti)
    ck("min pos >= -r iff P^(j+r) lies in Q^j", trans + [hits == {True, False}])
    for _ in range(10):
        g = rand_basis(rng, n)
        a, b = [0] + [rng.randint(0, 3) for _ in range(3)], [rng.randint(0, 3) for _ in range(3)] + [0]
        split.append(pos(flag(g, a), flag(g, b)) == sorted(y - x for x, y in zip(a, b)))
    ck("common splitting: pos is the difference of weights", split)
    # Sym^2 of the standard rank 2 variation: F^2 = <x^2>, F^1 = <x^2, xy>; N: x -> y, y -> 0
    F = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0]], [[1, 0, 0]]]

    def act(z, v):                                       # exp(zN) on (x^2, xy, y^2)
        return [v[0], v[1] + 2 * z * v[0], v[2] + z * v[1] + z * z * v[0]]

    def nil(v):
        return [0, 2 * v[0], v[1]]
    inf = all(contained([nil(v) for v in F[p]], F[p - 1]) for p in (1, 2))
    ck("Sym^2: infinitesimally transversal, but finite transport has pos {-2,0,2}",
       [inf] + [pos(F, [[act(z, v) for v in f] for f in F]) == [-2, 0, 2] for z in (1, Fraction(1, 7), -3)])
    # the Hodge array is not determined by pos(F,W): (0,3)+(3,0) against (1,1)+(2,2); value (-k)-p shifted
    H1, H2 = [(0, 3), (3, 0)], [(1, 1), (2, 2)]

    def pFW(H):                                          # split structure: p-weight p, decreasing W-index 6-k
        g = eye(len(H))
        return pos(flag(g, [p for p, _ in H]), flag(g, [6 - p - q for p, q in H]))
    ck("two Hodge arrays with the same pos(F,W)", [pFW(H1) == pFW(H2) == [0, 3], sorted(H1) != sorted(H2)])
    # extensions of Q(0) by Q(1): W_-2 = <e1>, F^0 = <e2 + t e1>. Decreasing indices: F^-1 = all, F^0; W^0 = all, W^2 = <e1>.
    full = [((1, 0), (0, 0)), ((0, 1), (0, 0))]
    e1 = [((1, 0), (0, 0))]

    def ext(re, im):
        Fp, Fm, W = [full, [((re, 1), (im, 0))]], [full, [((re, 1), (-im, 0))]], [full, e1, e1]
        return [table(Fp, W, cmeet), table(Fm, W, cmeet), table(Fp, Fm, cmeet)]
    base = ext(0, 1)
    ck("extension family: the three pairwise positions are constant off the real axis",
       [ext(r, i) == base for r, i in ((1, 1), (Fraction(1, 3), 5), (-2, Fraction(-1, 2)))])
    ck("on the real axis F = conj F, so pos(F, conj F) sees only the real splitting",
       [ext(0, 0)[2] == {(0, 0): 1, (1, 1): 1}, base[2] == {(0, 1): 1, (1, 0): 1}, ext(0, 0) == ext(Fraction(1, 2), 0)])
    # chains 0 = P_0, ..., P_m = 0
    ch = []
    for _ in range(4):
        c = [flag(eye(n), [0] * n)]
        c += [flag(rand_basis(rng, n), [0] + [rng.randint(0, 2) for _ in range(n - 1)]) for _ in range(3)] + [c[0]]
        ch.append(sum(sum(pos(p, q)) for p, q in zip(c, c[1:])) == 0)
    ck("closed chains have total degree 0", ch)
    line = flag(eye(3), [1, 0, 0])
    lam = pos(flag(eye(3), [0, 0, 0]), line)
    ck("the simplest leg type (1,0,0) is not symmetric, so it is no pos(F, conj F)",
       [lam == [0, 0, 1], sorted(-x for x in lam) != lam])
    # similitudes: definite form forces |eigenvalue|^2 = q, the hyperbolic plane does not
    q = 5
    S, f = [[0, 1], [1, 0]], [[1, 0], [0, q]]
    R, h = eye(2), [[1, -2], [2, 1]]

    def pull(g, s):
        return [[sum(g[a][i] * s[a][b] * g[b][j] for a in range(2) for b in range(2)) for j in range(2)] for i in range(2)]
    trh = h[0][0] + h[1][1]
    ck("similitudes of factor q: hyperbolic plane has eigenvalues 1 and q, definite plane has |x|^2 = q",
       [pull(f, S) == [[q * x for x in r] for r in S], f[0][0] ** 2 != q, inertia(S) == (1, 1, 0),
        pull(h, R) == [[q * x for x in r] for r in R], trh * trh - 4 * det(h) < 0, det(h) == q])


# ---------------------------------------------------------------- group cusps: the 56-dimensional algebra 1 + J + J* + 1
def mult(E, v):
    """Multiplication by the class E on H = A^0 + A^1 + A^2 + A^3."""
    a, X, Z = v[0], v[1:28], v[28:55]
    return [0] + scale(a, E) + cross(E, X) + [T(E, Z)]


def expi(B, v):
    """exp(iB) v as (real, imaginary)."""
    b1 = mult(B, v)
    b2 = mult(B, b1)
    b3 = mult(B, b2)
    return [x - HALF * y for x, y in zip(v, b2)], [x - Fraction(y, 6) for x, y in zip(b1, b3)]


def std(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


OFF = {3: 1, 2: 28, 1: 55, 0: 56}                        # F_0^p is spanned by the classes of degree <= 3-p


def hodge_flag(B, sign=1):
    vs = []
    for v in std(56):
        a, b = expi(B, v)
        vs.append((a, scale(sign, b)))
    return [vs[:OFF[p]] for p in range(4)]


def weight_filtration(E):
    """W_l = sum_j N^j ker N^(2j+l+1) for N = multiplication by E, l = -3..3. Returns spanning sets, l increasing."""
    I = std(56)
    images = [I]
    for _ in range(7):
        images.append([mult(E, v) for v in images[-1]])

    def ker(k):
        if k > 6:
            return I
        m = images[k]
        return nullspace([[m[c][r] for c in range(56)] for r in range(56) if any(m[c][r] for c in range(56))], 56)
    kers = {k: ker(k) for k in range(1, 5)}
    out = []
    for l in range(-3, 4):
        span = []
        for j in range(max(0, -l), 4):
            vs = kers[min(2 * j + l + 1, 4)]
            for _ in range(j):
                vs = [mult(E, v) for v in vs]
            span += [v for v in vs if any(v)]
        out.append(span)
    return out, [rank(m) for m in images[1:4]]


def hodge_numbers(E, B):
    """h^{p,q} = second difference of dim F^p meet W_k, F = exp(iB)F_0, W centred at 3."""
    W, _ = weight_filtration(E)
    F = hodge_flag(B)
    z = [0] * 56
    Wd = [[(v, z) for v in w] for w in reversed(W)]      # decreasing: index j <-> weight k = 6 - j
    t = table(F, Wd, cmeet)
    return {(p, 6 - j - p): m for (p, j), m in t.items()}


def hermitian(B):
    """Matrix of -i S(u, conj v) on exp(iB)(A^0 + A^1), S(x,y) = sum (-1)^deg(x) x y. Returns (real, imaginary)."""
    vs = [expi(B, v) for v in std(56)[:28]]

    def S(x, y):
        return x[0] * y[55] - T(x[1:28], y[28:55]) + T(x[28:55], y[1:28]) - x[55] * y[0]
    re, im = [], []
    for a, b in vs:
        # S(a+ib, c-id) = S(a,c)+S(b,d) + i(S(b,c)-S(a,d)); times -i
        re.append([S(b, c) - S(a, d) for c, d in vs])
        im.append([-S(a, c) - S(b, d) for c, d in vs])
    return re, im


def g_cusp_algebra(ck):
    rng = random.Random(17)
    E, G = rnd(rng), rnd(rng)
    I = std(56)
    ck("multiplications commute on 1+J+J*+1", [mult(E, mult(G, v)) == mult(G, mult(E, v)) for v in I])
    dia = [mk((1, 0, 0)), mk((1, 1, 0)), ONE]
    ck("ranks of N, N^2, N^3 at the three boundary types",
       [[weight_filtration(e)[1] for e in dia] == [[12, 0, 0], [20, 2, 0], [29, 2, 1]]])


def g_opposed(ck):
    dia = [mk((1, 0, 0)), mk((1, 1, 0)), ONE]
    opp = {(3, 0): 1, (2, 1): 27, (1, 2): 27, (0, 3): 1}
    neg = mk((1, -1, -1))
    ck("pos(F, conj F) is the Hodge diamond at a polarised point", [table(hodge_flag(ONE), hodge_flag(ONE, -1), cmeet) == opp])
    ck("pos(F, conj F) is the same at a point that is not polarised",
       [table(hodge_flag(neg), hodge_flag(neg, -1), cmeet) == opp])
    ck("opposition fails when N(B) = 0", [table(hodge_flag(dia[1]), hodge_flag(dia[1], -1), cmeet) != opp])


def g_metric(ck):
    rng = random.Random(18)
    neg = mk((1, -1, -1))
    sig = []
    for B, want in ((ONE, (1, 27)), (neg, (17, 11))):
        re, im = hermitian(B)
        m = [re[i] + [-x for x in im[i]] for i in range(28)] + [im[i] + re[i] for i in range(28)]
        p, q, z = inertia(m)
        sig.append((p, q, z) == (2 * want[0], 2 * want[1], 0))
    ck("Hodge-Riemann form on F^2: (1,27) in the cone, (17,11) outside", sig)
    B = U(invertible(rng), ONE)
    re, im = hermitian(B)
    n, bas = norm(B), basis()
    g = koecher(B, bas)
    schur = [[re[i][j] - Fraction(re[i][0] * re[0][j] + im[i][0] * im[j][0], re[0][0]) for j in range(1, 28)] for i in range(1, 28)]
    ck("Hodge metric: 8N on H^(3,0) and -2N g_B on H^(2,1)",
       [re[0][0] == 8 * n] + [schur[i][j] == -2 * n * g[i][j] for i in range(27) for j in range(27)])


def graded_pure(E, B):
    """For each weight k: is F^p gr_k + conj F^(k+1-p) gr_k = gr_k a direct sum for all p?"""
    W, _ = weight_filtration(E)
    F, z = hodge_flag(B), [0] * 56

    def real(vs):                                        # complex span as a real subspace of Q^112
        return [r for a, b in vs for r in (list(a) + list(b), [-x for x in b] + list(a))]
    FR = [real(f) for f in F]
    WR = [real([(v, z) for v in w]) for w in W]
    out = []
    for k in range(7):
        low = WR[k - 1] if k else []
        lo, hi = rank(low), rank(WR[k])
        if lo == hi:
            continue
        G = {p: sparse_meet(FR[p], WR[k], 112) if p < 4 else [] for p in range(max(0, k - 3), 4)}
        for p in range(max(1, k - 2), min(3, k) + 1):
            bar = [r[:56] + [-x for x in r[56:]] for r in G[k + 1 - p]] if k + 1 - p < 4 else []
            both = rank(G[p] + bar + low)
            out.append(both == hi and rank(G[p] + low) + rank(bar + low) - lo == hi)
    return out


DIAMONDS = {
    1: {(3, 1): 1, (2, 2): 10, (1, 3): 1, (2, 1): 16, (1, 2): 16, (2, 0): 1, (1, 1): 10, (0, 2): 1},
    2: {(3, 2): 1, (2, 3): 1, (2, 2): 16, (2, 1): 10, (1, 2): 10, (1, 1): 16, (1, 0): 1, (0, 1): 1},
    3: {(3, 3): 1, (2, 2): 27, (1, 1): 27, (0, 0): 1},
}


def cusp(ck, r):
    E = mk([1] * r + [0] * (3 - r))
    h = hodge_numbers(E, ONE)
    ck(f"limit Hodge numbers at a rank {r} boundary class", [h == DIAMONDS[r]])
    ck(f"rank {r}: the graded pieces are pure Hodge structures of weight k", graded_pure(E, ONE))
    if r == 1:
        zero = mk((0, 0, 0))
        ck("rank 1: pos(F,W) is the same at B = 0, where the graded pieces are not pure",
           [hodge_numbers(E, zero) == h, not all(graded_pure(E, zero))])
    ck(f"rank {r}: symmetry and Hodge numbers (1,27,27,1) of the limit",
       [all(h.get((q, p)) == m for (p, q), m in h.items()),
        [sum(m for (p, _), m in h.items() if p == s) for s in range(4)] == [1, 27, 27, 1]])


# ---------------------------------------------------------------- group cayley: E6/P1, F4/P4 and the affine quadric-like orbit
CARTAN_E6 = ((2, 0, -1, 0, 0, 0), (0, 2, 0, -1, 0, 0), (-1, 0, 2, -1, 0, 0),
             (0, -1, -1, 2, -1, 0), (0, 0, 0, -1, 2, -1), (0, 0, 0, 0, -1, 2))


def minuscule27():
    """Weights of the 27 with codimension, and the covering relations given by simple roots."""
    top = (1, 0, 0, 0, 0, 0)
    level, edges, todo = {top: 0}, {}, [top]
    while todo:
        w = todo.pop(0)
        edges[w] = []
        for i in range(6):
            if w[i] > 0:
                v = tuple(a - b for a, b in zip(w, CARTAN_E6[i]))
                edges[w].append(v)
                if v not in level:
                    level[v] = level[w] + 1
                    todo.append(v)
    return level, edges


def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def psub(p, q):
    n = max(len(p), len(q))
    out = [a - b for a, b in zip(p + [0] * (n - len(p)), q + [0] * (n - len(q)))]
    while out and not out[-1]:
        out.pop()
    return out


ROST3 = [1, 0, 0, 0, 1, 0, 0, 0, 1]                      # 1 + t^4 + t^8


def split_octonions_f2():
    """Multiplication and norm of the split octonions over F_2, by doubling M_2(F_2); elements are 8-bit integers."""
    def mm(a, b):
        a0, a1, a2, a3 = (a >> k & 1 for k in range(4))
        b0, b1, b2, b3 = (b >> k & 1 for k in range(4))
        return (a0 & b0 ^ a1 & b2) | (a0 & b1 ^ a1 & b3) << 1 | (a2 & b0 ^ a3 & b2) << 2 | (a2 & b1 ^ a3 & b3) << 3

    def adj(a):
        return (a >> 3 & 1) | (a & 2) | (a & 4) | (a & 1) << 3

    def dt(a):
        return (a & a >> 3 ^ a >> 1 & a >> 2) & 1
    M = [[mm(a, b) for b in range(16)] for a in range(16)]
    J = [adj(a) for a in range(16)]
    mul = [[0] * 256 for _ in range(256)]
    for x in range(256):
        a, b = x & 15, x >> 4
        for y in range(256):
            c, d = y & 15, y >> 4
            mul[x][y] = M[a][c] ^ M[J[d]][b] | (M[d][a] ^ M[b][J[c]]) << 4
    con = [J[x & 15] | (x >> 4) << 4 for x in range(256)]
    nrm = [dt(x & 15) ^ dt(x >> 4) for x in range(256)]
    return mul, con, nrm


def count_rank_one_f2():
    """Numbers of nonzero X in J3(split O) over F_2 with X# = 0, by trace."""
    mul, con, nrm = split_octonions_f2()
    if any(nrm[mul[x][y]] != nrm[x] & nrm[y] for x in range(256) for y in range(0, 256, 5)):
        return None
    by = [0, 0]
    for x2 in range(256):                                # d1 = 1 determines d2, d3, x1
        for x3 in range(256):
            d2, d3, x1 = nrm[x3], nrm[x2], con[mul[x2][x3]]
            if d2 & d3 == nrm[x1] and con[mul[x3][x1]] == (x2 if d2 else 0) and con[mul[x1][x2]] == (x3 if d3 else 0):
                by[1 ^ d2 ^ d3] += 1
    null = [x for x in range(256) if not nrm[x]]
    for x2 in null:                                      # d1 = 0
        for x3 in null:
            if mul[x2][x3]:
                continue
            for x1 in range(256):
                p, q = con[mul[x3][x1]], con[mul[x1][x2]]
                for d2 in (0, 1):
                    if p != (x2 if d2 else 0):
                        continue
                    for d3 in (0, 1):
                        if d2 & d3 == nrm[x1] and q == (x3 if d3 else 0) and (x1 or x2 or x3 or d2 or d3):
                            by[d2 ^ d3] += 1
    return by


def g_cayley(ck):
    level, edges = minuscule27()
    dim = 16
    ws = {k: sorted(w for w in level if level[w] == k) for k in range(dim + 1)}
    b = [len(ws[k]) for k in range(dim + 1)]
    ck("27 weights and Betti numbers of E6/P1", [len(level) == 27, b == [1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1]])
    ck("Poincare polynomial (1+t^4+t^8)(1+...+t^8)", [pmul(ROST3, [1] * 9) == b])

    def dual(w):                                         # longest Weyl element: minus the diagram automorphism
        return (-w[5], -w[1], -w[4], -w[3], -w[2], -w[0])

    def hpow(c, k):
        for _ in range(k):
            n = {}
            for w, x in c.items():
                for v in edges[w]:
                    n[v] = n.get(v, 0) + x
            c = n
        return c
    ck("duality reverses codimension", [level[dual(w)] == dim - level[w] for w in level])
    top = ws[dim][0]
    ck("degree of the Cayley plane is 78", [hpow({ws[0][0]: 1}, dim) == {top: 78}])
    ck("h is self-adjoint for the duality", [(v in edges[w]) == (dual(w) in edges[dual(v)]) for w in level for v in level])
    forms = []
    for k in range(9):
        cols = [hpow({w: 1}, dim - 2 * k) for w in ws[k]]
        forms.append([[c.get(dual(v), 0) for v in ws[k]] for c in cols])
    prim = [b[k] - (b[k - 1] if k else 0) for k in range(9)]
    ck("primitive classes only in degrees 0, 4, 8", [prim == ROST3])
    ck("Hodge-Riemann: every form a h^(16-2k) b is positive definite", [inertia(f) == (b[k], 0, 0) for k, f in enumerate(forms)])
    # smooth hyperplane section F4/P4 (dimension 15) by the Lefschetz theorem and duality
    y = b[:8] + b[:8][::-1]
    ck("hyperplane section: 24 classes, (1+t^4+t^8)(1+...+t^7)", [sum(y) == 24, pmul(ROST3, [1] * 8) == y])
    ck("P(E6/P1) - t P(F4/P4) = 1+t^4+t^8", [psub(b, [0] + y) == ROST3])
    aff = psub(b, y)                                     # classes in L: [X] - [Y]
    ck("[E6/P1] - [F4/P4] = L^8(1+L^4+L^8)", [aff == [0] * 8 + ROST3])

    def order(degs, npos):
        p = [0] * npos + [1]
        for d in degs:
            p = pmul(p, [-1] + [0] * (d - 1) + [1])
        return p
    ck("|F4(q)| = q^8(q^8+q^4+1) |Spin9(q)|", [order((2, 6, 8, 12), 24) == pmul(aff, order((2, 4, 6, 8), 16))])


def g_count(ck):
    q = 2
    by = count_rank_one_f2()
    ck("F_2: rank-one elements of trace 1 number q^8(q^8+q^4+1)", [by is not None and by[1] == q ** 8 * (q ** 8 + q ** 4 + 1)])
    ck("F_2: projective count of the Cayley plane",
       [by is not None and sum(by) == (q ** 8 + q ** 4 + 1) * (q ** 9 - 1), (q ** 8 + q ** 4 + 1) * (q ** 9 - 1) == 139503])


# ---------------------------------------------------------------- driver
GROUPS = {
    "cubic": g_cubic, "index": g_index, "glennie": g_glennie, "minimal": g_minimal, "fibres": g_fibres, "lines": g_lines, "pos": g_pos,
    "cuspalg": g_cusp_algebra, "opposed": g_opposed, "metric": g_metric, "cusp1": lambda ck: cusp(ck, 1), "cusp2": lambda ck: cusp(ck, 2), "cusp3": lambda ck: cusp(ck, 3),
    "cayley": g_cayley, "count": g_count,
}


def run_group(name):
    """List of (check, number of items, passed). An exception is recorded as a failed check."""
    out = []

    def ck(label, items):
        items = list(items)
        out.append((label, len(items), bool(items) and all(x is True for x in items)))
    try:
        GROUPS[name](ck)
    except Exception as err:                             # reported as a failure, never ignored
        out.append((f"exception {type(err).__name__}", 1, False))
    return out


def parse(argv):
    jobs, group, i = 4, None, 0
    while i < len(argv):
        if argv[i] == "--jobs" and i + 1 < len(argv) and argv[i + 1] in ("1", "2", "3", "4"):
            jobs = int(argv[i + 1])
        elif argv[i] == "--group" and i + 1 < len(argv) and argv[i + 1] in GROUPS:
            group = argv[i + 1]
        else:
            print("usage: verify_hodge_motives_bridge.py [--jobs 1..4] [--group NAME]", file=sys.stderr)
            raise SystemExit(2)
        i += 2
    return jobs, group


def main():
    jobs, group = parse(sys.argv[1:])
    names = [group] if group else list(GROUPS)
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(run_group, names))
    bad = checks = items = 0
    for name, res in zip(names, results):
        for label, n, ok in res:
            print(f"{'ok  ' if ok else 'FAIL'} {name}: {label} [{n}]")
            bad += not ok
            checks += 1
            items += n
    print(f"{'PASS' if not bad else 'FAIL'}: {checks - bad}/{checks} checks, {items} items, {len(names)} groups")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
