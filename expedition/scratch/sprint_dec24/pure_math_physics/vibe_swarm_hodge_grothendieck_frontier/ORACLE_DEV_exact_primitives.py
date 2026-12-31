#!/usr/bin/env python3
"""ORACLE DEV HARNESS — exact-Q primitives + from-scratch Strike-3 recomputation (@adversary-oracle).

Pure standard library, ZERO floats, fail-closed (every failed check raises ValueError;
no bare asserts anywhere, so -O cannot skip anything). Development/validation harness
for the Round-3 deliverable verify_hg_frontier.py — NOT a sealed deliverable.

Independence design: every J3(O) operation is implemented TWO ways (full 3x3 octonion
matrix route vs. component formula route) and cross-validated; the cubic norm is
additionally cross-validated against T(X#,X)/3 and against Cayley-Hamilton; inertia is
cross-validated against Sylvester leading minors and random congruence invariance.

Run: python3 -I -B ORACLE_DEV_exact_primitives.py   (also under -I -O -B and -I -B -W error)
"""
import random
from fractions import Fraction
from itertools import combinations_with_replacement, product

HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)


def check(cond, msg):
    if not cond:
        raise ValueError("CHECK FAILED: " + msg)


# =====================================================================
# Octonions over Q: structure constants from the oriented Fano plane
# =====================================================================
ORIENTED_LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))


def _structure_constants():
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = (1, i)
        t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ORIENTED_LINES:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y] = (1, z)
            t[y][x] = (-1, z)
    for i in range(8):
        for j in range(8):
            check(t[i][j] is not None, "Fano table incomplete at (%d,%d)" % (i, j))
    return t


SC = _structure_constants()


def omul(x, y):
    out = [Fraction(0)] * 8
    for i in range(8):
        a = Fraction(x[i])
        if a:
            row = SC[i]
            for j in range(8):
                b = Fraction(y[j])
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out


def omul_cd(x, y):
    """Independent Cayley-Dickson doubling from the reals: (a,b)(c,d) = (ac - conj(d)b, da + b conj(c))."""
    x = [Fraction(v) for v in x]
    y = [Fraction(v) for v in y]
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]

    def cj(u):
        return [u[0]] + [-t for t in u[1:]]

    left = [p - q for p, q in zip(omul_cd(a, c), omul_cd(cj(d), b))]
    right = [p + q for p, q in zip(omul_cd(d, a), omul_cd(b, cj(c)))]
    return left + right


def oconj(x):
    return [Fraction(x[0])] + [-Fraction(t) for t in x[1:]]


def odot(x, y):
    return sum(Fraction(a) * Fraction(b) for a, b in zip(x, y))


def onorm(x):
    return odot(x, x)


def ounit(k):
    v = [Fraction(0)] * 8
    v[k] = Fraction(1)
    return v


def test_octonions():
    rng = random.Random(20261231)
    E = [ounit(i) for i in range(8)]
    # composition (polarised) identity on the basis: labeling-free validity proof of the table
    for a, b, c, d in product(range(8), repeat=4):
        lhs = odot(omul(E[a], E[b]), omul(E[c], E[d])) + odot(omul(E[a], E[d]), omul(E[c], E[b]))
        check(lhs == 2 * (1 if a == c else 0) * (1 if b == d else 0),
              "composition identity fails at %s" % ((a, b, c, d),))
    # Fano table == Cayley-Dickson doubling on all basis pairs
    for i in range(8):
        for j in range(8):
            check(omul(E[i], E[j]) == omul_cd(E[i], E[j]), "Fano != Cayley-Dickson at (%d,%d)" % (i, j))
    # norm multiplicativity, alternativity, flexibility, conjugation on random integer octonions
    for _ in range(300):
        x = [Fraction(rng.randint(-3, 3)) for _ in range(8)]
        y = [Fraction(rng.randint(-3, 3)) for _ in range(8)]
        z = [Fraction(rng.randint(-3, 3)) for _ in range(8)]
        check(onorm(omul(x, y)) == onorm(x) * onorm(y), "norm not multiplicative")
        check(omul(omul(x, x), y) == omul(x, omul(x, y)), "left alternative law fails")
        check(omul(x, omul(y, y)) == omul(omul(x, y), y), "right alternative law fails")
        check(omul(omul(x, y), x) == omul(x, omul(y, x)), "flexibility fails")
        check(oconj(omul(x, y)) == omul(oconj(y), oconj(x)), "conjugation not anti-automorphic")
    print("     octonions: composition identity on 4096 basis quadruples, Fano==CD on 64 pairs,")
    print("     norm multiplicativity + alternative + flexible + conj laws on 300 random triples")


# =====================================================================
# Exact linear algebra over Q
# =====================================================================
def echelon(rows):
    """Sparse row echelon form over Q: {pivot column: normalized row as dict}."""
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
                y = v.get(k, Fraction(0)) - c * x
                if y:
                    v[k] = y
                else:
                    v.pop(k, None)
    return piv


def rank(rows):
    return len(echelon(rows))


def nullspace(rows, n):
    """Basis of {x in Q^n : row.x = 0 for all rows} (reduced echelon route)."""
    m = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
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
        if r == len(m):
            break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        out.append(v)
    return out


def meet(U1, U2, n):
    """Basis of the intersection of two row spaces in Q^n (Zassenhaus)."""
    rows = [list(u) + list(u) for u in U1] + [list(w) + [Fraction(0)] * n for w in U2]
    piv = echelon(rows)
    return [[r.get(n + k, Fraction(0)) for k in range(n)] for j, r in piv.items() if j >= n]


def det_q(mat):
    """Determinant by exact Fraction Gaussian elimination with row pivoting."""
    m = [[Fraction(x) for x in row] for row in mat]
    n = len(m)
    det = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            det = -det
        piv = m[c][c]
        det *= piv
        for i in range(c + 1, n):
            f = Fraction(m[i][c], piv)
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return det


def det_bareiss(mat):
    """Determinant by fraction-free Bareiss elimination (independent operation order)."""
    m = [[Fraction(x) for x in row] for row in mat]
    n = len(m)
    if n == 1:
        return m[0][0]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if m[k][k] == 0:
            p = next((i for i in range(k + 1, n) if m[i][k]), None)
            if p is None:
                return Fraction(0)
            m[k], m[p] = m[p], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = Fraction(m[i][j] * m[k][k] - m[i][k] * m[k][j], prev)
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def inertia(mat):
    """Exact inertia (pos, neg, zero) of a symmetric rational matrix by congruent
    Gaussian elimination (LDL^T sign counting) with symmetric pivoting and the
    off-diagonal 2x2 pivot trick. ZERO floats."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            check(A[i][j] == A[j][i], "inertia: matrix not symmetric")
    pos = neg = zero = 0
    k = 0
    while k < n:
        p = next((i for i in range(k, n) if A[i][i] != 0), None)
        if p is None:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                zero += n - k
                break
            i, j = found
            for c in range(n):
                A[i][c] += A[j][c]
            for c in range(n):
                A[c][i] += A[c][j]
            p = i
        if p != k:
            A[k], A[p] = A[p], A[k]
            for r in range(n):
                A[r][k], A[r][p] = A[r][p], A[r][k]
        piv = A[k][k]
        check(piv != 0, "inertia: zero pivot after pivoting")
        if piv > 0:
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, n):
            f = Fraction(A[i][k], piv)
            if f:
                for c in range(n):
                    A[i][c] -= f * A[k][c]
                for c in range(n):
                    A[c][i] -= f * A[c][k]
        k += 1
    return (pos, neg, zero)


def ldlt_nopivot(mat):
    """Exact A = L D L^T for symmetric A with all leading pivots nonzero (fail-closed)."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        L[i][i] = Fraction(1)
    for k in range(n):
        piv = A[k][k]
        check(piv != 0, "ldlt_nopivot: zero leading pivot at %d" % k)
        D[k] = piv
        for i in range(k + 1, n):
            f = Fraction(A[i][k], piv)
            L[i][k] = f
            if f:
                for c in range(k, n):
                    A[i][c] -= f * A[k][c]
    return L, D


def leading_minors(mat):
    n = len(mat)
    return [det_q([row[:k] for row in mat[:k]]) for k in range(1, n + 1)]


def inertia_sylvester(mat):
    """Inertia from signs of leading principal minors (fail-closed on degenerate minors)."""
    ms = leading_minors(mat)
    check(all(m != 0 for m in ms), "sylvester: degenerate leading minor")
    seq = [Fraction(1)] + ms
    pos = sum(1 for a, b in zip(seq, seq[1:]) if a * b > 0)
    neg = sum(1 for a, b in zip(seq, seq[1:]) if a * b < 0)
    return (pos, neg, 0)


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def transpose(A):
    return [list(row) for row in zip(*A)]


def test_linalg():
    rng = random.Random(777)
    # known inertias, incl. cases exercising the off-diagonal pivot trick
    check(inertia([[1, 0, 0, 0], [0, -2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 0]]) == (2, 1, 1), "diag inertia")
    check(inertia([[2, 1], [1, 2]]) == (2, 0, 0), "pd 2x2 inertia")
    check(inertia([[0, 1], [1, 0]]) == (1, 1, 0), "indefinite 2x2 (off-diag pivot) inertia")
    check(inertia([[0, 0, 1], [0, 0, 0], [1, 0, 0]]) == (1, 1, 1), "3x3 off-diag pivot inertia")
    check(inertia([[0, 1, 1], [1, 0, 1], [1, 1, 0]]) == (1, 2, 0), "J-I 3x3 inertia")
    # det cross-check: Fraction elimination vs Bareiss
    for _ in range(60):
        n = rng.randint(1, 6)
        M = [[rng.randint(-4, 4) for _ in range(n)] for _ in range(n)]
        check(det_q(M) == det_bareiss(M), "det_q != det_bareiss on %s" % (M,))
    # inertia vs Sylvester on nondegenerate random symmetric matrices
    tried = 0
    while tried < 40:
        n = rng.randint(1, 6)
        M = [[rng.randint(-4, 4) for _ in range(n)] for _ in range(n)]
        M = [[M[i][j] + M[j][i] for j in range(n)] for i in range(n)]
        if any(m == 0 for m in leading_minors(M)):
            continue
        check(inertia(M) == inertia_sylvester(M), "inertia != sylvester on %s" % (M,))
        tried += 1
    # congruence invariance: inertia(P A P^T) == inertia(A) for unit-triangular P
    for _ in range(30):
        n = rng.randint(2, 6)
        A = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        A = [[A[i][j] + A[j][i] for j in range(n)] for i in range(n)]
        P = [[Fraction(1) if i == j else (Fraction(rng.randint(-3, 3)) if i > j else Fraction(0))
              for j in range(n)] for i in range(n)]
        B = matmul(matmul(P, A), transpose(P))
        check(inertia(B) == inertia(A), "congruence invariance fails")
    # LDL^T reconstruction on matrices with nonzero leading pivots + D sign count == inertia
    tried = 0
    while tried < 25:
        n = rng.randint(1, 5)
        M = [[rng.randint(-4, 4) for _ in range(n)] for _ in range(n)]
        M = [[M[i][j] + M[j][i] for j in range(n)] for i in range(n)]
        if any(m == 0 for m in leading_minors(M)):
            continue
        L, D = ldlt_nopivot(M)
        LD = [[L[i][k] * D[k] for k in range(n)] for i in range(n)]
        check(matmul(LD, transpose(L)) == [[Fraction(x) for x in row] for row in M], "LDL^T reconstruction fails")
        signs = (sum(1 for d in D if d > 0), sum(1 for d in D if d < 0), sum(1 for d in D if d == 0))
        check(signs == inertia(M), "D sign count != inertia")
        tried += 1
    # nullspace / meet dimension identities
    for _ in range(30):
        n = rng.randint(2, 7)
        rows = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(rng.randint(1, n))]
        ns = nullspace(rows, n)
        check(rank(rows) + len(ns) == n, "rank+nullity != n")
        for v in ns:
            check(all(sum(Fraction(r[i]) * v[i] for i in range(n)) == 0 for r in rows), "nullspace vector not in kernel")
        m = rng.randint(1, n)
        U1 = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(rng.randint(1, m))]
        U2 = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(rng.randint(1, m))]
        W = meet(U1, U2, n)
        check(rank(U1) + rank(U2) == rank(U1 + U2) + len(W), "Zassenhaus dimension formula fails")
        for v in W:
            check(rank(U1 + [v]) == rank(U1) and rank(U2 + [v]) == rank(U2), "meet vector not in both spaces")
    print("     linalg: det cross-check x60, inertia vs Sylvester x40, congruence invariance x30,")
    print("     LDL^T reconstruction x25, nullspace/meet dimension identities x30")


# =====================================================================
# J3(O): Hermitian 3x3 octonion matrices, flat 27-vector representation
# slots: x[0] at position (1,2), x[1] at (2,0), x[2] at (0,1); d[i] opposite x[i]
# =====================================================================
def mk(d, x0=None, x1=None, x2=None):
    z = [Fraction(0)] * 8
    out = [Fraction(v) for v in d]
    for x in (x0, x1, x2):
        out += [Fraction(v) for v in (x if x is not None else z)]
    check(len(out) == 27, "mk: bad length")
    return out


def slots(X):
    return X[0:3], [X[3:11], X[11:19], X[19:27]]


ONE = mk((1, 1, 1))


def basis(a=8):
    """Coordinate basis of J3 of the composition subalgebra of dimension a in {1,2,4,8}."""
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        v = [Fraction(0)] * 27
        v[i] = Fraction(1)
        out.append(v)
    return out


def add(X, Y):
    return [a + b for a, b in zip(X, Y)]


def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def scale(c, X):
    return [Fraction(c) * a for a in X]


def to_mat(X):
    """Hermitian 3x3 matrix of octonions (each entry an 8-vector)."""
    d, x = slots(X)
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        r = [Fraction(0)] * 8
        r[0] = d[i]
        M[i][i] = r
    M[1][2] = list(x[0])
    M[2][1] = oconj(x[0])
    M[2][0] = list(x[1])
    M[0][2] = oconj(x[1])
    M[0][1] = list(x[2])
    M[1][0] = oconj(x[2])
    return M


def from_mat(M):
    """Flat 27-vector from a Hermitian matrix; fail-closed on non-Hermitian input."""
    for i in range(3):
        check(all(v == 0 for v in M[i][i][1:]), "from_mat: diagonal entry not real")
    for i, j in ((0, 1), (0, 2), (1, 2)):
        check(M[j][i] == oconj(M[i][j]), "from_mat: not Hermitian at (%d,%d)" % (i, j))
    return mk([M[i][i][0] for i in range(3)], M[1][2], M[2][0], M[0][1])


def mmul(A, B):
    """3x3 matrix product over the octonions (order: A[i][k] * B[k][j])."""
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [Fraction(0)] * 8
            for k in range(3):
                p = omul(A[i][k], B[k][j])
                for t in range(8):
                    acc[t] += p[t]
            C[i][j] = acc
    return C


def jordan(X, Y):
    """X o Y = (XY + YX)/2 via FULL 3x3 octonion matrix multiplication (primary route)."""
    A, B = to_mat(X), to_mat(Y)
    P, Q = mmul(A, B), mmul(B, A)
    H = [[[(P[i][j][t] + Q[i][j][t]) * HALF for t in range(8)] for j in range(3)] for i in range(3)]
    return from_mat(H)


def jordan_comp(X, Y):
    """X o Y by the component formula (independent secondary route)."""
    d, x = slots(X)
    e, y = slots(Y)
    out = [Fraction(0)] * 27
    for i in range(3):
        out[i] = d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        u = oconj(omul(y[j], x[k]))
        v = oconj(omul(x[j], y[k]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = HALF * ((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t])
    return out


def tr(X):
    return X[0] + X[1] + X[2]


def T(X, Y):
    """Trace form tr(X o Y) via the matrix-route Jordan product (primary)."""
    return tr(jordan(X, Y))


def T_direct(X, Y):
    """Trace form by the direct bilinear formula (independent secondary route)."""
    return (sum(a * b for a, b in zip(X[0:3], Y[0:3]))
            + 2 * sum(a * b for a, b in zip(X[3:27], Y[3:27])))


def sharp(X):
    """Adjoint X# = X^2 - tr(X) X + S(X) E via matrix square (primary route)."""
    A = to_mat(X)
    X2 = from_mat(mmul(A, A))
    t = tr(X)
    S = (t * t - tr(X2)) * HALF
    return add(sub(X2, scale(t, X)), scale(S, ONE))


def sharp_comp(X):
    """Adjoint by the component formula (independent secondary route)."""
    d, x = slots(X)
    out = [Fraction(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return out


def norm(X):
    """Cubic norm N = det by the component formula (primary route)."""
    d, x = slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(x[i], x[i])
    n += 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n


def norm_via_adjoint(X):
    """Cubic norm via N = T(X#, X)/3 (independent secondary route)."""
    return Fraction(T(sharp(X), X), 3)


def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y# (the cup product H^2 x H^2 -> H^4)."""
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    """Symmetric trilinear form with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)


def U(X, Y):
    """Quadratic operator U_X Y = 2 X o (X o Y) - (X o X) o Y."""
    XY = jordan(X, Y)
    return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))


def lefschetz_inverse(E, Z):
    """Y with E x Y = Z (inverse Lefschetz at E): Y = T(Z,E) E /(2N(E)) - U_E Z / N(E)."""
    n = norm(E)
    check(n != 0, "lefschetz_inverse: E not invertible")
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))


def hodge_product(E, X, Y):
    """Product on H^2 from cup products + inverse Lefschetz of E alone (OPUS-70 Thm 1 shape)."""
    v = cup3(E, E, E)
    check(v != 0, "hodge_product: E not invertible")
    tx = Fraction(3 * cup3(E, E, X), v)
    ty = Fraction(3 * cup3(E, E, Y), v)
    star = lefschetz_inverse(E, cross(X, Y))
    c = Fraction(3 * cup3(E, X, Y), 2 * v)
    return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, E))


def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E."""
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v)
             for j in range(len(Xs))] for i in range(len(Xs))]


def rnd_dense(rng, h=2):
    return [Fraction(rng.randint(-h, h)) for _ in range(27)]


def rnd_sub(rng, a, h=2):
    """Random element of the J3 subalgebra over the a-dimensional composition subalgebra."""
    X = [Fraction(0)] * 27
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        X[i] = Fraction(rng.randint(-h, h))
    return X


def rnd_invertible(rng, h=1):
    while True:
        X = rnd_dense(rng, h)
        if norm(X) != 0:
            return X


def test_j3o():
    rng = random.Random(4242)
    S = [rnd_dense(rng, 2) for _ in range(8)]
    # two independent routes agree
    for X, Y in zip(S, S[1:]):
        check(jordan(X, Y) == jordan_comp(X, Y), "jordan matrix route != component route")
        check(sharp(X) == sharp_comp(X), "sharp matrix route != component route")
        check(T(X, Y) == T_direct(X, Y), "T via tr(jordan) != direct bilinear form")
        check(norm(X) == norm_via_adjoint(X), "norm component formula != T(X#,X)/3")
    # Jordan algebra axioms and cubic identities
    for X in S:
        N = norm(X)
        t = tr(X)
        X2 = jordan(X, X)
        S2 = Fraction(t * t - tr(X2), 2)
        check(jordan(X, ONE) == X, "ONE is not the identity")
        # Cayley-Hamilton: X^3 - t X^2 + S X - N E = 0 (Jordan powers)
        lhs = jordan(X, X2)
        rhs = add(sub(scale(t, X2), scale(S2, X)), scale(N, ONE))
        check(lhs == rhs, "Cayley-Hamilton fails")
        # adjoint identities
        check(jordan(X, sharp(X)) == scale(N, ONE), "X o X# = N E fails")
        check(sharp(sharp(X)) == scale(N, X), "X## = N X fails")
        check(T(sharp(X), X) == 3 * N, "T(X#,X) = 3N fails")
        check(norm(sharp(X)) == N * N, "N(X#) = N^2 fails")
        check(cup3(X, X, X) == 6 * N, "cup3(X,X,X) = 6N fails")
        check(tr(sharp(X)) == S2, "tr(X#) = S(X) fails")
    for X, Y in zip(S, S[1:]):
        check(jordan(X, Y) == jordan(Y, X), "Jordan product not commutative")
        # Jordan identity: (X o Y) o X^2 = X o (Y o X^2)
        X2 = jordan(X, X)
        check(jordan(jordan(X, Y), X2) == jordan(X, jordan(Y, X2)), "Jordan identity fails")
        # U-operator alternative formula: U_X Y = T(X,Y) X - X# x Y
        check(U(X, Y) == sub(scale(T(X, Y), X), cross(sharp(X), Y)), "U alternative formula fails")
    # fundamental identity U_{U_X Y} = U_X U_Y U_X
    for X, Y, Z in zip(S, S[1:], S[2:]):
        check(U(U(X, Y), Z) == U(X, U(Y, U(X, Z))), "fundamental identity fails")
    # exceptionality: the Jordan product is NOT associative on J3(O)
    witness = None
    for _ in range(200):
        X, Y, Z = rnd_dense(rng, 1), rnd_dense(rng, 1), rnd_dense(rng, 1)
        if jordan(jordan(X, Y), Z) != jordan(X, jordan(Y, Z)):
            witness = (X, Y, Z)
            break
    check(witness is not None, "no non-associativity witness found (J3(O) would be special!)")
    # inverse Lefschetz and the Thm-1 product at the unit and at a second polarisation
    B = basis()
    for _ in range(3):
        E = rnd_invertible(rng)
        for b in B[:9]:
            check(cross(E, lefschetz_inverse(E, b)) == b, "inverse Lefschetz fails at E")
    for X, Y in zip(S, S[1:]):
        check(hodge_product(ONE, X, Y) == jordan(X, Y), "Thm 1 product at ONE != Jordan product")
    P = rnd_invertible(rng)
    E = U(P, ONE)
    for X, Y in ((S[0], S[1]), (S[2], S[3])):
        check(hodge_product(E, U(P, X), U(P, Y)) == U(P, jordan(X, Y)), "Thm 1 transport by U_P fails")
    for b in B[:9]:
        check(cross(E, lefschetz_inverse(E, b)) == b, "inverse Lefschetz fails at second polarisation")
    print("     J3(O): dual-route cross-validation x8, Cayley-Hamilton + adjoint identities x8,")
    print("     Jordan identity, fundamental identity, exceptionality witness, inverse Lefschetz")
    print("     at ONE and at U(P,ONE), Thm-1 product = Jordan product + U_P transport")


# =====================================================================
# Glennie G8 / Q8 machinery, generic over any Jordan algebra
# =====================================================================
def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):
    """Glennie tensor G8 = H8(A,B,C) - H8(B,A,C) with
    H8(X,Y,Z) = {U_X U_Y Z, Z, X o Y} - U_X U_Y U_Z (X o Y),
    {P,Q,R} = 2((P o Q) o R + (R o Q) o P - (P o R) o Q)."""

    def triple(P, Q, R):
        a = mul(mul(P, Q), R)
        b = mul(mul(R, Q), P)
        c = mul(mul(P, R), Q)
        return gscale(2, gsub(gadd(a, b), c))

    def h8(X, Y, Z):
        XY = mul(X, Y)
        return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))

    return gsub(h8(A, B, C), h8(B, A, C))


def G8(A, B, C):
    return g8_generic(A, B, C, jordan, U, add, sub, scale)


def Q8(A, B, C):
    """Scalar Glennie invariant Q8 = T(G8(A,B,C), C)/3."""
    return Fraction(T(G8(A, B, C), C), 3)


def glennie_bound(E, A, B, C):
    """OPUS-69 Thm 4 shape: |G8|^2 <= det Gamma2 (det Gamma3)^2 / 2592."""
    return Fraction(det_q(hodge_gram(E, [A, B])) * det_q(hodge_gram(E, [A, B, C])) ** 2, 2592)


def test_glennie():
    rng = random.Random(13)
    # (1) free associative (word) algebra: G8 must vanish identically (the Glennie identity)
    def wmul(p, q):
        out = {}
        for u, a in p.items():
            for v, b in q.items():
                out[u + v] = out.get(u + v, Fraction(0)) + a * b
        return {w: c for w, c in out.items() if c}

    def wadd(p, q):
        out = dict(p)
        for w, c in q.items():
            out[w] = out.get(w, Fraction(0)) + c
        return {w: c for w, c in out.items() if c}

    def wsub(p, q):
        return wadd(p, {w: -c for w, c in q.items()})

    def wscale(c, p):
        return {w: Fraction(c) * x for w, x in p.items() if Fraction(c) * x}

    def wjordan(p, q):
        return wscale(HALF, wadd(wmul(p, q), wmul(q, p)))

    def wU(p, q):
        return wmul(wmul(p, q), p)

    x, y, z = {"x": Fraction(1)}, {"y": Fraction(1)}, {"z": Fraction(1)}
    G = g8_generic(x, y, z, wjordan, wU, wadd, wsub, wscale)
    check(G == {}, "free special algebra: G8 != 0 — Glennie identity fails for this H8 formula")
    # (2) special algebra of symmetric rational matrices: G8 == 0 on random triples
    def sm_mul(A, B):
        return matmul(A, B)

    def sm_jordan(A, B):
        P, Q = matmul(A, B), matmul(B, A)
        n = len(A)
        return [[(P[i][j] + Q[i][j]) * HALF for j in range(n)] for i in range(n)]

    def sm_U(A, B):
        return matmul(matmul(A, B), A)

    def sm_add(A, B):
        return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_sub(A, B):
        return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_scale(c, A):
        return [[Fraction(c) * a for a in row] for row in A]

    for _ in range(10):
        n = 3
        Ms = []
        for _ in range(3):
            M = [[Fraction(rng.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
            Ms.append([[M[i][j] + M[j][i] for j in range(n)] for i in range(n)])
        G = g8_generic(Ms[0], Ms[1], Ms[2], sm_jordan, sm_U, sm_add, sm_sub, sm_scale)
        check(all(v == 0 for row in G for v in row), "symmetric-matrix special algebra: G8 != 0")
    # (3) J3(H) (quaternionic subalgebra, basis(4)) is special: G8 == 0 on random triples
    for _ in range(10):
        A, B, C = rnd_sub(rng, 4, 1), rnd_sub(rng, 4, 1), rnd_sub(rng, 4, 1)
        check(G8(A, B, C) == [Fraction(0)] * 27, "J3(H) subalgebra: G8 != 0 (would be exceptional!)")
    # (4) J3(O) is exceptional: G8 != 0 on some dense triple
    found = False
    for _ in range(50):
        A, B, C = rnd_dense(rng, 1), rnd_dense(rng, 1), rnd_dense(rng, 1)
        if any(G8(A, B, C)):
            found = True
            break
    check(found, "G8 identically zero on J3(O) — would contradict exceptionality")
    # (5) OPUS-69 Thm 4 bound on dense triples at the unit polarisation
    tested = 0
    for _ in range(40):
        A, B, C = rnd_dense(rng, 1), rnd_dense(rng, 1), rnd_dense(rng, 1)
        G = G8(A, B, C)
        nG = T(G, G)
        bnd = glennie_bound(ONE, A, B, C)
        if nG == 0 or bnd <= 0:
            continue
        check(nG <= bnd, "Glennie bound violated: |G8|^2=%s > bound=%s" % (nG, bnd))
        tested += 1
    check(tested >= 5, "too few nonzero-bound draws to test the Glennie bound")
    print("     Glennie: G8==0 in free associative ring (identity), on symmetric matrices x10,")
    print("     on J3(H) x10; G8!=0 on J3(O); OPUS-69 bound |G8|^2 <= detG2 detG3^2/2592 on %d draws" % tested)


# =====================================================================
# Strike #3 from scratch: inverse-Lefschetz vs Q8^2 (OPUS-70 math0#523 claim)
# =====================================================================
def test_strike3():
    e = ounit
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    V = [ONE, A, B, C]
    V2 = [ONE, A2, B2, C]
    names = ["ONE", "A", "B", "C"]
    names2 = ["ONE", "A2", "B2", "C"]
    # (a) the 20 intersection numbers cup3(V[i],V[j],V[k]) agree
    trips = list(combinations_with_replacement(range(4), 3))
    check(len(trips) == 20, "expected 20 triples")
    bad = [(i, j, k) for i, j, k in trips
           if cup3(V[i], V[j], V[k]) != cup3(V2[i], V2[j], V2[k])]
    check(not bad, "strike3: intersection numbers differ at %s" % (bad,))
    # (b) Q8 and |G8|^2 for both triples
    G1, G2 = G8(A, B, C), G8(A2, B2, C)
    q1, q2 = Q8(A, B, C), Q8(A2, B2, C)
    n1, n2 = T(G1, G1), T(G2, G2)
    # (c) pairwise Jordan products within the 4-dim spans (the inverse-Lefschetz
    #     product table at E=ONE, since hodge_product(ONE,.,.) = jordan(.,.) )
    pair_diffs = []
    for i in range(4):
        for j in range(i, 4):
            p1 = jordan(V[i], V[j])
            p2 = jordan(V2[i], V2[j])
            h1 = hodge_product(ONE, V[i], V[j])
            h2 = hodge_product(ONE, V2[i], V2[j])
            check(h1 == p1 and h2 == p2, "Thm 1 product at ONE != Jordan product on strike pair")
            if p1 != p2:
                pair_diffs.append((names[i], names[j]))
    # (d) the OPUS-69 bound at the unit: equality case for the exceptional triple
    b1 = glennie_bound(ONE, A, B, C)
    b2 = glennie_bound(ONE, A2, B2, C)
    # report
    print("     STRIKE-3 RECOMPUTATION (from scratch, dual-route-validated primitives):")
    print("       20 intersection numbers agree: %s" % (not bad))
    print("       exceptional triple (A,B,C):   Q8 = %s, |G8|^2 = T(G8,G8) = %s, bound = %s" % (q1, n1, b1))
    print("       special triple   (A2,B2,C):   Q8 = %s, |G8|^2 = T(G8,G8) = %s, bound = %s" % (q2, n2, b2))
    print("       pairwise Jordan products within span{ONE,.,.,C} that DIFFER: %s" % (pair_diffs or "none"))
    return {"q1": q1, "q2": q2, "n1": n1, "n2": n2, "b1": b1, "b2": b2,
            "pair_diffs": pair_diffs, "same20": not bad}


# =====================================================================
# Strike #3 depth analysis: at what product-depth do the two triples'
# inverse-Lefschetz number families first diverge? (decides lead's B5)
# =====================================================================
def strike3_pair():
    e = ounit
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    return [ONE, A, B, C], [ONE, A2, B2, C]


def eval_word(w, V):
    if w[0] == "g":
        return V[w[1]]
    return jordan(eval_word(w[1], V), eval_word(w[2], V))


def word_depth(w):
    if w[0] == "g":
        return 0
    return 1 + max(word_depth(w[1]), word_depth(w[2]))


def words_up_to_depth(D):
    """All commutative Jordan words over 4 generators with depth <= D (dedup by frozenset structure)."""
    gens = [("g", i) for i in range(4)]
    levels = {0: gens}
    seen = set(gens)
    for d in range(1, D + 1):
        cur = []
        for d1 in range(0, d):
            d2 = d - 1 - d1
            if d2 < d1:
                continue
            for w1 in levels.get(d1, []):
                for w2 in levels.get(d2, []):
                    if d1 == d2 and w2 < w1:
                        continue
                    w = ("j", w1, w2)
                    key = repr(w)
                    if key not in seen:
                        seen.add(key)
                        cur.append(w)
        levels[d] = cur
    return [w for d in range(D + 1) for w in levels[d]]


def test_strike3_depth():
    V, V2 = strike3_pair()
    # do depth-1 products stay inside the 4-dim span?
    outside = [(i, j) for i in range(4) for j in range(i, 4)
               if rank(V + [jordan(V[i], V[j])]) > 4]
    print("     depth-1 products leaving span{V}: %d of 10 %s" % (len(outside), outside))
    # number families per word: T(W, V[k]) and cup3(W, V[k], V[l]); compare same word across triples
    for D in (1, 2, 3):
        ws = [w for w in words_up_to_depth(D) if word_depth(w) == D]
        diffs = []
        for w in ws:
            W1, W2 = eval_word(w, V), eval_word(w, V2)
            for k in range(4):
                if T(W1, V[k]) != T(W2, V2[k]):
                    diffs.append(("T", w, k, T(W1, V[k]), T(W2, V2[k])))
                for l in range(k, 4):
                    if cup3(W1, V[k], V[l]) != cup3(W2, V2[k], V2[l]):
                        diffs.append(("cup3", w, (k, l), cup3(W1, V[k], V[l]), cup3(W2, V2[k], V2[l])))
        print("     depth %d: %d words, %d divergent numbers%s" % (
            D, len(ws), len(diffs), ("; first: %s" % (diffs[0],)) if diffs else ""))
        if diffs:
            return D, diffs[0]
    return None, None


# =====================================================================
def main():
    results = {}
    failures = []
    for name, fn in (("octonions", test_octonions), ("linalg", test_linalg),
                     ("j3o", test_j3o), ("glennie", test_glennie)):
        try:
            fn()
            print("ok   " + name)
        except ValueError as err:
            failures.append((name, str(err)))
            print("FAIL " + name + ": " + str(err))
    try:
        results = test_strike3()
        print("ok   strike3")
    except ValueError as err:
        failures.append(("strike3", str(err)))
        print("FAIL strike3: " + str(err))
    try:
        test_strike3_depth()
        print("ok   strike3_depth")
    except ValueError as err:
        failures.append(("strike3_depth", str(err)))
        print("FAIL strike3_depth: " + str(err))
    if failures:
        raise ValueError("DEV HARNESS: %d group(s) failed: %s" % (len(failures), [f[0] for f in failures]))
    print("DEV HARNESS PASS: all primitive self-tests green; strike-3 recomputed from scratch.")


if __name__ == "__main__":
    main()
