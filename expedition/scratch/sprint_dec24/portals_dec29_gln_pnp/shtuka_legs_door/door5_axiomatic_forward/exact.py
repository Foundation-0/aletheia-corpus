"""Small rational matrix kernel. Rows are tuples. No numerical dependencies."""
from fractions import Fraction as Q


def check(ok, why):
    if not ok:
        raise ValueError(why)


def rat(x):
    check(type(x) in (int, Q), "expected rational")
    return Q(x)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def tr(a):
    return tuple(zip(*a, strict=True))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(a, b):
    bt = tr(b)
    return tuple(tuple(dot(row, col) for col in bt) for row in a)


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def scale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def sub(a, b):
    return tuple(tuple(x-y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def kron(a, b):
    return tuple(tuple(x*y for x in r for y in s) for r in a for s in b)


def rref(rows, n):
    """Reduce using first n columns only, allowing an augmented RHS."""
    a = [list(map(rat, r)) for r in rows]
    check(all(len(r) >= n and len(r) == len(a[0]) for r in a), "ragged rows")
    piv = []
    for j in range(n):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        p = a[i][j]
        a[i] = [x/p for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                c = row[j]
                a[k] = [x-c*y for x, y in zip(row, a[i], strict=True)]
        piv.append(j)
    return tuple(map(tuple, a)), tuple(piv)


def nullspace(rows, n):
    a, p = rref(rows, n)
    out = []
    for j in range(n):
        if j not in p:
            v = [0]*n
            v[j] = 1
            for k, i in enumerate(p):
                v[i] = -a[k][j]
            out.append(tuple(v))
    return tuple(out)


def inv(a):
    n = len(a)
    b, p = rref([row+u for row, u in zip(a, eye(n), strict=True)], n)
    check(len(p) == n and all(len(row) == 2*n for row in b), "singular or nonsquare")
    return tuple(row[n:] for row in b)


def det(a):
    b = [list(map(rat, row)) for row in a]
    d = Q(1)
    for i in range(len(b)):
        k = next((j for j in range(i, len(b)) if b[j][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            b[i], b[k] = b[k], b[i]
            d = -d
        d *= b[i][i]
        for j in range(i+1, len(b)):
            c = b[j][i]/b[i][i]
            b[j] = [x-c*y for x, y in zip(b[j], b[i], strict=True)]
    return d


def ldl(h):
    """H = U^t diag(d) U; every pivot must be strictly positive."""
    check(tr(h) == h, "not symmetric")
    a = [list(map(rat, row)) for row in h]
    u, d = [], []
    for i in range(len(a)):
        p = a[i][i]
        check(p > 0, "not positive definite")
        d.append(p)
        u.append(tuple([0]*i + [x/p for x in a[i][i:]]))
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k] -= p*u[i][j]*u[i][k]
    return tuple(d), tuple(u)


def congr(h, g):
    return mul(tr(g), mul(h, g))


def maxabs(a):
    return max(abs(x) for row in a for x in row)


def condition(h):
    def infinity_norm(a):
        return max(sum(map(abs, row)) for row in a)
    return infinity_norm(h)*infinity_norm(inv(h))
