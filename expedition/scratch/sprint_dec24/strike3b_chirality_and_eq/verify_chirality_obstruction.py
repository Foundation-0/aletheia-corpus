"""Exact finite audit. The only general representation theorems used are
complete reducibility over C and character orthogonality/completeness.
Matrices act on columns. B has columns e_i-e_5, G=B^T B=I+J.
"""

import itertools as it
import json
from fractions import Fraction as Q


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def mat(n, m, f):
    return tuple(tuple(f(i, j) for j in range(m)) for i in range(n))


def T(a):
    return tuple(zip(*a))


def mul(a, b):
    bt = T(b)
    return tuple(tuple(sum(x * y for x, y in zip(r, c)) for c in bt) for r in a)


def eye(n):
    return mat(n, n, lambda i, j: int(i == j))


def parity(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum(
        (-1) ** j * x * det(tuple(r[:j] + r[j + 1 :] for r in a[1:])) for j, x in enumerate(a[0]) if x
    )


def table(perms):
    index = {g: i for i, g in enumerate(perms)}
    tab = tuple(tuple(index[tuple(g[x] for x in h)] for h in perms) for g in perms)
    require(all(sorted(r) == list(range(len(perms))) for r in tab + T(tab)), "Latin square")
    return tab


P = tuple(it.permutations(range(5)))
sgn = tuple(map(parity, P))
even = tuple(i for i, s in enumerate(sgn) if s == 1)
S = table(P)
A = table(tuple(P[i] for i in even))
require(len(S) == 120 and len(A) == 60, "orders")
require(
    all(even[A[i][j]] == S[g][h] for i, g in enumerate(even) for j, h in enumerate(even)), "subgroup table"
)
B = mat(5, 4, lambda i, j: int(i == j) - int(i == 4))
G = mul(T(B), B)
I = eye(5)


def perm(p):
    return mat(5, 5, lambda i, j: int(p[j] == i))


def standard(p):
    return mat(4, 4, lambda i, j: int(p[j] == i) - int(p[4] == i))


std = tuple(map(standard, P))
# Q(sqrt(5)) basis U=(U0+sqrt(5) U1)/20. Top block I-(5+sqrt(5))J/20.
# These are the first four columns of a Householder reflection.
U0 = mat(5, 4, lambda i, j: 20 * int(i == j) - 5 * int(i < 4))
U1 = mat(5, 4, lambda i, j: -1 if i < 4 else 4)


def quadratic_product(a, b):
    a0, a1 = a
    b0, b1 = b
    u, v, w, z = mul(a0, b0), mul(a1, b1), mul(a0, b1), mul(a1, b0)
    return (
        mat(len(u), len(u[0]), lambda i, j: u[i][j] + 5 * v[i][j]),
        mat(len(u), len(u[0]), lambda i, j: w[i][j] + z[i][j]),
    )


def scaled(a, k):
    return tuple(tuple(k * x for x in row) for row in a)


def ortho(a, g):
    require(mul(T(a), mul(g, a)) == g, "metric")


def orientation(a, s):
    require(det(a) == s, "orientation")


def faithful(seq, n):
    require(len(set(seq)) == n, "injectivity")


def degrees_ok(d):
    require(sum(x * x for x in d) == 120, "sum of squares")


def audit_embeddings():
    direct, signed, orth = [], [], []
    require(all(sum(c) == 0 for c in T(U0) + T(U1)), "complement")
    for p, s, r in zip(P, sgn, std):
        M = perm(p)
        require(mul(M, B) == mul(B, r), "intertwining")
        ortho(r, G)
        orientation(r, s)
        orientation(scaled(r, s), s)
        # U^T M U as two integer matrices divided by 400. Same restriction
        # as r in an orthonormal basis, hence same determinant.
        u = quadratic_product((T(U0), T(U1)), (mul(M, U0), mul(M, U1)))
        require(
            quadratic_product(tuple(map(T, u)), u) == (scaled(eye(4), 400**2), scaled(eye(4), 0)),
            "quadratic orthogonality",
        )
        orth.append(u)
        # J/5 is projection onto the trivial summand.
        direct.append(mat(5, 5, lambda i, j: M[i][j] + Q(s - 1, 5)))
        signed.append(scaled(M, s))
        for a in (direct[-1], signed[-1]):
            ortho(a, I)
            orientation(a, 1)
    require(orth[0] == (scaled(eye(4), 400), scaled(eye(4), 0)), "orthonormal basis")
    for seq in (std, orth, direct, signed):
        faithful(seq, 120)
    faithful([orth[i] for i in even], 60)
    for i, j in it.product(range(120), repeat=2):
        k = S[i][j]
        require(sgn[k] == sgn[i] * sgn[j], "sign law")
        require(mul(std[i], std[j]) == std[k], "standard law")
        require(mul(signed[i], signed[j]) == signed[k], "signed law")
        # Scale direct by 5, so every product check uses integers.
    D = [tuple(tuple(int(5 * x) for x in r) for r in a) for a in direct]
    D5 = [scaled(a, 5) for a in D]
    require(all(mul(D[i], D[j]) == D5[S[i][j]] for i, j in it.product(range(120), repeat=2)), "direct law")
    return dict(
        std_distinct=len(set(std)),
        orthogonal_Qsqrt5=len(set(orth)),
        even_plus=60,
        odd_minus=60,
        direct_SO5=len(set(direct)),
        signed_SO5=len(set(signed)),
        pairs=120**2,
        A5_pairs=len(even) ** 2,
        gram=G,
    )


def classify():
    inv = [r.index(0) for r in S]
    classes = sorted({tuple(sorted({S[S[h][g]][inv[h]] for h in range(120)})) for g in range(120)})
    normals = []
    for mask in range(1 << (len(classes) - 1)):
        N = {0}
        for i, C in enumerate(classes[1:]):
            if mask >> i & 1:
                N.update(C)
        if all(S[g][h] in N for g in N for h in N):
            normals.append(N)
    require(normals == [{0}, set(even), set(range(120))], "normal subgroups")
    # std character = fixed points - 1. Sym^2(std) - 1 - std is a
    # virtual character. Norm 1 and positive degree certify irreducibility.
    chi = [sum(i == x for i, x in enumerate(p)) - 1 for p in P]
    values = []
    for i, (s, c) in enumerate(zip(sgn, chi)):
        sq = chi[S[i][i]]
        f = (c * c + sq) // 2 - 1 - c
        values.append((1, s, c, s * c, f, s * f, (c * c - sq) // 2))
    degrees = values[0]
    degrees_ok(degrees)
    require(mul(T(values), values) == scaled(eye(len(classes)), 120), "orthogonality")
    require(all(len({values[i] for i in C}) == 1 for C in classes), "class functions")
    # Complexification preserves dimension and determinant. A transposition
    # has eigenvalues +/-1. Its determinant tests the entire sign character.
    tau = P.index((1, 0, 2, 3, 4))
    cases = []
    for m in it.product(*(range(1 + 4 // d) for d in degrees)):
        if sum(x * d for x, d in zip(m, degrees)) != 4:
            continue
        trace = [sum(x * y for x, y in zip(m, row)) for row in values]
        sign = (-1) ** ((4 - trace[tau]) // 2)
        # Trace 4 implies identity for a finite-order matrix in dimension 4.
        ker = {i for i, c in enumerate(trace) if c == 4}
        require(ker in normals, "kernel normal")
        require(sign < 0 or set(even) <= ker, "SO4 obstruction")
        cases.append(dict(multiplicity=m, det_tau=sign, kernel=len(ker)))
    require(len(cases) == 7 and sum(a["det_tau"] == 1 for a in cases) == 3, "decomposition count")
    return dict(
        class_sizes=list(map(len, classes)),
        characters=[values[C[0]] for C in classes],
        degrees=degrees,
        normal_orders=list(map(len, normals)),
        dimension_four=cases,
        SO4_image_bound=2,
        product_reason="Each kernel contains A5, hence so does their intersection.",
    )


def faults():
    caught = []
    for why, func, args in [
        ("orientation", orientation, (std[1], 1)),
        ("metric", ortho, (std[1], eye(4))),
        ("injectivity", faithful, (std[:-1] + std[:1], 120)),
        ("sum of squares", degrees_ok, ((1, 1, 4, 4, 5, 5, 5),)),
        ("orientation", orientation, (perm(P[1]), 1)),
    ]:
        try:
            func(*args)
        except ValueError as e:
            require(str(e) == why, "wrong fault")
            caught.append(why)
        else:
            raise RuntimeError("missed " + why)
    return caught


if __name__ == "__main__":
    print(
        json.dumps(dict(embeddings=audit_embeddings(), proof=classify(), faults=faults()), sort_keys=True)
    )
