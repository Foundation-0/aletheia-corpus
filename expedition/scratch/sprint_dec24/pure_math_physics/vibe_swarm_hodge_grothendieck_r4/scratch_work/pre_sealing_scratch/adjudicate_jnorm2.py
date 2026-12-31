#!/usr/bin/env python3
"""Stage 2 adjudication of the seq-87 jnorm finding.

1. Subalgebra structure of span{1,e1,e2,e3} in the module table.
2. Sanity: charpoly and jnorm on diagonal points.
3. Full Cayley-Hamilton identity R(N) = X^3 - tr(X)X^2 + S(X)X - N*I = 0
   (Jordan powers, matrix route) for candidate norms.
4. Conj-fix candidate: diag + 2Re((x0*conj(x1))*x2) vs charpoly.
5. Cyclic-mapping test: brief formula true under cyclic labeling.
6. Naive row-det well-definedness on Hermitian points of the subalgebra.
"""
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vector3_coxeter_g2 as V


def oadd(x, y):
    return tuple(a + b for a, b in zip(x, y))


def osub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def oscale(c, x):
    return tuple(c * a for a in x)


def mat_of(X):
    d, x = V.slots(X)
    return V.jmat(d, x)


def x_of_mat(M):
    d = tuple(M[i][i][0] for i in range(3))
    return V.mk(d, M[1][2], M[0][2], M[0][1])


def permute_mat(M, pi):
    return [[M[pi[i]][pi[j]] for j in range(3)] for i in range(3)]


def det_via_charpoly(X):
    J2 = V.jordan(X, X)
    J3 = V.jordan(X, J2)
    t1 = V.jtr(X)
    t2 = V.jtr(J2)
    t3 = V.jtr(J3)
    S = (t1 * t1 - t2) * F(1, 2)
    return (t3 - t1 * t2 + S * t1) * F(1, 3)


def ch_residual(X, N):
    """R = X^3 - tr(X) X^2 + S(X) X - N*I via module jordan, matrix route."""
    J2 = V.jordan(X, X)
    J3 = V.jordan(X, J2)
    t1 = V.jtr(X)
    t2 = V.jtr(J2)
    S = (t1 * t1 - t2) * F(1, 2)
    R = V.jsub(J3, V.jscale(t1, J2))
    R = V.jadd(R, V.jscale(S, X))
    I = V.mk((F(1), F(1), F(1)))
    R = V.jsub(R, V.jscale(N, I))
    return R


def diag_part(X):
    d, x = V.slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * V.odot(x[i], x[i])
    return n


def norm_conjfix(X):
    d, x = V.slots(X)
    return diag_part(X) + 2 * V.omul(V.omul(x[0], V.oconj(x[1])), x[2])[0]


def norm_adv(X):
    d, x = V.slots(X)
    return diag_part(X) + 2 * V.omul(V.omul(x[2], x[0]), V.oconj(x[1]))[0]


def brief_formula(d, y1, y2, y3):
    n = d[0] * d[1] * d[2]
    for i, y in enumerate((y1, y2, y3)):
        n -= d[i] * V.odot(y, y)
    n += 2 * V.omul(V.omul(y1, y2), y3)[0]
    return n


def det_row(M, row):
    """Cofactor expansion along given row (associative entries only)."""
    cols = [c for c in range(3) if c != row]
    total = (F(0),) * 8
    for j in range(3):
        minor_rows = [r for r in range(3) if r != row]
        minor_cols = [c for c in range(3) if c != j]
        a = M[minor_rows[0]][minor_cols[0]]
        b = M[minor_rows[0]][minor_cols[1]]
        c = M[minor_rows[1]][minor_cols[0]]
        d = M[minor_rows[1]][minor_cols[1]]
        m = osub(V.omul(a, d), V.omul(b, c))
        term = V.omul(M[row][j], m)
        if (row + j) % 2 == 1:
            term = oscale(F(-1), term)
        total = oadd(total, term)
    return total


def main():
    e = V.ounit
    print("== 1. subalgebra span{1,e1,e2,e3} ==")
    for (i, j) in ((1, 2), (2, 1), (2, 3), (3, 2), (3, 1), (1, 3), (1, 1)):
        p = V.omul(e(i), e(j))
        nz = [(k, p[k]) for k in range(8) if p[k] != 0]
        print("  e%d*e%d = %s" % (i, j, nz))
    assoc_bad = 0
    units = [e(1), e(2), e(3)]
    for a in units:
        for b in units:
            for c in units:
                if V.omul(V.omul(a, b), c) != V.omul(a, V.omul(b, c)):
                    assoc_bad += 1
    print("  associativity failures on {e1,e2,e3} triples: %d/27" % assoc_bad)

    print("== 2. diagonal sanity ==")
    for d in ((F(1), F(2), F(3)), (F(2), F(-1), F(5))):
        X = V.mk(d)
        print("  d=%s jnorm=%s charpoly=%s (expect %s)" % (
            d, V.jnorm(X), det_via_charpoly(X), d[0] * d[1] * d[2]))

    print("== 3. full Cayley-Hamilton residual ==")
    rng = random.Random(777)
    cands = {
        "jnorm": V.jnorm,
        "charpoly": det_via_charpoly,
        "adv": norm_adv,
        "conjfix": norm_conjfix,
    }
    bad = {k: 0 for k in cands}
    n_pts = 20
    for _ in range(n_pts):
        X = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        for k, f in cands.items():
            R = ch_residual(X, f(X))
            if any(c != 0 for c in R):
                bad[k] += 1
    for k in cands:
        print("  CH residual nonzero for %s: %d/%d" % (k, bad[k], n_pts))

    print("== 4. conjfix vs charpoly ==")
    bad_cf = 0
    bad_ad = 0
    for _ in range(40):
        X = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        if norm_conjfix(X) != det_via_charpoly(X):
            bad_cf += 1
        if norm_adv(X) != det_via_charpoly(X):
            bad_ad += 1
    print("  conjfix mismatches: %d/40, adv mismatches: %d/40" % (bad_cf, bad_ad))

    print("== 5. cyclic-mapping test (brief formula under cyclic labeling) ==")
    bad_cyc = 0
    for _ in range(40):
        d = tuple(F(rng.randint(-2, 2)) for _ in range(3))
        ys = [tuple(F(rng.randint(-2, 2)) for _ in range(8)) for _ in range(3)]
        # cyclic labeling 0-based: M[0][1]=y3, M[1][2]=y1, M[2][0]=y2
        # module slots: slot0 at M[1][2]=y1, slot1 at M[0][2]=conj(y2), slot2 at M[0][1]=y3
        P = V.mk(d, ys[0], V.oconj(ys[1]), ys[2])
        if det_via_charpoly(P) != brief_formula(d, ys[0], ys[1], ys[2]):
            bad_cyc += 1
    print("  charpoly(cyclic-mapped) vs brief formula mismatches: %d/40" % bad_cyc)

    print("== 6. naive row-det well-definedness on subalgebra points ==")
    rng2 = random.Random(999)
    disagree = 0
    vs_char = 0
    n_sub = 20
    for _ in range(n_sub):
        d = tuple(F(rng2.randint(-2, 2)) for _ in range(3))
        xs = []
        for _s in range(3):
            v = [F(0)] * 8
            for k in range(4):
                v[k] = F(rng2.randint(-2, 2))
            xs.append(tuple(v))
        X = V.mk(d, xs[0], xs[1], xs[2])
        M = mat_of(X)
        r0 = det_row(M, 0)[0]
        r1 = det_row(M, 1)[0]
        r2 = det_row(M, 2)[0]
        if not (r0 == r1 == r2):
            disagree += 1
        if r0 != det_via_charpoly(X):
            vs_char += 1
    print("  row-expansion disagreements: %d/%d" % (disagree, n_sub))
    print("  row0-det vs charpoly mismatches: %d/%d" % (vs_char, n_sub))


if __name__ == "__main__":
    main()
