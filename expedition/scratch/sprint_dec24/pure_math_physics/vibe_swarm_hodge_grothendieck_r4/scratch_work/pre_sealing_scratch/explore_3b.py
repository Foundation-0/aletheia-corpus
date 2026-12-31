#!/usr/bin/env python3
"""Target 3B exploration: G2 3-form phi vs sign-blindness pairs on J_3(O).

J_3(O) element X = (d0,d1,d2, x0(8), x1(8), x2(8)) (27 coords).
N(X) = d0d1d2 - sum d_i |x_i|^2 + 2 Re((x0 x1) x2).
T(X,Y) = trace form; sharp = adjoint; cross(X,Y) = (X+Y)# - X# - Y#;
cup3(X,Y,Z) = T(cross(X,Y), Z) (symmetric trilinear, cup3(X,X,X) = 6 N(X)).
84-entry dataset on chart V = (ONE, A, B, C, star(A,B), star(B,C), star(C,A)).
phi(u,v,w) = <u, v w> on Im(O) = Q^7.
"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

LINES = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def unit_product(i, j):
    if not i or not j:
        return i + j, 1
    if i == j:
        return 0, -1
    for t in LINES:
        if i in t and j in t:
            return sum(t) - i - j, 1 if (t.index(i) + 1) % 3 == t.index(j) else -1
    raise ValueError("line")


MULT = {}
for i in range(8):
    for j in range(8):
        k, s = unit_product(i, j)
        MULT[(i, j)] = (s, k)


def omul(x, y):
    out = [F(0)] * 8
    for i in range(8):
        xi = x[i]
        if not xi:
            continue
        for j in range(8):
            yj = y[j]
            if yj:
                s, k = MULT[(i, j)]
                out[k] += s * xi * yj
    return tuple(out)


def oconj(x):
    return (x[0],) + tuple(-t for t in x[1:])


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def ounit(k):
    v = [F(0)] * 8
    v[k] = F(1)
    return tuple(v)


Z8 = tuple([F(0)] * 8)


def mk(d, x0=None, x1=None, x2=None):
    out = [F(v) for v in d]
    for x in (x0, x1, x2):
        out += [F(v) for v in (x if x is not None else Z8)]
    assert len(out) == 27
    return tuple(out)


ONE = mk((1, 1, 1))


def slots(X):
    return X[0:3], (X[3:11], X[11:19], X[19:27])


def add(X, Y):
    return tuple(a + b for a, b in zip(X, Y))


def sub(X, Y):
    return tuple(a - b for a, b in zip(X, Y))


def scale(c, X):
    return tuple(F(c) * a for a in X)


def tr(X):
    return X[0] + X[1] + X[2]


def jordan(X, Y):
    """X o Y = (XY + YX)/2 via 3x3 Hermitian octonion matrices."""
    dX, xX = slots(X)
    dY, xY = slots(Y)

    def scal(s):
        return (F(s),) + (F(0),) * 7

    def mat(d, x):
        return [[scal(d[0]), x[2], x[1]],
                [oconj(x[2]), scal(d[1]), x[0]],
                [oconj(x[1]), oconj(x[0]), scal(d[2])]]
    MX = mat(dX, xX)
    MY = mat(dY, xY)
    P = [[F(0)] * 3 for _ in range(3)]
    Q = [[F(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = Z8
            t = Z8
            for k in range(3):
                s = tuple(a + b for a, b in zip(s, omul(MX[i][k], MY[k][j])))
                t = tuple(a + b for a, b in zip(t, omul(MY[i][k], MX[k][j])))
            P[i][j] = s
            Q[i][j] = t
    # jordan product matrix = (P + Q)/2, must be Hermitian; extract coords
    out = [F(0)] * 27
    for i in range(3):
        out[i] = (P[i][i][0] + Q[i][i][0]) / 2
    # off-diagonal: M[0][1] = x2-slot, M[0][2] = x1-slot, M[1][2] = x0-slot
    out[3 + 0 * 8: 3 + 1 * 8] = [ (P[1][2][t] + Q[1][2][t]) / 2 for t in range(8) ]
    out[3 + 1 * 8: 3 + 2 * 8] = [ (P[0][2][t] + Q[0][2][t]) / 2 for t in range(8) ]
    out[3 + 2 * 8: 3 + 3 * 8] = [ (P[0][1][t] + Q[0][1][t]) / 2 for t in range(8) ]
    return tuple(out)


def T(X, Y):
    return tr(jordan(X, Y))


def T_direct(X, Y):
    return (sum(a * b for a, b in zip(X[0:3], Y[0:3]))
            + 2 * sum(a * b for a, b in zip(X[3:27], Y[3:27])))


def norm(X):
    d, x = slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(x[i], x[i])
    n += 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n


def sharp(X):
    """Adjoint via component formula (frontier sharp_comp)."""
    d, x = slots(X)
    out = [F(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return tuple(out)


def cross(X, Y):
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    return T(cross(X, Y), Z)


def star(X, Y):
    Z = cross(X, Y)
    return sub(scale(F(1, 2) * tr(Z), ONE), Z)


def dataset84(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    return tuple(cup3(V[i], V[j], V[k]) for i, j, k in trips)


# ---------------- G2 3-form ----------------

def im(x):
    """Imaginary part of octonion x as 7-vector."""
    return tuple(x[1:])


def phi(u, v, w):
    """phi(u,v,w) = <u, v w> for imaginary octonions u,v,w (7-vectors)."""
    U = (F(0),) + tuple(u)
    V = (F(0),) + tuple(v)
    W = (F(0),) + tuple(w)
    return odot(U, omul(V, W))


def cross7(u, v):
    """Octonion cross product on Im(O): Im(u v) for imaginary u,v."""
    U = (F(0),) + tuple(u)
    V = (F(0),) + tuple(v)
    return omul(U, V)[1:]


def main():
    # --- validate J3(O) implementation ---
    import random
    rng = random.Random(7)
    bad = 0
    for _ in range(50):
        X = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        Y = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        Z = tuple(F(rng.randint(-3, 3)) for _ in range(27))
        if cup3(X, X, X) != 6 * norm(X):
            bad += 1
        if T(X, Y) != T_direct(X, Y):
            bad += 1
        # cup3 symmetric?
        if cup3(X, Y, Z) != cup3(Y, X, Z) or cup3(X, Y, Z) != cup3(X, Z, Y):
            bad += 1
        # N via adjoint: N = T(X#, X)/3
        if T(sharp(X), X) != 3 * norm(X):
            bad += 1
    print("J3(O) validation failures: %d (of 50 random triples x 4 checks)" % bad)

    # --- validate phi ---
    bad = 0
    E = [ounit(i)[1:] for i in range(1, 8)]  # imaginary basis e1..e7 as 7-vectors
    for i in range(7):
        for j in range(7):
            for k in range(7):
                a = phi(E[i], E[j], E[k])
                b = phi(E[j], E[i], E[k])
                if a != -b:
                    bad += 1
                # phi(u,v,w) = <u, v x w>
                if phi(E[i], E[j], E[k]) != odot(E[i], cross7(E[j], E[k])):
                    bad += 1
    print("phi alternativity/cross-product failures: %d (of 343)" % bad)
    # G2 invariance spot check: automorphism = conjugation by unit octonions?
    # (inner automorphisms are trivial in octonions; use known G2 element:
    #  the map generated by reflections in hyperplanes perpendicular to roots)
    # Simple exact check: phi is invariant under the automorphism group;
    # test with the automorphism induced by permuting via a unit loop element
    # is NOT an automorphism in general, so instead test SO(7) behavior:
    # reflection P_m (flip coordinate m) is NOT an automorphism; report exact
    # transformation of phi under it on a sample.
    u = (F(1), F(2), F(0), F(-1), F(0), F(0), F(3))
    v = (F(0), F(1), F(1), F(0), F(-2), F(0), F(0))
    w = (F(2), F(0), F(-1), F(0), F(0), F(1), F(0))
    p0 = phi(u, v, w)
    # reflection flipping coordinate 0 (e1 axis) in Im(O):
    def refl(m, x):
        y = list(x)
        y[m] = -y[m]
        return tuple(y)
    p1 = phi(refl(0, u), refl(0, v), refl(0, w))
    print("phi(u,v,w) = %s ; under reflection of coord 0: %s (det -1 map)" % (p0, p1))
    # conjugation on Im(O) = -Id (det -1):
    p2 = phi(tuple(-t for t in u), tuple(-t for t in v), tuple(-t for t in w))
    print("under -Id on Im(O) (conjugation, det -1): %s (expect -phi = %s)" % (p2, -p0))

    # --- sign-blindness pair from the swarm frontier probe ---
    e = ounit
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))
    d0 = dataset84(A0, B0, C0)
    print("\nfrontier p0: dataset84 computed (%d entries)" % len(d0))
    for j in (6, 16, 26):
        ds = {}
        for t in (1, 2, 3):
            for s in (1, -1):
                Cn = list(C0)
                Cn[j] = Cn[j] + F(s * t)
                ds[(s, t)] = dataset84(A0, B0, tuple(Cn))
        even = all(ds[(1, t)] == ds[(-1, t)] for t in (1, 2, 3))
        ndiff = sum(1 for i in range(84) if ds[(1, 1)][i] != d0[i])
        print("dir coord %d: dataset even in t (t=1,2,3 => polynomial proof): %s ; entries differing at t=1: %d"
              % (j, even, ndiff))
        # phi on the slots of C(t)
        def slots_of(Ct):
            d, x = slots(Ct)
            return x
        ph = {}
        for t in (1, 2, 3):
            for s in (1, -1):
                Cn = list(C0)
                Cn[j] = Cn[j] + F(s * t)
                x = slots_of(tuple(Cn))
                ph[(s, t)] = phi(im(x[0]), im(x[1]), im(x[2]))
        x0s = slots(C0)[1]
        phi0 = phi(im(x0s[0]), im(x0s[1]), im(x0s[2]))
        lin = all(ph[(1, t)] + ph[(-1, t)] == 2 * phi0 for t in (1, 2, 3))
        sep = all(ph[(1, t)] != ph[(-1, t)] for t in (1, 2, 3))
        print("   phi(slots of C(+-t)): +1=%s -1=%s +2=%s -2=%s ; linear-in-t: %s ; separates: %s"
              % (ph[(1, 1)], ph[(-1, 1)], ph[(1, 2)], ph[(-1, 2)], lin, sep))


if __name__ == "__main__":
    main()
