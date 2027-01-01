#!/usr/bin/env python3
"""Exact probes for Sangaku bare operators past the curvature-only Descartes check.

Bend-vectors use coordinates (b, bx, by, bbar) with
    <v,w> = b*bbar' + bbar*b' - 2*(bx*bx' + by*by')
so <v,v> = -2 and mutual tangency reads <v,w> = +2.
"""

from __future__ import annotations

import math
from fractions import Fraction

import sympy as sp

# ---------------------------------------------------------------------------
# Linear algebra over exact rationals
# ---------------------------------------------------------------------------

def dot4(v, w):
    b, bx, by, bb = v
    c, cx, cy, cb = w
    return b * cb + bb * c - 2 * (bx * cx + by * cy)


def add(v, w):
    return tuple(a + b for a, b in zip(v, w))


def smul(s, v):
    return tuple(s * a for a in v)


def reflect_bend(v, triple):
    """Other Soddy solution tangent to the three circles in `triple`."""
    s = (0, 0, 0, 0)
    for w in triple:
        s = add(s, w)
    return add(smul(-1, v), smul(2, s))


ETA = (
    (0, 0, 0, 1),
    (0, -2, 0, 0),
    (0, 0, -2, 0),
    (1, 0, 0, 0),
)


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))


def mat_mul(A, B):
    n = len(A)
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n))
        for i in range(n)
    )


def Q_desc(k):
    return sum(k) ** 2 - 2 * sum(x * x for x in k)


def reflect_curv(k, i):
    kn = list(k)
    kn[i] = 2 * (sum(k) - k[i]) - k[i]
    return tuple(kn)


def main():
    print("=" * 78)
    print("A. BEND-LATTICE, NOT THE CURVATURE CONE")
    print("=" * 78)
    # Classical root: outer curvature -1 at origin, two curvature-2 circles, one curvature-3.
    v_out = (-1, 0, 0, 1)             # center (0,0), r=1, signed curvature -1
    v_r = (2, 1, 0, 0)                 # center (1/2,0), r=1/2
    v_l = (2, -1, 0, 0)                # center (-1/2,0), r=1/2
    v_u = (3, 0, 2, 1)                 # center (0,2/3), r=1/3
    v_in = reflect_bend(v_out, (v_r, v_l, v_u))
    print("inner Soddy bend-vector", v_in)
    for name, v in [("out", v_out), ("R", v_r), ("L", v_l), ("U", v_u), ("in", v_in)]:
        assert dot4(v, v) == -2, (name, dot4(v, v))
        assert all(isinstance(x, int) for x in v)
    tangent_pairs = [
        (v_out, v_r), (v_out, v_l), (v_out, v_u),
        (v_r, v_l), (v_r, v_u), (v_l, v_u),
        (v_in, v_r), (v_in, v_l), (v_in, v_u),
    ]
    prods = [dot4(a, b) for a, b in tangent_pairs]
    print("self-norms all -2; tangency products", set(prods))
    assert set(prods) == {2}

    # Signature of eta
    eta = sp.Matrix(ETA)
    print("eigenvalues of eta (value: multiplicity)", eta.eigenvals())

    # One more integer step: replace v_r using the other three of the root quadruple.
    v6 = reflect_bend(v_r, (v_out, v_l, v_u))
    print("reflection of right circle", v6, "norm", dot4(v6, v6), "tangencies",
          [dot4(v6, w) for w in (v_out, v_l, v_u)])
    assert dot4(v6, v6) == -2
    assert all(dot4(v6, w) == 2 for w in (v_out, v_l, v_u))

    print()
    print("=" * 78)
    print("B. MOD-4 WALL: APOLLONIAN GROUP IS A PROPER SUBGROUP OF O(eta;Z)")
    print("=" * 78)
    root = (-1, 2, 2, 3)
    assert Q_desc(root) == 0
    orbit = {root}
    frontier = [root]
    bad_mod4 = []
    for depth in range(6):
        nxt = []
        for k in frontier:
            for i in range(4):
                kn = reflect_curv(k, i)
                assert Q_desc(kn) == 0
                for x in kn:
                    if x % 4 not in (2, 3) and x % 4 != -1:  # -1 % 4 == 3 in Python
                        # Python: -1 % 4 == 3, 2 % 4 == 2, 3 % 4 == 3, 6 % 4 == 2
                        pass
                    if x % 4 not in (2, 3):
                        bad_mod4.append((depth, kn, x))
                if kn not in orbit and max(abs(x) for x in kn) <= 5000:
                    orbit.add(kn)
                    nxt.append(kn)
        frontier = nxt
    print(f"orbit size depth<=6 (cap 5000): {len(orbit)}; mod-4 violators: {len(bad_mod4)}")
    assert bad_mod4 == []
    strip = (0, 0, 1, 1)
    print("strip quadruple Q", Q_desc(strip), "residues", [x % 4 for x in strip])
    assert Q_desc(strip) == 0
    assert any(x % 4 not in (2, 3) for x in strip)

    # Swap b <-> bbar is an integral Lorentz transformation (inversion in the unit circle).
    def swap_bb(v):
        b, bx, by, bb = v
        return (bb, bx, by, b)

    swapped = swap_bb(v_r)
    print("unit-circle inversion of right circle", swapped, "norm", dot4(swapped, swapped))
    assert dot4(swapped, swapped) == -2
    assert swapped[0] % 4 == 0  # curvature 0, outside the wall

    # Curvature-space generators and a hyperbolic even word.
    S = []
    for i in range(4):
        M = [[1 if r == c else 0 for c in range(4)] for r in range(4)]
        for j in range(4):
            M[i][j] = -1 if j == i else 2
        S.append(tuple(tuple(row) for row in M))
    Aform = tuple(tuple((1 if i != j else -1) for j in range(4)) for i in range(4))
    # Q = k^T (J - 2I) k, and J-2I has 1 off-diagonal and -1 on diagonal. Yes Aform.

    def cong(S_i):
        # S^T A S
        ST = tuple(tuple(S_i[r][c] for r in range(4)) for c in range(4))
        return mat_mul(ST, mat_mul(Aform, S_i))

    assert cong(S[0]) == Aform
    def spectral_radius(M):
        ev = sp.Matrix(M).eigenvals()
        rho = max(abs(complex(sp.N(e, 25))) for e in ev)
        return rho, ev

    best = (1.0, "id")
    # Pair products are the tangency case (parabolic). Longer words supply the boost.
    gens = S
    words = [("S0 S1", mat_mul(S[0], S[1]))]
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            words.append((f"S{i}S{j}", mat_mul(S[i], S[j])))
    # Powers of a tangent pair stay parabolic. Hyperbolic words braid three indices.
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            for k in range(4):
                if k == i or k == j:
                    continue
                W = mat_mul(mat_mul(mat_mul(S[i], S[j]), S[i]), S[k])
                words.append((f"S{i}S{j}S{i}S{k}", W))
    seen = set()
    for name, W in words:
        key = tuple(tuple(row) for row in W)
        if key in seen:
            continue
        seen.add(key)
        rho, ev = spectral_radius(W)
        flag = "HYPERBOLIC" if rho > 1 + 1e-8 else "parabolic/elliptic"
        print(f"  {name:12s} rho={rho:.8f} {flag} eigs={ev}")
        if rho > best[0]:
            best = (rho, name, W)
    print(f"largest short-word rho={best[0]:.8f} at {best[1]}")
    if len(best) < 3:
        raise RuntimeError("no hyperbolic word found")
    H = sp.Matrix(best[2])
    print("hyperbolic charpoly", sp.factor(H.charpoly().as_expr()))
    vec = sp.Matrix([-1, 2, 2, 3])
    grown = vec
    bits = []
    for n in range(1, 7):
        grown = H * grown
        bits.append(max(abs(int(x)).bit_length() for x in grown))
    print("bit-length under the hyperbolic word", bits)

    print()
    print("=" * 78)
    print("C. SPIN COVER: GAUSSIAN SL(2,Z[i]), NOT HURWITZ, NOT FULL Cl(1,3)")
    print("=" * 78)
    I = sp.I
    herm = {
        "out": sp.Matrix([[-1, 0], [0, 1]]),
        "R": sp.Matrix([[2, 1], [1, 0]]),
        "L": sp.Matrix([[2, -1], [-1, 0]]),
        "U": sp.Matrix([[3, -2 * I], [2 * I, 1]]),
        "in": sp.Matrix([[15, -4 * I], [4 * I, 1]]),
    }
    def is_gauss(z):
        re, im = sp.simplify(z).as_real_imag()
        return re.is_integer and im.is_integer

    for name, M in herm.items():
        assert sp.simplify(M.det()) == -1, (name, M.det())
        assert all(is_gauss(a) for a in M), name
    print("all five Hermitian bend matrices lie in M_2(Z[i]), det = -1")

    # Parabolic Gaussian element, in the bend-lattice, exits the mod-4 wall.
    g = sp.Matrix([[1, 1], [0, 1]])
    assert g.det() == 1
    MR = herm["R"]
    MRp = sp.simplify(g * MR * g.H)
    print("g M_R g^* =", MRp, "det", MRp.det())
    assert MRp == sp.Matrix([[4, 1], [1, 0]])
    assert MRp[0, 0] % 4 == 0

    # Hurwitz units: real parts in {0, ±1/2, ±1} only. No 60-degree rotation.
    units = []
    for s in (1, -1):
        units.append((s, 0, 0, 0))
        units.append((0, s, 0, 0))
        units.append((0, 0, s, 0))
        units.append((0, 0, 0, s))
    for a in (1, -1):
        for b in (1, -1):
            for c in (1, -1):
                for d in (1, -1):
                    units.append((Fraction(a, 2), Fraction(b, 2), Fraction(c, 2), Fraction(d, 2)))
    assert len(units) == 24
    real_parts = sorted({u[0] for u in units})
    print("Hurwitz unit real parts", real_parts, "count", len(units))
    # quaternion order: u^12 = 1 for the binary tetrahedral group? check via pairs
    # Represent product and power on tuples.

    def qmul(p, q):
        a, b, c, d = p
        e, f, g, h = q
        return (
            a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e,
        )

    one = (1, 0, 0, 0)
    max_order = 1
    for u in units:
        p = u
        order = 1
        while p != one:
            p = qmul(p, u)
            order += 1
            if order > 24:
                raise RuntimeError("Hurwitz unit order exploded", u)
        max_order = max(max_order, order)
    print("max Hurwitz unit order", max_order)
    # 60-degree spatial rotation would be conjugation by cos(30)+sin(30)*axis = sqrt(3)/2 + (1/2)*axis
    # real part sqrt(3)/2 is not in the Hurwitz coordinate set.
    assert sp.sqrt(3) / 2 not in [sp.Integer(0), sp.Integer(1), sp.Integer(-1), sp.Rational(1, 2), sp.Rational(-1, 2)]
    x = sp.symbols("x")
    zeta12 = sp.exp(sp.I * sp.pi / 6)
    mp12 = sp.minpoly(zeta12, x)
    print("hexlet step spinor zeta_12 =", sp.simplify(zeta12), "minpoly", mp12, "degree", sp.degree(mp12))
    omega = sp.exp(2 * sp.pi * sp.I / 3)
    mp_i = sp.minpoly(sp.I, x)
    mp_w = sp.minpoly(omega, x)
    print("minpoly i", mp_i, "minpoly omega", mp_w)
    # zeta_12 is degree 4, so it lies in neither Q(i) nor Q(omega).
    assert sp.degree(mp12) == 4
    assert sp.degree(mp_i) == 2 and sp.degree(mp_w) == 2

    print()
    print("=" * 78)
    print("D. TWO-CORE NECKLACE VS THREE-CORE HEXLET")
    print("=" * 78)
    R, rho = sp.symbols("R rho", positive=True)
    # d_axis = rho / sin(pi/n); for a candidate n the quadratic coeff is 1/sin^2 - 1
    # Equations after placing core radii 1 and R, externally tangent:
    # h^2 + d^2 = (1+rho)^2, (h-(1+R))^2 + d^2 = (R+rho)^2, d = rho / sin(pi/n)
    def hexlet_poly(n):
        s = sp.sin(sp.pi / n)
        d2 = (rho / s) ** 2
        # subtract the two expanded equations to eliminate h^2, then substitute h from the linear relation
        # From expansion (see notes): quadratic terms cancel iff d^2 - rho^2 coefficient matches, i.e. iff
        # the rho^2 coefficient in h^2 = (1+rho)^2 - d^2 is the same as in the other sphere.
        # Direct solve:
        h = sp.symbols("h")
        e1 = h ** 2 + d2 - (1 + rho) ** 2
        e2 = (h - (1 + R)) ** 2 + d2 - (R + rho) ** 2
        # resultant in h
        res = sp.resultant(sp.expand(e1), sp.expand(e2), h)
        return sp.factor(res)

    for n in (3, 4, 5, 6, 7, 8):
        res = hexlet_poly(n)
        # For generic R, does a positive rho identity hold? Inspect if (some factor) is independent of a condition on R.
        print(f"n={n} resultant in (R,rho):", res)

    # Closed form for n=6: rho = R(R+1)/(R^2+R+1), and it satisfies both equations.
    h, rho, R = sp.symbols("h rho R", positive=True)
    rho6 = R * (R + 1) / (R ** 2 + R + 1)
    d2 = (2 * rho6) ** 2
    h2 = (1 + rho6) ** 2 - d2
    e2 = sp.simplify(sp.expand((sp.sqrt(h2) - (1 + R)) ** 2 + d2 - (R + rho6) ** 2))
    # sqrt(h2) may be the negative branch; test the algebraic identity without sqrt by using h = 1 - rho*(R-1)/(R+1)
    h6 = sp.simplify(1 - rho6 * (R - 1) / (R + 1))
    e1s = sp.simplify(sp.together(h6 ** 2 + (2 * rho6) ** 2 - (1 + rho6) ** 2))
    e2s = sp.simplify(sp.together((h6 - 1 - R) ** 2 + (2 * rho6) ** 2 - (R + rho6) ** 2))
    print("n=6 identity e1", e1s, "e2", e2s)
    assert e1s == 0 and e2s == 0

    # Rational rho(R) for every R>0 exactly when the resultant is linear over Q(R).
    # Niven: sin(pi/n) is rational only for n in {1,2,6} among positive integers,
    # and sin^2(pi/n) in Q for n in {1,2,3,4,6}. Those are the rational necklaces.
    def necklace_ok(rho_of_R, n):
        rr = sp.simplify(rho_of_R)
        s = sp.sin(sp.pi / n)
        # h from the equal-core-tangent linear relation is not needed: substitute the
        # two sphere equations using h^2 = (1+rho)^2 - (rho/sin)^2 and the partner.
        d2 = (rr / s) ** 2
        h2 = sp.simplify((1 + rr) ** 2 - d2)
        # eliminate h^2 between the spheres; the difference must vanish identically
        # (h - (1+R))^2 + d2 - (R+rho)^2 = h^2 - 2 h (1+R) + (1+R)^2 + d2 - (R+rho)^2
        # Use the closed h we already trust only for n=6. Here solve h^2=h2 and require
        # that some choice of sign fits the second equation identically.
        target = sp.simplify((R + rr) ** 2 - d2)
        # (h - (1+R))^2 = h^2 - 2(1+R)h + (1+R)^2 equals target - (1+R)^2 + something wait.
        # Second equation: (h -(1+R))^2 = (R+rho)^2 - d2 = target - wait target I defined as (R+rho)^2 - d2.
        # So (h -(1+R))^2 = target.
        # And h^2 = h2. Expand (h -(1+R))^2 - target = h2 - 2(1+R)h + (1+R)^2 - target.
        # This still contains h. Square to clear the sign:
        # 2(1+R)h = h2 + (1+R)^2 - target, so the identity is that the RHS squared equals 4(1+R)^2 h2.
        rhs = sp.simplify(h2 + (1 + R) ** 2 - target)
        gap = sp.simplify(sp.together(rhs ** 2 - 4 * (1 + R) ** 2 * h2))
        return rr, gap

    for n, expr in (
        (3, 3 * R * (R + 1) / (R ** 2 - R + 1)),
        (4, 2 * R * (R + 1) / (R ** 2 + 1)),
        (6, R * (R + 1) / (R ** 2 + R + 1)),
    ):
        rr, gap = necklace_ok(expr, n)
        print(f"n={n} rho={rr} identity gap={gap}")
        assert gap == 0

    # n=5 keeps sqrt(5): at R=2 the positive root is irrational of degree 2.
    rho5 = sp.simplify((5 - sp.sqrt(5)) * 2 * 3 / (2 * 4 + (sp.sqrt(5) - 1) * 2 + 2))
    print("n=5 rho(R=2)", rho5, "minpoly", sp.minpoly(rho5, x))
    assert sp.degree(sp.minpoly(rho5, x)) == 2

    # Symmetric Soddy/Kanagawa hexlet: bends (-1, 2, 2) force six spheres of bend 3.
    # Centers lie on the circle of radius 2/3 in the plane x=0, chord of 60 deg equals 2/3 = 2*(1/3).
    r_hex = Fraction(1, 3)
    rad_c = Fraction(2, 3)
    chord = 2 * rad_c * sp.sin(sp.pi / 6)
    print("symmetric hexlet chord", chord, "vs diameter", 2 * r_hex)
    assert chord == 2 * r_hex

    print()
    print("Steiner / cyclotomic degree of cos(2*pi/n) = field of a closing n-chain:")
    for n in range(3, 13):
        c = sp.cos(2 * sp.pi / n)
        mp = sp.minpoly(c, x)
        print(f"  n={n:2d}  deg Q(cos 2pi/n)={sp.degree(mp)}  minpoly={mp}")

    print()
    print("=" * 78)
    print("E. LIE QUADRIC (signature (3,2)): TANGENCY IS NULL SEPARATION, ORIENTED")
    print("=" * 78)

    def lie(center, radius):
        x, y = center
        r = radius
        Y0 = (1 + x * x + y * y - r * r) / 2
        Y1 = (1 - (x * x + y * y) + r * r) / 2
        return (Y0, Y1, x, y, r)

    def lie_dot(Y, Z):
        # -Y0 Z0 + Y1 Z1 + Y2 Z2 + Y3 Z3 - Y4 Z4
        return -Y[0] * Z[0] + Y[1] * Z[1] + Y[2] * Z[2] + Y[3] * Z[3] - Y[4] * Z[4]

    # external tangency of the two curvature-2 circles: opposite orientation signs
    L_r = lie((Fraction(1, 2), 0), Fraction(1, 2))
    L_l = lie((Fraction(-1, 2), 0), Fraction(-1, 2))  # opposite orientation
    L_l_same = lie((Fraction(-1, 2), 0), Fraction(1, 2))
    # internal tangency outer (positive radius, same orientation as inner positive)
    L_out = lie((0, 0), 1)
    L_r_pos = L_r
    print("self", lie_dot(L_r, L_r), lie_dot(L_out, L_out))
    print("external opposite-orientation", lie_dot(L_r, L_l), "same-orientation", lie_dot(L_r, L_l_same))
    print("internal same-orientation", lie_dot(L_out, L_r_pos))
    assert lie_dot(L_r, L_r) == 0
    assert lie_dot(L_r, L_l) == 0
    assert lie_dot(L_out, L_r_pos) == 0
    assert lie_dot(L_r, L_l_same) != 0

    # Poincaré geodesic = Lie-orthogonal to the absolute.
    # Unit circle as absolute, radius +1. A circle orthogonal to it has Lie product? 
    # Bend-vector test already: <v, v_U> = 0.
    v_abs = (1, 0, 0, -1)  # b=+1, center 0, bbar=-1
    assert dot4(v_abs, v_abs) == -2
    # line through origin: b=0, direction (1,0), offset 0
    v_line = (0, 1, 0, 0)
    assert dot4(v_line, v_line) == -2
    assert dot4(v_line, v_abs) == 0
    # circular geodesic center 2, r=sqrt(3), b=1/sqrt(3)
    sqrt3 = sp.sqrt(3)
    b = 1 / sqrt3
    v_geo = (b, 2 * b, 0, b)  # bbar = b*4 - sqrt3 = (4-3)/sqrt3 = 1/sqrt3 = b
    assert sp.simplify(dot4(v_geo, v_geo)) == -2
    assert sp.simplify(dot4(v_geo, v_abs)) == 0
    print("Poincare line and circular geodesic are the linear slice <v, v_abs> = 0")

    print()
    print("=" * 78)
    print("F. JAPANESE THEOREM: CARNOT COBOUNDARY, AND WHERE THE SUM DIES")
    print("=" * 78)
    # Exact Carnot on the 3-4-5 right triangle.
    # vertices (0,0),(3,0),(0,4), O=(3/2,2), R=5/2, r=1
    # distances: to x-axis = 2, to y-axis = 3/2, to hypotenuse 4x+3y-12=0 is 0
    dsum = Fraction(2) + Fraction(3, 2) + 0
    print("3-4-5 Carnot d_a+d_b+d_c", dsum, "R+r", Fraction(5, 2) + 1)
    assert dsum == Fraction(5, 2) + 1

    def tri_inradius(pts):
        (x1, y1), (x2, y2), (x3, y3) = pts
        a = math.hypot(x2 - x3, y2 - y3)
        b = math.hypot(x1 - x3, y1 - y3)
        c = math.hypot(x1 - x2, y1 - y2)
        s = 0.5 * (a + b + c)
        area = 0.5 * abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
        return area / s

    # cyclic quadrilateral: square, two triangulations
    sq = [(1.0, 1.0), (1.0, -1.0), (-1.0, -1.0), (-1.0, 1.0)]
    sum1 = tri_inradius([sq[0], sq[1], sq[2]]) + tri_inradius([sq[0], sq[2], sq[3]])
    sum2 = tri_inradius([sq[0], sq[1], sq[3]]) + tri_inradius([sq[1], sq[2], sq[3]])
    print(f"Euclidean cyclic square spreads {abs(sum1-sum2):.3e} sums {sum1:.12f} {sum2:.12f}")

    # explicit coboundary on the square: diagonal signed distances cancel
    # circumcenter 0, R=sqrt(2)
    # diagonal from (1,1) to (-1,-1) is the line x-y=0? (1,1),(-1,-1) is the line y=x.
    # Distance from 0 to y=x is 0, so this diagonal is a diameter and contributes 0.
    # Use a non-diameter cyclic quad instead.
    # Points on the unit circle: angles with rational coordinates via Pythagorean.
    cyc = [
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-5, 13), Fraction(12, 13)),
        (Fraction(-8, 17), Fraction(-15, 17)),
    ]
    # Check concyclic: all on unit circle.
    for p in cyc:
        assert p[0] ** 2 + p[1] ** 2 == 1

    def area_r(pts):
        (x1, y1), (x2, y2), (x3, y3) = pts
        a = sp.sqrt((x2 - x3) ** 2 + (y2 - y3) ** 2)
        b = sp.sqrt((x1 - x3) ** 2 + (y1 - y3) ** 2)
        c = sp.sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2)
        s = (a + b + c) / 2
        # Heron can be messy; use shoelace / semiperimeter
        area = sp.Abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) / 2
        return sp.simplify(area / s)

    sA = sp.simplify(area_r([cyc[0], cyc[1], cyc[2]]) + area_r([cyc[0], cyc[2], cyc[3]]))
    sB = sp.simplify(area_r([cyc[0], cyc[1], cyc[3]]) + area_r([cyc[1], cyc[2], cyc[3]]))
    print("exact cyclic quad inradius sums equal?", sp.simplify(sA - sB) == 0, "value", sA)

    # non-cyclic quad
    nc = [(0.0, 0.0), (3.0, 0.0), (2.2, 1.5), (0.4, 2.0)]

    def ptol_gap(p):
        # Ptolemy defect |ac+bd-ef| for quad 0123 with diagonals 02, 13? order around boundary 0,1,2,3
        def d(i, j):
            return math.hypot(p[i][0] - p[j][0], p[i][1] - p[j][1])
        return abs(d(0, 1) * d(2, 3) + d(0, 3) * d(1, 2) - d(0, 2) * d(1, 3))

    nc1 = tri_inradius([nc[0], nc[1], nc[2]]) + tri_inradius([nc[0], nc[2], nc[3]])
    nc2 = tri_inradius([nc[0], nc[1], nc[3]]) + tri_inradius([nc[1], nc[2], nc[3]])
    print(f"non-cyclic Ptolemy defect {ptol_gap(nc):.6f} inradius sums {nc1:.8f} vs {nc2:.8f} delta {abs(nc1-nc2):.8f}")

    # Signed-distance coboundary on this cyclic quad, common circumcenter 0, R=1.
    # For each triangle, sum of signed distances from 0 to the three sidelines, minus (number)*R, equals sum of inradii.
    def signed_dist(p, q):
        # line through p,q; sign positive if origin is to the left of directed edge p->q? 
        # standard: (q-p) cross origin-relative. Distance = (px*qy - py*qx) / |q-p| with sign of cross of (q-p) with (O-p) wait.
        # Line ax+by+c=0. Use formula: signed dist of origin to line through p,q is
        # cross(p, q) / |q-p|, which is positive if the origin is to the left of directed segment p->q.
        cross = p[0] * q[1] - p[1] * q[0]
        length = math.hypot(q[0] - p[0], q[1] - p[1])
        return cross / length

    def triangle_dsum(tri):
        a, b, c = tri
        # orient triangle counterclockwise so interior is to the left
        area2 = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        if area2 < 0:
            b, c = c, b
        return signed_dist(b, c) + signed_dist(c, a) + signed_dist(a, b)  # opposite the usual vertex order: sides

    # For a triangle inscribed in the unit circle with circumcenter 0, Carnot says sum of signed
    # distances from O to the sides equals R+r = 1+r, with the sign convention "positive when O
    # is inside". Check on an acute triangle of the quad.
    tri0 = [tuple(map(float, cyc[0])), tuple(map(float, cyc[1])), tuple(map(float, cyc[2]))]
    r0 = tri_inradius(tri0)
    # recompute signed distances with inward normal (towards O if acute)
    def inward_dists(tri):
        out = []
        O = (0.0, 0.0)
        for i in range(3):
            p = tri[i]
            q = tri[(i + 1) % 3]
            # unit normal of line, pick the one pointing towards the third vertex
            third = tri[(i + 2) % 3]
            dx, dy = q[0] - p[0], q[1] - p[1]
            length = math.hypot(dx, dy)
            nx, ny = -dy / length, dx / length
            # signed dist of origin
            # line: (X-p)·n 
            # evaluate sign so that third vertex is positive
            if (third[0] - p[0]) * nx + (third[1] - p[1]) * ny < 0:
                nx, ny = -nx, -ny
            dist_O = (O[0] - p[0]) * nx + (O[1] - p[1]) * ny
            out.append(dist_O)
        return out

    ds = inward_dists(tri0)
    print(f"unit-circle triangle Carnot: sum d={sum(ds):.12f} R+r={1+r0:.12f} delta={abs(sum(ds)-(1+r0)):.3e}")

    # Internal diagonal cancellation across the two triangulations is the coboundary:
    # collect signed inward distances of every edge in triangulation A and show internal diagonal sums to 0.
    def edge_key(p, q):
        return tuple(sorted((tuple(p), tuple(q))))

    def coboundary_report(pts, tris):
        acc = {}
        for tri in tris:
            # inward distances keyed by unordered edge, with sign relative to a global line orientation
            O = (0.0, 0.0)
            for i in range(3):
                p = tri[i]
                q = tri[(i + 1) % 3]
                third = tri[(i + 2) % 3]
                dx, dy = q[0] - p[0], q[1] - p[1]
                length = math.hypot(dx, dy)
                nx, ny = -dy / length, dx / length
                if (third[0] - p[0]) * nx + (third[1] - p[1]) * ny < 0:
                    nx, ny = -nx, -ny
                dist = (O[0] - p[0]) * nx + (O[1] - p[1]) * ny
                acc[edge_key(p, q)] = acc.get(edge_key(p, q), 0.0) + dist
        internal = {e: v for e, v in acc.items() if abs(v) < 1e-9 or True}
        return acc

    ptsf = [tuple(map(float, p)) for p in cyc]
    trisA = [(ptsf[0], ptsf[1], ptsf[2]), (ptsf[0], ptsf[2], ptsf[3])]
    acc = coboundary_report(ptsf, trisA)
    # diagonal is edge 0-2
    diag = edge_key(ptsf[0], ptsf[2])
    boundary_sum = sum(v for e, v in acc.items() if e != diag)
    print(f"internal diagonal signed-distance sum {acc[diag]:.3e}; boundary sum {boundary_sum:.12f}")
    assert abs(acc[diag]) < 1e-9

    # Hyperbolic and spherical
    def hyp_dist(u, v):
        # Poincaré disk
        nu = u[0] ** 2 + u[1] ** 2
        nv = v[0] ** 2 + v[1] ** 2
        dx = u[0] - v[0]
        dy = u[1] - v[1]
        arg = 1 + 2 * (dx * dx + dy * dy) / ((1 - nu) * (1 - nv))
        return math.acosh(arg)

    def hyp_inradius(tri):
        a = hyp_dist(tri[1], tri[2])
        b = hyp_dist(tri[0], tri[2])
        c = hyp_dist(tri[0], tri[1])
        s = 0.5 * (a + b + c)
        val = (math.sinh(s - a) * math.sinh(s - b) * math.sinh(s - c) / math.sinh(s))
        val = max(val, 0.0)
        return math.atanh(math.sqrt(val))

    def on_circle(center, radius, ang):
        return (center[0] + radius * math.cos(ang), center[1] + radius * math.sin(ang))

    center = (0.15, 0.05)
    rad = 0.35
    angs = [0.2, 1.3, 2.7, 5.2]
    hpts = [on_circle(center, rad, a) for a in angs]
    # confirm inside disk and Euclidean-cyclic by construction
    assert all(p[0] ** 2 + p[1] ** 2 < 1 for p in hpts)
    he1 = tri_inradius([hpts[0], hpts[1], hpts[2]]) + tri_inradius([hpts[0], hpts[2], hpts[3]])
    he2 = tri_inradius([hpts[0], hpts[1], hpts[3]]) + tri_inradius([hpts[1], hpts[2], hpts[3]])
    hh1 = hyp_inradius([hpts[0], hpts[1], hpts[2]]) + hyp_inradius([hpts[0], hpts[2], hpts[3]])
    hh2 = hyp_inradius([hpts[0], hpts[1], hpts[3]]) + hyp_inradius([hpts[1], hpts[2], hpts[3]])
    print(f"same 4 points: Euclidean inradius-sum delta {abs(he1-he2):.3e}")
    print(f"               hyperbolic inradius-sum delta {abs(hh1-hh2):.6e}  ({hh1:.8f} vs {hh2:.8f})")

    # Carnot linearity fails hyperbolically on one triangle
    # Use three points, compute r vs (not a Euclidean R). Just record the two sums.

    def sph_dist(u, v):
        # unit sphere chord via 3D points
        return math.acos(max(-1.0, min(1.0, sum(a * b for a, b in zip(u, v)))))

    def sph_inradius(tri):
        a = sph_dist(tri[1], tri[2])
        b = sph_dist(tri[0], tri[2])
        c = sph_dist(tri[0], tri[1])
        s = 0.5 * (a + b + c)
        val = math.sin(s - a) * math.sin(s - b) * math.sin(s - c) / math.sin(s)
        return math.atan(math.sqrt(max(val, 0.0)))

    def sph_point(lat, lon):
        return (
            math.cos(lat) * math.cos(lon),
            math.cos(lat) * math.sin(lon),
            math.sin(lat),
        )

    # small circle of latitude, 4 longitudes: spherical cyclic
    lats = 0.6
    lons = [0.2, 1.4, 2.6, 4.5]
    spts = [sph_point(lats, lon) for lon in lons]
    ss1 = sph_inradius([spts[0], spts[1], spts[2]]) + sph_inradius([spts[0], spts[2], spts[3]])
    ss2 = sph_inradius([spts[0], spts[1], spts[3]]) + sph_inradius([spts[1], spts[2], spts[3]])
    print(f"spherical small-circle quad inradius-sum delta {abs(ss1-ss2):.6e} ({ss1:.8f} vs {ss2:.8f})")

    # a second spherical latitude to see if it was an accident
    for lat in (0.3, 0.9, 1.1):
        spts = [sph_point(lat, lon) for lon in lons]
        ss1 = sph_inradius([spts[0], spts[1], spts[2]]) + sph_inradius([spts[0], spts[2], spts[3]])
        ss2 = sph_inradius([spts[0], spts[1], spts[3]]) + sph_inradius([spts[1], spts[2], spts[3]])
        print(f"  lat={lat:.2f} spherical delta {abs(ss1-ss2):.6e}")

    # Candidate replacements: tanh r (hyperbolic) and tan r (spherical) are not invariant either.
    def pair_sums(rfun, pts):
        a = rfun([pts[0], pts[1], pts[2]]) + rfun([pts[0], pts[2], pts[3]])
        b = rfun([pts[0], pts[1], pts[3]]) + rfun([pts[1], pts[2], pts[3]])
        return a, b

    def tanh_r(tri):
        return math.tanh(hyp_inradius(tri))

    def tan_r(tri):
        return math.tan(sph_inradius(tri))

    # A quad pushed toward the Poincaré boundary, where curvature is no longer mild.
    far = [on_circle((0.45, 0.0), 0.4, a) for a in (0.1, 1.7, 3.3, 5.4)]
    assert all(p[0] ** 2 + p[1] ** 2 < 0.999 for p in far)
    for label, fun, pts in (
        ("hyp r", hyp_inradius, hpts),
        ("hyp tanh r", tanh_r, hpts),
        ("hyp r far", hyp_inradius, far),
        ("hyp tanh r far", tanh_r, far),
        ("sph r", sph_inradius, spts),
        ("sph tan r", tan_r, spts),
    ):
        a, b = pair_sums(fun, pts)
        print(f"  {label:16s} delta {abs(a-b):.6e}")

    print()
    print("=" * 78)
    print("G. CASEY: PLUCKER / PTOLEMY, NOT det(t_ij)=0")
    print("=" * 78)
    # Four circles internally tangent to the unit circle, rational data.
    circles = [
        (Fraction(1, 2), Fraction(1, 2), 0),          # r, cx, cy
        (Fraction(1, 3), Fraction(-2, 3), 0),
        (Fraction(1, 4), 0, Fraction(3, 4)),
        (Fraction(1, 5), 0, Fraction(-4, 5)),
    ]

    def ext_tangent_sq(c1, c2):
        r1, x1, y1 = c1
        r2, x2, y2 = c2
        d2 = (x1 - x2) ** 2 + (y1 - y2) ** 2
        return d2 - (r1 - r2) ** 2

    ts = {}
    for i in range(4):
        for j in range(i + 1, 4):
            ts[(i, j)] = ext_tangent_sq(circles[i], circles[j])
            print(f"t_{i}{j}^2 =", ts[(i, j)])
    # Ptolemy on the lengths: t12 t34 + t14 t23 - t13 t24 = 0
    # With squares, check (t12 t34)^2 + (t14 t23)^2 + 2 t12 t34 t14 t23  vs (t13 t24)^2
    # i.e. whether sqrt(a)*sqrt(b) + sqrt(c)*sqrt(d) = sqrt(e)*sqrt(f)
    # Let A=t01^2, B=t23^2, C=t03^2, D=t12^2, E=t02^2, F=t13^2
    # relation sqrt(A)sqrt(B)+sqrt(C)sqrt(D) = sqrt(E)sqrt(F)   or another pairing
    A = ts[(0, 1)]
    B = ts[(2, 3)]
    C = ts[(0, 3)]
    D = ts[(1, 2)]
    E = ts[(0, 2)]
    F = ts[(1, 3)]
    # three candidate Ptolemy pairings of a 4-point complete graph
    pairings = {
        "01*23 + 03*12 - 02*13": (A, B, C, D, E, F),
        "01*23 + 02*13 - 03*12": (A, B, E, F, C, D),
        "02*13 + 03*12 - 01*23": (E, F, C, D, A, B),
    }
    for name, (a, b, c, d, e, f) in pairings.items():
        # (sqrt a sqrt b + sqrt c sqrt d)^2 - (sqrt e sqrt f)^2
        # = ab + cd + 2 sqrt(abcd) - ef
        left = a * b + c * d - e * f
        cross = 2 * sp.sqrt(a * b * c * d)
        val = sp.simplify(left + cross)
        val2 = sp.simplify(left - cross)
        print(name, "residual factors", val, "OR", val2)

    # numerical lengths and det of the symmetric tangent matrix
    lengths = {}
    for (i, j), s2 in ts.items():
        lengths[(i, j)] = math.sqrt(float(s2))
        lengths[(j, i)] = lengths[(i, j)]
    T = [[0.0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i != j:
                T[i][j] = lengths[(i, j)]
    detT = float(sp.Matrix(T).det())
    print(f"det(t_ij) with zero diagonal = {detT:.8e}")
    # Cayley-Menger of the four tangent-lengths (are the 'points' coplanar? they are in a plane of circles)
    def cayley_menger(d):
        # 5x5 bordered matrix of squared distances
        M = sp.zeros(5)
        for i in range(1, 5):
            M[0, i] = M[i, 0] = 1
        for i in range(4):
            for j in range(4):
                if i != j:
                    M[i + 1, j + 1] = d[i][j] ** 2  # already? pass squared
        return M

    D2 = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i != j:
                D2[i][j] = ts[(min(i, j), max(i, j))]
    CM = sp.zeros(5)
    for i in range(1, 5):
        CM[0, i] = 1
        CM[i, 0] = 1
    for i in range(4):
        for j in range(4):
            CM[i + 1, j + 1] = D2[i][j]
    print("Cayley-Menger det of tangent lengths", sp.factor(CM.det()))

    print()
    print("=" * 78)
    print("H. MALFATTI 3-4-5: THREE QUADRATICS, ONE RESULTANT")
    print("=" * 78)
    u, v, w = sp.symbols("u v w", positive=True)
    f1 = 2 * v ** 2 + w ** 2 + 2 * v * w - 3
    f2 = 3 * u ** 2 + w ** 2 + 2 * u * w - 4
    f3 = 3 * u ** 2 + 2 * v ** 2 + 2 * u * v - 5
    # eliminate w then v
    r_w = sp.resultant(f1, f2, w)
    print("resultant in w degree", sp.total_degree(r_w), "factor", sp.factor(r_w))
    r_v = sp.resultant(r_w, f3, v)
    r_v_f = sp.factor(r_v)
    print("univariate in u (factored)", r_v_f)
    z = sp.symbols("z")
    quartic = 9 * z ** 4 - 30 * z ** 3 + 29 * z ** 2 - 10 * z + 1
    print("in z=u^2", sp.factor(quartic))
    zroots = sp.solve(quartic, z)
    print("z roots", [sp.simplify(r0) for r0 in zroots])
    # Positive radii are squares of the positive u,v,w branch that meets all three equations.
    sols = sp.solve([f1, f2, f3], [u, v, w], dict=True)
    good = []
    for sol in sols:
        if all(sol[var].is_real and sol[var] > 0 for var in (u, v, w)):
            good.append({var: sp.simplify(sol[var]) for var in (u, v, w)})
    print("positive (u,v,w) count", len(good))
    for sol in good:
        radii = {var: sp.simplify(sol[var] ** 2) for var in (u, v, w)}
        print("  radii x,y,z", radii)

    print()
    print("=" * 78)
    print("I. ENVELOPE OF UNIT CIRCLES ON THE PARABOLA: A2 JET")
    print("=" * 78)
    t, xx, yy = sp.symbols("t x y")
    F = (xx - t) ** 2 + (yy - t ** 2) ** 2 - 1
    Ft = sp.diff(F, t)
    Ftt = sp.diff(Ft, t)
    Fttt = sp.diff(Ftt, t)
    # solve Ftt=0 => y = 1/2 + 3 t^2, then the cusp condition (1+4 t^2)^3 = 4
    s = sp.symbols("s", positive=True)
    cusp = sp.solve(sp.Eq((1 + 4 * s) ** 3, 4), s)
    print("cusp t^2 solutions", cusp)
    s0 = (sp.Integer(2) ** sp.Rational(2, 3) - 1) / 4
    assert sp.simplify((1 + 4 * s0) ** 3 - 4) == 0
    t0 = sp.sqrt(s0)
    y0 = sp.simplify(sp.Rational(1, 2) + 3 * s0)
    # x from Ft=0: x = t - 2 t (y - t^2)
    x0 = sp.simplify(t0 - 2 * t0 * (y0 - s0))
    print("Fttt at cusp", sp.simplify(Fttt.subs(t, t0)), "which is 24*t ≠ 0")
    print("Ftt symbol", sp.factor(Ftt))
    # confirm F=0 and Ft=0 at (x0,y0,t0)
    print("F at cusp", sp.simplify(F.subs({t: t0, xx: x0, yy: y0})))
    print("Ft at cusp", sp.simplify(Ft.subs({t: t0, xx: x0, yy: y0})))
    print("Ftt at cusp", sp.simplify(Ftt.subs({t: t0, xx: x0, yy: y0})))
    print("Fttt at cusp", sp.simplify(Fttt.subs({t: t0, xx: x0, yy: y0})))

    print()
    print("ALL ASSERTS PASSED")


if __name__ == "__main__":
    main()
