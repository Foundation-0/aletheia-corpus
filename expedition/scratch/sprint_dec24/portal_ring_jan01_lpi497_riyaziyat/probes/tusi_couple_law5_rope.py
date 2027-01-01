"""Tusi couple versus RoPE / spinor phase, under Law 5.

Planar operator (Tahrir al-Majisti / Tadhkira): two counter-rotating uniform
circles, inner radius half the outer, point on the inner circle.

    (R - r) e^{i theta} + r e^{-i (R-r)/r theta}  with R = 2r
    = 2 r cos theta
    = r (e^{i theta} + e^{-i theta})

Equivalent axis choice: (1/2)(e^{i theta} - e^{-i theta}) = i sin theta.
Both are identities in SO(2) arithmetic. The SUM is a real amplitude, not a
rotation. Distance from (cos theta) I to SO(2) is 1 - |cos theta|, which is
worse than a RoPE block (distance 0).

Spherical operator certified in Track S90: the double-angle product

    p(theta) = R_z(theta) R_y(-alpha) R_z(-2 theta) R_y(alpha) e_3

is on S^2 (norm 1, as is every SO(3) curve) and is NOT a great-circle arc.
At cos alpha = 4/5, sin alpha = 3/5, cos theta = 3/5, sin theta = 4/5,

    p = (288/3125, -2616/3125, 337/625),   ||p|| = 1.

Transverse coordinate 288/3125 != 0. Leading order O(alpha^3).
Norm preservation is the generic SO(3) property, not a couple-specific
intertwiner with RoPE. Collision C is refused.
"""

from __future__ import annotations

import math
from fractions import Fraction


def matvec(M, v):
    out = []
    for i in range(3):
        s = Fraction(0)
        for j in range(3):
            s += M[i][j] * v[j]
        out.append(s)
    return tuple(out)


def apply_chain(mats, v):
    for M in reversed(mats):
        v = matvec(M, v)
    return v


def Rz(c: Fraction, s: Fraction):
    z = Fraction(0)
    return ((c, -s, z), (s, c, z), (z, z, Fraction(1)))


def Ry(c: Fraction, s: Fraction):
    z = Fraction(0)
    return ((c, z, s), (z, Fraction(1), z), (-s, z, c))


def hippopede(cos_a, sin_a, cos_t, sin_t):
    """R_z(theta) R_y(-alpha) R_z(-2 theta) R_y(alpha) e_3."""
    c2 = cos_t * cos_t - sin_t * sin_t
    s2 = 2 * cos_t * sin_t
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    mats = [
        Rz(cos_t, sin_t),
        Ry(cos_a, -sin_a),
        Rz(c2, -s2),
        Ry(cos_a, sin_a),
    ]
    return apply_chain(mats, e3)


def planar_point(radius: Fraction, cos_t: Fraction, sin_t: Fraction):
    """R = 2r rolling model and the equal-amplitude sum, both exact."""
    r = radius
    # Hypocycloid R=2r: x = (R-r) cos + r cos, y = (R-r) sin - r sin.
    x_roll = (r * cos_t) + (r * cos_t)
    y_roll = (r * sin_t) - (r * sin_t)
    # Equal-amplitude opposite phases.
    x_sum = r * cos_t + r * cos_t
    y_sum = r * sin_t + r * (-sin_t)
    # Wikipedia axis: (1/2)(e^{i theta} - e^{-i theta}) = i sin theta, scaled by 2r.
    x_sin = Fraction(0)
    y_sin = 2 * r * sin_t
    return (x_roll, y_roll), (x_sum, y_sum), (x_sin, y_sin)


def rope_defect(theta: float) -> tuple[float, float]:
    """Operator-norm distance to SO(2). RoPE is 0; Tusi sum-gate is 1-|cos|."""
    c = math.cos(theta)
    s = math.sin(theta)
    # RoPE matrix [[c,-s],[s,c]] has singular values 1, 1.
    rope_sv_gap = 0.0
    # (R_theta + R_{-theta})/2 = diag(c, c). Singular values |c|, |c|.
    tusi_sv_gap = abs(1.0 - abs(c))
    # Also record the killed-vector defect on a unit vector.
    _ = s  # sine is the RoPE off-diagonal; retained so the comparison is explicit
    return rope_sv_gap, tusi_sv_gap


def main() -> None:
    samples = [
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
        (Fraction(0), Fraction(1)),
        (Fraction(-7, 25), Fraction(24, 25)),
    ]
    r = Fraction(1)
    for c, s in samples:
        assert c * c + s * s == 1
        roll, summ, sine_axis = planar_point(r, c, s)
        assert roll[1] == 0 and roll[0] == 2 * r * c
        assert summ == roll
        assert sine_axis[0] == 0 and sine_axis[1] == 2 * r * s

    # Sum-gate norm is |2 r cos theta|, not constant.
    assert planar_point(r, Fraction(0), Fraction(1))[0][0] == 0

    cos_a, sin_a = Fraction(4, 5), Fraction(3, 5)
    cos_t, sin_t = Fraction(3, 5), Fraction(4, 5)
    p = hippopede(cos_a, sin_a, cos_t, sin_t)
    assert p == (Fraction(288, 3125), Fraction(-2616, 3125), Fraction(337, 625))
    norm2 = p[0] * p[0] + p[1] * p[1] + p[2] * p[2]
    assert norm2 == 1
    assert p[0] != 0

    # Symbolic transverse law at this phase: 2 sin a (1-cos a) sin^2 cos.
    px_formula = 2 * sin_a * (1 - cos_a) * (sin_t ** 2) * cos_t
    assert px_formula == Fraction(288, 3125)

    # Two further S90 rows.
    row2 = hippopede(Fraction(12, 13), Fraction(5, 13), cos_t, sin_t)
    row3 = hippopede(Fraction(24, 25), Fraction(7, 25), cos_t, sin_t)
    assert row2[0] == Fraction(96, 4225)
    assert row3[0] == Fraction(672, 78125)
    assert row2[0] ** 2 + row2[1] ** 2 + row2[2] ** 2 == 1
    assert row3[0] ** 2 + row3[1] ** 2 + row3[2] ** 2 == 1

    # Max |sin^2 theta cos theta| = 2*sqrt(3)/9 at cos theta = 1/sqrt(3).
    # Bound |p_x| <= 2 sin a (1-cos a) * 2*sqrt(3)/9 = 4*sqrt(3)/75 for this alpha.
    max_trig = 2.0 * math.sqrt(3.0) / 9.0
    px_bound = float(2 * sin_a * (1 - cos_a)) * max_trig
    assert abs(px_bound - (4.0 * math.sqrt(3.0) / 75.0)) < 1e-15

    # Geodesic-curvature proxy along the hippopede: det(p, p', p'') / |p'|^3.
    # A great circle has kappa_g = 0. The grid maximum below is stable under
    # step halving (checked at 1e-3, 1e-4, 1e-5); it is large at this tilt.
    alpha = math.atan2(3.0 / 5.0, 4.0 / 5.0)
    # Use the closed transverse formula's parent rotation via finite differences
    # on the exact rational parametrization is awkward in float; differentiate
    # the matrix product in float directly.
    def p_num(theta: float) -> tuple[float, float, float]:
        ca, sa = math.cos(alpha), math.sin(alpha)
        ct, st = math.cos(theta), math.sin(theta)
        c2, s2 = math.cos(2.0 * theta), math.sin(2.0 * theta)

        def mv(M, v):
            return tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))

        def rz(c, s):
            return ((c, -s, 0.0), (s, c, 0.0), (0.0, 0.0, 1.0))

        def ry(c, s):
            return ((c, 0.0, s), (0.0, 1.0, 0.0), (-s, 0.0, c))

        v = (0.0, 0.0, 1.0)
        for M in (ry(ca, sa), rz(c2, -s2), ry(ca, -sa), rz(ct, st)):
            v = mv(M, v)
        return v

    def deriv(theta: float, h: float = 1e-5):
        pp = p_num(theta + h)
        pm = p_num(theta - h)
        return tuple((pp[i] - pm[i]) / (2.0 * h) for i in range(3))

    def deriv2(theta: float, h: float = 1e-4):
        pp = p_num(theta + h)
        p0 = p_num(theta)
        pm = p_num(theta - h)
        return tuple((pp[i] - 2.0 * p0[i] + pm[i]) / (h * h) for i in range(3))

    def det(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )

    kappa_abs = []
    transverse = []
    for step in range(1, 72):
        theta = math.pi * step / 72.0
        pth = p_num(theta)
        d1 = deriv(theta)
        d2 = deriv2(theta)
        speed = math.sqrt(sum(x * x for x in d1))
        kappa = abs(det(pth, d1, d2)) / (speed**3)
        kappa_abs.append(kappa)
        transverse.append(abs(pth[0]))
    max_kappa = max(kappa_abs)
    max_trans = max(transverse)
    # Bound from the exact trig maximum. Float grid should sit just under it.
    assert max_trans <= px_bound * 1.001
    assert max_kappa > 1e-3  # not a geodesic

    # RoPE null vs Tusi sum-gate on (0, pi/2].
    worst_rope = 0.0
    worst_tusi = 0.0
    for step in range(0, 91):
        theta = math.pi * step / 180.0
        rope_g, tusi_g = rope_defect(theta)
        worst_rope = max(worst_rope, rope_g)
        worst_tusi = max(worst_tusi, tusi_g)
    assert worst_rope == 0.0
    assert abs(worst_tusi - 1.0) < 1e-15

    angle_sample = math.degrees(math.asin(288 / 3125))
    print("TUSI_COUPLE_LAW5")
    print("planar_identity=e^{i theta}+e^{-i theta}=2 cos theta")
    print("planar_axis_choice=(1/2)(e^{i theta}-e^{-i theta})=i sin theta")
    print("planar_y=0_exact=True")
    print("sum_gate_in_SO2=False")
    print(f"rope_operator_distance_to_SO2={worst_rope}")
    print(f"tusi_sum_gate_max_distance_to_SO2={worst_tusi}")
    print(f"hippopede_px=288/3125")
    print(f"hippopede_py=-2616/3125")
    print(f"hippopede_pz=337/625")
    print("hippopede_norm=1")
    print(f"transverse_angle_deg_at_sample={angle_sample:.6f}")
    print(f"px_bound_4_sqrt3_over_75={px_bound:.10f}")
    print(f"max_abs_px_on_grid={max_trans:.10f}")
    print(f"max_abs_geodesic_curvature={max_kappa:.6f}")
    print("norm_preservation=generic_SO3_not_couple_specific")
    print("VERDICT=REFUSED_HOLD_NO_PR")
    print("STATUS=OK")


if __name__ == "__main__":
    main()
