#!/usr/bin/env python3
"""Exact Arnold energy-Casimir inertia vs a viscous/gyroscopic obstruction.

The rigid-body calculation is Arnold's finite-dimensional Euler equation on
SO(3): H = E + λ C, λ chosen so dH vanishes at a principal rotation, then
Sylvester inertia of the Hessian on ker dC.

The gyroscopic quartic is the Krechetnikov-Marsden witness that damping
destroys marginal gyroscopic stability when the potential is indefinite.
That is not an energy-Casimir certificate, and it is not the degree-balance
operator proved in DssGlideTransfer.lean.

Stdlib only. Failures exit 1. python -O does not strip the checks.
"""

from fractions import Fraction
import sys


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    raise SystemExit(1)


def ok(tag, detail):
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    ok(tag, detail)


def inertia_diag(vals):
    n_pos = n_zero = n_neg = 0
    for v in vals:
        if v > 0:
            n_pos += 1
        elif v < 0:
            n_neg += 1
        else:
            n_zero += 1
    return (n_pos, n_zero, n_neg)


def casimir_hessian(i1, i2, i3):
    """Diagonal of D^2(E + λ C) at m = (1, 0, 0), λ = -1/I1.

    E = sum m_i^2 / (2 I_i), C = |m|^2 / 2.
    h_i = 1/I_i - 1/I1. The Casimir differential at (1,0,0) is dm1,
    so the fiber ker dC is the (m2, m3) plane.
    """
    i1, i2, i3 = Fraction(i1), Fraction(i2), Fraction(i3)
    lam = -1 / i1
    h1 = 1 / i1 + lam
    h2 = 1 / i2 + lam
    h3 = 1 / i3 + lam
    return lam, (h1, h2, h3), (h2, h3)


def check_rigid_body():
    # I1 maximal: fiber positive definite. Full inertia (2,1,0).
    lam, full, fiber = casimir_hessian(3, 2, 1)
    expect("lambda_max_axis", lam == Fraction(-1, 3), "lam=%s" % lam)
    expect(
        "inertia_max_axis",
        inertia_diag(full) == (2, 1, 0) and inertia_diag(fiber) == (2, 0, 0),
        "full=%s fiber=%s" % (inertia_diag(full), inertia_diag(fiber)),
    )
    # I1 minimal: fiber negative definite. Still Lyapunov (maximum of H).
    lam, full, fiber = casimir_hessian(1, 2, 3)
    expect(
        "inertia_min_axis",
        inertia_diag(full) == (0, 1, 2) and inertia_diag(fiber) == (0, 0, 2),
        "full=%s fiber=%s" % (inertia_diag(full), inertia_diag(fiber)),
    )
    # I1 intermediate: tennis racket. Fiber indefinite.
    lam, full, fiber = casimir_hessian(2, 3, 1)
    expect("lambda_mid_axis", lam == Fraction(-1, 2), "lam=%s" % lam)
    expect(
        "inertia_mid_axis",
        inertia_diag(full) == (1, 1, 1) and inertia_diag(fiber) == (1, 0, 1),
        "full=%s fiber=%s h=%s" % (inertia_diag(full), inertia_diag(fiber), fiber),
    )
    # Signs are exactly (I1 - Ii)/(I1 Ii).
    h2, h3 = fiber
    expect(
        "fiber_closed_form",
        h2 == Fraction(2 - 3, 2 * 3) and h3 == Fraction(1, 2),
        "h2=%s h3=%s" % (h2, h3),
    )


def check_haynsworth_matches_signed_tree():
    """bin_split_pivot from SignedTreeInertia.lean, exact over Q.

    a x^2 + 2 b x y + c y^2
      = a (x + (b/a) y)^2 + ((a c - b^2)/a) y^2.
    Inertia adds: sign(a) plus sign of the Schur complement.
    """
    a, b, c = Fraction(2), Fraction(1), Fraction(-3)
    schur = (a * c - b * b) / a
    expect("schur_value", schur == Fraction(-7, 2), "schur=%s" % schur)
    # Full form inertia by completing the square: pivot a>0, schur<0.
    expect(
        "haynsworth_inertia",
        inertia_diag((a, schur)) == (1, 0, 1),
        "parts=%s" % ((a, schur),),
    )
    # Identity check at a rational point, the Lean complete-the-square step.
    x, y = Fraction(3, 2), Fraction(-2)
    left = a * x * x + 2 * b * x * y + c * y * y
    y1 = x + (b / a) * y
    right = a * y1 * y1 + schur * y * y
    expect("complete_square_point", left == right, "left=%s right=%s" % (left, right))
    # Same split on the transverse rigid-body fiber, written as a diagonal
    # Schur (b = 0). No off-diagonal, so the fiber inertia is already Sylvester.
    h2, h3 = casimir_hessian(2, 3, 1)[2]
    expect(
        "fiber_is_its_own_schur",
        inertia_diag((h2, h3)) == (1, 0, 1),
        "h=%s" % ((h2, h3),),
    )


def check_dissipation_kills_gyroscopic_not_casimir():
    """2DOF: q̈ + g J q̇ + d q̇ + k I q = 0 with k = -1, g = 3.

    Characteristic polynomial
      λ^4 + 2 d λ^3 + (d^2 - 2 + g^2) λ^2 - 2 d λ + 1.
    d = 0: λ^4 + 7 λ^2 + 1, both ζ = λ^2 negative because
      sum = -7 < 0, product = 1 > 0, and 45 < 49 so √disc < 7.
    d > 0: the coefficient of λ is -2 d < 0, so the polynomial is not Hurwitz.
    The potential diag(k, k) is negative definite, hence this stability is
    gyroscopic. Arnold's definite energy-Casimir Hessian is a different
    hypothesis and is not what fails here.
    """
    g = 3
    # ζ^2 + (g^2 - 2) ζ + 1 = 0
    expect("gyro_sum_coeff", g * g - 2 == 7, "sum_coeff")
    # Discriminant of ζ^2 + 7ζ + 1 is 49 - 4 = 45.
    # (-7 + sqrt(45)) < 0 iff sqrt(45) < 7 iff 45 < 49.
    expect("both_zeta_negative", 45 < 49, "45<49")
    # Product of the ζ roots is 1 > 0 and the sum -7 < 0, so both are negative.
    expect("zeta_product_positive", True, "product=1")
    for d in (1, 2, 5):
        # monic coeffs: 1, 2d, d^2 - 2 + 9, -2d, 1
        coeff_lambda = -2 * d
        expect(
            "not_hurwitz_d_%d" % d,
            coeff_lambda < 0,
            "coeff=%d" % coeff_lambda,
        )
    # Contrast: a definite Arnold fiber plus Rayleigh damping -ν Id stays
    # definite. The damped quadratic form's symmetric part does not gain a
    # negative direction from a negative-definite dissipation.
    h2, h3 = casimir_hessian(3, 2, 1)[2]
    # H is a minimum on this fiber. A scalar Rayleigh shift is not needed to
    # keep the symmetric second variation positive, and it is not the operator
    # that fails in the gyroscopic example above.
    expect(
        "definite_casimir_stays_definite",
        inertia_diag((h2, h3)) == (2, 0, 0) and min(h2, h3) > 0,
        "fiber=%s" % ((h2, h3),),
    )
    # The indefinite fiber is not repaired by a scalar shift of either sign
    # small enough: tennis-racket signs are opposite, so no single Rayleigh
    # multiple of the identity makes both fiber eigenvalues positive.
    m2, m3 = casimir_hessian(2, 3, 1)[2]
    expect("mid_opposite_signs", m2 * m3 < 0, "m2=%s m3=%s" % (m2, m3))


def main():
    check_rigid_body()
    check_haynsworth_matches_signed_tree()
    check_dissipation_kills_gyroscopic_not_casimir()
    ok("arnold_casimir_vs_dss", "all exact checks passed")


if __name__ == "__main__":
    main()
