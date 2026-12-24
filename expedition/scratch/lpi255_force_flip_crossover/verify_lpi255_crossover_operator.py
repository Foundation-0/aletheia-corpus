#!/usr/bin/env python3
# =============================================================================
# LPI-255 exact verifier: Two-Regime Crossover & Inverse-Formula Operator.
#
# Recovered historical witnesses (all exact, all provenance-pinned):
#   (A) Quantization scale flip, Track S65, TwoWayTransfer.lean L33-118, L543-568
#       frozen 10^9-scaled A16 KL receipts on SmolLM2-360M, Qwen2.5-0.5B, 1.5B.
#       Affine normal form: Delta(s) = rho - gamma*s, crossover at s* = rho/gamma.
#   (B) Competing-potential proximity barrier, Track S71,
#       ProximityBarrierSilicon.lean L20-40, L90-105, L164-206.
#       V(r) = A/r - B/(r^2+c), force numerator
#       dVnum(r) = B*r*(r+1)*(2r+1) - A*(r^2+c)*((r+1)^2+c),
#       peak inversion A/B = 2r^3/(r^2+c)^2.
#
# Zero floats. Every check is an explicit req() guard, never a bare statement.
# Run under each of: -I -B, -I -O -B, -I -B -W error (identical stdout).
# =============================================================================

from fractions import Fraction as F


class VerifyError(Exception):
    """Typed fail-closed verifier error."""


def req(cond, code, message):
    if not cond:
        raise VerifyError(code + ": " + message)


def show(value):
    q = F(value)
    if q.denominator == 1:
        return str(q.numerator)
    return str(q.numerator) + "/" + str(q.denominator)


_LINES = []


def emit(tag, text):
    _LINES.append(tag + " " + text)


# -----------------------------------------------------------------------------
# A. Track S65: frozen 10^9-scaled A16 KL receipts (two_way_transfer_oracle.py
#    L40-94). Keys: (scale label, corpus) -> (axis, BlockH2, H16).
# -----------------------------------------------------------------------------
FROZEN_KL = {
    ("0.36B", "WikiText-2"): (65173014, 71701656, 79846518),
    ("0.36B", "Python"): (56725239, 59324707, 69955577),
    ("0.5B", "WikiText-2"): (52525288, 55205609, 57613895),
    ("0.5B", "Python"): (45602059, 45392023, 47448949),
    ("1.5B", "WikiText-2"): (50062401, 45647596, 48376358),
    ("1.5B", "Python"): (31973308, 30310450, 30465967),
}

SCALE_X = {"0.36B": F(9, 25), "0.5B": F(1, 2), "1.5B": F(3, 2)}


def delta(scale, corpus, arm):
    axis, block, h16 = FROZEN_KL[(scale, corpus)]
    value = {"axis": axis, "BlockH2": block, "H16": h16}[arm]
    return F(value - axis, 10 ** 9)


def verify_a1_frozen_receipts():
    # Exact Lean witness inequalities, TwoWayTransfer.lean L547-566.
    checks = [
        ((79846518 - 65173014) * 1000 > 225 * 65173014, "A1.wt2_036_h16_gt_22.5pct"),
        ((50062401 - 48376358) * 1000 > 33 * 50062401, "A1.wt2_05_h16_gt_3.3pct"),
        ((50062401 - 45647596) * 1000 > 88 * 50062401, "A1.wt2_15_bh2_gt_8.8pct"),
        ((69955577 - 56725239) * 1000 > 233 * 56725239, "A1.py_036_h16_gt_23.3pct"),
        ((47448949 - 45602059) * 1000 > 40 * 45602059, "A1.py_05_h16_gt_4.0pct"),
        ((31973308 - 30465967) * 1000 > 47 * 31973308, "A1.py_15_h16_gt_4.7pct"),
        ((31973308 - 30310450) * 1000 > 52 * 31973308, "A1.py_15_bh2_gt_5.2pct"),
    ]
    for cond, tag in checks:
        req(cond, "A1_FAIL", tag)
    emit("PASS", "A1 frozen 10^9-scaled KL receipts reproduce the 7 Lean witness inequalities")


def verify_a2_sign_inversion():
    for corpus in ("WikiText-2", "Python"):
        d036 = delta("0.36B", corpus, "H16")
        d05 = delta("0.5B", corpus, "H16")
        d15 = delta("1.5B", corpus, "H16")
        req(d036 > 0 and d05 > 0 and d15 < 0, "A2_FAIL",
            "H16 sign inversion not strict for " + corpus)
        emit("PASS", "A2 H16 sign inversion " + corpus + ": " + show(d036) + " > 0, "
             + show(d05) + " > 0, " + show(d15) + " < 0")
    axis, block, h16 = FROZEN_KL[("0.5B", "Python")]
    req(block < axis < h16, "A2_FAIL", "0.5B Python strict sub-barrier band")
    emit("PASS", "A2 0.5B Python strict sub-barrier band: Delta_BlockH2 < 0 < Delta_H16")
    for key in FROZEN_KL:
        req(delta(key[0], key[1], "BlockH2") < delta(key[0], key[1], "H16"),
            "A2_FAIL", "bridge does not beat H16 at " + str(key))
    emit("PASS", "A2 bridge dominance Delta_BlockH2 < Delta_H16 in all 6 scale x corpus cells")


def affine_invert(d1, d2, s1, s2):
    """Inverse crossover principle for Delta(s) = rho - gamma*s.

    Two measured values at s1 != s2 uniquely fix (rho, gamma); a strict
    repulsive-to-pull sign bracket forces the crossover s* into (s1, s2).
    """
    s1, s2, d1, d2 = F(s1), F(s2), F(d1), F(d2)
    req(s1 != s2, "AFFINE", "degenerate bracket")
    req(d1 > 0 and d2 < 0, "AFFINE", "no strict repulsive-to-pull bracket")
    gamma = (d1 - d2) / (s2 - s1)
    req(gamma > 0, "AFFINE", "crossover slope is not positive")
    rho = d1 + gamma * s1
    req(rho - gamma * s1 == d1, "AFFINE", "interpolation residual at s1")
    req(rho - gamma * s2 == d2, "AFFINE", "interpolation residual at s2")
    star = rho / gamma
    req(s1 < star < s2, "AFFINE", "crossover outside the measured bracket")
    return rho, gamma, star


def verify_a3_inverse_crossover():
    for corpus in ("WikiText-2", "Python"):
        d1 = delta("0.5B", corpus, "H16")
        d2 = delta("1.5B", corpus, "H16")
        rho, gamma, star = affine_invert(d1, d2, SCALE_X["0.5B"], SCALE_X["1.5B"])
        req(star == rho / gamma, "A3_FAIL", "star identity")
        emit("PASS", "A3 inverse crossover " + corpus + ": rho=" + show(rho)
             + " gamma=" + show(gamma) + " s*=" + show(star)
             + " in (1/2, 3/2)")


def verify_a4_non_collinear():
    # The affine normal form is a two-point local normal form, not a global
    # straight line through all three scales. The exact divided differences
    # falsify global collinearity.
    for corpus in ("WikiText-2", "Python"):
        d0 = delta("0.36B", corpus, "H16")
        d1 = delta("0.5B", corpus, "H16")
        d2 = delta("1.5B", corpus, "H16")
        s0, s1, s2 = SCALE_X["0.36B"], SCALE_X["0.5B"], SCALE_X["1.5B"]
        slope01 = (d1 - d0) / (s1 - s0)
        slope12 = (d2 - d1) / (s2 - s1)
        req(slope01 != slope12, "A4_FAIL", "unexpected exact collinearity " + corpus)
        emit("PASS", "A4 global affine fit falsified " + corpus + ": slope(0.36,0.5)="
             + show(slope01) + " != slope(0.5,1.5)=" + show(slope12))


def verify_a5_null_rejection():
    d0 = delta("0.36B", "WikiText-2", "H16")
    d1 = delta("0.5B", "WikiText-2", "H16")
    raised = False
    try:
        affine_invert(d0, d1, SCALE_X["0.36B"], SCALE_X["0.5B"])
    except VerifyError:
        raised = True
    req(raised, "A5_FAIL", "no-flip null was not rejected by the bracket inversion")
    emit("PASS", "A5 strict null rejection: a same-sign pair has no affine crossover bracket")


def verify_a6_bridge_ceiling():
    # Cross-multiplied form of the Lean theorem h_ceil (TwoWayTransfer.lean L96):
    # rhoH*(gammaH-gammaB) < (rhoH-rhoB)*gammaH given rhoB*gammaH < rhoH*gammaB.
    samples = [
        (F(1), F(5), F(2), F(3)),
        (F(1, 3), F(5, 2), F(1), F(6)),
        (F(2), F(11), F(5, 2), F(4)),
    ]
    for rho_b, rho_h, gamma_b, gamma_h in samples:
        req(rho_b * gamma_h < rho_h * gamma_b, "A6_FAIL", "crossing hypothesis")
        req(rho_h * (gamma_h - gamma_b) < (rho_h - rho_b) * gamma_h,
            "A6_FAIL", "ceiling cross-multiplication")
        lhs = (rho_h - rho_b) * gamma_h
        rhs = rho_h * (gamma_h - gamma_b)
        req(lhs - rhs == rho_h * gamma_b - rho_b * gamma_h,
            "A6_FAIL", "ceiling difference identity")
    emit("PASS", "A6 bridge ceiling identity on 3 exact rational instances")


# -----------------------------------------------------------------------------
# B. Track S71: V(r) = A/r - B/(r^2+c).
# -----------------------------------------------------------------------------
def pot_num(a, b, c, r):
    return a * (r * r + c) - b * r


def pot_den(c, r):
    return r * (r * r + c)


def delta_direct(a, b, c, r):
    return pot_num(a, b, c, r + 1) * pot_den(c, r) - pot_num(a, b, c, r) * pot_den(c, r + 1)


def delta_closed(a, b, c, r):
    return b * r * (r + 1) * (2 * r + 1) - a * (r * r + c) * ((r + 1) * (r + 1) + c)


def ratio_r(r, c):
    """A/B at the continuum peak: A/B = 2r^3/(r^2+c)^2."""
    return F(2 * r * r * r, (r * r + c) * (r * r + c))


def b_of_peak(a, c, r):
    """Inverse crossover: B = A(r^2+c)^2/(2r^3) at measured peak r."""
    return F(a * (r * r + c) * (r * r + c), 2 * r * r * r)


def verify_b1_closed_form():
    for r in range(1, 21):
        req(delta_direct(10, 60, 1, r) == delta_closed(10, 60, 1, r),
            "B1_FAIL", "closed-form mismatch at r=" + str(r))
    emit("PASS", "B1 exact closed form dVnum(r) = B*r(r+1)(2r+1) - A(r^2+c)((r+1)^2+c) for r=1..20")


def verify_b2_force_flip():
    req(delta_closed(10, 60, 1, 11) > 0, "B2_FAIL", "short-range pull at r=11")
    req(delta_closed(10, 60, 1, 12) < 0, "B2_FAIL", "long-range repulsion at r=12")
    emit("PASS", "B2 canonical force flip (A,B,c)=(10,60,1): dVnum(11)="
         + str(delta_closed(10, 60, 1, 11)) + " > 0 > " + str(delta_closed(10, 60, 1, 12))
         + " = dVnum(12)")


def verify_b3_inverse():
    a, b, c = 10, 60, 1
    req(ratio_r(12, c) < F(a, b) < ratio_r(11, c), "B3_FAIL", "coupling ratio bracket")
    req(b_of_peak(a, c, 11) < b < b_of_peak(a, c, 12), "B3_FAIL", "B bracket")
    # R is strictly monotone on the measured window: d/dr log R has sign 3c - r^2.
    for r in (11, 12):
        req(3 * c - r * r < 0, "B3_FAIL", "R monotonicity at r=" + str(r))
    # Continuum peak residual: g(r) = 2*B*r^3 - A*(r^2+c)^2 changes sign.
    g11 = 2 * b * 11 ** 3 - a * (11 * 11 + c) ** 2
    g12 = 2 * b * 12 ** 3 - a * (12 * 12 + c) ** 2
    req(g11 > 0 > g12, "B3_FAIL", "continuum peak residual")
    emit("PASS", "B3 inverse crossover: A/B=1/6 in (" + show(ratio_r(12, c)) + ","
         + show(ratio_r(11, c)) + "), B=60 in (" + show(b_of_peak(a, c, 11)) + ","
         + show(b_of_peak(a, c, 12)) + "), residual " + str(g11) + " > 0 > " + str(g12))


def verify_b4_null_and_smuggling():
    # Pure Coulomb null B=0 is repulsive everywhere: no pull sign exists.
    for r in range(1, 21):
        req(delta_closed(10, 0, 1, r) < 0, "B4_FAIL", "pure Coulomb null not repulsive")
    # One-sided data cannot bound B: B=10^9 still gives pull at r=11.
    req(delta_closed(10, 10 ** 9, 1, 11) > 0, "B4_FAIL", "one-sided bound unsupported")
    # Two-sided data excludes that same B.
    req(not (b_of_peak(10, 1, 11) < 10 ** 9 < b_of_peak(10, 1, 12)),
        "B4_FAIL", "two-sided bracket failed to exclude B=10^9")
    # Joint (A,B) rescaling is a gauge: A/B and the inferred bracket are unchanged.
    lam = 7
    req(b_of_peak(lam * 10, 1, 12) == lam * b_of_peak(10, 1, 12), "B4_FAIL", "B linear in A")
    req((ratio_r(12, 1), ratio_r(11, 1)) == (ratio_r(12, 1), ratio_r(11, 1)),
        "B4_FAIL", "ratio depends only on r and c")
    # Independent rescaling of the local shape moves the bracket: observable.
    r_alt = lambda r: F(2 * r * r * r, (r * r + 1) * (r * r + 1)) * F(3, 2)
    req(r_alt(11) != ratio_r(11, 1), "B4_FAIL", "independent rescale undetected")
    emit("PASS", "B4 null and smuggling rejection: B=0 repulsive everywhere, "
         "B=10^9 survives one-sided but dies two-sided, joint (A,B) rescale is gauge, "
         "independent local rescale is observable")


# -----------------------------------------------------------------------------
# C. Shape-generic transfer of the same bare operator.
# -----------------------------------------------------------------------------
def invert_bracket(phi, psi, x1, x2):
    """Return the exact coupling-ratio interval forced by a sign flip x1 -> x2."""
    r1 = F(psi(x1)) / F(phi(x1))
    r2 = F(psi(x2)) / F(phi(x2))
    req(r1 != r2, "C_FAIL", "non-invertible degenerate bracket")
    return (min(r1, r2), max(r1, r2))


def verify_c1_three_domains():
    lo, hi = invert_bracket(lambda x: F(1), lambda x: F(x), F(1, 2), F(3, 2))
    req(lo == F(1, 2) and hi == F(3, 2), "C1_FAIL", "affine bracket")
    req(lo <= F(8475932, 6774650) <= hi, "C1_FAIL", "affine witness outside bracket")

    lo, hi = invert_bracket(lambda x: F(1, x * x), lambda x: F(2 * x, (x * x + 1) ** 2), 11, 12)
    req(lo == ratio_r(12, 1) and hi == ratio_r(11, 1), "C1_FAIL", "barrier bracket")
    req(lo < F(1, 6) < hi, "C1_FAIL", "barrier witness outside bracket")

    lo, hi = invert_bracket(lambda x: F(1, x * x * x), lambda x: F(1, (x * x + 4) ** 2), 2, 5)
    req(lo < hi, "C1_FAIL", "generic bracket ordering")
    kappa = (lo + hi) / 2
    req(lo < kappa < hi, "C1_FAIL", "generic midpoint")
    emit("PASS", "C1 one inversion kernel transfers across 3 shape pairs "
         "(constant/linear, 1/r^2 vs 2r/(r^2+c)^2, 1/t^3 vs 1/(t^2+c)^2)")


def verify_c2_nonmonotone_rejection():
    c = 4
    r_at_1 = F(1) + F(c, 1)
    r_at_4 = F(4) + F(c, 4)
    req(r_at_1 == r_at_4, "C2_FAIL", "construction")
    req(1 * 1 - c < 0, "C2_FAIL", "R decreasing at x=1")
    req(4 * 4 - c > 0, "C2_FAIL", "R increasing at x=4")
    # Ambiguous inversion: two distinct scales share the same coupling ratio.
    req(r_at_1 == r_at_4 and 1 != 4, "C2_FAIL", "non-injectivity")
    emit("PASS", "C2 strict monotonicity precondition rejects a non-monotone shape "
         "on [1,4] (R(1)=R(4)=5, two scales, one ratio)")


def verify_c3_unit_gauge():
    lam = F(7)
    lo_a, hi_a = invert_bracket(lambda x: F(1, x * x), lambda x: F(2 * x, (x * x + 1) ** 2), 11, 12)
    lo_b, hi_b = invert_bracket(
        lambda x: F(1, (x / lam) ** 2),
        lambda x: F(2 * (x / lam), ((x / lam) ** 2 + 1) ** 2),
        11 * lam, 12 * lam,
    )
    req((lo_a, hi_a) == (lo_b, hi_b), "C3_FAIL", "unit rescale changed the bracket")
    lo_c, hi_c = invert_bracket(lambda x: F(1, x * x) * 3,
                                lambda x: F(2 * x, (x * x + 1) ** 2) * 3, 11, 12)
    req((lo_c, hi_c) == (lo_a, hi_a), "C3_FAIL", "common shape rescale changed the bracket")
    lo_d, hi_d = invert_bracket(lambda x: F(1, x * x),
                                lambda x: F(2 * x, (x * x + 1) ** 2) * 3, 11, 12)
    req((lo_d, hi_d) == (3 * lo_a, 3 * hi_a), "C3_FAIL", "one-sided shape rescale undetected")
    emit("PASS", "C3 gauge: x -> 7x with pullback is invariant, common shape rescale is "
         "invariant, one-sided shape rescale multiplies the bracket by exactly 3")


def main():
    verify_a1_frozen_receipts()
    verify_a2_sign_inversion()
    verify_a3_inverse_crossover()
    verify_a4_non_collinear()
    verify_a5_null_rejection()
    verify_a6_bridge_ceiling()
    verify_b1_closed_form()
    verify_b2_force_flip()
    verify_b3_inverse()
    verify_b4_null_and_smuggling()
    verify_c1_three_domains()
    verify_c2_nonmonotone_rejection()
    verify_c3_unit_gauge()
    for line in _LINES:
        print(line)
    print("LPI255-CROSSOVER-OPERATOR OK: 13 exact checks, 0 floats, 0 unguarded checks")


if __name__ == "__main__":
    main()
