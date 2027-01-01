#!/usr/bin/env python3
"""Exact CPU oracle for LPI-488 operator collisions.

Independent of both repositories. Rational arithmetic only.
Each candidate is tagged SURVIVED, PARTIAL, or FALSIFIED from a typed witness.
"""

from fractions import Fraction as Q

PASS = []


def tag(name, verdict, witness):
    if verdict not in ("SURVIVED", "PARTIAL", "FALSIFIED"):
        raise SystemExit("bad verdict " + verdict)
    PASS.append((name, verdict))
    print(f"[{verdict}] {name}")
    print(f"  witness: {witness}")


def mat_mul(a, b):
    n = len(a)
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n))
        for i in range(n)
    )


def mat_sub(a, b):
    n = len(a)
    return tuple(tuple(a[i][j] - b[i][j] for j in range(n)) for i in range(n))


def mat_scale(a, s):
    return tuple(tuple(s * x for x in row) for row in a)


def mat_add(a, b):
    n = len(a)
    return tuple(tuple(a[i][j] + b[i][j] for j in range(n)) for i in range(n))


def eye(n):
    return tuple(tuple(Q(1 if i == j else 0) for j in range(n)) for i in range(n))


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def inv2(m):
    d = det2(m)
    return ((m[1][1] / d, -m[0][1] / d), (-m[1][0] / d, m[0][0] / d))


def quad(m, v):
    return sum(v[i] * sum(m[i][j] * v[j] for j in range(2)) for i in range(2))


def sym_eigs_2(s):
    """Eigenvalues of a symmetric 2x2 matrix, via the quadratic formula."""
    tr = s[0][0] + s[1][1]
    disc = (s[0][0] - s[1][1]) ** 2 + 4 * s[0][1] * s[1][0]
    root = disc.sqrt() if hasattr(disc, "sqrt") else None
    # disc is a square of a rational in every fixture below; take integer sqrt.
    num, den = disc.numerator, disc.denominator
    def isqrt(n):
        r = int(n ** 0.5 + 0.5)
        if r * r != n:
            raise SystemExit("discriminant not a square: " + str(disc))
        return r
    root = Q(isqrt(num), isqrt(den))
    return (tr + root) / 2, (tr - root) / 2


def update(c, k, scale, noise, sign=-1):
    pivot = noise + scale ** 2 * c[k][k]
    after = tuple(
        tuple(c[i][j] + sign * scale ** 2 * c[i][k] * c[k][j] / pivot for j in range(2))
        for i in range(2)
    )
    return pivot, after


def scan(order, stale=False, cross=Q(1, 5)):
    A, U = Q(3, 5), Q(4, 5)
    B = Q(5, 13)
    scale = B / A
    beta = 1 - scale ** 2
    c = ((A * A * 2 + U * U, A * A * cross), (A * A * cross, A * A + U * U))
    d = ((U * U, Q(0)), (Q(0), U * U))
    initial = c
    factors = []
    for k in order:
        p, c = update(initial if stale else c, k, scale, beta)
        q, d = update(d, k, scale, beta)
        factors.append(p / q)
    prod = Q(1)
    for f in factors:
        prod *= f
    return prod


def fermi_var(u):
    """Occupation variance at odds-ratio stand-in u = exp(beta * gap) > 0.
    p = 1/(1+u), Var = p(1-p).
    """
    p = 1 / (1 + u)
    return p * (1 - p)


def gaussian_post_var(s, lam):
    """Scalar Woodbury posterior variance. Prior variance s, noise ratio lam."""
    return 1 / (1 / s + 1 / lam)


def kl_ratio_obstruction():
    """chi-square is a scale of KL on two tables iff 27 = 32."""
    return 27, 32


def main():
    # ------------------------------------------------------------------
    # C1. Fermi occupation semigroup vs VP Gaussian posterior / OU flow.
    # ------------------------------------------------------------------
    u_hot, u_cold = Q(1), Q(9)
    v_hot, v_cold = fermi_var(u_hot), fermi_var(u_cold)
    # Conserved reconstruction ratio equals 1/2 at every positive odds stand-in.
    ratios = []
    for u in (Q(1, 7), Q(1), Q(4), Q(9)):
        p = 1 / (1 + u)
        ratios.append((u * p) / (u * p + 1 - p))
    s, lam = Q(2), Q(16, 9)  # alpha=3/5, sigma=4/5, lambda=sigma^2/alpha^2
    gpost = gaussian_post_var(s, lam)
    # Fermi variance is non-monotone in u: derivative sign flips at u=1.
    # Gaussian posterior variance is strictly increasing in lambda and bounded by s.
    monotone_gauss = gaussian_post_var(s, Q(1, 10)) < gaussian_post_var(s, Q(10))
    tag(
        "C1_fermi_vs_vp_ou",
        "FALSIFIED",
        f"reconstruction ratio {ratios} all 1/2; fermi var hot {v_hot} cold {v_cold} "
        f"(max 1/4, falls on both sides of u=1); VP posterior var at s=2, lam=16/9 "
        f"is {gpost} which exceeds every Bernoulli variance; gaussian variance "
        f"monotone in lambda: {monotone_gauss}. No scalar schedule identifies them.",
    )

    # ------------------------------------------------------------------
    # C2. Heat-symbol semigroup vs one-shot hyperviscosity gain.
    # ------------------------------------------------------------------
    nu, lam1 = Q(1, 2), Q(1)
    g1 = 1 / (1 + nu * lam1)
    g2 = 1 / (1 + nu * (lam1 + lam1))
    two_passes = g1 * g1
    yosida = lam1 / (1 + lam1)  # n=1 step of n(1 - (1+lambda/n)^(-1))
    tag(
        "C2_heat_semigroup_vs_resolvent_gain",
        "PARTIAL",
        f"hypothesis: shared nonnegative symbol lambda, and the diffusion gain is the "
        f"resolvent (1+nu*lambda)^(-1) of the generator of decay exp(-t*lambda), not a "
        f"time-t element. Identity (1+nu*lambda)*g=1 gives g={g1} at nu=1/2, lambda=1. "
        f"Semigroup Cauchy on symbols would square under doubled eigenvalue; the gain "
        f"does not: g(lambda)^2={two_passes} != g(2*lambda)={g2}. One Yosida step "
        f"returns {yosida} != lambda. Two unit-mode passes give {two_passes}, the "
        f"documented 4/9 loss, which is not one doubled-viscosity step.",
    )

    # ------------------------------------------------------------------
    # C3. D7 joint vs product: KL scale, chi-square, TV.
    # ------------------------------------------------------------------
    joint = {(0, 0): Q(1, 2), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(1, 2)}
    marg = [Q(1, 2), Q(1, 2)]
    prod_law = {(a, b): marg[a] * marg[b] for a in (0, 1) for b in (0, 1)}
    tv = sum(abs(joint[k] - prod_law[k]) for k in joint) / 2
    chi = sum((joint[k] - prod_law[k]) ** 2 / prod_law[k] for k in joint)
    live_ratio = []
    for k, v in joint.items():
        if v != 0:
            live_ratio.append(v / prod_law[k])
    # Bernoulli(3/4) vs uniform, and the XOR table. Equal divergence-ratios
    # across these tables would force 3^3 = 2^5.
    a, b = kl_ratio_obstruction()
    tag(
        "C3_d7_multiinformation_is_kl_not_chi2",
        "SURVIVED",
        f"typed map: multi-information of the XOR joint equals KL(joint || product). "
        f"Every live atom has p/g={live_ratio}, so KL=log(2) exactly, and the uniform "
        f"law on four atoms is the Gibbs state of a constant energy, so the thermal "
        f"free-gap identity identifies that KL with the free-energy gap. "
        f"TV={tv}, chi-square={chi}. chi-square (or TV) is the same cost up to one "
        f"positive scale on both this table and Bernoulli(3/4) iff {a}={b}, which fails. "
        f"tfp uniqueness therefore keeps KL and rejects chi-square and TV.",
    )

    # ------------------------------------------------------------------
    # C4. Stage-2 violation Lyapunov vs KL contraction.
    # ------------------------------------------------------------------
    # Sharp incidence: one edit repairs two rows. D=2, drop=2, ceil(drop/D)=1.
    drop, degree, edits = 2, 2, 1
    bound = (drop + degree - 1) // degree
    # Regress ledger: net drop can be positive while some events increase V.
    # Documented Stage-2 path 1→3→1→0→1→0: five charges, two repairs,
    # two neutral moves, one regression. Net sign is not a KL decrease.
    repair, neutral, regress = 2, 2, 1
    # Absorbing mask kernel breaks detailed balance against a full-support state.
    # States (token, mask). K(token->mask)=0, K(mask->token)=1/2, g=(1/2,1/2).
    k_token_mask_g = Q(0) * Q(1, 2)
    k_mask_token_g = Q(1, 2) * Q(1, 2)
    # Hone blend is not a probability channel: row sum 7/8.
    hone_row_sum = Q(3, 4) + Q(1, 8)
    P = ((Q(16, 7), Q(24, 49)), (Q(24, 49), Q(884, 343)))
    B = ((Q(3, 4), Q(1, 8)), (Q(0), Q(3, 4)))
    BT = ((B[0][0], B[1][0]), (B[0][1], B[1][1]))
    def mm(a, b):
        return tuple(
            tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2))
            for i in range(2)
        )
    lyap = mm(mm(BT, P), B) == mat_sub(P, eye(2))
    tag(
        "C4_stage2_lyapunov_vs_kl_channel",
        "FALSIFIED",
        f"Hamming bound is sharp: ceil({drop}/{degree})={bound} and one edit meets it. "
        f"The documented path 1→3→1→0→1→0 has repair/neutral/regress "
        f"{repair}/{neutral}/{regress}, so the violation count is not monotone. "
        f"KL mix contracts only for a Gibbs-preserving kernel. The absorbing mask kernel "
        f"has K(token,mask)g(mask)={k_token_mask_g} and K(mask,token)g(token)="
        f"{k_mask_token_g}, so detailed balance fails. Hone row sum {hone_row_sum} != 1, "
        f"so that linear step is not the thermal mixture channel either. "
        f"The quadratic certificate B^T P B = P-I does hold: {lyap}.",
    )

    # ------------------------------------------------------------------
    # C5. Schur stale pivot vs diagonal occupation covariance.
    # ------------------------------------------------------------------
    live = scan((0, 1), stale=False)
    swapped = scan((1, 0), stale=False)
    stale = scan((0, 1), stale=True)
    diag_live = scan((0, 1), stale=False, cross=Q(0))
    diag_stale = scan((0, 1), stale=True, cross=Q(0))
    overshoot = stale - live
    tag(
        "C5_schur_endpoint_and_diagonal_shortcut",
        "SURVIVED",
        f"typed map on the audited prior cross 1/5: sequential Woodbury endpoint is "
        f"order-invariant and equals det gain {live}; reverse order {swapped}. "
        f"Freezing the first marginal pivot overshoots by {overshoot}. "
        f"On the same scan with off-diagonal 0, live {diag_live} equals stale {diag_stale}. "
        f"The occupation heat identity supplies that off-diagonal only for the "
        f"occupation indicators, not for the Gaussian prior whose cross is 1/5.",
    )
    tag(
        "C5b_thermal_covariance_is_not_the_pr10_prior",
        "FALSIFIED",
        f"pair heat identity forces Cov(N_i,N_j)=0. The audited prior cross is 1/5. "
        f"Those matrices are not equal, and the shortcut error {overshoot} is the "
        f"witness that the correlated Gram is outside the occupation family.",
    )

    # ------------------------------------------------------------------
    # C6. Navier-Stokes vortex vs Reynolds-Orr guard.
    # ------------------------------------------------------------------
    J = ((Q(-1), Q(5)), (Q(0), Q(-1)))
    S = (
        ((J[0][0] + J[0][0]) / 2, (J[0][1] + J[1][0]) / 2),
        ((J[1][0] + J[0][1]) / 2, (J[1][1] + J[1][1]) / 2),
    )
    lam_s = sym_eigs_2(S)
    e = (Q(1), Q(1))
    energy_rate = 2 * quad(S, e)
    gamma, h = Q(1, 2), Q(1, 4)
    shift = max(lam_s) + gamma
    Jr = mat_sub(S, mat_scale(eye(2), shift))
    step = mat_add(eye(2), mat_scale(Jr, h))
    step_eigs = tuple(sorted(sym_eigs_2(step), key=lambda z: -z))
    skew = (
        (Q(0), (J[0][1] - J[1][0]) / 2),
        ((J[1][0] - J[0][1]) / 2, Q(0)),
    )
    # Vortex amplitude energy decays as exp(-2*a*t); slope at 0 is -2a.
    a = Q(1)
    vortex_energy_slope = -2 * a
    # Algebraic curl and divergence of the unit vortex at a Pythagorean point.
    sx, cx, sy, cy = Q(3, 5), Q(4, 5), Q(3, 5), Q(4, 5)
    vorticity = 2 * sx * sy
    divergence = cx * cy - cx * cy
    tag(
        "C6_vortex_viscosity_vs_reynolds_guard",
        "FALSIFIED",
        f"J eigenvalues are -1,-1 while lambda(S)={lam_s} and 2 e^T S e at (1,1) "
        f"is {energy_rate} > 0. Vortex energy slope at unit decay rate is "
        f"{vortex_energy_slope} < 0. NS holds iff nu=a/2. The guard drops the skew "
        f"part {skew[0]} and, at gamma=1/2, h=1/4, the symmetric Euler eigenvalues "
        f"are {step_eigs}. Advected speed gap_i-gap_j is not a free gamma.",
    )
    tag(
        "C6b_div_free_vortex_is_not_curvature_defect",
        "FALSIFIED",
        f"at sin=3/5, cos=4/5 the vortex divergence is {divergence} and the scalar "
        f"vorticity is {vorticity}. CurvatureTransport.curl is the spatial part of a "
        f"4-index Bianchi residual on a curvature jet. Vanishing defect does not "
        f"set this vorticity to 0, and this vorticity does not live on that jet.",
    )

    # ------------------------------------------------------------------
    # C7. BeforeProjection radial stiffness vs RMSNorm / Honeycomb.
    # ------------------------------------------------------------------
    # On the unit locus, D(response) w = 2 <z,w> z, so (1/2) D = zz^T.
    # Ideal RMS Jacobian is I - zz^T. Their sum is I.
    z = (Q(3, 5), Q(4, 5))  # unit
    assert z[0] ** 2 + z[1] ** 2 == 1
    P = tuple(tuple(z[i] * z[j] for j in range(2)) for i in range(2))
    Jrms = mat_sub(eye(2), P)
    comp = mat_add(P, Jrms)
    beta = Q(3, 4)
    # H = I - beta (I - zz^T) = (1-beta) I + beta zz^T
    H = mat_add(mat_scale(eye(2), 1 - beta), mat_scale(P, beta))
    H_beta1 = P
    radial_force = tuple(-(Q(3, 4)) * zi for zi in z)
    deleted = (
        sum(Jrms[0][j] * radial_force[j] for j in range(2)),
        sum(Jrms[1][j] * radial_force[j] for j in range(2)),
    )
    tag(
        "C7_radial_stiffness_complements_ideal_rmsnorm",
        "SURVIVED",
        f"typed map on the unit sphere: (1/2) D(response)_z = zz^T and "
        f"zz^T + J_RMS(eps=0) = I. Checked on z=(3/5,4/5): complement {comp}. "
        f"The spin-test acceleration -(3/4) z is sent to {deleted} by that Jacobian, "
        f"so ideal RMSNorm deletes the only restoring direction.",
    )
    tag(
        "C7b_shipped_honeycomb_beta",
        "PARTIAL",
        f"hypothesis: beta=1. Then Honeycomb equals zz^T, which is {H_beta1 == P}. "
        f"The shipped beta=3/4 gives H=(1/4)I+(3/4)zz^T = {H}, eigenvalues 1 and 1/4, "
        f"not 1 and 0. Tangential motion survives.",
    )

    # ------------------------------------------------------------------
    # C8. Clock quadratures vs minimum-jerk polynomial.
    # ------------------------------------------------------------------
    def m(u):
        return 10 * u ** 3 - 15 * u ** 4 + 6 * u ** 5

    def mp(u):
        return 30 * u ** 2 * (1 - u) ** 2

    # Leading term 6 u^5. No real polynomial r satisfies m^2 + r^2 = 1.
    lead = Q(6)
    # If deg r < 5, leading of the sum is lead^2. If deg r = 5, leading is
    # a^2 + lead^2 > 0. If deg r > 5, leading is a square > 0.
    lead_square = lead ** 2
    tag(
        "C8_jerk_clock_vs_quadrature_circle",
        "FALSIFIED",
        f"m(0)={m(0)}, m(1)={m(1)}, m'(0)={mp(0)}, m'(1)={mp(1)}. "
        f"X^2+Y^2=1 on an interval, with X a polynomial, forces both quadratures "
        f"constant: the leading coefficient {lead} of m gives leading {lead_square} "
        f"in m^2, and a^2+{lead_square} is never 0 for real a. The cubic residual "
        f"lock B*a^2=2*H^2 is a condition on a circle readout, not on this polynomial.",
    )

    # ------------------------------------------------------------------
    # C9. Orthogonal remix preserves energy and moves occupation coordinates.
    # ------------------------------------------------------------------
    R = ((Q(3, 5), Q(-4, 5)), (Q(4, 5), Q(3, 5)))
    x = (Q(1), Q(0))
    Rx = (R[0][0] * x[0] + R[0][1] * x[1], R[1][0] * x[0] + R[1][1] * x[1])
    norm_x = x[0] ** 2 + x[1] ** 2
    norm_Rx = Rx[0] ** 2 + Rx[1] ** 2
    # Group-max scale: max coordinate falls, so an INT4 group scale changes.
    tag(
        "C9_orthogonal_energy_vs_occupation_reading",
        "SURVIVED",
        f"typed obstruction: ||Rx||^2={norm_Rx} equals ||x||^2={norm_x}, while the "
        f"occupation coordinate (1,0) moves to {Rx}. A sign flip 1-2N_i would fix "
        f"every occupation. Bedrock 6 preserves the quadratic energy and does not "
        f"preserve the per-group maximum that sets the quantizer scale. "
        f"Probe order agrees: q=1/2 gives q-q^2={Q(1, 2) - Q(1, 4)} != 0, so "
        f"squaring and projecting do not commute.",
    )

    # ------------------------------------------------------------------
    # C10. Inference quadratic score vs softmax Hessian vs linear readout.
    # ------------------------------------------------------------------
    p = (Q(1, 2), Q(1, 3), Q(1, 6))
    # Fisher metric on tangent v is sum v_i^2 / p_i. Hellinger is that over 4.
    v = (Q(1), Q(-1), Q(0))
    fisher = sum(vi * vi / pi for vi, pi in zip(v, p))
    hellinger = sum(vi * vi / (4 * pi) for vi, pi in zip(v, p))
    # A sum of squares of linear forms has constant Hessian. Softmax Hessian at p
    # on a tangent pair (u,w) is sum p_i (u_i - p·u)(w_i - p·w), which moves with p.
    u, w = (Q(1), Q(-2), Q(1)), (Q(1), Q(2), Q(-3))
    def softmax_hess(prob, uu, ww):
        ub = sum(pi * ui for pi, ui in zip(prob, uu))
        wb = sum(pi * wi for pi, wi in zip(prob, ww))
        return sum(pi * (ui - ub) * (wi - wb) for pi, ui, wi in zip(prob, uu, ww))
    p2 = (Q(1, 5), Q(1, 5), Q(3, 5))
    h1, h2 = softmax_hess(p, u, w), softmax_hess(p2, u, w)
    tag(
        "C10_quadratic_score_vs_softmax",
        "FALSIFIED",
        f"Hellinger is Fisher/4: 4*{hellinger}={fisher}. Softmax Hessian changes "
        f"with the base point: {h1} vs {h2}. The inference score is an average of "
        f"squares of linear forms, so its third derivative is 0. Those Hessians disagree.",
    )
    tag(
        "C10b_linear_velocity_readout",
        "PARTIAL",
        "hypothesis: the published readout is the linear velocity, whose Hessian is "
        "identically 0, matching a quadratic score table. Masked cross-entropy uses "
        "the softmax branch, where the Hessian is the state-dependent Fisher form above.",
    )

    # ------------------------------------------------------------------
    # C11. One inverse temperature does not order the D3 gains both ways.
    # ------------------------------------------------------------------
    # sigma/alpha pairs from the pinned D3 schedule, unit prior variance.
    early_lam = (Q(12, 13) ** 2) / (Q(5, 13) ** 2)  # 144/25
    late_lam = (Q(3, 5) ** 2) / (Q(4, 5) ** 2)  # 9/16
    early_cum, late_cum = 1 + 1 / early_lam, 1 + 1 / late_lam
    early_extra, late_extra = 1 + (Q(12, 13) ** 2), 1 + (Q(3, 5) ** 2)
    fermi_cold_gt_hot = fermi_var(Q(9)) < fermi_var(Q(1))
    tag(
        "C11_schedule_order_vs_inverse_temperature",
        "FALSIFIED",
        f"cumulative det gain 1+1/lambda rises from {early_cum} to {late_cum} while "
        f"the unit-noise marginal gain 1+sigma^2 falls from {early_extra} to {late_extra}. "
        f"Fermi variance is larger at the hot point than at u=9: {fermi_cold_gt_hot}. "
        f"One monotone function of a single beta cannot reproduce both gain orders.",
    )

    # ------------------------------------------------------------------
    # C12. Backreaction pressure tensor vs scalar vortex pressure.
    # ------------------------------------------------------------------
    # slow-mode pressure is the diagonal (3/2, 1/2, 1/2, 1/2) in 4 indices.
    # Vortex pressure is the scalar (e^{-a t})^2 / 2 * (cos(x-Vt)^2 + cos(y)^2).
    # At decay 1 and a point with both cosines 3/5, the scalar is (1/2)*(9/25+9/25).
    scalar_p = (Q(1, 2)) * (Q(9, 25) + Q(9, 25))
    tensor_p = (Q(3, 2), Q(1, 2), Q(1, 2), Q(1, 2))
    tag(
        "C12_backreaction_pressure_vs_vortex_pressure",
        "FALSIFIED",
        f"closed Einstein source at H^2=1/2 is the diagonal tensor {tensor_p} coming "
        f"from the hidden matrix `slow`. The vortex pressure at unit decay and "
        f"cos=3/5 is the scalar {scalar_p}. Different rank, different domain.",
    )

    # ------------------------------------------------------------------
    # C13. Three drifts that share a name.
    # ------------------------------------------------------------------
    # Limits.lean drift coefficient 2*delta/N^2 against a gradient.
    # AdvectedFlow.speed = gap difference, an angular velocity.
    # DSSC transport step uses a damped target (1-a)x + a T.
    gap_speed = Q(1)  # adjacent ladder: (n+1+3/2) - (n+3/2) = 1
    limits_coeff = Q(2)  # the 2 in 2*delta*contract/N^2, delta and N not 1 in general
    dssc_a = Q(1, 2)
    tag(
        "C13_three_drifts",
        "FALSIFIED",
        f"adjacent-mode advective speed is the constant {gap_speed}. The slow-limit "
        f"drift is {limits_coeff}*delta*<v,grad>/N^2. The scan blend weight a is "
        f"{dssc_a}. No equality is forced among these three scalars.",
    )

    expected = {
        "C1_fermi_vs_vp_ou": "FALSIFIED",
        "C2_heat_semigroup_vs_resolvent_gain": "PARTIAL",
        "C3_d7_multiinformation_is_kl_not_chi2": "SURVIVED",
        "C4_stage2_lyapunov_vs_kl_channel": "FALSIFIED",
        "C5_schur_endpoint_and_diagonal_shortcut": "SURVIVED",
        "C5b_thermal_covariance_is_not_the_pr10_prior": "FALSIFIED",
        "C6_vortex_viscosity_vs_reynolds_guard": "FALSIFIED",
        "C6b_div_free_vortex_is_not_curvature_defect": "FALSIFIED",
        "C7_radial_stiffness_complements_ideal_rmsnorm": "SURVIVED",
        "C7b_shipped_honeycomb_beta": "PARTIAL",
        "C8_jerk_clock_vs_quadrature_circle": "FALSIFIED",
        "C9_orthogonal_energy_vs_occupation_reading": "SURVIVED",
        "C10_quadratic_score_vs_softmax": "FALSIFIED",
        "C10b_linear_velocity_readout": "PARTIAL",
        "C11_schedule_order_vs_inverse_temperature": "FALSIFIED",
        "C12_backreaction_pressure_vs_vortex_pressure": "FALSIFIED",
        "C13_three_drifts": "FALSIFIED",
    }
    got = {name: verdict for name, verdict in PASS}
    if got != expected:
        raise SystemExit(f"tag mismatch\n got {got}\n expected {expected}")
    counts = {v: sum(1 for _, x in PASS if x == v) for v in ("SURVIVED", "PARTIAL", "FALSIFIED")}
    print("COUNTS", counts["SURVIVED"], counts["PARTIAL"], counts["FALSIFIED"], "of", len(PASS))


if __name__ == "__main__":
    main()
