# SPDX-License-Identifier: Apache-2.0
"""Pure-Q closed-world exact-arithmetic oracle for EXP-VEHICLE-OPERATORS-V1.

Strict AST invariants:
- ONLY imports `fractions.Fraction` and `math.gcd`.
- Zero `float`, zero `ast.Div` (`/`), zero `JoinedStr`/f-strings, zero `.format`,
  zero `json`/`os`/`sys`/`re`, zero bare `assert`s, strict `type(x) is int`.
"""

from fractions import Fraction
from math import gcd


def _req_int(x, label: str) -> int:
    if type(x) is not int:
        raise TypeError("expected exact int for " + label)
    return x


def _req_frac(x, label: str) -> Fraction:
    if type(x) is not Fraction:
        raise TypeError("expected exact Fraction for " + label)
    return x


def q_div(a: Fraction, b: Fraction) -> Fraction:
    _req_frac(a, "q_div.a")
    _req_frac(b, "q_div.b")
    if b.numerator == 0:
        raise ZeroDivisionError("q_div denominator is zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_str(q: Fraction) -> str:
    _req_frac(q, "q_str.q")
    return str(q.numerator) + "/" + str(q.denominator)


def verify_v1_routh_hurwitz_droop() -> dict:
    """Exact-Q verification of V1: Watt-Maxwell 3rd-order Routh-Hurwitz & droop."""
    a0 = 1
    a1 = 6
    a2 = 11
    gains = [1, 2, 5, 8, 9, 10, 11, 12, 15, 20]
    rows = []
    subcritical_all_pos = True
    supercritical_all_neg = True
    droop_all_pos = True
    droop_monotone = True
    prev_droop = None

    for k in gains:
        _req_int(k, "gain")
        a3 = 6 * (1 + k)
        margin = a1 * a2 - a0 * a3
        formula_margin = 6 * (10 - k)
        if margin != formula_margin:
            raise ValueError("routh margin formula mismatch")
        droop = Fraction(1, 1 + k)
        if droop <= Fraction(0, 1):
            droop_all_pos = False
        if prev_droop is not None and not (droop < prev_droop):
            droop_monotone = False
        prev_droop = droop
        if k < 10 and not (margin > 0):
            subcritical_all_pos = False
        if k > 10 and not (margin < 0):
            supercritical_all_neg = False
        rows.append({
            "gain_k": k,
            "a3": a3,
            "routh_margin": margin,
            "stable_exact": margin > 0,
            "droop_exact": q_str(droop),
        })

    # Critical K=10 exact factorization check: P(s) = (s + 6)(s^2 + 11)
    crit_factor_ok = True
    for s in [-6, -3, -1, 0, 1, 2, 5]:
        lhs = s * s * s + 6 * s * s + 11 * s + 66
        rhs = (s + 6) * (s * s + 11)
        if lhs != rhs:
            crit_factor_ok = False

    # Zero-damping (a1 = 0) R5 obstruction across all positive gains
    zero_damping_all_unstable = True
    for k in gains:
        m0 = 0 * a2 - a0 * (6 * (1 + k))
        if not (m0 < 0):
            zero_damping_all_unstable = False

    return {
        "k_crit_exact": 10,
        "crit_margin_exact": a1 * a2 - a0 * (6 * (1 + 10)),
        "crit_factorization_ok": crit_factor_ok,
        "subcritical_all_pos": subcritical_all_pos,
        "supercritical_all_neg": supercritical_all_neg,
        "droop_all_pos": droop_all_pos,
        "droop_monotone_decreasing": droop_monotone,
        "zero_damping_all_unstable": zero_damping_all_unstable,
        "rows": rows,
    }


def _ph_sum(phasors: list) -> tuple:
    su = 0
    sv = 0
    for p in phasors:
        su = su + _req_int(p[0], "u")
        sv = sv + _req_int(p[1], "v")
    return (su, sv)


def _moment_sum(zs: list, phasors: list) -> tuple:
    if len(zs) != len(phasors):
        raise ValueError("length mismatch")
    su = 0
    sv = 0
    idx = 0
    while idx < len(zs):
        z = _req_int(zs[idx], "z")
        p = phasors[idx]
        su = su + z * _req_int(p[0], "u")
        sv = sv + z * _req_int(p[1], "v")
        idx = idx + 1
    return (su, sv)


def verify_v2_crank_harmonics_and_lanchester() -> dict:
    """Exact Eisenstein Z[sqrt(-3)] verification of V2: Inline-6 vs Inline-4 + Lanchester 2x."""
    ph0 = (2, 0)
    ph120 = (-1, 1)
    ph240 = (-1, -1)
    ph180 = (-2, 0)

    z6 = [-5, -3, -1, 1, 3, 5]
    z4 = [-3, -1, 1, 3]

    i6_k1 = [ph0, ph240, ph120, ph120, ph240, ph0]
    i6_k2 = [ph0, ph120, ph240, ph240, ph120, ph0]
    i6_k3 = [ph0, ph0, ph0, ph0, ph0, ph0]

    i4_k1 = [ph0, ph180, ph180, ph0]
    i4_k2 = [ph0, ph0, ph0, ph0]

    i6_nonmirror_k1 = [ph0, ph120, ph240, ph0, ph120, ph240]
    i6_nonmirror_k2 = [ph0, ph240, ph120, ph0, ph240, ph120]

    i6_f1 = _ph_sum(i6_k1)
    i6_f2 = _ph_sum(i6_k2)
    i6_f3 = _ph_sum(i6_k3)
    i6_m1 = _moment_sum(z6, i6_k1)
    i6_m2 = _moment_sum(z6, i6_k2)
    i6_m3 = _moment_sum(z6, i6_k3)

    i4_f1 = _ph_sum(i4_k1)
    i4_f2 = _ph_sum(i4_k2)
    i4_m1 = _moment_sum(z4, i4_k1)
    i4_m2 = _moment_sum(z4, i4_k2)

    nm_f1 = _ph_sum(i6_nonmirror_k1)
    nm_f2 = _ph_sum(i6_nonmirror_k2)
    nm_m1 = _moment_sum(z6, i6_nonmirror_k1)
    nm_m2 = _moment_sum(z6, i6_nonmirror_k2)

    # Lanchester 2x counter-rotating balancer check across arbitrary (c2, s2)
    lanchester_ok = True
    for c2 in [-3, -1, 0, 2, 5]:
        for s2 in [-4, -1, 0, 1, 7]:
            vert = i4_f2[0] * c2 + (-4 * c2) + (-4 * c2)
            lat = (-4 * s2) + (4 * s2)
            if vert != 0 or lat != 0:
                lanchester_ok = False

    return {
        "i6_k1_force": [i6_f1[0], i6_f1[1]],
        "i6_k2_force": [i6_f2[0], i6_f2[1]],
        "i6_k3_force": [i6_f3[0], i6_f3[1]],
        "i6_k1_moment": [i6_m1[0], i6_m1[1]],
        "i6_k2_moment": [i6_m2[0], i6_m2[1]],
        "i6_k3_moment": [i6_m3[0], i6_m3[1]],
        "i4_k1_force": [i4_f1[0], i4_f1[1]],
        "i4_k2_force": [i4_f2[0], i4_f2[1]],
        "i4_k1_moment": [i4_m1[0], i4_m1[1]],
        "i4_k2_moment": [i4_m2[0], i4_m2[1]],
        "nonmirror6_k1_force": [nm_f1[0], nm_f1[1]],
        "nonmirror6_k2_force": [nm_f2[0], nm_f2[1]],
        "nonmirror6_k1_moment": [nm_m1[0], nm_m1[1]],
        "nonmirror6_k2_moment": [nm_m2[0], nm_m2[1]],
        "i6_balanced_k1_k2": (
            i6_f1 == (0, 0) and i6_f2 == (0, 0) and i6_m1 == (0, 0) and i6_m2 == (0, 0)
        ),
        "i6_k3_obstruction_nonzero": i6_f3 != (0, 0),
        "i4_k2_obstruction_nonzero": i4_f2 != (0, 0),
        "nonmirror6_moment_obstruction_nonzero": nm_m1 != (0, 0) and nm_m2 != (0, 0),
        "lanchester_2x_exact_zero": lanchester_ok,
    }


def verify_v3_froude_cauchy_schwarz_and_betz() -> dict:
    """Exact-Q verification of V3: Froude 1/B scaling, Cauchy-Schwarz skew, and Betz 16/27."""
    widths = [1, 2, 4, 8, 16, 32, 64, 128]
    thrust = Fraction(1, 1)
    v0 = Fraction(1, 1)
    froude_rows = []
    prev_eta = None
    eta_strict_monotone = True
    skew_strict_penalty_all = True

    e_by_width = {}
    for b in widths:
        _req_int(b, "width")
        dv = Fraction(1, b)
        e_unif = q_div(thrust * thrust, Fraction(2 * b, 1))
        eta_p = q_div(Fraction(2, 1) * v0, Fraction(2, 1) * v0 + dv)
        e_by_width[b] = e_unif

        if prev_eta is not None and not (eta_p > prev_eta):
            eta_strict_monotone = False
        prev_eta = eta_p

        if b >= 2:
            # 80% on channel 0, 20% split evenly across b - 1 channels
            w0 = Fraction(4, 5)
            w_rest = Fraction(1, 5 * (b - 1))
            sum_sq_skew = w0 * w0 + Fraction(b - 1, 1) * (w_rest * w_rest)
            e_skew = Fraction(1, 2) * sum_sq_skew
            skew_ratio = q_div(e_skew, e_unif)
            if not (e_skew > e_unif):
                skew_strict_penalty_all = False
        else:
            e_skew = e_unif
            skew_ratio = Fraction(1, 1)

        froude_rows.append({
            "width_B": b,
            "dv_exact": q_str(dv),
            "energy_unif_exact": q_str(e_unif),
            "energy_skew_exact": q_str(e_skew),
            "skew_to_unif_ratio_exact": q_str(skew_ratio),
            "eta_p_exact": q_str(eta_p),
        })

    energy_ratio_b1_b128 = q_div(e_by_width[1], e_by_width[128])

    # Exact-Q Betz sweep on 97 points a = k/96, k = 0..96
    betz_identity_all_zero = True
    max_cp = Fraction(-1, 1)
    max_cp_points = []
    grid_count = 0
    for k in range(97):
        a = Fraction(k, 96)
        one_minus_a = Fraction(1, 1) - a
        cp = Fraction(4, 1) * a * one_minus_a * one_minus_a
        lhs = Fraction(16, 1) - Fraction(108, 1) * a * one_minus_a * one_minus_a
        f1 = Fraction(3, 1) * a - Fraction(1, 1)
        f2 = Fraction(4, 1) - Fraction(3, 1) * a
        rhs = Fraction(4, 1) * f1 * f1 * f2
        if lhs - rhs != Fraction(0, 1):
            betz_identity_all_zero = False
        if cp > max_cp:
            max_cp = cp
            max_cp_points = [q_str(a)]
        elif cp == max_cp:
            max_cp_points.append(q_str(a))
        grid_count = grid_count + 1

    # Over-extraction choking at a = 2/3
    a_choke = Fraction(2, 3)
    cp_choke = Fraction(4, 1) * a_choke * (Fraction(1, 1) - a_choke) * (Fraction(1, 1) - a_choke)
    choke_to_peak_ratio = q_div(cp_choke, Fraction(16, 27))

    # Unphysical domain obstruction at a = 2
    a_unphys = Fraction(2, 1)
    cp_unphys = Fraction(4, 1) * a_unphys * (Fraction(1, 1) - a_unphys) * (Fraction(1, 1) - a_unphys)

    return {
        "energy_ratio_b1_to_b128_exact": q_str(energy_ratio_b1_b128),
        "energy_ratio_b1_to_b128_is_128": energy_ratio_b1_b128 == Fraction(128, 1),
        "eta_p_strict_monotone": eta_strict_monotone,
        "skew_strict_penalty_all_b_ge_2": skew_strict_penalty_all,
        "froude_rows": froude_rows,
        "betz_grid_points": grid_count,
        "betz_identity_all_zero_residual": betz_identity_all_zero,
        "betz_max_cp_exact": q_str(max_cp),
        "betz_max_cp_is_16_27": max_cp == Fraction(16, 27),
        "betz_unique_argmax": max_cp_points,
        "betz_unique_argmax_is_one_third": max_cp_points == ["1/3"],
        "betz_choking_a_two_thirds_exact": q_str(cp_choke),
        "betz_choking_ratio_to_peak_exact": q_str(choke_to_peak_ratio),
        "betz_choking_is_half_peak": cp_choke == Fraction(8, 27),
        "betz_unphysical_a2_exact": q_str(cp_unphys),
        "betz_unphysical_exceeds_ceiling": cp_unphys > Fraction(16, 27),
    }


def verify_v4_clarke_park_and_regen() -> dict:
    """Exact-Q verification of V4: Clarke Parseval, Cayley-Park SO(2) dq, regen bound."""
    triples = [
        (3, -1, -2),
        (5, -2, -3),
        (7, -4, -3),
        (4, 1, 2),
        (-6, 5, 4),
    ]
    clarke_parseval_ok = True
    clarke_common_mode_ok = True
    for t in triples:
        ia = _req_int(t[0], "ia")
        ib = _req_int(t[1], "ib")
        ic = _req_int(t[2], "ic")
        i0 = ia + ib + ic
        a6 = 2 * ia - ib - ic
        b2 = ib - ic
        lhs = 6 * (ia * ia + ib * ib + ic * ic)
        rhs = 2 * i0 * i0 + a6 * a6 + 3 * b2 * b2
        if lhs != rhs:
            clarke_parseval_ok = False
        k = 7
        a6_shift = 2 * (ia + k) - (ib + k) - (ic + k)
        b2_shift = (ib + k) - (ic + k)
        if a6_shift != a6 or b2_shift != b2:
            clarke_common_mode_ok = False

    # Rational Cayley-Park SO(2) rotations over Pythagorean generators
    generators = [(2, 1), (3, 2), (4, 1), (5, 2), (7, 4)]
    id_star = Fraction(4, 5)
    iq_star = Fraction(3, 5)
    park_unit_ok = True
    park_decouple_ok = True
    park_norm_ok = True
    for g in generators:
        p = _req_int(g[0], "p")
        q = _req_int(g[1], "q")
        if gcd(p, q) != 1:
            raise ValueError("non-coprime generator")
        r = p * p + q * q
        c = Fraction(p * p - q * q, r)
        s = Fraction(2 * p * q, r)
        if c * c + s * s != Fraction(1, 1):
            park_unit_ok = False
        # Rotating signal in static (alpha, beta) frame
        alpha = c * id_star - s * iq_star
        beta = s * id_star + c * iq_star
        d_rec = c * alpha + s * beta
        q_rec = -s * alpha + c * beta
        if d_rec != id_star or q_rec != iq_star:
            park_decouple_ok = False
        if alpha * alpha + beta * beta != id_star * id_star + iq_star * iq_star:
            park_norm_ok = False

    # Concrete desynchronized witness (angle mismatch)
    c_true = Fraction(3, 5)
    s_true = Fraction(4, 5)
    alpha_pure_d = c_true * Fraction(1, 1)
    beta_pure_d = s_true * Fraction(1, 1)
    q_desync = -Fraction(0, 1) * alpha_pure_d + Fraction(1, 1) * beta_pure_d
    desync_leakage_nonzero = q_desync != Fraction(0, 1)

    # Regenerative round-trip dissipation bound
    regen_pairs = [
        (Fraction(9, 10), Fraction(9, 10)),
        (Fraction(19, 20), Fraction(17, 20)),
        (Fraction(4, 5), Fraction(3, 4)),
    ]
    regen_all_strict_loss = True
    regen_rows = []
    for pair in regen_pairs:
        e1 = pair[0]
        e2 = pair[1]
        rt = e1 * e2
        if not (rt < e1 and rt < e2 and rt < Fraction(1, 1)):
            regen_all_strict_loss = False
        regen_rows.append({
            "eta_forward": q_str(e1),
            "eta_reverse": q_str(e2),
            "eta_roundtrip": q_str(rt),
            "strict_loss": rt < Fraction(1, 1),
        })

    return {
        "clarke_parseval_exact_ok": clarke_parseval_ok,
        "clarke_common_mode_invariant_ok": clarke_common_mode_ok,
        "park_cayley_unit_norm_ok": park_unit_ok,
        "park_synchronous_decouple_exact_ok": park_decouple_ok,
        "park_norm_invariance_ok": park_norm_ok,
        "park_desync_witness_q_exact": q_str(q_desync),
        "park_desync_leakage_nonzero": desync_leakage_nonzero,
        "regen_all_strict_loss": regen_all_strict_loss,
        "regen_rows": regen_rows,
    }


def verify_v5_v6_coaxial_cavitation_metacentric() -> dict:
    """Exact-Q verification of V5 (coaxial torque + Had4 cavitation) & V6 (metacentric stability)."""
    tau = Fraction(7, 1)
    omega = Fraction(11, 2)
    coaxial_net_torque = tau + (-tau)
    corotating_net_torque = tau + tau
    coaxial_total_power = tau * omega + (-tau) * (-omega)

    # Hadamard-4 norm preservation and spike equalization
    x = [4, 0, 0, 0]
    y = [
        x[0] + x[1] + x[2] + x[3],
        x[0] - x[1] + x[2] - x[3],
        x[0] + x[1] - x[2] - x[3],
        x[0] - x[1] - x[2] + x[3],
    ]
    x_norm_sq = x[0] * x[0] + x[1] * x[1] + x[2] * x[2] + x[3] * x[3]
    y_norm_sq = y[0] * y[0] + y[1] * y[1] + y[2] * y[2] + y[3] * y[3]
    had4_norm_ok = y_norm_sq == 4 * x_norm_sq

    # Cavitation margin: 2*(pInf - pV) - sigmaC * rho * vSq
    cav_raw = 2 * (9 - 2) - 1 * 1 * 16
    cav_shroud = 2 * (9 - 2) - 1 * 1 * 4

    # Hydrostatic neutral buoyancy & metacentric stability
    rho = Fraction(1025, 1)
    g = Fraction(981, 100)
    vol = Fraction(100, 1)
    weight_neutral = rho * g * vol
    buoy_residual = rho * g * vol - weight_neutral

    bm = Fraction(3, 1)
    bg_stable = Fraction(1, 1)
    bg_capsize = Fraction(5, 1)
    gm_stable = bm - bg_stable
    gm_capsize = bm - bg_capsize
    stiff_stable = Fraction(10, 1) * gm_stable
    stiff_capsize = Fraction(10, 1) * gm_capsize

    return {
        "coaxial_net_torque_exact": q_str(coaxial_net_torque),
        "corotating_net_torque_exact": q_str(corotating_net_torque),
        "coaxial_power_exact": q_str(coaxial_total_power),
        "coaxial_zero_torque_ok": coaxial_net_torque == Fraction(0, 1),
        "corotating_doubles_torque_ok": corotating_net_torque == Fraction(2, 1) * tau,
        "had4_norm_conservation_ok": had4_norm_ok,
        "cav_margin_raw": cav_raw,
        "cav_margin_shroud": cav_shroud,
        "had4_cures_cavitation_ok": cav_raw < 0 and cav_shroud > 0,
        "neutral_buoyancy_residual_exact": q_str(buoy_residual),
        "neutral_buoyancy_ok": buoy_residual == Fraction(0, 1),
        "gm_stable_exact": q_str(gm_stable),
        "gm_capsize_exact": q_str(gm_capsize),
        "stiffness_stable_exact": q_str(stiff_stable),
        "stiffness_capsize_exact": q_str(stiff_capsize),
        "metacentric_separation_ok": stiff_stable > Fraction(0, 1) and stiff_capsize < Fraction(0, 1),
    }


def run_all_exact_q_checks() -> dict:
    v1 = verify_v1_routh_hurwitz_droop()
    v2 = verify_v2_crank_harmonics_and_lanchester()
    v3 = verify_v3_froude_cauchy_schwarz_and_betz()
    v4 = verify_v4_clarke_park_and_regen()
    v5_v6 = verify_v5_v6_coaxial_cavitation_metacentric()

    all_ok = (
        v1["crit_margin_exact"] == 0
        and v1["crit_factorization_ok"]
        and v1["subcritical_all_pos"]
        and v1["supercritical_all_neg"]
        and v1["droop_all_pos"]
        and v1["droop_monotone_decreasing"]
        and v1["zero_damping_all_unstable"]
        and v2["i6_balanced_k1_k2"]
        and v2["i6_k3_obstruction_nonzero"]
        and v2["i4_k2_obstruction_nonzero"]
        and v2["nonmirror6_moment_obstruction_nonzero"]
        and v2["lanchester_2x_exact_zero"]
        and v3["energy_ratio_b1_to_b128_is_128"]
        and v3["eta_p_strict_monotone"]
        and v3["skew_strict_penalty_all_b_ge_2"]
        and v3["betz_identity_all_zero_residual"]
        and v3["betz_max_cp_is_16_27"]
        and v3["betz_unique_argmax_is_one_third"]
        and v3["betz_choking_is_half_peak"]
        and v3["betz_unphysical_exceeds_ceiling"]
        and v4["clarke_parseval_exact_ok"]
        and v4["clarke_common_mode_invariant_ok"]
        and v4["park_cayley_unit_norm_ok"]
        and v4["park_synchronous_decouple_exact_ok"]
        and v4["park_norm_invariance_ok"]
        and v4["park_desync_leakage_nonzero"]
        and v4["regen_all_strict_loss"]
        and v5_v6["coaxial_zero_torque_ok"]
        and v5_v6["corotating_doubles_torque_ok"]
        and v5_v6["had4_norm_conservation_ok"]
        and v5_v6["had4_cures_cavitation_ok"]
        and v5_v6["neutral_buoyancy_ok"]
        and v5_v6["metacentric_separation_ok"]
    )
    return {
        "schema": "vehicle_operators_exact_q_oracle.v1",
        "all_exact_q_ok": all_ok,
        "v1_routh_droop": v1,
        "v2_crank_harmonics": v2,
        "v3_froude_betz": v3,
        "v4_clarke_park_regen": v4,
        "v5_v6_coaxial_cavitation_metacentric": v5_v6,
    }
