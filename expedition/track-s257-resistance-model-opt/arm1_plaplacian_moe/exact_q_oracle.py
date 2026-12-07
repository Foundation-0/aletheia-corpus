"""Exact-Q (fractions.Fraction) oracle for EXP-Q125 Arm 1.

Pure rational arithmetic ONLY (zero floating-point operations, zero math imports,
zero bare asserts). Verifies exact conservation, monotonicity, energy reduction,
R5 pressure-inversion failure, and Physarum conductance dynamics.
"""
from __future__ import annotations

from fractions import Fraction


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _abs_q(x: Fraction) -> Fraction:
    return -x if x < 0 else x


def _frac_to_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def _p3_dissipation(u: list[Fraction]) -> Fraction:
    """Exact p=3 Laplacian routing dissipation Phi_3(u) = sum_e u_e^3."""
    total = Fraction(0, 1)
    for val in u:
        total += val * val * val
    return total


def _p3_resistance_potential(u: list[Fraction], c: Fraction) -> Fraction:
    """Exact potential E_3(u) = sum_e (u_e + (c/3) * u_e^3) whose gradient is 1 + c*u_e^2."""
    total = Fraction(0, 1)
    third = Fraction(1, 3)
    for val in u:
        total += val + c * third * val * val * val
    return total


def _turbulent_step(
    u: list[Fraction],
    affinities: list[Fraction],
    c: Fraction,
    damping: Fraction,
    invert: bool,
) -> list[Fraction]:
    """Single exact-Q damped routing step under R_e(u) = 1 + c * u_e^2 (or R5 inverted)."""
    scores: list[Fraction] = []
    denom = Fraction(0, 1)
    one = Fraction(1, 1)
    for u_e, a_e in zip(u, affinities):
        r_e = one + c * u_e * u_e
        g_e = a_e * r_e if invert else a_e / r_e
        scores.append(g_e)
        denom += g_e
    _require(denom > 0, "Total conductance must be strictly positive")
    one_minus_h = one - damping
    next_u: list[Fraction] = []
    for u_e, g_e in zip(u, scores):
        q_e = g_e / denom
        next_u.append(one_minus_h * u_e + damping * q_e)
    return next_u


def verify_turbulent_p3_relaxation() -> dict:
    """Theorem Q1a: Exact-Q turbulent p=3 back-pressure strictly lowers max overload & Phi_3 energy,
    while R5 inverted pressure strictly increases both."""
    one = Fraction(1, 1)
    cases = [
        (
            "E4_congested_uniform_affinity",
            [Fraction(7, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)],
            [one, one, one, one],
            Fraction(16, 1),
            Fraction(1, 4),
            4,
        ),
        (
            "E8_congested_uniform_affinity",
            [Fraction(5, 8)] + [Fraction(3, 56)] * 7,
            [one] * 8,
            Fraction(64, 1),
            Fraction(1, 4),
            4,
        ),
        (
            "E4_congested_heterogeneous_affinity",
            [Fraction(11, 20), Fraction(5, 20), Fraction(2, 20), Fraction(2, 20)],
            [Fraction(5, 4), Fraction(6, 5), Fraction(1, 1), Fraction(4, 5)],
            Fraction(16, 1),
            Fraction(1, 4),
            2,
        ),
    ]

    case_reports: list[dict] = []
    all_passed = True

    for name, u0, affinities, c_val, h_val, steps in cases:
        _require(sum(u0, Fraction(0, 1)) == one, f"{name}: initial u0 not on simplex")
        init_max = max(u0)
        init_phi3 = _p3_dissipation(u0)
        init_pot = _p3_resistance_potential(u0, c_val)

        # Forward turbulent back-pressure trajectory
        u_cur = list(u0)
        simplex_exact = True
        monotone_max = True
        monotone_phi3 = True
        prev_max = init_max
        prev_phi3 = init_phi3
        for _ in range(steps):
            u_cur = _turbulent_step(u_cur, affinities, c_val, h_val, invert=False)
            if sum(u_cur, Fraction(0, 1)) != one:
                simplex_exact = False
            cur_max = max(u_cur)
            cur_phi3 = _p3_dissipation(u_cur)
            if cur_max > prev_max:
                monotone_max = False
            if cur_phi3 > prev_phi3:
                monotone_phi3 = False
            prev_max = cur_max
            prev_phi3 = cur_phi3

        final_max = max(u_cur)
        final_phi3 = _p3_dissipation(u_cur)
        final_pot = _p3_resistance_potential(u_cur, c_val)

        # R5 inverted pressure trajectory (anti-dissipative positive feedback)
        u_inv = list(u0)
        inv_simplex_exact = True
        for _ in range(steps):
            u_inv = _turbulent_step(u_inv, affinities, c_val, h_val, invert=True)
            if sum(u_inv, Fraction(0, 1)) != one:
                inv_simplex_exact = False
        inv_max = max(u_inv)
        inv_phi3 = _p3_dissipation(u_inv)

        passed = (
            simplex_exact
            and inv_simplex_exact
            and monotone_max
            and monotone_phi3
            and (final_max < init_max)
            and (final_phi3 < init_phi3)
            and (final_pot < init_pot)
            and (inv_max > init_max)
            and (inv_phi3 > init_phi3)
        )
        if not passed:
            all_passed = False

        case_reports.append(
            {
                "case": name,
                "n_experts": len(u0),
                "c_exact": _frac_to_str(c_val),
                "damping_exact": _frac_to_str(h_val),
                "steps": steps,
                "simplex_exact": simplex_exact,
                "inv_simplex_exact": inv_simplex_exact,
                "monotone_max_decrease": monotone_max,
                "monotone_phi3_decrease": monotone_phi3,
                "init_max_load": _frac_to_str(init_max),
                "final_max_load": _frac_to_str(final_max),
                "r5_inverted_max_load": _frac_to_str(inv_max),
                "init_phi3": _frac_to_str(init_phi3),
                "final_phi3": _frac_to_str(final_phi3),
                "r5_inverted_phi3": _frac_to_str(inv_phi3),
                "strict_overload_reduced": final_max < init_max,
                "strict_phi3_reduced": final_phi3 < init_phi3,
                "strict_potential_reduced": final_pot < init_pot,
                "r5_inverted_worsened_overload": inv_max > init_max,
                "r5_inverted_worsened_phi3": inv_phi3 > init_phi3,
                "passed": passed,
            }
        )

    return {"theorem": "Q1a_turbulent_p3_relaxation", "passed": all_passed, "cases": case_reports}


def verify_turbulent_p3_discrete_tokens() -> dict:
    """Theorem Q1b: Exact-Q sequential top-2 token routing over M=32 tokens with heterogeneous
    affinities strictly lowers max-expert share and Phi_3 energy vs zero-drag greedy routing."""
    n_experts = 8
    top_k = 2
    n_tokens = 32
    c_val = Fraction(n_experts * n_experts, 1)
    one = Fraction(1, 1)

    # Deterministic rational affinities with strong head-expert preference (experts 0,1 highest)
    token_affinities: list[list[Fraction]] = []
    for t in range(n_tokens):
        row: list[Fraction] = []
        for e in range(n_experts):
            # Base preference peaks on e=0,1 plus mild token-dependent rational modulation
            base = Fraction(12 - e, 10)
            mod = Fraction(((t * 5 + e * 3) % 7) - 3, 50)
            row.append(base + mod)
        token_affinities.append(row)

    def _route_stream(mode: str) -> tuple[list[Fraction], Fraction, Fraction]:
        counts = [0] * n_experts
        total_assign = 0
        for row in token_affinities:
            scores: list[tuple[Fraction, int]] = []
            for e in range(n_experts):
                u_e = Fraction(counts[e], total_assign) if total_assign > 0 else Fraction(1, n_experts)
                r_e = one + c_val * u_e * u_e
                if mode == "naive":
                    sc = row[e]
                elif mode == "turbulent_p3":
                    sc = row[e] / r_e
                elif mode == "r5_inverted":
                    sc = row[e] * r_e
                else:
                    raise ValueError(f"Unknown mode: {mode}")
                # Deterministic tie-break: higher score first, then smaller index
                scores.append((sc, -e))
            scores.sort(reverse=True)
            for idx in range(top_k):
                chosen = -scores[idx][1]
                counts[chosen] += 1
                total_assign += 1
        shares = [Fraction(cnt, total_assign) for cnt in counts]
        return shares, max(shares), _p3_dissipation(shares)

    naive_u, naive_max, naive_phi3 = _route_stream("naive")
    turb_u, turb_max, turb_phi3 = _route_stream("turbulent_p3")
    inv_u, inv_max, inv_phi3 = _route_stream("r5_inverted")

    simplex_ok = (
        sum(naive_u, Fraction(0, 1)) == one
        and sum(turb_u, Fraction(0, 1)) == one
        and sum(inv_u, Fraction(0, 1)) == one
    )
    active_naive = sum(1 for u in naive_u if u > 0)
    active_turb = sum(1 for u in turb_u if u > 0)
    active_inv = sum(1 for u in inv_u if u > 0)

    passed = (
        simplex_ok
        and (turb_max < naive_max)
        and (turb_phi3 < naive_phi3)
        and (active_turb > active_naive)
        and (inv_max >= naive_max)
        and (inv_phi3 > turb_phi3)
    )
    return {
        "theorem": "Q1b_turbulent_p3_discrete_tokens",
        "n_experts": n_experts,
        "top_k": top_k,
        "n_tokens": n_tokens,
        "simplex_exact": simplex_ok,
        "naive_max_share": _frac_to_str(naive_max),
        "turbulent_p3_max_share": _frac_to_str(turb_max),
        "r5_inverted_max_share": _frac_to_str(inv_max),
        "naive_phi3": _frac_to_str(naive_phi3),
        "turbulent_p3_phi3": _frac_to_str(turb_phi3),
        "r5_inverted_phi3": _frac_to_str(inv_phi3),
        "active_experts": {
            "naive": active_naive,
            "turbulent_p3": active_turb,
            "r5_inverted": active_inv,
        },
        "strict_overload_reduced": turb_max < naive_max,
        "strict_phi3_reduced": turb_phi3 < naive_phi3,
        "r5_inverted_worse_than_turbulent": inv_phi3 > turb_phi3,
        "passed": passed,
    }


def verify_physarum_conductance_oracle() -> dict:
    """Theorem Q2: Exact-Q Physarum update D_{t+1} = (1-gamma)*D_t + eta*|Q_t|^mu
    verifies exact zero-flux geometric decay, exact active fixed-point identity,
    and Bonifaci-Mehlhorn parallel-channel competition."""
    one = Fraction(1, 1)
    gamma = Fraction(1, 5)
    eta = Fraction(1, 5)
    one_minus_g = one - gamma
    steps = 20

    # Part A: Exact decay of zero-flux vs preservation of active channels for mu in {1, 2}
    sub_reports: list[dict] = []
    part_a_ok = True
    fluxes = [Fraction(0, 1), Fraction(0, 1), Fraction(1, 2), Fraction(3, 2)]
    d0 = [Fraction(1, 1), Fraction(2, 1), Fraction(1, 1), Fraction(1, 4)]

    for mu in (1, 2):
        d = list(d0)
        exact_identities_ok = True
        monotone_zero_decay = True
        for step in range(1, steps + 1):
            prev_zero_0 = d[0]
            prev_zero_1 = d[1]
            next_d: list[Fraction] = []
            for d_k, q_k in zip(d, fluxes):
                aq = _abs_q(q_k)
                q_pow = aq if mu == 1 else aq * aq
                next_d.append(one_minus_g * d_k + eta * q_pow)
            d = next_d
            if not (d[0] < prev_zero_0 and d[1] < prev_zero_1):
                monotone_zero_decay = False
            # Exact closed-form check: D_k(t) - D_k* == (1-gamma)^t * (D_k(0) - D_k*)
            decay_pow = one_minus_g ** step
            for idx, (d_k, d_init, q_k) in enumerate(zip(d, d0, fluxes)):
                aq = _abs_q(q_k)
                q_pow = aq if mu == 1 else aq * aq
                d_star = (eta * q_pow) / gamma
                lhs = d_k - d_star
                rhs = decay_pow * (d_init - d_star)
                if lhs != rhs:
                    exact_identities_ok = False
                if idx in (0, 1) and d_k != decay_pow * d_init:
                    exact_identities_ok = False

        zero_shrunk_below_2pct = d[0] < Fraction(1, 50) and d[1] < Fraction(1, 25)
        active_preserved = d[2] > Fraction(1, 4) and d[3] > Fraction(1, 1)
        ordering_ok = d[3] > d[2] > d[1] > d[0] > 0
        passed = exact_identities_ok and monotone_zero_decay and zero_shrunk_below_2pct and active_preserved and ordering_ok
        if not passed:
            part_a_ok = False
        sub_reports.append(
            {
                "mu": mu,
                "steps": steps,
                "exact_closed_form_identities": exact_identities_ok,
                "monotone_zero_decay": monotone_zero_decay,
                "final_D_zero_ch0": _frac_to_str(d[0]),
                "final_D_zero_ch1": _frac_to_str(d[1]),
                "final_D_active_ch2": _frac_to_str(d[2]),
                "final_D_active_ch3": _frac_to_str(d[3]),
                "active_to_zero_ratio": _frac_to_str(d[3] / d[0]),
                "ordering_strict": ordering_ok,
                "passed": passed,
            }
        )

    # Part B: Coupled parallel-channel Kirchhoff/Physarum selection (mu=1, Bonifaci-Mehlhorn)
    # 4 parallel channels with lengths L = [1, 3, 5, 9], total current I = 1
    lengths = [Fraction(1, 1), Fraction(3, 1), Fraction(5, 1), Fraction(9, 1)]
    d_par = [Fraction(1, 1)] * 4
    gamma_p = Fraction(1, 2)
    eta_p = Fraction(1, 2)
    par_steps = 7
    shortest_share_monotone = True
    longest_decay_monotone = True
    prev_short_share = Fraction(0, 1)
    prev_long_d = d_par[3]
    for _ in range(par_steps):
        conds = [d_par[i] / lengths[i] for i in range(4)]
        g_tot = sum(conds, Fraction(0, 1))
        q_par = [conds[i] / g_tot for i in range(4)]
        if q_par[0] <= prev_short_share:
            shortest_share_monotone = False
        prev_short_share = q_par[0]
        d_par = [(one - gamma_p) * d_par[i] + eta_p * q_par[i] for i in range(4)]
        if d_par[3] >= prev_long_d:
            longest_decay_monotone = False
        prev_long_d = d_par[3]

    # Final flow shares
    final_conds = [d_par[i] / lengths[i] for i in range(4)]
    final_gtot = sum(final_conds, Fraction(0, 1))
    final_shares = [c / final_gtot for c in final_conds]
    part_b_ok = (
        shortest_share_monotone
        and longest_decay_monotone
        and final_shares[0] > Fraction(90, 100)
        and final_shares[3] < Fraction(1, 100)
        and sum(final_shares, Fraction(0, 1)) == one
    )

    return {
        "theorem": "Q2_physarum_conductance_erosion",
        "passed": part_a_ok and part_b_ok,
        "decoupled_flux_cases": sub_reports,
        "coupled_parallel_competition": {
            "lengths": [_frac_to_str(x) for x in lengths],
            "steps": par_steps,
            "shortest_share_strictly_increasing": shortest_share_monotone,
            "longest_conductance_strictly_decreasing": longest_decay_monotone,
            "final_shortest_share": _frac_to_str(final_shares[0]),
            "final_longest_share": _frac_to_str(final_shares[3]),
            "flow_conservation_exact": sum(final_shares, Fraction(0, 1)) == one,
            "passed": part_b_ok,
        },
    }


def verify_integral_wall_resistance_oracle() -> dict:
    """Theorem Q1c: Exact-Q adaptive integral turbulent wall resistance fixed point & contraction.

    With rational multiplicative step R_e' = R_e * (1 + lam * ((E * u_e)^2 - 1) / 2),
    verify in exact Fraction arithmetic:
      (1) Uniform load u_e = 1/E is an EXACT fixed point (R_e' == R_e),
      (2) Overloaded experts (u_e > 1/E) strictly increase resistance while underloaded decrease,
      (3) Coupling conductance flow q_e = (a_e / R_e) / sum_j(a_j / R_j) strictly drives
          max-expert overload and Phi_3(q) downward relative to initial congested state,
      (4) Inverted R5 feedback strictly worsens overload and Phi_3.
    """
    one = Fraction(1, 1)
    half = Fraction(1, 2)
    e_cnt = 4
    e_q = Fraction(e_cnt, 1)
    lam = Fraction(1, 8)

    # 1. Exact fixed point at uniform u = [1/4, 1/4, 1/4, 1/4]
    u_unif = [Fraction(1, e_cnt)] * e_cnt
    r_init = [Fraction(3, 2), Fraction(1, 1), Fraction(4, 5), Fraction(7, 10)]
    r_unif_next = [r * (one + lam * ((e_q * u) * (e_q * u) - one) * half) for r, u in zip(r_init, u_unif)]
    fixed_point_exact = r_unif_next == r_init

    # 2. Monotone direction & flow equilibration under heterogeneous affinities
    affinities = [Fraction(3, 1), Fraction(2, 1), Fraction(1, 1), Fraction(1, 1)]
    r_cur = [one] * e_cnt
    q_init = [a / sum(affinities, Fraction(0, 1)) for a in affinities]
    init_max = max(q_init)
    init_phi3 = _p3_dissipation(q_init)

    # Run 3 exact rational integral-resistance steps
    direction_ok = True
    q_cur = list(q_init)
    for _ in range(3):
        next_r: list[Fraction] = []
        for r_e, u_e in zip(r_cur, q_cur):
            mult = one + lam * ((e_q * u_e) * (e_q * u_e) - one) * half
            if u_e > Fraction(1, e_cnt) and not (mult > one):
                direction_ok = False
            if u_e < Fraction(1, e_cnt) and not (mult < one):
                direction_ok = False
            next_r.append(r_e * mult)
        r_cur = next_r
        scores = [a / r for a, r in zip(affinities, r_cur)]
        tot = sum(scores, Fraction(0, 1))
        q_cur = [s / tot for s in scores]

    final_max = max(q_cur)
    final_phi3 = _p3_dissipation(q_cur)
    simplex_ok = sum(q_cur, Fraction(0, 1)) == one

    # 3. R5 inverted feedback (multiply by R instead of divide)
    r_inv = [one] * e_cnt
    q_inv = list(q_init)
    for _ in range(3):
        r_inv = [r_e * (one + lam * ((e_q * u_e) * (e_q * u_e) - one) * half) for r_e, u_e in zip(r_inv, q_inv)]
        scores_inv = [a * r for a, r in zip(affinities, r_inv)]
        tot_inv = sum(scores_inv, Fraction(0, 1))
        q_inv = [s / tot_inv for s in scores_inv]

    inv_max = max(q_inv)
    inv_phi3 = _p3_dissipation(q_inv)
    passed = (
        fixed_point_exact
        and direction_ok
        and simplex_ok
        and (final_max < init_max)
        and (final_phi3 < init_phi3)
        and (inv_max > init_max)
        and (inv_phi3 > init_phi3)
    )
    return {
        "theorem": "Q1c_integral_wall_resistance",
        "fixed_point_exact_at_uniform": fixed_point_exact,
        "monotone_resistance_sign_exact": direction_ok,
        "simplex_exact": simplex_ok,
        "init_max_load": _frac_to_str(init_max),
        "final_max_load": _frac_to_str(final_max),
        "r5_inverted_max_load": _frac_to_str(inv_max),
        "strict_overload_reduced": final_max < init_max,
        "strict_phi3_reduced": final_phi3 < init_phi3,
        "r5_inverted_worsened": (inv_max > init_max) and (inv_phi3 > init_phi3),
        "passed": passed,
    }


def run_exact_q_oracle() -> dict:
    """Run all exact-Q verification theorems and return a JSON-serializable report."""
    q1a = verify_turbulent_p3_relaxation()
    q1b = verify_turbulent_p3_discrete_tokens()
    q1c = verify_integral_wall_resistance_oracle()
    q2 = verify_physarum_conductance_oracle()
    all_passed = bool(q1a["passed"] and q1b["passed"] and q1c["passed"] and q2["passed"])
    return {
        "schema": "s257.arm1.exact_q_oracle.v1",
        "arithmetic": "exact_fractions_Fraction_zero_float",
        "all_passed": all_passed,
        "q1a_turbulent_p3_relaxation": q1a,
        "q1b_turbulent_p3_discrete_tokens": q1b,
        "q1c_integral_wall_resistance": q1c,
        "q2_physarum_conductance_erosion": q2,
    }
