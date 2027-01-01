#!/usr/bin/env python3
"""Zero-shared-code exact rational oracle for Jan-01 Diffusion Convergence Ring.

Verifies four cross-pillar exact-operator collisions across:
  - NVlabs/Sana (LiteMLA & Frame-wise Split-Stream GDN, SCMScheduler trigFlow)
  - NVlabs/SoloSpec (DiffusionGemma parallel block drafter & top-K soft carry)
  - Moissanite-Labs/diffusion (BEDROCK_IDENTITIES, NEGATIVE_RESULTS, Stage-2 M3,
    run_open_dcoder.py pact_sites/dssc, open PR #10 Woodbury-Schur, PR #11)
  - Moissanite-Labs/weft-loom (#104 conceptual quotient, #105 GDN invariants)
  - Foundation-0/math0 (#666, #669, #675, #676) & bayt-al-hikma (#48)

Discipline:
  - Pure Python stdlib (fractions.Fraction, int, hashlib, json).
  - ZERO floating-point literals or float() conversions.
  - ZERO bare assert statements (explicit ConvergenceOracleFailure checks).
  - Deterministic, byte-identical output across -I -B, -I -O -B, -I -B -W error.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json


class ConvergenceOracleFailure(RuntimeError):
    """Raised whenever an algebraic invariant or falsification witness fails."""


_CHECKS = 0


def require(cond: bool, msg: str) -> None:
    global _CHECKS
    _CHECKS += 1
    if not cond:
        raise ConvergenceOracleFailure(msg)


def require_eq(actual: object, expected: object, msg: str) -> None:
    require(
        actual == expected,
        f"{msg}: actual={actual!r} != expected={expected!r}",
    )


def relu_q(x: Fraction) -> Fraction:
    return x if x > Fraction(0) else Fraction(0)


def relu_vec(v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(relu_q(x) for x in v)


def dot_vec(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    require_eq(len(u), len(v), "dot_vec dimension mismatch")
    acc = Fraction(0)
    for x, y in zip(u, v):
        acc += x * y
    return acc


def rot2_apply(
    cos_t: Fraction,
    sin_t: Fraction,
    v: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    require_eq(
        cos_t * cos_t + sin_t * sin_t,
        Fraction(1),
        "rot2_apply requires exact unit circle point",
    )
    return (cos_t * v[0] - sin_t * v[1], sin_t * v[0] + cos_t * v[1])


# ============================================================================
# Suite 1: NVlabs/Sana LiteMLA & Split-Stream Frame-GDN x math0#676 & #666
# ============================================================================


def sana_split_stream_gdn_two_frame(
    k0: tuple[Fraction, Fraction],
    k1: tuple[Fraction, Fraction],
    q1: tuple[Fraction, Fraction],
    v0: Fraction,
    v1: Fraction,
    beta0: Fraction,
    beta1: Fraction,
    g1: Fraction,
    r0: tuple[Fraction, Fraction],
    r1: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    """Exact rational model of NVlabs/Sana 2-frame scalar-value Split-Stream GDN.

    Matches diffusion/model/ops/frame_gdn/api.py:36-42 and fused_gdn.py:293-381:
      - k0, k1, q1 >= 0 (post-ReLU, post-key_scale vectors in R^2).
      - Numerator rotates keys/queries: k_rot_t = R_t k_t, q_rot_1 = R_1 q_1,
        with row state m_t = g_t m_{t-1} (I - beta_t k_rot_t k_rot_t^T)
                             + beta_t v_t k_rot_t^T,
        num_1 = m_1 . q_rot_1.
      - Denominator Z-stream uses unrotated k_t, q_1:
        z_t = g_t (I - beta_t k_t k_t^T) z_{t-1} + beta_t k_t,
        den_1 = q_1 . z_1.
    """
    for coord in k0 + k1 + q1:
        require(coord >= Fraction(0), "post-ReLU coordinates must be >= 0")

    k0_rot = rot2_apply(r0[0], r0[1], k0)
    k1_rot = rot2_apply(r1[0], r1[1], k1)
    q1_rot = rot2_apply(r1[0], r1[1], q1)

    # Frame 0 (from zero initial state)
    m0 = (beta0 * v0 * k0_rot[0], beta0 * v0 * k0_rot[1])
    z0 = (beta0 * k0[0], beta0 * k0[1])

    # Frame 1 delta updates
    m0_dot_k1rot = dot_vec(m0, k1_rot)
    dv1 = beta1 * (v1 - g1 * m0_dot_k1rot)
    m1 = (
        g1 * m0[0] + dv1 * k1_rot[0],
        g1 * m0[1] + dv1 * k1_rot[1],
    )

    z0_dot_k1 = dot_vec(z0, k1)
    dz1 = beta1 * (Fraction(1) - g1 * z0_dot_k1)
    z1 = (
        g1 * z0[0] + dz1 * k1[0],
        g1 * z0[1] + dz1 * k1[1],
    )

    num1 = dot_vec(m1, q1_rot)
    den1 = dot_vec(q1, z1)
    return num1, den1


def verify_suite1_sana_rope_gdn() -> dict[str, object]:
    phases_4 = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
    )

    # 1A.1: 4-phase RoPE cancellation vs ReLU(RoPE) L1 DC floor
    grid_vals = [Fraction(n) for n in range(-4, 5)]
    rect_l1_cases = 0
    for k1 in grid_vals:
        for k2 in grid_vals:
            vec = (k1, k2)
            raw_sum = [Fraction(0), Fraction(0)]
            rect_sum = [Fraction(0), Fraction(0)]
            for c, s in phases_4:
                rk = rot2_apply(c, s, vec)
                raw_sum[0] += rk[0]
                raw_sum[1] += rk[1]
                rrk = relu_vec(rk)
                rect_sum[0] += rrk[0]
                rect_sum[1] += rrk[1]
            require_eq(tuple(raw_sum), (Fraction(0), Fraction(0)), "4-phase raw RoPE cancellation")
            l1_norm = abs(k1) + abs(k2)
            require_eq(tuple(rect_sum), (l1_norm, l1_norm), "4-phase ReLU(RoPE) L1 DC spike")
            rect_l1_cases += 1

    # 4-phase rectified kernel sum identity:
    # sum_{j=0}^3 <ReLU(R_j u), ReLU(R_j v)> = (|u1||v1| + |u2||v2|) + <u, v>
    sample_vecs = [
        (Fraction(a), Fraction(b))
        for a in (-3, -1, 0, 2, 5)
        for b in (-2, 0, 1, 4)
    ]
    kernel_sum_cases = 0
    for u in sample_vecs:
        for v in sample_vecs:
            ksum = Fraction(0)
            for c, s in phases_4:
                ksum += dot_vec(relu_vec(rot2_apply(c, s, u)), relu_vec(rot2_apply(c, s, v)))
            expected = abs(u[0]) * abs(v[0]) + abs(u[1]) * abs(v[1]) + dot_vec(u, v)
            require_eq(ksum, expected, "4-phase ReLU-RoPE kernel identity")
            kernel_sum_cases += 1

    # Shift-invariance break on orthogonal positive vectors under Pythagorean RoPE (3/5, 4/5)
    u_orth = (Fraction(1), Fraction(0))
    v_orth = (Fraction(0), Fraction(1))
    base_ip = dot_vec(relu_vec(u_orth), relu_vec(v_orth))
    rot_ip = dot_vec(
        relu_vec(rot2_apply(Fraction(3, 5), Fraction(4, 5), u_orth)),
        relu_vec(rot2_apply(Fraction(3, 5), Fraction(4, 5), v_orth)),
    )
    require_eq(base_ip, Fraction(0), "unrotated orthogonal ReLU kernel")
    require_eq(rot_ip, Fraction(12, 25), "Pythagorean rotated orthogonal ReLU leakage")

    # 1A.2: Exact NVlabs/Sana Split-Stream GDN Mass-Defect Bilinear Law
    # For v0 = v1 = 1, g1 = 1, Delta_R = R_1^T R_0:
    #   num_1 - den_1 = beta0 * (q1 - beta1 * (q1 . k1) * k1)^T (Delta_R - I) k0
    so2_rotations = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(-12, 13)),
    )
    pos_vecs = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(1, 2), Fraction(1, 3)),
        (Fraction(2, 7), Fraction(5, 7)),
    )
    betas = (Fraction(1, 4), Fraction(1, 2), Fraction(1))

    mass_defect_cases = 0
    nontrivial_violations = 0
    for r0 in so2_rotations[:3]:
        for r1 in so2_rotations:
            # Delta_R = R_1^T R_0 has cos = c1*c0 + s1*s0, sin = c1*s0 - s1*c0
            d_cos = r1[0] * r0[0] + r1[1] * r0[1]
            d_sin = r1[0] * r0[1] - r1[1] * r0[0]
            for k0 in pos_vecs:
                dr_minus_i_k0 = (
                    (d_cos - Fraction(1)) * k0[0] - d_sin * k0[1],
                    d_sin * k0[0] + (d_cos - Fraction(1)) * k0[1],
                )
                for k1 in pos_vecs:
                    for q1 in pos_vecs:
                        q1_k1 = dot_vec(q1, k1)
                        for b0 in betas:
                            for b1 in betas:
                                num1, den1 = sana_split_stream_gdn_two_frame(
                                    k0=k0,
                                    k1=k1,
                                    q1=q1,
                                    v0=Fraction(1),
                                    v1=Fraction(1),
                                    beta0=b0,
                                    beta1=b1,
                                    g1=Fraction(1),
                                    r0=r0,
                                    r1=r1,
                                )
                                proj_q1 = (
                                    q1[0] - b1 * q1_k1 * k1[0],
                                    q1[1] - b1 * q1_k1 * k1[1],
                                )
                                closed_defect = b0 * dot_vec(proj_q1, dr_minus_i_k0)
                                require_eq(
                                    num1 - den1,
                                    closed_defect,
                                    "Sana Split-Stream GDN bilinear mass-defect identity",
                                )
                                if (d_cos, d_sin) == (Fraction(1), Fraction(0)):
                                    require_eq(
                                        num1,
                                        den1,
                                        "Zero relative RoPE must conserve constant mass",
                                    )
                                elif num1 != den1:
                                    nontrivial_violations += 1
                                mass_defect_cases += 1

    require(nontrivial_violations > 0, "Expected non-trivial RoPE mass-conservation violations")

    # Witness A: Arbitrary negative blowup out_1(delta) = 1 + delta - 1/delta on constant v0=v1=+1
    for inv_delta in (10, 100, 1000):
        delta = Fraction(1, inv_delta)
        num_w, den_w = sana_split_stream_gdn_two_frame(
            k0=(Fraction(0), Fraction(1)),
            k1=(delta, Fraction(0)),
            q1=(Fraction(1), Fraction(0)),
            v0=Fraction(1),
            v1=Fraction(1),
            beta0=Fraction(1),
            beta1=Fraction(1),
            g1=Fraction(1),
            r0=(Fraction(1), Fraction(0)),
            r1=(Fraction(0), Fraction(-1)),  # Delta_R = R_1^T R_0 = J ((0,-1),(1,0))
        )
        require(den_w > Fraction(0), "Witness A denominator is strictly positive")
        require_eq(den_w, delta, "Witness A denominator exact value")
        require_eq(num_w, delta + delta * delta - Fraction(1), "Witness A numerator exact value")
        require_eq(
            num_w / den_w,
            Fraction(1) + delta - Fraction(inv_delta),
            "Witness A unbounded negative ratio",
        )

    # Witness B: Strictly interior unit-norm positive k0 = k1 = q1 = (3/5, 4/5) > 0
    u_int = (Fraction(3, 5), Fraction(4, 5))
    num_int, den_int = sana_split_stream_gdn_two_frame(
        k0=u_int,
        k1=u_int,
        q1=u_int,
        v0=Fraction(1),
        v1=Fraction(1),
        beta0=Fraction(1),
        beta1=Fraction(1, 4),
        g1=Fraction(1),
        r0=(Fraction(1), Fraction(0)),
        r1=(Fraction(-1), Fraction(0)),
    )
    require_eq(den_int, Fraction(1), "Interior positive witness denominator = 1")
    require_eq(num_int, Fraction(-1, 2), "Interior positive witness numerator = -1/2")
    require_eq(num_int / den_int, Fraction(-1, 2), "Interior positive witness sign-inverted output")

    return {
        "rectified_l1_cases": rect_l1_cases,
        "rectified_kernel_cases": kernel_sum_cases,
        "orthogonal_pythagorean_leakage": str(rot_ip),
        "split_stream_mass_defect_cases": mass_defect_cases,
        "split_stream_violations": nontrivial_violations,
        "witness_delta_1_10_out": "-89/10",
        "witness_interior_positive_out": "-1/2",
    }


# ============================================================================
# Suite 2: Discrete Diffusion Coarsening x bayt#48 C_2 Reversal & SoloSpec
# ============================================================================


def collision_purity(probs: tuple[Fraction, ...]) -> Fraction:
    require_eq(sum(probs, Fraction(0)), Fraction(1), "simplex sum must equal 1")
    for p in probs:
        require(p >= Fraction(0), "probabilities must be non-negative")
    return sum((p * p for p in probs), Fraction(0))


def top1_and_margin(probs: tuple[Fraction, ...]) -> tuple[Fraction, Fraction]:
    ordered = sorted(probs, reverse=True)
    top1 = ordered[0]
    top2 = ordered[1] if len(ordered) >= 2 else Fraction(0)
    return top1, top1 - top2


def coarsen_probs(
    probs: tuple[Fraction, ...],
    fibers: tuple[tuple[int, ...], ...],
) -> tuple[Fraction, ...]:
    seen: list[int] = []
    out: list[Fraction] = []
    for f in fibers:
        require(len(f) > 0, "empty fiber disallowed")
        seen.extend(f)
        out.append(sum((probs[i] for i in f), Fraction(0)))
    require_eq(sorted(seen), list(range(len(probs))), "fibers must partition vocabulary")
    return tuple(out)


def verify_suite2_coarsening_reversal() -> dict[str, object]:
    # Exact Quadratic Purity Decomposition across 256 rational 4-token posteriors:
    # C_2(pi_* p) - C_2(p) = sum_{c in C} q(c)^2 * (1 - C_2(p_{|F_c})) >= 0
    fibers_4_to_2 = ((0, 1), (2, 3))
    decomp_cases = 0
    for w0 in (1, 2, 4, 7):
        for w1 in (1, 3, 5, 7):
            for w2 in (1, 2, 6, 9):
                for w3 in (1, 4, 5, 8):
                    tot = Fraction(w0 + w1 + w2 + w3)
                    p = (
                        Fraction(w0) / tot,
                        Fraction(w1) / tot,
                        Fraction(w2) / tot,
                        Fraction(w3) / tot,
                    )
                    q = coarsen_probs(p, fibers_4_to_2)
                    intra_excess = Fraction(0)
                    for qc, fib in zip(q, fibers_4_to_2):
                        if qc > Fraction(0):
                            cond = tuple(p[i] / qc for i in fib)
                            intra_excess += qc * qc * (Fraction(1) - collision_purity(cond))
                    require_eq(
                        collision_purity(q) - collision_purity(p),
                        intra_excess,
                        "Quadratic C_2 coarsening purity decomposition",
                    )
                    require(intra_excess > Fraction(0), "Strict purity increase on positive fibers")
                    decomp_cases += 1

    # DSSC thresholds from Moissanite-Labs/diffusion dllm/run_open_dcoder.py:177-178
    # good: best >= 3/5 and margin >= 9/20; instant commit: best >= 9/10 and margin >= 4/5
    fibers_3_to_2 = ((0, 1), (2,))
    p_a = (Fraction(23, 50), Fraction(23, 50), Fraction(4, 50))
    p_b = (Fraction(39, 50), Fraction(1, 50), Fraction(10, 50))
    q_a = coarsen_probs(p_a, fibers_3_to_2)
    q_b = coarsen_probs(p_b, fibers_3_to_2)

    a_surf_top1, a_surf_margin = top1_and_margin(p_a)
    a_coarse_top1, a_coarse_margin = top1_and_margin(q_a)
    b_surf_top1, b_surf_margin = top1_and_margin(p_b)
    b_coarse_top1, b_coarse_margin = top1_and_margin(q_b)

    # Surface A fails even DSSC 'good', while coarsened A triggers instant commit!
    require(a_surf_top1 < Fraction(3, 5), "Surface A top-1 below DSSC good threshold")
    require_eq(a_surf_margin, Fraction(0), "Surface A margin is zero")
    require(
        Fraction(1) - a_surf_top1 > Fraction(1, 2),
        "Surface A Bayes error exceeds 1/2",
    )
    require(
        a_coarse_top1 >= Fraction(9, 10) and a_coarse_margin >= Fraction(4, 5),
        "Coarsened A triggers instant DSSC latch",
    )

    # Exact bayt#48 Simpson / C_2 Double Reversal between Step A and Step B:
    # Coarsened space prefers A on purity, margin, and Bayes error;
    # True surface space prefers B on purity, margin, and Bayes error!
    require(collision_purity(q_a) > collision_purity(q_b), "Coarse purity prefers A")
    require(a_coarse_margin > b_coarse_margin, "Coarse margin prefers A")
    require(Fraction(1) - a_coarse_top1 < Fraction(1) - b_coarse_top1, "Coarse Bayes risk prefers A")

    require(collision_purity(p_a) < collision_purity(p_b), "Surface purity prefers B")
    require(a_surf_margin < b_surf_margin, "Surface margin prefers B")
    require(Fraction(1) - a_surf_top1 > Fraction(1) - b_surf_top1, "Surface Bayes risk prefers B")

    # Two-stage coarse-then-fine MAP suboptimality + SoloSpec / bayt#48 D*(K) rescue
    p_map_trap = (Fraction(5, 20), Fraction(5, 20), Fraction(4, 20), Fraction(6, 20))
    fibers_trap = ((0, 1, 2), (3,))
    q_trap = coarsen_probs(p_map_trap, fibers_trap)
    require_eq(q_trap, (Fraction(14, 20), Fraction(6, 20)), "Coarse MAP selects fiber 0")
    two_stage_best = max(p_map_trap[i] for i in fibers_trap[0])
    global_best = max(p_map_trap)
    require_eq(two_stage_best, Fraction(5, 20), "Two-stage MAP picks 5/20 token")
    require_eq(global_best, Fraction(6, 20), "Global MAP token is 6/20 in fiber 1")
    require(two_stage_best < global_best, "Two-stage coarse-to-fine MAP misses global optimum")

    # SoloSpec top-K soft-embedding carry / bayt#48 rate-distortion tail D*(K) = sum_{j>K} p_(j)
    ordered_trap = sorted(p_map_trap, reverse=True)
    d_star = [sum(ordered_trap[k:], Fraction(0)) for k in range(len(ordered_trap) + 1)]
    require_eq(
        d_star,
        [Fraction(1), Fraction(14, 20), Fraction(9, 20), Fraction(4, 20), Fraction(0)],
        "Exact bayt#48 D*(K) truncation distortion curve",
    )

    return {
        "purity_decomposition_cases": decomp_cases,
        "reversal_coarse_C2": f"{collision_purity(q_a)} > {collision_purity(q_b)}",
        "reversal_surface_C2": f"{collision_purity(p_a)} < {collision_purity(p_b)}",
        "reversal_surface_bayes_error": f"{Fraction(1) - a_surf_top1} vs {Fraction(1) - b_surf_top1}",
        "two_stage_map_gap": str(global_best - two_stage_best),
    }


# ============================================================================
# Suite 3: VP/trigFlow Variance Defect, math0#669 M3 Adjoint & H128 Crossover
# ============================================================================


def rational_circle(u: Fraction) -> tuple[Fraction, Fraction]:
    """Weierstrass/Cayley rational point (alpha(u), sigma(u)) on S^1(Q)."""
    den = Fraction(1) + u * u
    return (Fraction(1) - u * u) / den, (Fraction(2) * u) / den


def m3_progress(t: Fraction) -> Fraction:
    return t * t * t * (Fraction(10) - Fraction(15) * t + Fraction(6) * t * t)


def m3_derivative(t: Fraction) -> Fraction:
    one_minus_t = Fraction(1) - t
    return Fraction(30) * t * t * one_minus_t * one_minus_t


def solve_pontryagin_costate(
    step_multipliers: list[Fraction],
    terminal_grad: Fraction,
) -> list[Fraction]:
    """Solve (I - J_traj)^T p = e_N * terminal_grad explicitly and check matrix eq."""
    n = len(step_multipliers)
    p = [Fraction(0)] * (n + 1)
    p[n] = terminal_grad
    for k in range(n - 1, -1, -1):
        p[k] = step_multipliers[k] * p[k + 1]

    # Verify every row of ((I - J_traj)^T p)_k = p_k - J_{k+1,k} p_{k+1}
    for k in range(n):
        lhs_k = p[k] - step_multipliers[k] * p[k + 1]
        require_eq(lhs_k, Fraction(0), f"Pontryagin interior row {k}")
    require_eq(p[n], terminal_grad, "Pontryagin terminal boundary condition")
    return p


def walsh_matrix(size: int) -> list[list[int]]:
    if size == 1:
        return [[1]]
    half = walsh_matrix(size // 2)
    top = [row + row for row in half]
    bot = [row + [-x for x in row] for row in half]
    return top + bot


def mat_vec_q(mat: list[list[Fraction]], vec: list[Fraction]) -> list[Fraction]:
    return [
        sum((m_ij * v_j for m_ij, v_j in zip(row, vec)), Fraction(0))
        for row in mat
    ]


def group_scale_energy(vec: list[Fraction], r: int, g: int) -> Fraction:
    require_eq(len(vec), r * g, "group_scale_energy length mismatch")
    total = Fraction(0)
    for j in range(r):
        grp = vec[j * g : (j + 1) * g]
        mx = max(abs(x) for x in grp)
        total += mx * mx
    return total


def round_half_away_from_zero(x: Fraction) -> int:
    sign = -1 if x < Fraction(0) else 1
    ax = abs(x)
    # floor(ax + 1/2)
    shifted = ax + Fraction(1, 2)
    q = shifted.numerator // shifted.denominator
    return sign * q


def quantize_group_int_m(vec: list[Fraction], r: int, g: int, m_grid: int) -> list[Fraction]:
    require_eq(len(vec), r * g, "quantize_group_int_m length mismatch")
    out: list[Fraction] = []
    for j in range(r):
        grp = vec[j * g : (j + 1) * g]
        mx = max(abs(x) for x in grp)
        if mx == Fraction(0):
            out.extend([Fraction(0)] * g)
        else:
            scale = mx / Fraction(m_grid)
            for x in grp:
                q_int = round_half_away_from_zero(x / scale)
                if q_int > m_grid:
                    q_int = m_grid
                elif q_int < -m_grid:
                    q_int = -m_grid
                out.append(Fraction(q_int) * scale)
    return out


def proj_dist_sq(u: list[Fraction], v: list[Fraction]) -> Fraction:
    """Exact projective squared error min_{c in Q} ||u - c v||^2 / ||u||^2."""
    uu = sum((x * x for x in u), Fraction(0))
    vv = sum((y * y for y in v), Fraction(0))
    uv = sum((x * y for x, y in zip(u, v)), Fraction(0))
    require(uu > Fraction(0) and vv > Fraction(0), "proj_dist_sq requires non-zero vectors")
    return Fraction(1) - (uv * uv) / (uu * vv)


def verify_suite3_transport_pontryagin_hadamard() -> dict[str, object]:
    # 2A.1: Universal Lagrange Variance-Defect Law on S^1(Q) trigFlow & Linear Flow-Euler
    u_grid = (
        Fraction(0),
        Fraction(1, 5),
        Fraction(1, 3),
        Fraction(1, 2),
        Fraction(2, 3),
        Fraction(1),
    )
    taus = (Fraction(1, 4), Fraction(1), Fraction(4), Fraction(9, 2))
    vp_step_cases = 0
    for tau in taus:
        for i2 in range(len(u_grid)):
            for i1 in range(i2 + 1, len(u_grid)):
                a1, s1 = rational_circle(u_grid[i1])
                a2, s2 = rational_circle(u_grid[i2])
                require_eq(a1 * a1 + s1 * s1, Fraction(1), "S^1(Q) point 1")
                require_eq(a2 * a2 + s2 * s2, Fraction(1), "S^1(Q) point 2")

                v1 = tau * a1 * a1 + s1 * s1
                v2 = tau * a2 * a2 + s2 * s2
                a_ddim = (tau * a1 * a2 + s1 * s2) / v1
                ddim_var = a_ddim * a_ddim * v1
                sin_delta = a1 * s2 - s1 * a2
                expected_ddim_defect = tau * sin_delta * sin_delta / v1
                require_eq(v2 - ddim_var, expected_ddim_defect, "Exact DDIM/trigFlow variance defect")
                require(expected_ddim_defect > Fraction(0), "DDIM strictly loses variance on non-zero step")

                # SanaSprint SCMScheduler local-Tweedie step variance defect
                x0_hat_var = (tau * a1 / v1) ** 2 * v1
                scm_var = a2 * a2 * x0_hat_var + s2 * s2
                expected_scm_defect = tau * a2 * a2 * s1 * s1 / v1
                require_eq(v2 - scm_var, expected_scm_defect, "Exact SCMScheduler local-Tweedie defect")

                # Exact DDPM Schur bridge variance restores 0 variance defect
                require_eq(ddim_var + expected_ddim_defect, v2, "Exact Schur bridge variance conservation")
                vp_step_cases += 1

    # Linear Flow-Euler x_t = (1-t) x_0 + t eps variance defect = tau * (t1 - t2)^2 / V(t1)
    t_grid = (Fraction(0), Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8), Fraction(1))
    euler_cases = 0
    for tau in taus:
        for i2 in range(len(t_grid)):
            for i1 in range(i2 + 1, len(t_grid)):
                t1, t2 = t_grid[i1], t_grid[i2]
                h = t1 - t2
                v1 = (Fraction(1) - t1) ** 2 * tau + t1 * t1
                v2 = (Fraction(1) - t2) ** 2 * tau + t2 * t2
                vel_coeff = (t1 - (Fraction(1) - t1) * tau) / v1
                a_euler = Fraction(1) - h * vel_coeff
                require_eq(
                    v2 - a_euler * a_euler * v1,
                    tau * h * h / v1,
                    "Exact Flow-Euler variance defect law",
                )
                euler_cases += 1

    # 2A.2: math0#669 Discrete Pontryagin Adjoint & Stage-2 M3 Quintic Terminal CFL Instability
    for num in range(0, 17):
        t = Fraction(num, 16)
        require_eq(
            Fraction(1) - m3_progress(t),
            (Fraction(1) - t) ** 3 * (Fraction(1) + Fraction(3) * t + Fraction(6) * t * t),
            "Exact M3 polynomial factorization 1 - s(t) = (1-t)^3 (1 + 3t + 6t^2)",
        )

    m3_nfe8_terminal = Fraction(0)
    for n_steps in (4, 8, 16, 32):
        h = Fraction(1, n_steps)
        lin_mults: list[Fraction] = []
        m3_t_mults: list[Fraction] = []
        m3_s_mults: list[Fraction] = []
        for k in range(n_steps):
            tk = Fraction(k, n_steps)
            tk1 = Fraction(k + 1, n_steps)
            # Linear clock Euler multiplier: 1 - h / (1 - tk)
            lin_mults.append(Fraction(1) - h / (Fraction(1) - tk))
            # M3 clock uniform-t Euler multiplier: 1 - h * s'(tk) / (1 - s(tk))
            m3_t_mults.append(Fraction(1) - h * m3_derivative(tk) / (Fraction(1) - m3_progress(tk)))
            # M3 clock matched-progress Delta_s Euler multiplier: 1 - (s(tk1) - s(tk)) / (1 - s(tk))
            ds = m3_progress(tk1) - m3_progress(tk)
            m3_s_mults.append(Fraction(1) - ds / (Fraction(1) - m3_progress(tk)))

        # Verify closed-form M3 pre-terminal multiplier at t = 1 - h:
        # (-20 + 45h - 24h^2) / (10 - 15h + 6h^2) < -1 for all N >= 3
        expected_last = (
            Fraction(-20) + Fraction(45) * h - Fraction(24) * h * h
        ) / (Fraction(10) - Fraction(15) * h + Fraction(6) * h * h)
        require_eq(m3_t_mults[-1], expected_last, f"M3 terminal multiplier closed form N={n_steps}")
        require(m3_t_mults[-1] < Fraction(-1), f"M3 uniform-t Euler violates CFL at N={n_steps}")
        require_eq(lin_mults[-1], Fraction(0), f"Linear uniform-t Euler hits 0 at N={n_steps}")

        # Matched-progress Delta_s multipliers are all strictly in [0, 1) (0 at final step)
        for idx, m_s in enumerate(m3_s_mults[:-1]):
            require(Fraction(0) < m_s < Fraction(1), f"Matched-progress strict contraction step {idx}")
        require_eq(m3_s_mults[-1], Fraction(0), "Matched-progress exact endpoint landing")

        # Solve discrete Pontryagin adjoint (I - J)^T p = e_N
        p_m3_t = solve_pontryagin_costate(m3_t_mults, Fraction(1))
        require_eq(p_m3_t[n_steps - 1], expected_last, "Pontryagin pre-terminal costate amplification")
        if n_steps == 8:
            m3_nfe8_terminal = expected_last

    require_eq(m3_nfe8_terminal, Fraction(-472, 263), "Stage-2 NFE-8 M3 terminal multiplier -472/263")

    # 2B.1: BEDROCK_IDENTITIES Open Boundary #1 — Exact Rational H16 = (1/4)(W4 x W4) (r=4, g=4)
    r, g = 4, 4
    w16_int = walsh_matrix(16)
    h16 = [[Fraction(x, 4) for x in row] for row in w16_int]
    # Verify H16^T H16 = I_16
    for i in range(16):
        for j in range(16):
            ip = sum((h16[k][i] * h16[k][j] for k in range(16)), Fraction(0))
            require_eq(ip, Fraction(1 if i == j else 0), "H16 exact orthogonality")

    # Minimax spherical tie sup_{||w||_2 = 1} Phi_{4,4}(U w) = 1
    e0 = [Fraction(1 if i == 0 else 0) for i in range(16)]
    h16_t_e0 = mat_vec_q(h16, e0)  # H16 is symmetric, so H16^T e0 = H16 e0
    require_eq(group_scale_energy(e0, r, g), Fraction(1), "Identity spherical supremum = 1")
    require_eq(
        group_scale_energy(mat_vec_q(h16, h16_t_e0), r, g),
        Fraction(1),
        "H16 spherical supremum = 1 (exact minimax tie)",
    )

    # Factored tensor envelope Phi((H_r x H_g)(a x u)) / Phi(a x u) in [1/g, g] = [1/4, 4]
    a_amps = (Fraction(3), Fraction(-1), Fraction(2), Fraction(1, 2))
    u_spike = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    u_flat = (Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    vec_spike = [ai * ui for ai in a_amps for ui in u_spike]
    vec_flat = [ai * ui for ai in a_amps for ui in u_flat]
    ratio_spike = group_scale_energy(mat_vec_q(h16, vec_spike), r, g) / group_scale_energy(vec_spike, r, g)
    ratio_flat = group_scale_energy(mat_vec_q(h16, vec_flat), r, g) / group_scale_energy(vec_flat, r, g)
    require_eq(ratio_spike, Fraction(1, g), "1-sparse within-group spike achieves 1/g gain")
    require_eq(ratio_flat, Fraction(g), "Walsh-flat within-group block suffers g-fold blowup")

    # Exact INT4 (M = 7) group quantization + anisotropic Gram trace tr(delta H^T G H delta^T)
    w_clean = (
        [Fraction(70)] * 4
        + [Fraction(1), Fraction(2), Fraction(3), Fraction(7)]
        + [Fraction(-7), Fraction(4), Fraction(-2), Fraction(1)]
        + [Fraction(5), Fraction(-3), Fraction(2), Fraction(-7)]
    )
    q_id = quantize_group_int_m(w_clean, r=4, g=4, m_grid=7)
    err_id = [a - b for a, b in zip(q_id, w_clean)]
    mse_id = sum((e * e for e in err_id), Fraction(0))
    require_eq(mse_id, Fraction(0), "Identity basis INT4 error is identically 0 on group-aligned grid")

    hw_clean = mat_vec_q(h16, w_clean)
    q_rot_dom = quantize_group_int_m(hw_clean, r=4, g=4, m_grid=7)
    delta_rot = [a - b for a, b in zip(q_rot_dom, hw_clean)]
    mse_rot = sum((e * e for e in delta_rot), Fraction(0))
    w_rec = mat_vec_q(h16, q_rot_dom)
    err_rec = [a - b for a, b in zip(w_rec, w_clean)]
    mse_rec = sum((e * e for e in err_rec), Fraction(0))
    require_eq(mse_rot, mse_rec, "Orthogonal invariance ||Q(Hw)-Hw||^2 = ||H^T Q(Hw)-w||^2")
    require(mse_rot > Fraction(50), "Cross-group Hadamard smearing induces massive INT4 rounding MSE")

    # Anisotropic empirical Gram G = diag(100, 1, ..., 1) amplifies output error further
    gram_diag = [Fraction(100)] + [Fraction(1)] * 15
    gram_err_id = sum((g_i * e_i * e_i for g_i, e_i in zip(gram_diag, err_id)), Fraction(0))
    gram_err_rot = sum((g_i * e_i * e_i for g_i, e_i in zip(gram_diag, err_rec)), Fraction(0))
    require_eq(gram_err_id, Fraction(0), "Identity Gram-weighted error = 0")
    require(gram_err_rot > mse_rot, "Anisotropic Gram amplifies rotated quantization error")

    # 2B.2: BEDROCK_IDENTITIES Open Boundary #3 — Projective Finite-Precision Imprint vs Intrinsic
    ray_u = [Fraction(7), Fraction(3), Fraction(-2), Fraction(1)]
    d_base = proj_dist_sq(ray_u, quantize_group_int_m(ray_u, r=1, g=4, m_grid=7))
    for scale_lam in (Fraction(1, 3), Fraction(2), Fraction(11, 5)):
        scaled_u = [scale_lam * x for x in ray_u]
        d_scaled = proj_dist_sq(scaled_u, quantize_group_int_m(scaled_u, r=1, g=4, m_grid=7))
        require_eq(d_scaled, d_base, "1-homogeneous dynamic scale is projectively invariant")

    # Quantized-scale grid (e.g. integer-rounded scale Delta_q = max(1, round(mx / 7)))
    # preserves dyadic/integer multiples when exact, but breaks under non-homogeneous scaling
    def fixed_scale_quant(v: list[Fraction]) -> list[Fraction]:
        mx = max(abs(x) for x in v)
        raw_s = mx / Fraction(7)
        q_s = max(1, round_half_away_from_zero(raw_s))
        sc = Fraction(q_s)
        return [Fraction(max(-7, min(7, round_half_away_from_zero(x / sc)))) * sc for x in v]

    d_fixed_1 = proj_dist_sq(ray_u, fixed_scale_quant(ray_u))
    ray_u_3_2 = [Fraction(3, 2) * x for x in ray_u]
    d_fixed_3_2 = proj_dist_sq(ray_u_3_2, fixed_scale_quant(ray_u_3_2))
    require(d_fixed_1 != d_fixed_3_2, "Quantized scale grid breaks projective scale invariance")

    return {
        "vp_trigflow_cases": vp_step_cases,
        "flow_euler_cases": euler_cases,
        "stage2_nfe8_m3_terminal_multiplier": str(m3_nfe8_terminal),
        "h16_factored_ratio_bounds": f"[{ratio_spike}, {ratio_flat}]",
        "h16_int4_mse_id_vs_rot": f"{mse_id} vs {mse_rot}",
        "h16_gram_error_rot": str(gram_err_rot),
    }


# ============================================================================
# Suite 4: Moissanite-Labs/diffusion PR #10 PACT-Schur & PR #11 3x3 Hadamard
# ============================================================================


def pact_sites_stock_exact(
    scores: list[Fraction],
    log_tau: Fraction,
    positions: list[int],
) -> list[int]:
    """Exact rational transcription of dllm/run_open_dcoder.py:132-160 pact_sites."""
    order = sorted(range(len(scores)), key=lambda i: (-scores[i], i))

    def count(indices: list[int]) -> int:
        total = Fraction(0)
        for j, idx in enumerate(indices):
            total += scores[idx]
            if total < log_tau:
                return j
        return len(indices)

    limit = count(order)
    if limit < 2:
        return order[:1]
    chosen: list[int] = []
    for gap in range(8, 0, -1):
        for idx in order:
            if all(abs(positions[idx] - positions[other]) >= gap for other in chosen):
                chosen.append(idx)
                if len(chosen) == limit:
                    break
        if len(chosen) == limit:
            break
    chosen.sort(key=lambda idx: (-scores[idx], idx))
    return chosen[: max(1, count(chosen))]


def schur_downdate(
    cov: list[list[Fraction]],
    pivot: int,
    beta: Fraction,
) -> list[list[Fraction]]:
    n = len(cov)
    denom = beta + cov[pivot][pivot]
    require(denom > Fraction(0), "Schur pivot denominator must be positive")
    col = [cov[i][pivot] for i in range(n)]
    return [
        [cov[i][j] - (col[i] * col[j]) / denom for j in range(n)]
        for i in range(n)
    ]


def pact_sites_naive_mult_bug(
    scores: list[Fraction],
    log_tau: Fraction,
    cov_init: list[list[Fraction]],
    beta: Fraction,
) -> list[int]:
    """Literal multiplicative weighting scores[j] * (C_jj^(m) / C_jj^(0)) on negative log-probs."""
    n = len(scores)
    cov = [row[:] for row in cov_init]
    diag0 = [cov[i][i] for i in range(n)]
    remaining = list(range(n))
    chosen: list[int] = []
    running_total = Fraction(0)
    while remaining:
        best_idx = max(
            remaining,
            key=lambda j: (scores[j] * (cov[j][j] / diag0[j]), -j),
        )
        weighted_score = scores[best_idx] * (cov[best_idx][best_idx] / diag0[best_idx])
        if chosen and running_total + weighted_score < log_tau:
            break
        running_total += weighted_score
        chosen.append(best_idx)
        remaining.remove(best_idx)
        cov = schur_downdate(cov, best_idx, beta)
    return chosen


def pact_sites_schur_reciprocal(
    scores: list[Fraction],
    log_tau: Fraction,
    cov_init: list[list[Fraction]],
    beta: Fraction,
) -> list[int]:
    """Sign-consistent reciprocal Schur penalty scores[j] * (C_jj^(0) / C_jj^(m)) <= scores[j] < 0."""
    n = len(scores)
    cov = [row[:] for row in cov_init]
    diag0 = [cov[i][i] for i in range(n)]
    remaining = list(range(n))
    chosen: list[int] = []
    running_total = Fraction(0)
    while remaining:
        best_idx = max(
            remaining,
            key=lambda j: (scores[j] * (diag0[j] / cov[j][j]), -j),
        )
        penalized_score = scores[best_idx] * (diag0[best_idx] / cov[best_idx][best_idx])
        if chosen and running_total + penalized_score < log_tau:
            break
        running_total += penalized_score
        chosen.append(best_idx)
        remaining.remove(best_idx)
        cov = schur_downdate(cov, best_idx, beta)
    return chosen


def det2_i_plus_c_over_beta(
    cov: list[list[Fraction]],
    i: int,
    j: int,
    beta: Fraction,
) -> Fraction:
    a = Fraction(1) + cov[i][i] / beta
    b = Fraction(1) + cov[j][j] / beta
    c = cov[i][j] / beta
    return a * b - c * c


def det3(m: list[list[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def verify_suite4_diffusion_repo_gaps() -> dict[str, object]:
    # 3.1: Long-range coupled code identifier fixture (pos = [0, 4, 12])
    # Site 0 (pos=0) & Site 2 (pos=12, distance 12 >= 8) are 100% correlated twins (C_02 = 1);
    # Site 1 (pos=4, distance 4 < 8) is independent (C_01 = C_12 = 0).
    positions = [0, 4, 12]
    scores = [Fraction(-1, 10), Fraction(-3, 20), Fraction(-1, 8)]
    log_tau = Fraction(-3, 10)
    beta = Fraction(1, 9)
    cov_coupled = [
        [Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(1)],
    ]

    stock_sel = pact_sites_stock_exact(scores, log_tau, positions)
    naive_bug_sel = pact_sites_naive_mult_bug(scores, log_tau, cov_coupled, beta)
    sound_schur_sel = pact_sites_schur_reciprocal(scores, log_tau, cov_coupled, beta)

    # Stock gap=8 skips independent site 1 (distance 4 < 8) and commits correlated twin site 2!
    require_eq(stock_sel, [0, 2], "Stock gap=8 commits long-range correlated twin [0, 2]")
    # Naive multiplicative weighting on negative log-probs inflates twin 2 score to -1/80 > -3/20
    # and commits ALL THREE sites [0, 2, 1] past log_tau!
    require_eq(naive_bug_sel, [0, 2, 1], "Naive multiplicative PR#10 formula inverts negative log-scores")
    # Sound reciprocal Schur penalty demotes twin 2 to -5/4 < -3/10 and selects independent [0, 1]!
    require_eq(sound_schur_sel, [0, 1], "Sign-consistent Schur penalty rescues independent pair [0, 1]")

    # Compare joint determinant information gain det(I + C_{S,S} / beta):
    gain_coupled_02 = det2_i_plus_c_over_beta(cov_coupled, 0, 2, beta)
    gain_indep_01 = det2_i_plus_c_over_beta(cov_coupled, 0, 1, beta)
    require_eq(gain_coupled_02, Fraction(19), "Coupled twin [0,2] joint det = 19")
    require_eq(gain_indep_01, Fraction(100), "Independent pair [0,1] joint det = 100")
    require(gain_indep_01 > gain_coupled_02, "Independent pair strictly dominates coupled twin in log-det")

    # 3.2: Path-independence of 3-step Schur product across all 6 permutations
    cov3 = [
        [Fraction(3), Fraction(1), Fraction(1, 2)],
        [Fraction(1), Fraction(2), Fraction(-1, 3)],
        [Fraction(1, 2), Fraction(-1, 3), Fraction(5, 2)],
    ]
    beta3 = Fraction(1, 2)
    i_plus_c = [
        [
            (Fraction(1) if i == j else Fraction(0)) + cov3[i][j] / beta3
            for j in range(3)
        ]
        for i in range(3)
    ]
    target_det3 = det3(i_plus_c)
    perms = (
        (0, 1, 2),
        (0, 2, 1),
        (1, 0, 2),
        (1, 2, 0),
        (2, 0, 1),
        (2, 1, 0),
    )
    for perm in perms:
        c_cur = [row[:] for row in cov3]
        prod_pivots = Fraction(1)
        for idx in perm:
            prod_pivots *= Fraction(1) + c_cur[idx][idx] / beta3
            c_cur = schur_downdate(c_cur, idx, beta3)
        require_eq(prod_pivots, target_det3, f"3-step Schur det invariance perm={perm}")

    # Greedy 1-by-1 Schur pivot suboptimality boundary witness for 2-element subset selection:
    # Mode 0 has variance 5 and correlates strongly (cov=2) with BOTH modes 1 and 2 (each var=4, orthogonal to each other).
    # Wait: check PSD of [[5, 2, 2], [2, 4, 0], [2, 0, 4]]:
    #   leading minors: 5 > 0; 20 - 4 = 16 > 0; det = 5*16 - 2*8 + 2*(-8) = 80 - 32 = 48 > 0!
    cov_subopt = [
        [Fraction(5), Fraction(2), Fraction(2)],
        [Fraction(2), Fraction(4), Fraction(0)],
        [Fraction(2), Fraction(0), Fraction(4)],
    ]
    require(det3(cov_subopt) == Fraction(48), "cov_subopt is strictly PD (det=48)")
    beta_sub = Fraction(1)
    # Greedy 1-by-1 maximum variance picks pivot 0 first (1 + 5 = 6 > 5), then 1 or 2:
    greedy_2_det = det2_i_plus_c_over_beta(cov_subopt, 0, 1, beta_sub)
    global_2_det = det2_i_plus_c_over_beta(cov_subopt, 1, 2, beta_sub)
    # greedy {0,1}: 6*5 - 4 = 26; global {1,2}: 5*5 - 0 = 25 -> wait: 26 > 25!
    # Now scale variance of modes 1, 2 to 49/10 (< 5) with cov(0,1)=cov(0,2)=3:
    # Check PD of [[5, 3, 3], [3, 49/10, 0], [3, 0, 49/10]]:
    # det = 49/10 * (5 * 49/10 - 9 - 9) = 49/10 * (245/10 - 18) = 49/10 * 65/10 = 3185/100 > 0!
    cov_subopt2 = [
        [Fraction(5), Fraction(3), Fraction(3)],
        [Fraction(3), Fraction(49, 10), Fraction(0)],
        [Fraction(3), Fraction(0), Fraction(49, 10)],
    ]
    require_eq(det3(cov_subopt2), Fraction(637, 20), "cov_subopt2 is strictly PD (det=637/20 > 0)")
    # Greedy step 1 picks site 0 because C_00 = 5 > 49/10 = C_11 = C_22!
    # Best pair containing 0 has det(I + C_{0,1}) = 6 * (59/10) - 9 = 354/10 - 90/10 = 264/10 = 132/5 = 26.4!
    # Global best pair {1, 2} has det(I + C_{1,2}) = (59/10)^2 = 3481/100 = 34.81 > 26.4!!
    greedy_pair_det = det2_i_plus_c_over_beta(cov_subopt2, 0, 1, beta_sub)
    global_pair_det = det2_i_plus_c_over_beta(cov_subopt2, 1, 2, beta_sub)
    require_eq(greedy_pair_det, Fraction(132, 5), "Greedy Schur 2-subset det = 132/5")
    require_eq(global_pair_det, Fraction(3481, 100), "Global optimal 2-subset det = 3481/100")
    require(
        global_pair_det > greedy_pair_det,
        "Greedy 1-by-1 maximum Schur pivot is strictly suboptimal on star-correlated PD Gram",
    )

    # 3.3: Upgrade PR #11 DiffusionThermalBridge.lean hadamard_gap_n3_identity to ordered-ring PSD bound
    # Build 3x3 PSD integer Gram matrices G = B^T B for integer 3x3 B with G_00 > 0:
    psd_hadamard_cases = 0
    for a in (-2, -1, 1, 2):
        for b in (-2, 0, 1):
            for c in (-1, 0, 2):
                for d in (-1, 1, 2):
                    # B rows
                    b_rows = [
                        (a, b, c),
                        (0, d, b),
                        (c, -a, d),
                    ]
                    g_mat = [
                        [
                            sum(b_rows[k][i] * b_rows[k][j] for k in range(3))
                            for j in range(3)
                        ]
                        for i in range(3)
                    ]
                    g00, g01, g02 = g_mat[0][0], g_mat[0][1], g_mat[0][2]
                    g11, g12, g22 = g_mat[1][1], g_mat[1][2], g_mat[2][2]
                    require(g00 > 0, "G_00 > 0")
                    require(g00 * g11 - g01 * g01 >= 0, "2x2 minor (0,1) >= 0")
                    require(g00 * g22 - g02 * g02 >= 0, "2x2 minor (0,2) >= 0")
                    det_g = (
                        g00 * (g11 * g22 - g12 * g12)
                        - g01 * (g01 * g22 - g12 * g02)
                        + g02 * (g01 * g12 - g11 * g02)
                    )
                    sos_rhs = (
                        (g00 * g12 - g01 * g02) ** 2
                        + (g01 * g01) * (g00 * g22 - g02 * g02)
                        + (g02 * g02) * (g00 * g11 - g01 * g01)
                        + (g01 * g02) ** 2
                    )
                    require_eq(
                        g00 * (g00 * g11 * g22 - det_g),
                        sos_rhs,
                        "PR#11 3x3 Hadamard SOS decomposition",
                    )
                    require(det_g <= g00 * g11 * g22, "Ordered-ring 3x3 PSD Hadamard det inequality")
                    if g01 == 0 and g02 == 0 and g12 == 0:
                        require_eq(det_g, g00 * g11 * g22, "Diagonal equality case")
                    else:
                        require(det_g < g00 * g11 * g22, "Strict off-diagonal Hadamard gap")
                    psd_hadamard_cases += 1

    return {
        "pact_stock_vs_naive_vs_sound": f"{stock_sel} vs {naive_bug_sel} vs {sound_schur_sel}",
        "pact_det_coupled_vs_indep": f"{gain_coupled_02} vs {gain_indep_01}",
        "schur_3step_target_det": str(target_det3),
        "greedy_vs_global_2subset_det": f"{greedy_pair_det} < {global_pair_det}",
        "psd_hadamard_n3_cases": psd_hadamard_cases,
    }


def main() -> None:
    s1 = verify_suite1_sana_rope_gdn()
    s2 = verify_suite2_coarsening_reversal()
    s3 = verify_suite3_transport_pontryagin_hadamard()
    s4 = verify_suite4_diffusion_repo_gaps()

    payload = {
        "suite1_sana_rope_gdn": s1,
        "suite2_coarsening_reversal": s2,
        "suite3_transport_pontryagin_hadamard": s3,
        "suite4_diffusion_repo_gaps": s4,
        "total_exact_checks": _CHECKS,
        "verdict": "ALL_DIFFUSION_CONVERGENCE_ORACLES_PASS",
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    payload["payload_sha256"] = digest
    print(json.dumps(payload, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
