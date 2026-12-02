#!/usr/bin/env python3
"""
exact_q_cascade_oracle.py — Track S258 / EXP-Q126 Arm 1
Pure exact-Q (fractions.Fraction / int) oracle for:
  1. Series-Parallel quantization variance dilution (R_par < R_ser) and
     hybrid spine-vs-parallel variance collapse ordering.
  2. Dynamic L1d -> L2 -> L3 silicon-impedance ladder expected latency
     inequality E[T_cascade] < T_tier2 and exact critical exit thresholds.
  3. Lossless 1-bit XNOR & 2-bit 32-row-tiled packing round-trips and exact
     split-byte 16-entry nibble-LUT integer matvec equivalence.
  4. Exact-Q roofline lower bound T_roof = max(N_bytes/BW, N_ops/Peak).

Strict invariants: ZERO floats, ZERO float division ('/'), ZERO bare asserts.
"""

from __future__ import annotations

from fractions import Fraction


def require_true(cond: bool, msg: str) -> None:
    if cond is not True:
        raise ValueError(msg)


def require_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(name + " must be exact int, got " + type(val).__name__)
    return val


def require_pos_frac(val: object, name: str) -> Fraction:
    if type(val) is not Fraction or val <= Fraction(0, 1):
        raise ValueError(name + " must be positive Fraction")
    return val


def frac_inv(q: Fraction) -> Fraction:
    require_pos_frac(q, "q")
    return Fraction(q.denominator, q.numerator)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if type(a) is not Fraction or type(b) is not Fraction or b == Fraction(0, 1):
        raise ValueError("frac_div requires Fraction operands and nonzero denominator")
    return a * Fraction(b.denominator, b.numerator)


def frac_str(q: Fraction) -> str:
    return str(q.numerator) + "/" + str(q.denominator)


def frac_to_decimal_str(q: Fraction, digits: int = 6) -> str:
    """Convert exact Fraction to fixed decimal string using pure integer arithmetic."""
    require_int(digits, "digits")
    require_true(digits >= 0, "digits must be non-negative")
    sign = "-" if q < Fraction(0, 1) else ""
    aq = -q if q < Fraction(0, 1) else q
    scale = 1
    for _ in range(digits):
        scale *= 10
    scaled_num = aq.numerator * scale
    rounded = (2 * scaled_num + aq.denominator) // (2 * aq.denominator)
    int_part = rounded // scale
    frac_part = rounded % scale
    if digits == 0:
        return sign + str(int_part)
    return sign + str(int_part) + "." + str(frac_part).zfill(digits)


# =========================================================================
# 1. Series-Parallel Quantization Variance Dilution (R_par < R_ser)
# =========================================================================

# Shared exact rational parallel residual gain constants (synchronized with runtime):
#   branch_scale(B) = BRANCH_GAIN / B = 2 / B  (Tier0 B=4 -> 1/2; Full B=8 -> 1/4)
# Note: both 1/2 (0.5) and 1/4 (0.25) are exact dyadic rationals in IEEE-754 float32.
BRANCH_GAIN_NUM = 2
BRANCH_GAIN_DEN = 1
TIER0_N_BRANCHES = 4
FULL_N_BRANCHES = 8
TIER0_BRANCH_SCALE_NUM = Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * TIER0_N_BRANCHES).numerator
TIER0_BRANCH_SCALE_DEN = Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * TIER0_N_BRANCHES).denominator
FULL_BRANCH_SCALE_NUM = Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * FULL_N_BRANCHES).numerator
FULL_BRANCH_SCALE_DEN = Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * FULL_N_BRANCHES).denominator


def branch_scale_q(n_branches: int) -> Fraction:
    """Exact rational parallel residual gain branch_scale = BRANCH_GAIN / B."""
    require_int(n_branches, "n_branches")
    require_true(n_branches >= 1, "n_branches must be positive")
    return Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * n_branches)


def scaled_parallel_variance(r_branch: Fraction, n_branches: int, scale_q: Fraction) -> Fraction:
    """Exact variance of scale_q * sum_{b=1}^B e_b for B i.i.d. branches with variance r_branch.

    Var(scale_q * sum e_b) = scale_q^2 * B * r_branch.
    When scale_q = 1 / B, this identically equals R_par = r_branch / B.
    """
    require_pos_frac(r_branch, "r_branch")
    require_int(n_branches, "n_branches")
    require_true(n_branches >= 1, "n_branches must be positive")
    require_pos_frac(scale_q, "scale_q")
    return scale_q * scale_q * Fraction(n_branches, 1) * r_branch


def series_resistance(rs: list[Fraction]) -> Fraction:
    require_true(len(rs) >= 1, "series_resistance requires >= 1 element")
    acc = Fraction(0, 1)
    for idx, r in enumerate(rs):
        acc += require_pos_frac(r, "rs[" + str(idx) + "]")
    return acc


def parallel_resistance(rs: list[Fraction]) -> Fraction:
    require_true(len(rs) >= 1, "parallel_resistance requires >= 1 element")
    cond = Fraction(0, 1)
    for idx, r in enumerate(rs):
        cond += frac_inv(require_pos_frac(r, "rs[" + str(idx) + "]"))
    return frac_inv(cond)


def quant_noise_resistance(bits: int) -> Fraction:
    """Exact rational uniform-quantization variance R(b) = 1 / (3 * (2^b - 1)^2) on [-1, 1]."""
    require_int(bits, "bits")
    require_true(bits >= 1 and bits <= 16, "bits must be in [1, 16]")
    levels_minus_one = (1 << bits) - 1
    return Fraction(1, 3 * levels_minus_one * levels_minus_one)


def verify_series_parallel_theorem() -> dict[str, object]:
    """Prove R_par < min(R_k) < R_ser and hybrid spine-vs-parallel variance collapse in Q."""
    equal_branch_proofs: list[dict[str, object]] = []
    r_2bit = quant_noise_resistance(2)
    for n_branches in (2, 4, 8, 16):
        rs = [r_2bit for _ in range(n_branches)]
        r_ser = series_resistance(rs)
        r_par = parallel_resistance(rs)
        unit_scale = Fraction(1, n_branches)
        r_par_unit = scaled_parallel_variance(r_2bit, n_branches, unit_scale)
        dep_scale = branch_scale_q(n_branches)
        r_par_dep = scaled_parallel_variance(r_2bit, n_branches, dep_scale)
        gain_sq = Fraction(BRANCH_GAIN_NUM * BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * BRANCH_GAIN_DEN)
        ratio = frac_div(r_ser, r_par)
        expected_ratio = Fraction(n_branches * n_branches, 1)
        strict_lt = (r_par < r_2bit) and (r_2bit < r_ser)
        require_true(strict_lt, "strict R_par < R_branch < R_ser failed")
        require_true(r_par == frac_div(r_2bit, Fraction(n_branches, 1)), "exact 1/B dilution failed")
        require_true(r_par_unit == r_par, "scaled_parallel_variance(1/B) != parallel_resistance")
        require_true(r_par_dep == gain_sq * r_par, "scaled_parallel_variance(g/B) != g^2 * parallel_resistance")
        require_true(ratio == expected_ratio, "R_ser / R_par must equal B^2 exactly")
        equal_branch_proofs.append(
            {
                "B": n_branches,
                "deployed_branch_scale_q": frac_str(dep_scale),
                "R_branch_q": frac_str(r_2bit),
                "R_par_unit_1_over_B_q": frac_str(r_par),
                "R_par_deployed_q": frac_str(r_par_dep),
                "R_ser_q": frac_str(r_ser),
                "R_ser_over_R_par_unit_q": frac_str(ratio),
                "strict_R_par_lt_R_ser": strict_lt,
            }
        )

    # Heterogeneous branch noise resistances (e.g., 1-bit + 2-bit + 3-bit + 8-bit branches)
    het_rs = [
        quant_noise_resistance(1),
        quant_noise_resistance(2),
        quant_noise_resistance(3),
        quant_noise_resistance(8),
    ]
    het_par = parallel_resistance(het_rs)
    het_ser = series_resistance(het_rs)
    het_min = min(het_rs)
    het_strict = (het_par < het_min) and (het_min < het_ser)
    require_true(het_strict, "heterogeneous R_par < min < R_ser failed")

    # Hybrid Series-Parallel Architecture Comparison (B = 8 parallel branches + 3 serial spine stages)
    # Parameterized explicitly with the EXACT deployed branch_scale = branch_scale_q(B) = 2/B = 1/4!
    n_par = FULL_N_BRANCHES
    full_scale = branch_scale_q(n_par)
    tier0_scale = branch_scale_q(TIER0_N_BRANCHES)
    r_1b = quant_noise_resistance(1)
    r_2b = quant_noise_resistance(2)
    r_8b = quant_noise_resistance(8)

    # Exact deployed circuit variance:
    #   R_total = R_spine_in + R_spine_mid + R_spine_head + (g/B)^2 * B * R_branch
    # For g = 2, B = 8: branch_scale = 2/8 = 1/4 => (1/4)^2 * 8 = 1/2 * R_branch (4x ideal 1/B variance).
    r_b0_int8 = series_resistance([r_8b, r_8b, r_8b]) + scaled_parallel_variance(r_8b, n_par, full_scale)
    r_sp_2bit = series_resistance([r_8b, r_8b, r_8b]) + scaled_parallel_variance(r_2b, n_par, full_scale)
    r_sp_1bit = series_resistance([r_8b, r_8b, r_8b]) + scaled_parallel_variance(r_1b, n_par, full_scale)
    r_b1_u2b = series_resistance([r_2b, r_2b, r_2b]) + scaled_parallel_variance(r_2b, n_par, full_scale)
    r_r5_s1b = series_resistance([r_1b, r_1b, r_1b]) + scaled_parallel_variance(r_8b, n_par, full_scale)

    # Under deployed g = 2 (scale = 1/4), honest exact ordering is:
    #   B0_int8 (7/390150) < M_sp_2bit (7231/390150) < B1_u2bit (7/54) < M_sp_1bit (21677/130050) < R5_spine_1bit (390151/390150)
    ordering_ok = (
        (r_b0_int8 < r_sp_2bit)
        and (r_sp_2bit < r_b1_u2b)
        and (r_b1_u2b < r_sp_1bit)
        and (r_sp_1bit < r_r5_s1b)
    )
    require_true(r_b0_int8 < r_sp_2bit, "B0_uniform_int8 < M_sp_bitwise_2bit failed")
    require_true(r_sp_2bit < r_b1_u2b, "M_sp_bitwise_2bit < B1_uniform_2bit failed")
    require_true(r_b1_u2b < r_sp_1bit, "B1_uniform_2bit < M_sp_bitwise_1bit failed under g=2")
    require_true(r_sp_1bit < r_r5_s1b, "M_sp_bitwise_1bit < R5_spine_1bit_collapse failed")

    gain_vs_b1 = frac_div(r_b1_u2b, r_sp_2bit)
    gain_vs_r5 = frac_div(r_r5_s1b, r_sp_2bit)
    sp_passed = all(bool(p["strict_R_par_lt_R_ser"]) for p in equal_branch_proofs) and het_strict and ordering_ok

    return {
        "passed": sp_passed,
        "equal_branch_proofs": equal_branch_proofs,
        "heterogeneous_proof": {
            "R_list_q": [frac_str(x) for x in het_rs],
            "R_par_q": frac_str(het_par),
            "R_min_q": frac_str(het_min),
            "R_ser_q": frac_str(het_ser),
            "strict_R_par_lt_min_lt_R_ser": het_strict,
        },
        "hybrid_circuit_variance_q": {
            "B": n_par,
            "branch_gain_q": frac_str(Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN)),
            "branch_scale_q": frac_str(full_scale),
            "tier0_branch_scale_q": frac_str(tier0_scale),
            "B0_uniform_int8": frac_str(r_b0_int8),
            "M_sp_bitwise_2bit": frac_str(r_sp_2bit),
            "B1_uniform_2bit": frac_str(r_b1_u2b),
            "M_sp_bitwise_1bit": frac_str(r_sp_1bit),
            "R5_spine_1bit_collapse": frac_str(r_r5_s1b),
            "deployed_ordering": "B0_uniform_int8 < M_sp_bitwise_2bit < B1_uniform_2bit < M_sp_bitwise_1bit < R5_spine_1bit_collapse",
            "strict_ordering_verified": ordering_ok,
            "variance_reduction_sp2bit_vs_b1_u2bit_q": frac_str(gain_vs_b1),
            "variance_reduction_sp2bit_vs_b1_u2bit_dec": frac_to_decimal_str(gain_vs_b1, 4),
            "variance_reduction_sp2bit_vs_r5_spine1b_q": frac_str(gain_vs_r5),
            "variance_reduction_sp2bit_vs_r5_spine1b_dec": frac_to_decimal_str(gain_vs_r5, 4),
        },
    }


# =========================================================================
# 2. Exact Silicon-Impedance Ladder Expected Latency Inequality
# =========================================================================

# Exact Track S255 (EXP-Q124) Intel Core i9-11900H measured rooflines as exact Fractions
S255_BW_L1D_GBS = Fraction(28490, 100)       # 284.90 GB/s (L1d <= 48 KiB)
S255_BW_L2_GBS = Fraction(14779, 100)        # 147.79 GB/s (L2 <= 1280 KiB)
S255_BW_L3_GBS = Fraction(5713, 100)         # 57.13 GB/s  (L3 <= 24 MiB)
S255_BW_DRAM_GBS = Fraction(2233, 100)       # 22.33 GB/s  (DRAM > 24 MiB)
S255_PEAK_INT8_GOPS = Fraction(12894, 100)   # 128.94 GOP/s
S255_PEAK_BITWISE_GBITOPS = Fraction(367697, 100)  # 3676.97 Gbit-ops/s


def exact_roofline_ns(
    n_bytes: int,
    n_ops: int,
    bw_gbs: Fraction,
    compute_gops: Fraction,
) -> tuple[Fraction, str]:
    """Return exact-Q roofline time in nanoseconds (SI: bytes / (GB/s) = ns) and bound type."""
    require_int(n_bytes, "n_bytes")
    require_int(n_ops, "n_ops")
    require_true(n_bytes > 0 and n_ops > 0, "n_bytes and n_ops must be positive")
    require_pos_frac(bw_gbs, "bw_gbs")
    require_pos_frac(compute_gops, "compute_gops")
    t_mem = frac_div(Fraction(n_bytes, 1), bw_gbs)
    t_cmp = frac_div(Fraction(n_ops, 1), compute_gops)
    if t_mem >= t_cmp:
        return t_mem, "memory"
    return t_cmp, "compute"


def expected_cascade_latency(
    t0: Fraction,
    t1: Fraction,
    t2: Fraction,
    alpha0: Fraction,
    alpha1: Fraction,
) -> Fraction:
    """E[T] = T0 + (1 - alpha0)*T1 + (1 - alpha0 - alpha1)*T2 in exact Q."""
    require_pos_frac(t0, "t0")
    require_pos_frac(t1, "t1")
    require_pos_frac(t2, "t2")
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    require_true(zero <= alpha0 <= one, "alpha0 out of [0, 1]")
    require_true(zero <= alpha1 <= one, "alpha1 out of [0, 1]")
    require_true(alpha0 + alpha1 <= one, "alpha0 + alpha1 > 1")
    return t0 + (one - alpha0) * t1 + (one - alpha0 - alpha1) * t2


def compute_sp_net_bytes_exact(
    d_in: int,
    d_h: int,
    n_branches: int,
    d_b: int,
    n_classes: int,
    has_mid: int,
    spine_bits: int,
    branch_bits: int,
) -> dict[str, int]:
    """Compute exact weight, metadata, and total bytes for an Arm 1 Series-Parallel network."""
    for name, v in (
        ("d_in", d_in),
        ("d_h", d_h),
        ("n_branches", n_branches),
        ("d_b", d_b),
        ("n_classes", n_classes),
        ("has_mid", has_mid),
        ("spine_bits", spine_bits),
        ("branch_bits", branch_bits),
    ):
        require_int(v, name)
    require_true(d_in > 0 and (d_in % 64) == 0, "d_in must be positive multiple of 64")
    require_true(d_h > 0 and (d_h % 64) == 0, "d_h must be positive multiple of 64")
    require_true(d_b > 0 and (d_b % 64) == 0, "d_b must be positive multiple of 64")
    require_true(n_branches > 0 and n_classes > 0, "n_branches and n_classes must be positive")
    require_true(has_mid in (0, 1), "has_mid must be 0 or 1")
    require_true(spine_bits in (1, 2, 8), "spine_bits must be 1, 2, or 8")
    require_true(branch_bits in (1, 2, 8), "branch_bits must be 1, 2, or 8")

    spine_params = d_h * d_in + (d_h * d_h if has_mid == 1 else 0) + n_classes * d_h
    branch_params = n_branches * (d_b * d_h + d_h * d_b)
    spine_weight_bytes = (spine_params * spine_bits) // 8
    branch_weight_bytes = (branch_params * branch_bits) // 8

    # FP32 metadata: per-row scales (4 B each), spine biases (4 B each), RMSNorm weights (4 B each)
    spine_meta_rows = (
        (d_h * 3)  # w_in scales + bias + norm1
        + (d_h * 3 if has_mid == 1 else 0)  # w_mid scales + bias + norm2
        + d_h  # norm_out
        + (n_classes * 2)  # w_head scales + bias
    )
    branch_meta_rows = n_branches * (d_b + d_h)  # w_up scales + w_down scales
    meta_bytes = (spine_meta_rows + branch_meta_rows) * 4

    total_bytes = spine_weight_bytes + branch_weight_bytes + meta_bytes
    return {
        "spine_params": spine_params,
        "branch_params": branch_params,
        "total_params": spine_params + branch_params,
        "spine_weight_bytes": spine_weight_bytes,
        "branch_weight_bytes": branch_weight_bytes,
        "meta_bytes": meta_bytes,
        "total_bytes": total_bytes,
    }


def verify_impedance_ladder_theorem() -> dict[str, object]:
    """Prove Z0 < Z1 < Z2 and exact critical exit condition for E[T_cascade] < T_tier2."""
    # Exact silicon memory impedances Z_k = 1 / BW_k (ns per byte)
    z0 = frac_inv(S255_BW_L1D_GBS)
    z1 = frac_inv(S255_BW_L2_GBS)
    z2 = frac_inv(S255_BW_L3_GBS)
    z_strict = (z0 < z1) and (z1 < z2)
    require_true(z_strict, "silicon impedance ladder Z0 < Z1 < Z2 failed")

    # Exact working-set weight+metadata bytes derived from our 3 Arm 1 tier architectures:
    # Tier 0 (L1d): d_in=64, d_h=64, has_mid=0, B=4, d_b=256, C=3 (INT8 spine + 1-bit XNOR parallel)
    t0_layout = compute_sp_net_bytes_exact(64, 64, TIER0_N_BRANCHES, 256, 3, 0, 8, 1)
    # Tier 1 (L2): d_in=256, d_h=384, has_mid=1, B=8, d_b=256, C=3 (INT8 spine + 2-bit LUT parallel)
    t1_layout = compute_sp_net_bytes_exact(256, 384, FULL_N_BRANCHES, 256, 3, 1, 8, 2)
    # Tier 2 (L3): Same architecture all INT8
    t2_layout = compute_sp_net_bytes_exact(256, 384, FULL_N_BRANCHES, 256, 3, 1, 8, 8)

    w0_bytes = t0_layout["total_bytes"]
    w1_bytes = t1_layout["total_bytes"]
    w2_bytes = t2_layout["total_bytes"]

    cache_fit_ok = (w0_bytes <= 44 * 1024) and (w1_bytes <= 1024 * 1024) and (w2_bytes > 1280 * 1024)
    require_true(w0_bytes <= 44 * 1024, "Tier 0 exceeds 44 KiB L1d budget")
    require_true(w1_bytes <= 1024 * 1024, "Tier 1 exceeds 1 MiB L2 budget")
    require_true(w2_bytes > 1280 * 1024, "Tier 2 must spill past 1280 KiB L2 into L3")

    # Pure memory-transfer roofline times T_k = W_k * Z_k (ns)
    t0_mem = Fraction(w0_bytes, 1) * z0
    t1_mem = Fraction(w1_bytes, 1) * z1
    t2_mem = Fraction(w2_bytes, 1) * z2
    t_strict = (t0_mem < t1_mem) and (t1_mem < t2_mem)
    require_true(t_strict, "T0_mem < T1_mem < T2_mem failed")

    # Exact critical threshold when alpha1 = 0:
    # E[T] < T2 <=> alpha0 * (T1 + T2) > T0 + T1 <=> alpha0 > (T0 + T1) / (T1 + T2)
    alpha0_crit = frac_div(t0_mem + t1_mem, t1_mem + t2_mem)
    crit_in_unit = Fraction(0, 1) < alpha0_crit < Fraction(1, 1)
    require_true(crit_in_unit, "alpha0_crit must lie in (0, 1)")

    # Verify exact boundary identity: at alpha0 = alpha0_crit, alpha1 = 0, E[T] == T2
    e_at_crit = expected_cascade_latency(t0_mem, t1_mem, t2_mem, alpha0_crit, Fraction(0, 1))
    boundary_eq = (e_at_crit == t2_mem)
    require_true(boundary_eq, "exact boundary E[T(alpha0_crit, 0)] == T2 failed")

    # Verify strict inequality & monotonicity across grid of exit fractions
    grid_points: list[dict[str, object]] = []
    prev_e: Fraction | None = None
    grid_ok = True
    for num in (0, 2, 4, 5, 6, 7, 8, 9):
        a0 = Fraction(num, 10)
        rem = Fraction(1, 1) - a0
        a1 = rem * Fraction(1, 2)
        e_t = expected_cascade_latency(t0_mem, t1_mem, t2_mem, a0, a1)
        speedup = frac_div(t2_mem, e_t)
        lhs_cond = a0 * (t1_mem + t2_mem) + a1 * t2_mem
        rhs_cond = t0_mem + t1_mem
        beats_t2 = e_t < t2_mem
        iff_ok = (beats_t2 == (lhs_cond > rhs_cond))
        require_true(iff_ok, "iff speedup condition failed")
        mono_ok = True if prev_e is None else (e_t < prev_e)
        require_true(mono_ok, "expected latency must strictly decrease as alpha0 rises")
        grid_ok = grid_ok and iff_ok and mono_ok
        prev_e = e_t
        grid_points.append(
            {
                "alpha0_q": frac_str(a0),
                "alpha1_q": frac_str(a1),
                "alpha2_q": frac_str(Fraction(1, 1) - a0 - a1),
                "E_T_mem_ns_dec": frac_to_decimal_str(e_t, 3),
                "speedup_over_t2_dec": frac_to_decimal_str(speedup, 4),
                "beats_t2": beats_t2,
            }
        )

    ladder_passed = z_strict and cache_fit_ok and t_strict and crit_in_unit and boundary_eq and grid_ok
    return {
        "passed": ladder_passed,
        "silicon_impedances_ns_per_byte_q": {
            "Z0_L1d": frac_str(z0),
            "Z1_L2": frac_str(z1),
            "Z2_L3": frac_str(z2),
            "strict_Z0_lt_Z1_lt_Z2": z_strict,
        },
        "tier_working_set_bytes": {
            "tier0_L1d": w0_bytes,
            "tier1_L2": w1_bytes,
            "tier2_L3": w2_bytes,
        },
        "tier_mem_roofline_ns_dec": {
            "T0_L1d": frac_to_decimal_str(t0_mem, 3),
            "T1_L2": frac_to_decimal_str(t1_mem, 3),
            "T2_L3": frac_to_decimal_str(t2_mem, 3),
        },
        "alpha0_critical_at_alpha1_0_q": frac_str(alpha0_crit),
        "alpha0_critical_at_alpha1_0_dec": frac_to_decimal_str(alpha0_crit, 6),
        "exact_boundary_equality_verified": boundary_eq,
        "grid_verification": grid_points,
    }


# =========================================================================
# 3. Pure-Integer Bit-Packing Lossless Round-Trip & Exact LUT Equivalence
# =========================================================================

def _splitmix64(x: int) -> int:
    mask = (1 << 64) - 1
    x = (x + 0x9E3779B97F4A7C15) & mask
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & mask
    return (x ^ (x >> 31)) & mask


def pack_1bit_exact(signs: list[int], m_rows: int, k_cols: int) -> list[int]:
    require_int(m_rows, "m_rows")
    require_int(k_cols, "k_cols")
    require_true(m_rows > 0 and k_cols > 0 and (k_cols % 64) == 0, "invalid 1bit shape")
    require_true(len(signs) == m_rows * k_cols, "signs length mismatch")
    n_words = k_cols // 64
    out: list[int] = [0] * (m_rows * n_words)
    for r in range(m_rows):
        row_off = r * k_cols
        dst_off = r * n_words
        for w in range(n_words):
            bits = 0
            base = row_off + w * 64
            for b in range(64):
                v = require_int(signs[base + b], "signs elem")
                if v >= 0:
                    bits |= (1 << b)
            out[dst_off + w] = bits
    return out


def unpack_1bit_exact(packed: list[int], m_rows: int, k_cols: int) -> list[int]:
    require_int(m_rows, "m_rows")
    require_int(k_cols, "k_cols")
    require_true(m_rows > 0 and k_cols > 0 and (k_cols % 64) == 0, "invalid 1bit shape")
    n_words = k_cols // 64
    require_true(len(packed) == m_rows * n_words, "packed 1bit length mismatch")
    out: list[int] = [0] * (m_rows * k_cols)
    for r in range(m_rows):
        src_off = r * n_words
        dst_off = r * k_cols
        for w in range(n_words):
            bits = require_int(packed[src_off + w], "packed word")
            base = dst_off + w * 64
            for b in range(64):
                out[base + b] = 1 if ((bits >> b) & 1) else -1
    return out


def pack_2bit_tiles_exact(codes: list[int], m_rows: int, k_cols: int) -> list[int]:
    require_int(m_rows, "m_rows")
    require_int(k_cols, "k_cols")
    require_true(m_rows > 0 and k_cols > 0 and (k_cols % 4) == 0, "invalid 2bit shape")
    require_true(len(codes) == m_rows * k_cols, "codes length mismatch")
    n_groups = k_cols // 4
    full_rows = (m_rows // 32) * 32
    out: list[int] = [0] * (m_rows * n_groups)

    for i in range(0, full_rows, 32):
        tile_off = i * n_groups
        for g in range(n_groups):
            col = g * 4
            dst_base = tile_off + g * 32
            for r in range(32):
                src = (i + r) * k_cols + col
                c0 = require_int(codes[src + 0], "c0")
                c1 = require_int(codes[src + 1], "c1")
                c2 = require_int(codes[src + 2], "c2")
                c3 = require_int(codes[src + 3], "c3")
                require_true(0 <= c0 <= 3 and 0 <= c1 <= 3 and 0 <= c2 <= 3 and 0 <= c3 <= 3, "code out of range")
                out[dst_base + r] = c0 | (c1 << 2) | (c2 << 4) | (c3 << 6)

    for i in range(full_rows, m_rows):
        dst_off = i * n_groups
        row_off = i * k_cols
        for g in range(n_groups):
            src = row_off + g * 4
            c0 = require_int(codes[src + 0], "c0")
            c1 = require_int(codes[src + 1], "c1")
            c2 = require_int(codes[src + 2], "c2")
            c3 = require_int(codes[src + 3], "c3")
            require_true(0 <= c0 <= 3 and 0 <= c1 <= 3 and 0 <= c2 <= 3 and 0 <= c3 <= 3, "code out of range")
            out[dst_off + g] = c0 | (c1 << 2) | (c2 << 4) | (c3 << 6)
    return out


def unpack_2bit_tiles_exact(packed: list[int], m_rows: int, k_cols: int) -> list[int]:
    require_int(m_rows, "m_rows")
    require_int(k_cols, "k_cols")
    require_true(m_rows > 0 and k_cols > 0 and (k_cols % 4) == 0, "invalid 2bit shape")
    n_groups = k_cols // 4
    require_true(len(packed) == m_rows * n_groups, "packed 2bit length mismatch")
    full_rows = (m_rows // 32) * 32
    out: list[int] = [0] * (m_rows * k_cols)

    for i in range(0, full_rows, 32):
        tile_off = i * n_groups
        for g in range(n_groups):
            col = g * 4
            src_base = tile_off + g * 32
            for r in range(32):
                b = require_int(packed[src_base + r], "packed byte")
                dst = (i + r) * k_cols + col
                out[dst + 0] = b & 3
                out[dst + 1] = (b >> 2) & 3
                out[dst + 2] = (b >> 4) & 3
                out[dst + 3] = (b >> 6) & 3

    for i in range(full_rows, m_rows):
        src_off = i * n_groups
        row_off = i * k_cols
        for g in range(n_groups):
            b = require_int(packed[src_off + g], "packed byte")
            dst = row_off + g * 4
            out[dst + 0] = b & 3
            out[dst + 1] = (b >> 2) & 3
            out[dst + 2] = (b >> 4) & 3
            out[dst + 3] = (b >> 6) & 3
    return out


def verify_bitpacking_and_lut_oracle() -> dict[str, object]:
    """Verify 1-bit & 2-bit lossless round-trips and exact algebraic kernel identities."""
    # 1. Exact 1-bit XNOR-popcnt round-trip + algebraic dot-product identity
    rng = 0x123456789ABCDEF0
    m1, k1 = 37, 192
    w1_signs: list[int] = []
    for _ in range(m1 * k1):
        rng = _splitmix64(rng)
        w1_signs.append(1 if (rng & 1) else -1)
    x1_signs: list[int] = []
    for _ in range(k1):
        rng = _splitmix64(rng)
        x1_signs.append(1 if (rng & 1) else -1)

    w1_packed = pack_1bit_exact(w1_signs, m1, k1)
    w1_rt = unpack_1bit_exact(w1_packed, m1, k1)
    xnor_rt_exact = (w1_rt == w1_signs)
    require_true(xnor_rt_exact, "1-bit lossless round-trip failed")
    x1_packed = pack_1bit_exact(x1_signs, 1, k1)

    n_words = k1 // 64
    xnor_parity_exact = True
    for r in range(m1):
        direct_dot = 0
        for c in range(k1):
            direct_dot += w1_signs[r * k1 + c] * x1_signs[c]
        xor_cnt = 0
        for w in range(n_words):
            xor_cnt += (w1_packed[r * n_words + w] ^ x1_packed[w]).bit_count()
        xnor_dot = k1 - 2 * xor_cnt
        row_ok = (direct_dot == xnor_dot)
        require_true(row_ok, "1-bit XNOR identity mismatch")
        xnor_parity_exact = xnor_parity_exact and row_ok

    # 2. Exact 2-bit 32-row-tiled round-trip + split-byte 16-entry nibble-LUT identity
    m2, k2 = 67, 132
    codebook = [-3, -1, 1, 3]
    codes: list[int] = []
    for _ in range(m2 * k2):
        rng = _splitmix64(rng)
        codes.append(rng & 3)
    x2: list[int] = []
    for _ in range(k2):
        rng = _splitmix64(rng)
        x2.append((rng % 255) - 127)

    w2_packed = pack_2bit_tiles_exact(codes, m2, k2)
    w2_rt = unpack_2bit_tiles_exact(w2_packed, m2, k2)
    lut2_rt_exact = (w2_rt == codes)
    require_true(lut2_rt_exact, "2-bit 32-row-tiled lossless round-trip failed")

    # Verify split-byte 16-entry LUT reconstructs exact signed 16-bit pair sums and dot product
    n_pairs = k2 // 2
    lut_lo: list[list[int]] = []
    lut_hi: list[list[int]] = []
    for p in range(n_pairs):
        lo_p = [0] * 16
        hi_p = [0] * 16
        for c1 in range(4):
            for c0 in range(4):
                val = codebook[c0] * x2[2 * p] + codebook[c1] * x2[2 * p + 1]
                u16 = val & 0xFFFF
                nib = (c1 << 2) | c0
                lo_p[nib] = u16 & 0xFF
                hi_p[nib] = (u16 >> 8) & 0xFF
        lut_lo.append(lo_p)
        lut_hi.append(hi_p)

    lut2_parity_exact = True
    for r in range(m2):
        direct_dot = 0
        for c in range(k2):
            direct_dot += codebook[codes[r * k2 + c]] * x2[c]
        lut_dot = 0
        for p in range(n_pairs):
            nib = (codes[r * k2 + 2 * p + 1] << 2) | codes[r * k2 + 2 * p]
            u16 = lut_lo[p][nib] | (lut_hi[p][nib] << 8)
            s16 = u16 - 65536 if u16 >= 32768 else u16
            lut_dot += s16
        row_ok = (direct_dot == lut_dot)
        require_true(row_ok, "2-bit split-byte LUT identity mismatch")
        lut2_parity_exact = lut2_parity_exact and row_ok

    # Exact int16 accumulator non-overflow proof for 16 groups (32 pairs = 64 cols)
    max_abs_pair = 3 * 128 + 3 * 128
    max_32_pairs = 32 * max_abs_pair
    int16_safe = (max_32_pairs == 24576) and (max_32_pairs < 32767)
    require_true(int16_safe, "int16 non-overflow bound failed")

    pack_passed = xnor_rt_exact and xnor_parity_exact and lut2_rt_exact and lut2_parity_exact and int16_safe
    return {
        "passed": pack_passed,
        "xnor_1bit_shape": [m1, k1],
        "xnor_1bit_roundtrip_exact": xnor_rt_exact,
        "xnor_1bit_algebraic_parity_exact": xnor_parity_exact,
        "lut2_2bit_shape": [m2, k2],
        "lut2_2bit_roundtrip_exact": lut2_rt_exact,
        "lut2_split_byte_nibble_parity_exact": lut2_parity_exact,
        "int16_flush_block_pairs": 32,
        "int16_max_abs_sum": max_32_pairs,
        "int16_limit": 32767,
        "int16_overflow_impossible": int16_safe,
    }


def run_all_exact_q_checks() -> dict[str, object]:
    sp = verify_series_parallel_theorem()
    ladder = verify_impedance_ladder_theorem()
    pack = verify_bitpacking_and_lut_oracle()
    all_pass = bool(sp["passed"]) and bool(ladder["passed"]) and bool(pack["passed"])
    require_true(all_pass, "exact-Q oracle checks failed")
    return {
        "schema": "aletheia.s258_arm1_exact_q_oracle.v1",
        "zero_floats_exact_q": True,
        "all_passed": all_pass,
        "series_parallel_variance_dilution": sp,
        "silicon_impedance_ladder": ladder,
        "bitpacking_and_lut_equivalence": pack,
    }


if __name__ == "__main__":
    result = run_all_exact_q_checks()
    print("EXACT_Q_ORACLE_PASS all_passed=" + str(result["all_passed"]))
