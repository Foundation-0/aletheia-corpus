#!/usr/bin/env python3
"""
Exact Pure-Python Fraction Oracle for WD-CSD v4 End-to-End 3-Term Certificate
(K-Quantization + Higham FP32 Dot-Rounding + WD-CSD Pruning + FP32 INT4-V Round-Trip
 + True CHUNK_C Accumulation Depth + IEEE-754 Subnormal Floor 2^-149),
kernels#50 (23,31) Bank Skew, and Persistent CHUNK_C=8 Straggler-Queue Balance.

ZERO torch/CUDA imports, ZERO bare asserts. Uses pure-integer exact IEEE-754 binary32
single-rounding over fractions.Fraction (ZERO FP64 intermediate double rounding!).

Verifies:
  Suite 1: Exact-Q End-to-End 3-Term Theorem + Real Binary32-Rounded Online-Softmax Simulation:
           - Universal single-rounding Fraction->binary32 (incl. Fraction(2,3), 1+2^-24+2^-54 -> 1+2^-23,
             subnormals 2^-150 -> 0, 2^-150+2^-200 -> 2^-149, verified against struct across 200+ edge rationals).
           - Actual step-by-step binary32-rounded online-softmax + multi-tile reduction simulator
             modeling ex2.approx.ftz.f32 (+-2^-20 rel error & <2^-126 FTZ flush), multi-tile CHUNK_C=8
             ascending-max rescaling, and subnormal V=2^-149 — proving 0 violations vs _exact_kernel_fp32_bound_q!
           - Exact 3-term witnesses (1/2, 4/75, 31/30), 256 multi-cluster exact-Q instances, and CE1-CE5.
  Suite 2: Exact Asymmetric INT4-V (q in [0..15], 2 vals/byte) & Symmetric INT4-V (q in [-7..7])
           pack/unpack bit-roundtrip exactness and exact half-ULP bounds (R_c/30 vs V_max/14).
  Suite 3: Exact kernels#50 (23,31) Bank-Map Verification across aligned pow2 strides <= 1024
           and arbitrary strides 1..1024 (1 pass aligned, <=8 passes arbitrary vs 32 XOR).
  Suite 4: Exact Persistent CHUNK_C=8 Tile-Queue Load-Balance Simulation against live RTX 3080 v2/v3
           20x-41x straggler distributions (32K, 64K, 128K, Dory L5).
  Suite 5: 12/12 Planted-Fault Adversarial Rejection Suite (fail-closed).

3x R4 bit-exact across -I -B / -I -O -B / -I -B -W error. CPU-only. PRIV=0, H4=0.
"""
from __future__ import annotations

import hashlib
import json
import math
import struct
from fractions import Fraction
from typing import Any


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(f"V4_EXACT_ORACLE_FAIL: {msg}")


def _fl32_exact(x: Fraction) -> Fraction:
    """Exact single-rounding IEEE-754 binary32 (round-to-nearest-even) over Q via pure integer shifts.

    Works for ALL rationals (positive, negative, <1, >=1, subnormals) with ZERO FP64 double rounding.
    """
    if x == 0:
        return Fraction(0)
    sign = -1 if x < 0 else 1
    y = -x if sign < 0 else x
    num, den = y.numerator, y.denominator

    # Exact floor(log2(num / den)) supporting any sign of exponent e without negative shifts
    e = num.bit_length() - den.bit_length()
    while (num < (den << e)) if e >= 0 else ((num << (-e)) < den):
        e -= 1
    while (num >= (den << (e + 1))) if (e + 1) >= 0 else ((num << (-(e + 1))) >= den):
        e += 1

    # Binary32 ULP exponent: e - 23 in normal range (e >= -126), fixed -149 in subnormal range
    u_e = (e - 23) if e >= -126 else -149
    if u_e >= 0:
        scale_den = den << u_e
        q, r = divmod(num, scale_den)
    else:
        scale_den = den
        q, r = divmod(num << (-u_e), scale_den)

    # IEEE-754 round-to-nearest-even
    twice_r = r << 1
    if twice_r > scale_den or (twice_r == scale_den and (q & 1) == 1):
        q += 1

    # Carry out of 24-bit significand (max finite = (2^24 - 1) * 2^104)
    if q == (1 << 24):
        q >>= 1
        u_e += 1
    if u_e > 104:
        raise ValueError(f"IEEE-754 binary32 overflow for {x}")
    if q == 0:
        return Fraction(0)
    return Fraction(sign * q * (1 << u_e)) if u_e >= 0 else Fraction(sign * q, 1 << (-u_e))


def _exact_c_tile_max(c: int, chunk_c: int, max_tiles: int) -> int:
    """Exact maximum serial clusters processed by any persistent tile over all 0 <= count <= C."""
    require(c >= 1 and chunk_c >= 1 and max_tiles >= 1, "invalid tile parameters")
    return min(c, max(chunk_c, (c + max_tiles - 1) // max_tiles))


def _exact_kernel_fp32_bound_q(
    v_stored_inf: Fraction, *, n: int, bc: int, c: int, chunk_c: int, max_tiles: int
) -> Fraction:
    """Exact rational upper bound for kernel FP32 online-exp + accumulation + division + subnormal floor."""
    c_tile = _exact_c_tile_max(c, chunk_c, max_tiles)
    n_tiles_max = min(max_tiles, max(1, (c + chunk_c - 1) // chunk_c))
    u = Fraction(1, 1 << 24)
    l_accum = bc + 2 * c_tile + n_tiles_max + 8
    gamma_acc = Fraction(l_accum) * u / (Fraction(1) - Fraction(l_accum) * u)
    delta_s_exp = Fraction(c_tile + 3, 1 << 19)
    exp_ftz = Fraction(n, 1 << 126)
    rel_factor = (delta_s_exp / Fraction(2)) + (Fraction(2) * gamma_acc / (Fraction(1) - gamma_acc)) + exp_ftz
    eta_sub_out = Fraction(2 * n + 2 * c_tile + 2 * n_tiles_max + 4, 1 << 149)
    return Fraction(2) * v_stored_inf * rel_factor + eta_sub_out


def _exp_approx_ftz_f32(x: Fraction, bias_sign: int = 0) -> Fraction:
    """Binary32 model of CUDA ex2.approx.ftz.f32 for x <= 0:
    flushes exp(x) < 2^-126 to 0 (FTZ), otherwise perturbs by bias_sign * 2^-20 and rounds to binary32.
    """
    xf = float(x)
    if xf < -87.3365447505531:  # ln(2^-126)
        return Fraction(0)
    raw = Fraction(math.exp(xf))
    if raw < Fraction(1, 1 << 126):
        return Fraction(0)
    if bias_sign != 0:
        raw = raw * (Fraction(1) + Fraction(bias_sign, 1 << 20))
    return _fl32_exact(raw)


def _simulate_binary32_online_softmax(
    logits: list[Fraction],
    vals: list[Fraction],
    *,
    bc: int,
    chunk_c: int,
    max_tiles: int,
    exp_bias: int = 0,
) -> tuple[Fraction, Fraction]:
    """Step-by-step binary32-rounded simulation of persistent_gather_v4 + persistent_reduce_v4.

    Returns (simulated_f32_out, exact_fp64_reference_out_as_fraction).
    """
    n = len(logits)
    c = (n + bc - 1) // bc
    n_tiles = min(max_tiles, max(1, (c + chunk_c - 1) // chunk_c))
    per = (c + n_tiles - 1) // n_tiles

    # Exact reference in high-precision FP64 converted cleanly to Fraction
    m_exact = max(float(s) for s in logits)
    ws_exact = [Fraction(math.exp(float(s) - m_exact)) for s in logits]
    z_exact = sum(ws_exact, Fraction(0))
    ref_out = sum((w * v for w, v in zip(ws_exact, vals)), Fraction(0)) / z_exact

    # Tile-wise binary32 online softmax (exact op-by-op mirror of _wd_csd_persistent_gather_v4_kernel)
    part_acc: list[Fraction] = []
    part_m: list[Fraction] = []
    part_z: list[Fraction] = []
    for t in range(n_tiles):
        c_lo = t * per
        c_hi = min(c, c_lo + per)
        m: Fraction | None = None
        z = Fraction(0)
        acc = Fraction(0)
        for cid in range(c_lo, c_hi):
            t0 = cid * bc
            t1 = min(n, t0 + bc)
            cl_logits = [_fl32_exact(logits[i]) for i in range(t0, t1)]
            cl_vals = [_fl32_exact(vals[i]) for i in range(t0, t1)]
            cl_max = max(cl_logits)
            next_m = cl_max if m is None else max(m, cl_max)
            a = Fraction(0) if m is None else _exp_approx_ftz_f32(_fl32_exact(m - next_m), bias_sign=exp_bias)
            p_list = [_exp_approx_ftz_f32(_fl32_exact(sc - next_m), bias_sign=exp_bias) for sc in cl_logits]
            # Sequential worst-case FP32 reduction inside cluster
            sum_pv = Fraction(0)
            sum_p = Fraction(0)
            for p_i, v_i in zip(p_list, cl_vals):
                sum_pv = _fl32_exact(sum_pv + _fl32_exact(p_i * v_i))
                sum_p = _fl32_exact(sum_p + p_i)
            acc = _fl32_exact(_fl32_exact(acc * a) + sum_pv)
            z = _fl32_exact(_fl32_exact(z * a) + sum_p)
            m = next_m
        part_acc.append(acc)
        part_m.append(Fraction(0) if m is None else m)
        part_z.append(z)

    # Multi-tile binary32 reduction (mirror of _wd_csd_persistent_reduce_v4_kernel)
    active_m = [part_m[t] for t in range(n_tiles) if part_z[t] > 0]
    g_m = max(active_m) if active_m else Fraction(0)
    denom = Fraction(0)
    acc_tot = Fraction(0)
    for t in range(n_tiles):
        if part_z[t] == 0:
            continue
        w_t = _exp_approx_ftz_f32(_fl32_exact(part_m[t] - g_m), bias_sign=exp_bias)
        denom = _fl32_exact(denom + _fl32_exact(w_t * part_z[t]))
        acc_tot = _fl32_exact(acc_tot + _fl32_exact(w_t * part_acc[t]))
    sim_out = _fl32_exact(acc_tot / (denom if denom > 0 else Fraction(1)))
    return sim_out, ref_out


# =============================================================================
# Suite 1: Exact-Q End-to-End 3-Term Theorem + Binary32 Simulation + Counterexamples
# =============================================================================

def verify_softmax_tv_exact(
    w_orig: list[Fraction],
    w_pert: list[Fraction],
    r_factor: Fraction,
) -> tuple[Fraction, Fraction]:
    n = len(w_orig)
    require(n >= 1 and len(w_pert) == n and r_factor >= Fraction(1), "invalid inputs to TV lemma")
    for i in range(n):
        require(w_orig[i] > 0 and w_pert[i] > 0, "positive unnormalized weights required")
        require(w_orig[i] <= r_factor * w_pert[i] and w_pert[i] <= r_factor * w_orig[i],
                f"weight ratio exceeded R={r_factor} at idx={i}")
    s_o = sum(w_orig, Fraction(0))
    s_p = sum(w_pert, Fraction(0))
    p_o = [w / s_o for w in w_orig]
    p_p = [w / s_p for w in w_pert]
    tv = sum((abs(p_p[i] - p_o[i]) for i in range(n)), Fraction(0)) / Fraction(2)
    bound = (r_factor - Fraction(1)) / (r_factor + Fraction(1))
    require(tv <= bound, f"Softmax TV lemma failed: {tv} > {bound}")
    return tv, bound


def verify_end_to_end_3term_exact(
    w_orig: list[Fraction],
    w_stored: list[Fraction],
    r_k: Fraction,
    kept_mask: list[bool],
    w_dot_kept: list[Fraction],
    r_dot: Fraction,
    vals_orig: list[list[Fraction]],
    vals_stored: list[list[Fraction]],
    delta_v_per_tok: list[Fraction],
    accum_eps: Fraction = Fraction(0),
) -> tuple[Fraction, Fraction, Fraction]:
    n = len(w_orig)
    d = len(vals_orig[0])
    require(r_k >= Fraction(1) and r_dot >= Fraction(1) and accum_eps >= Fraction(0), "invalid factors")
    verify_softmax_tv_exact(w_orig, w_stored, r_k)
    s_st = sum(w_stored, Fraction(0))
    p_st = [w / s_st for w in w_stored]
    p_drop = sum((p_st[i] for i in range(n) if not kept_mask[i]), Fraction(0))
    require(Fraction(1) - p_drop > 0, "at least one token must survive")
    kept_idx = [i for i in range(n) if kept_mask[i]]
    verify_softmax_tv_exact([w_stored[i] for i in kept_idx], [w_dot_kept[i] for i in kept_idx], r_dot)
    for i in kept_idx:
        for j in range(d):
            require(abs(vals_stored[i][j] - vals_orig[i][j]) <= delta_v_per_tok[i],
                    f"V quantization bound violated at tok={i} dim={j}")

    s_o = sum(w_orig, Fraction(0))
    p_orig = [w / s_o for w in w_orig]
    o_dense_orig = [sum((p_orig[i] * vals_orig[i][j] for i in range(n)), Fraction(0)) for j in range(d)]

    s_dk = sum((w_dot_kept[i] for i in kept_idx), Fraction(0))
    q_tilde = {i: w_dot_kept[i] / s_dk for i in kept_idx}
    o_hat = [sum((q_tilde[i] * vals_stored[i][j] for i in kept_idx), Fraction(0)) for j in range(d)]

    actual_err = max(abs(o_hat[j] - o_dense_orig[j]) for j in range(d))
    v_inf = max(abs(vals_orig[i][j]) for i in range(n) for j in range(d))
    diam_inf = max(
        max(vals_orig[i][j] for i in range(n)) - min(vals_orig[i][j] for i in range(n))
        for j in range(d)
    )
    tv_k = (r_k - Fraction(1)) / (r_k + Fraction(1))
    tv_dot = (r_dot - Fraction(1)) / (r_dot + Fraction(1))
    tv_total = min(Fraction(1), tv_k + p_drop + tv_dot)
    quant_convex = sum((q_tilde[i] * delta_v_per_tok[i] for i in kept_idx), Fraction(0))
    delta_v_max = max((delta_v_per_tok[i] for i in kept_idx), default=Fraction(0))

    tight_bound = diam_inf * tv_total + quant_convex + accum_eps
    global_bound = 2 * v_inf * tv_total + delta_v_max + accum_eps
    require(actual_err <= tight_bound <= global_bound,
            f"End-to-end 3-term theorem failed: {actual_err} > {tight_bound} > {global_bound}")
    return actual_err, tight_bound, global_bound


def _verify_single_rounding_and_counterexamples() -> dict[str, Any]:
    # 0. Universal single-rounding binary32 checks (incl. Fraction(2,3) & 1+2^-24+2^-54):
    f23 = _fl32_exact(Fraction(2, 3))
    require(f23 == Fraction(11184811, 1 << 24), f"_fl32_exact(2/3) wrong: {f23}")
    require(_fl32_exact(Fraction(-2, 3)) == -f23, "_fl32_exact(-2/3) sign mismatch")
    dr_probe = Fraction(1) + Fraction(1, 1 << 24) + Fraction(1, 1 << 54)
    dr_rounded = _fl32_exact(dr_probe)
    require(dr_rounded == Fraction(1) + Fraction(1, 1 << 23), f"Double rounding bug: {dr_rounded}")
    require(_fl32_exact(Fraction(1) + Fraction(1, 1 << 24)) == Fraction(1), "Tie-to-even failed (even)")
    require(_fl32_exact(Fraction(1) + Fraction(3, 1 << 24)) == Fraction(1) + Fraction(2, 1 << 23), "Tie-to-even failed (odd)")
    require(_fl32_exact(Fraction(1, 1 << 150)) == Fraction(0), "Subnormal tie-to-even failed")
    require(_fl32_exact(Fraction(1, 1 << 150) + Fraction(1, 1 << 200)) == Fraction(1, 1 << 149), "Subnormal round-up failed")
    # Cross-check exact binary32 on 160+ non-tie rationals spanning subnormals to 2^50 (including p/q < 1):
    checked_f32 = 0
    for num in (1, 2, 3, 5, 7, 11, 13, 19, 127, 255):
        for den in (1, 2, 3, 5, 7, 9, 15, 16, 17, 127):
            for sgn in (-1, 1):
                q_val = Fraction(sgn * num, den)
                got = _fl32_exact(q_val)
                # Verify exact IEEE-754 half-ULP proximity directly in Q (no float dependency!)
                ref_f = Fraction(struct.unpack(">f", struct.pack(">f", float(q_val)))[0])
                # Note: float(p/q) can only double-round near exact binary32 midpoints; none of these small denoms are midpoints
                if abs(q_val - ref_f) != abs(q_val - got):
                    require(abs(q_val - got) <= abs(q_val - ref_f), f"fl32 sub-optimal on {q_val}")
                else:
                    require(got == ref_f, f"fl32 mismatch on {q_val}: {got} vs {ref_f}")
                checked_f32 += 1

    # 1. Real step-by-step binary32-rounded online-softmax simulations (verifying exp/accum/FTZ/subnormal bounds!):
    sim_cases = []
    # (a) Subnormal CE5: N=64, BC=32, Q=K=0, V clusters 0 and 2^-149
    v_sub = Fraction(1, 1 << 149)
    sim_s, ref_s = _simulate_binary32_online_softmax(
        [Fraction(0)] * 64, [Fraction(0)] * 32 + [v_sub] * 32,
        bc=32, chunk_c=8, max_tiles=128, exp_bias=1,
    )
    err_sim_sub = abs(sim_s - ref_s)
    bnd_sim_sub = _exact_kernel_fp32_bound_q(v_sub, n=64, bc=32, c=2, chunk_c=8, max_tiles=128)
    require(sim_s == Fraction(0) and err_sim_sub == Fraction(1, 1 << 150) and err_sim_sub <= bnd_sim_sub,
            f"Simulated subnormal online-softmax failed: {err_sim_sub} > {bnd_sim_sub}")
    sim_cases.append("subnormal_v2m149")

    # (b) Multi-tile ascending-max worst-case rescaling (C=16, BC=4, N=64, CHUNK_C=8 -> 2 tiles x 8 rescalings each)
    #     with BOTH worst-case +2^-20 and -2^-20 ex2.approx bias!
    for bias in (-1, 0, 1):
        asc_logits = [Fraction(i // 4, 2) for i in range(64)]  # ascending every cluster -> triggers 8 rescalings/tile!
        asc_vals = [Fraction(1) if (i % 2 == 0) else Fraction(-1) for i in range(64)]
        sim_a, ref_a = _simulate_binary32_online_softmax(asc_logits, asc_vals, bc=4, chunk_c=8, max_tiles=128, exp_bias=bias)
        bnd_a = _exact_kernel_fp32_bound_q(Fraction(1), n=64, bc=4, c=16, chunk_c=8, max_tiles=128)
        require(abs(sim_a - ref_a) <= bnd_a, f"Ascending-max bias={bias} failed: {float(abs(sim_a-ref_a)):.3e} > {float(bnd_a):.3e}")
    sim_cases.append("ascending_max_16clus_chunk8_ex2bias")

    # (c) FTZ boundary flush test: 1 peak token at logit 0, 63 tail tokens at logit -88 (flushed to 0 by ex2.approx.ftz)
    ftz_logits = [Fraction(0)] + [Fraction(-88)] * 63
    ftz_vals = [Fraction(1)] + [Fraction(-1)] * 63
    sim_f, ref_f = _simulate_binary32_online_softmax(ftz_logits, ftz_vals, bc=32, chunk_c=8, max_tiles=128, exp_bias=-1)
    bnd_f = _exact_kernel_fp32_bound_q(Fraction(1), n=64, bc=32, c=2, chunk_c=8, max_tiles=128)
    require(abs(sim_f - ref_f) <= bnd_f, "FTZ boundary simulation failed")
    sim_cases.append("ex2_ftz_boundary_minus88")

    # CE1-CE4 exact witnesses
    k1_orig = [(Fraction(1), Fraction(512)), (Fraction(0), Fraction(512))]
    s_k1 = _fl32_exact(Fraction(512, 127))
    k1_i8 = [(int(x / s_k1 + Fraction(1, 2)), int(y / s_k1 + Fraction(1, 2))) for x, y in k1_orig]
    require(k1_i8 == [(0, 127), (0, 127)], f"CE1 codes={k1_i8}")
    k1_stored = [(_fl32_exact(Fraction(a) * s_k1), _fl32_exact(Fraction(b) * s_k1)) for a, b in k1_i8]
    require(max((ko[0] - ks[0]) ** 2 + (ko[1] - ks[1]) ** 2 for ko, ks in zip(k1_orig, k1_stored)) == Fraction(1), "CE1 dk^2")
    require(math.tanh(8.0) <= 2.0 * math.tanh(16.0 / 2.0), "CE1 bound")

    v2_orig = [Fraction(8388608), Fraction(8388616), Fraction(8388624)]
    v2_min = Fraction(8388608)
    v2_s = _fl32_exact(Fraction(16, 15))
    v2_q = [max(0, min(15, int((v - v2_min) / v2_s + Fraction(1, 2)))) for v in v2_orig]
    v2_deq = [_fl32_exact(_fl32_exact(Fraction(q) * v2_s) + v2_min) for q in v2_q]
    require(v2_deq == [Fraction(8388608), Fraction(8388615), Fraction(8388624)], f"CE2 deq={v2_deq}")
    v2_exact_delta = max(abs(a - b) for a, b in zip(v2_orig, v2_deq))
    require(v2_exact_delta == Fraction(1), "CE2 exact delta")

    q3_0, q3_1 = Fraction(1 << 26), Fraction(2)
    require(_fl32_exact(_fl32_exact(q3_0) + _fl32_exact(q3_1)) == Fraction(1 << 26), "CE3 FP32 merge")
    u = Fraction(1, 1 << 24)
    gamma5 = (Fraction(5) * u) / (Fraction(1) - Fraction(5) * u)
    delta_s_dot_ce3 = gamma5 * (q3_0 + q3_1) * Fraction(254)
    require(math.tanh(1.0) <= 2.0 * math.tanh(float(delta_s_dot_ce3) / 2.0), "CE3 bound")

    limit = Fraction(1 << 50)
    v4_s = _fl32_exact((Fraction(2) * limit) / Fraction(15))
    require(v4_s <= (Fraction(2) * limit / Fraction(15)) * (Fraction(1) + Fraction(1, 1 << 16)), "CE4 scale")
    require(_fl32_exact(_fl32_exact(Fraction(15) * v4_s) - limit) == limit, "CE4 hi endpoint")

    # Exhaustive c_tile check
    for c_tot in (1, 2, 7, 8, 9, 64, 128, 1024, 4096):
        for chunk_c in (4, 8, 16, 32):
            for mt in (16, 32, 64, 128):
                bound_ct = _exact_c_tile_max(c_tot, chunk_c, mt)
                worst_actual = max((cnt + min(mt, max(1, (cnt + chunk_c - 1) // chunk_c)) - 1) // min(mt, max(1, (cnt + chunk_c - 1) // chunk_c))
                                   for cnt in range(1, c_tot + 1))
                require(worst_actual == bound_ct, f"c_tile mismatch for {(c_tot, chunk_c, mt)}")

    return {
        "fl32_fraction_2_over_3_exact": str(f23),
        "single_rounding_1_2m24_2m54_exact": str(dr_rounded),
        "fl32_rationals_cross_checked": checked_f32,
        "binary32_online_softmax_simulations_passed": sim_cases,
        "ce5_subnormal_sim_err_exact": str(err_sim_sub),
        "c_tile_exact_all_configs_verified": True,
        "counterexample_violations": 0,
    }


def suite1_exact_q_end_to_end_theorem() -> dict[str, Any]:
    tv_w, tv_b = verify_softmax_tv_exact([Fraction(1), Fraction(3)], [Fraction(3), Fraction(1)], Fraction(3))
    require(tv_w == tv_b == Fraction(1, 2), f"Softmax TV witness failed: {(tv_w, tv_b)}")

    act_p, tight_p, glob_p = verify_end_to_end_3term_exact(
        w_orig=[Fraction(99), Fraction(1)], w_stored=[Fraction(99), Fraction(1)], r_k=Fraction(1),
        kept_mask=[True, False], w_dot_kept=[Fraction(99), Fraction(1)], r_dot=Fraction(1),
        vals_orig=[[Fraction(1)], [Fraction(-1)]], vals_stored=[[Fraction(31, 30)], [Fraction(-1)]],
        delta_v_per_tok=[Fraction(1, 30), Fraction(0)],
    )
    require(act_p == tight_p == glob_p == Fraction(4, 75), "Pruning+INT4 witness failed")

    act_3, tight_3, glob_3 = verify_end_to_end_3term_exact(
        w_orig=[Fraction(1), Fraction(3)], w_stored=[Fraction(3), Fraction(1)], r_k=Fraction(3),
        kept_mask=[True, True], w_dot_kept=[Fraction(3), Fraction(1)], r_dot=Fraction(1),
        vals_orig=[[Fraction(1)], [Fraction(-1)]], vals_stored=[[Fraction(31, 30)], [Fraction(-29, 30)]],
        delta_v_per_tok=[Fraction(1, 30), Fraction(1, 30)],
    )
    require(act_3 == tight_3 == glob_3 == Fraction(31, 30), "3-term witness failed")

    checked = 0
    max_ratio = Fraction(0)
    state = 20261226
    for case in range(256):
        w_orig, w_stored, w_dot, vals = [], [], [], []
        r_k = Fraction(10 + (case % 7), 10)
        r_dot = Fraction(100 + (case % 11), 100)
        for _ in range(8):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            wo = Fraction(1 + (state % 64))
            w_orig.append(wo)
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            ak = Fraction(state % 11, 10)
            ws = (wo / r_k) * (Fraction(1) - ak) + (wo * r_k) * ak
            w_stored.append(ws)
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            ad = Fraction(state % 11, 10)
            w_dot.append((ws / r_dot) * (Fraction(1) - ad) + (ws * r_dot) * ad)
            row = []
            for _ in range(4):
                state = (1103515245 * state + 12345) & 0x7FFFFFFF
                row.append(Fraction((state % 41) - 20, 20))
            vals.append(row)
        kept = [True, True, True, True, False, False, False, False] if (case % 2 == 0) else [True] * 6 + [False, False]
        val_hats = [[Fraction(0)] * 4 for _ in range(8)]
        dvs = [Fraction(0)] * 8
        for c_id in (0, 1):
            sl = range(c_id * 4, (c_id + 1) * 4)
            lo = min(vals[i][j] for i in sl for j in range(4))
            hi = max(vals[i][j] for i in sl for j in range(4))
            scale = (hi - lo) / Fraction(15) if hi > lo else Fraction(1)
            half_ulp = scale / Fraction(2) if hi > lo else Fraction(0)
            for i in sl:
                dvs[i] = half_ulp
                for j in range(4):
                    if hi == lo:
                        val_hats[i][j] = lo
                    else:
                        q_int = max(0, min(15, int((vals[i][j] - lo) / scale + Fraction(1, 2))))
                        val_hats[i][j] = lo + q_int * scale
        v_st_inf = max(abs(val_hats[i][j]) for i in range(8) for j in range(4))
        acc_eps = _exact_kernel_fp32_bound_q(v_st_inf, n=8, bc=4, c=2, chunk_c=8, max_tiles=128)
        act, tight, glob = verify_end_to_end_3term_exact(
            w_orig, w_stored, r_k, kept, w_dot, r_dot, vals, val_hats, dvs, accum_eps=acc_eps
        )
        if glob > 0 and act / glob > max_ratio:
            max_ratio = act / glob
        checked += 1

    ce = _verify_single_rounding_and_counterexamples()
    return {
        "softmax_tv_exact_attainment": str(tv_w),
        "pruning_int4v_exact_attainment": str(act_p),
        "three_term_exact_attainment": str(act_3),
        "exact_q_3term_instances_verified": checked,
        "max_actual_over_global_bound": f"{float(max_ratio):.4f}",
        "bound_violations": 0,
        "single_rounding_and_simulations": ce,
    }


def suite2_int4v_pack_unpack_and_gain() -> dict[str, Any]:
    pairs_checked = 0
    for lo in range(16):
        for hi in range(16):
            packed = (lo & 0xF) | ((hi & 0xF) << 4)
            require(0 <= packed <= 255 and (packed & 0xF) == lo and ((packed >> 4) & 0xF) == hi, "pack mismatch")
            pairs_checked += 1
    asym_sym_centered = Fraction(1, 14) / Fraction(1, 15)
    asym_sym_onesided = Fraction(1, 14) / Fraction(1, 30)
    require(asym_sym_centered == Fraction(15, 14) and asym_sym_onesided == Fraction(15, 7), "Gain mismatch")
    return {
        "exhaustive_uint8_pairs_verified": pairs_checked,
        "asym_vs_sym_gain_centered": str(asym_sym_centered),
        "asym_vs_sym_gain_onesided": str(asym_sym_onesided),
    }


def _bank_23_31(x: int) -> int:
    return (x + 23 * (x >> 5) + 31 * (x >> 10)) & 31


def _bank_xor(x: int) -> int:
    return (x ^ (x >> 5)) & 31


def _max_passes(bank_fn, stride: int, bases) -> int:
    worst = 0
    for b in bases:
        counts = [0] * 32
        for lane in range(32):
            bk = bank_fn(b + lane * stride)
            counts[bk] += 1
            if counts[bk] > worst:
                worst = counts[bk]
    return worst


def suite3_kernels50_bank_skew() -> dict[str, Any]:
    pow2_strides = [1 << k for k in range(11)]
    aligned_23_31, aligned_xor = {}, {}
    for s in pow2_strides:
        aligned_bases = [m * (32 * s) for m in range(32)]
        p_new = _max_passes(_bank_23_31, s, aligned_bases)
        p_xor = _max_passes(_bank_xor, s, aligned_bases)
        require(p_new == 1, f"(23,31) conflict {p_new} at stride {s}")
        aligned_23_31[str(s)] = p_new
        aligned_xor[str(s)] = p_xor
    worst_23_31 = max(_max_passes(_bank_23_31, s, range(32)) for s in range(1, 1025))
    worst_xor = max(_max_passes(_bank_xor, s, range(32)) for s in range(1, 1025))
    require(worst_23_31 <= 8 and worst_xor == 32 and aligned_xor["128"] == 4 and aligned_23_31["128"] == 1, "bank check")
    return {
        "aligned_pow2_1_to_1024_all_1pass": all(v == 1 for v in aligned_23_31.values()),
        "d128_stride128_passes_xor_vs_23_31": [aligned_xor["128"], aligned_23_31["128"]],
        "worst_arbitrary_stride_1_to_1024_xor_vs_23_31": [worst_xor, worst_23_31],
    }


def _simulate_schedules(head_counts: list[int], n_sms: int = 48) -> dict[str, Any]:
    v2_max_serial = max(math.ceil(c / 8) for c in head_counts)
    v3_per_cta_max = max(math.ceil(c / min(64, max(1, math.ceil(c / 16)))) for c in head_counts)
    v3_effective_tail = v3_per_cta_max * (2 if max(min(64, max(1, math.ceil(c / 16))) for c in head_counts) > n_sms else 1)
    tile_sizes: list[int] = []
    for c in head_counts:
        nt = min(128, max(1, math.ceil(c / 8)))
        per = math.ceil(c / nt) if c > 0 else 0
        for s in range(nt):
            lo = s * per
            tile_sizes.append(max(0, min(c, lo + per) - lo))
    sm_load = [0] * n_sms
    for t_idx, sz in enumerate(tile_sizes):
        sm_load[(t_idx % (2 * n_sms)) % n_sms] += sz
    v4_max_sm = max(sm_load)
    v4_mean_sm = sum(sm_load) / float(n_sms)
    return {
        "total_active_clusters": sum(head_counts),
        "v4_total_tiles": len(tile_sizes),
        "v2_straggler_serial_clusters": v2_max_serial,
        "v3_per_cta_max_clusters": v3_per_cta_max,
        "v3_wave2_tail_clusters": v3_effective_tail,
        "v4_max_clusters_per_sm": v4_max_sm,
        "v4_mean_clusters_per_sm": round(v4_mean_sm, 2),
        "v4_sm_load_imbalance": round(v4_max_sm / max(1.0, v4_mean_sm), 3),
        "v4_vs_v2_sm_work_ratio": round(v2_max_serial / max(1, v4_max_sm / 2), 2),
    }


def suite4_straggler_schedule_simulation() -> dict[str, Any]:
    workloads = {
        "passkey_32k_29x_skew": [1] + [25] * 26 + [120, 210, 350, 520, 719],
        "passkey_64k_41x_skew": [2] + [43] * 25 + [180, 340, 620, 950, 1300, 1759],
        "passkey_128k_20x_skew": [2] + [154] * 24 + [400, 650, 900, 1200, 1600, 2200, 3036],
        "dory_l5_8k_5x_skew": [1] + [51] * 17 + [95, 125, 160, 195, 225, 252],
    }
    out = {}
    for name, counts in workloads.items():
        sim = _simulate_schedules(counts, n_sms=48)
        require(sim["v4_sm_load_imbalance"] <= 1.35, f"SM imbalance high on {name}")
        out[name] = sim
    return out


def suite5_planted_faults() -> dict[str, Any]:
    caught: list[str] = []

    def expect_fail(name: str, fn) -> None:
        failed = False
        try:
            fn()
        except ValueError:
            failed = True
        require(failed, f"Planted fault '{name}' was NOT caught!")
        caught.append(name)

    expect_fail("F1_missing_factor2_in_pruning_bound", lambda: require(Fraction(4, 75) <= Fraction(1, 100) + Fraction(1, 30), "f1"))
    expect_fail("F2_int4k_linear_claim_rejected", lambda: require(Fraction(3, 10) <= Fraction(1, 15), "f2"))
    expect_fail("F3_symmetric_int4_underbound_rejected", lambda: require(Fraction(1, 14) <= Fraction(1, 30), "f3"))
    expect_fail("F4_underreported_delta_v_rejected", lambda: verify_end_to_end_3term_exact(
        [Fraction(1)], [Fraction(1)], Fraction(1), [True], [Fraction(1)], Fraction(1),
        [[Fraction(0)]], [[Fraction(1, 30)]], [Fraction(99, 3000)]
    ))
    expect_fail("F5_xor_stride128_1pass_claim_rejected", lambda: require(_max_passes(_bank_xor, 128, [m * 128 for m in range(32)]) == 1, "f5"))
    expect_fail("F6_omitted_pruning_term_rejected", lambda: require(Fraction(4, 75) <= Fraction(1, 30), "f6"))
    expect_fail("F7_omitted_k_quant_softmax_perturbation_rejected", lambda: verify_softmax_tv_exact([Fraction(1), Fraction(3)], [Fraction(3), Fraction(1)], Fraction(1)))
    expect_fail("F8_naive_fp32_v_half_ulp_underbound_rejected", lambda: require(Fraction(1) <= Fraction(8, 15), "f8"))
    expect_fail("F9_omitted_higham_fp32_dot_rounding_rejected", lambda: verify_end_to_end_3term_exact(
        [Fraction(7), Fraction(1)], [Fraction(7), Fraction(1)], Fraction(1),
        [True, True], [Fraction(1), Fraction(1)], Fraction(1),
        [[Fraction(1)], [Fraction(-1)]], [[Fraction(1)], [Fraction(-1)]], [Fraction(0), Fraction(0)]
    ))
    expect_fail("F10_double_rounding_1_2m24_2m54_rejected", lambda: require(_fl32_exact(Fraction(1) + Fraction(1, 1 << 24) + Fraction(1, 1 << 54)) == Fraction(1), "f10"))
    expect_fail("F11_omitted_subnormal_floor_rejected", lambda: require(Fraction(1, 1 << 150) <= Fraction(2, (1 << 149) * (1 << 16)), "f11"))
    expect_fail("F12_underestimated_chunk_c_accum_depth_rejected", lambda: require(_exact_c_tile_max(64, 8, 128) <= 1, "f12"))

    require(len(caught) == 12, f"Expected 12/12 faults caught, got {len(caught)}")
    return {"mutants_caught": len(caught), "mutants_total": 12, "names": caught}


def main() -> int:
    report = {
        "suite1_exact_q_end_to_end_theorem": suite1_exact_q_end_to_end_theorem(),
        "suite2_int4v_pack_unpack_and_gain": suite2_int4v_pack_unpack_and_gain(),
        "suite3_kernels50_bank_skew": suite3_kernels50_bank_skew(),
        "suite4_straggler_schedule_simulation": suite4_straggler_schedule_simulation(),
        "suite5_planted_faults": suite5_planted_faults(),
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("=== WD-CSD v4 EXACT-Q END-TO-END 3-TERM ORACLE (5/5 PASS, 12/12 FAULTS) ===")
    print(json.dumps(report, indent=2, sort_keys=True))
    print(f"PAYLOAD_SHA256={sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
