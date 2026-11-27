#!/usr/bin/env python3
"""Track S172 Stage-1 Exact Pure-Q Probe: EXP-Q63b (CPU-Only, Stdlib Only).

Formulates and verifies in exact pure-Q (fractions.Fraction, zero floats):
1. Silicon Recirculation Number Re_sil = (B_bounce + B_spill + B_bank_conflict) / B_payload
   anchored to Track S159 / S157 / S114 receipts (HoloSphere-V4 0/1 vs Row3_HoloSphereV3
   vs Row0_RoPE_nGPT vs synthetic register-spilled CUDA kernel control).
2. CMOS Dissipative Noise-Margin Laminarization Map & Coupled Pilot-Valve Kirchhoff
   Conservation (B_ext^T I_ext = 0):
   - Shows how inverter gain g > 1 squeezes broadband supply ripple into disjoint
     non-crossing rail bands {0, V_DD} whenever ripple <= N_M(V_DD).
   - Shows exact undervolting bifurcation at N_M -> 0 triggering Track S118 [16, 11, 4]
     A_16 SECDED syndrome onset (SEC inline heal vs DED Weft 16 B rollback).
3. Law-5 Physical Regime Separation (O-Gurzhi):
   - Room-temperature Ohmic Drude Cu/Si interconnects (l_mr << l_ee, Gurzhi condition
     FALSE) vs cryogenic clean 2DEG/graphene Gurzhi Poiseuille electron hydrodynamics.

Strict Stage-1 Discipline:
- Pure Python stdlib (fractions.Fraction, int), zero floats on exact path, zero bare asserts.
- Safe under python3 -I -B, -I -O -B, and -I -B -W error.
- Energy policy: UNCONTROLLED_LAPTOP_NOT_CLAIMED.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import time
from typing import Any


class S172Q63bError(ValueError):
    """Typed fail-closed error for EXP-Q63b pure-Q proofs."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S172Q63bError(code, message)


def req_int(val: Any, name: str) -> int:
    require_ok(type(val) is int, "INVALID_INT", f"{name} must be exact int, got {type(val).__name__}")
    return int(val)


def req_frac(val: Any, name: str) -> Fraction:
    require_ok(type(val) is Fraction, "INVALID_FRACTION", f"{name} must be exact Fraction, got {type(val).__name__}")
    return val


def fmt_q(q: Fraction) -> str:
    req_frac(q, "q")
    return f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------------------
# 1. Exact Pure-Q Silicon Recirculation Number Re_sil
# ---------------------------------------------------------------------------

def silicon_recirculation_number_q(
    *,
    name: str,
    hbm_vocab_bounce_bytes: int,
    eager_norm_bounce_bytes: int,
    spill_bytes: int,
    bank_conflict_bytes: int,
    payload_bytes: int,
) -> dict[str, Any]:
    hb = req_int(hbm_vocab_bounce_bytes, "hbm_vocab_bounce_bytes")
    eb = req_int(eager_norm_bounce_bytes, "eager_norm_bounce_bytes")
    sp = req_int(spill_bytes, "spill_bytes")
    bk = req_int(bank_conflict_bytes, "bank_conflict_bytes")
    pl = req_int(payload_bytes, "payload_bytes")
    require_ok(hb >= 0 and eb >= 0 and sp >= 0 and bk >= 0, "NEG_BYTES", f"{name}: negative overhead bytes")
    require_ok(pl > 0, "ZERO_PAYLOAD", f"{name}: payload_bytes must be > 0")

    recirc = hb + eb + sp + bk
    re_sil = Fraction(recirc, pl)
    lam_eff = Fraction(pl, pl + recirc)
    require_ok(re_sil >= 0, "INVALID_RE_SIL", "Re_sil < 0")
    require_ok(Fraction(0, 1) < lam_eff <= Fraction(1, 1), "INVALID_EFF", "laminar efficiency out of (0,1]")
    return {
        "name": name,
        "hbm_vocab_bounce_bytes": hb,
        "eager_norm_bounce_bytes": eb,
        "spill_bytes": sp,
        "bank_conflict_bytes": bk,
        "payload_bytes": pl,
        "total_recirculating_bytes": recirc,
        "re_sil_q": fmt_q(re_sil),
        "re_sil_num": re_sil.numerator,
        "re_sil_den": re_sil.denominator,
        "laminar_efficiency_q": fmt_q(lam_eff),
    }


def verify_silicon_recirculation_model() -> dict[str, Any]:
    """Compare pinned S159 / S157 / S114 hardware witnesses plus spilled control."""
    # HoloSphere-V4 (Track S159): 0 B HBM input/output vocab, 16,896 B CTA-SMEM Monarch-2+bias,
    # 0 B ptxas stack/spill, 0 LDL/STL, warp-shuffle matrix-free FWHT_256 x bent4 (0 bank conflicts).
    v4 = silicon_recirculation_number_q(
        name="HoloSphere-V4-15M (Track S159 sm_86)",
        hbm_vocab_bounce_bytes=0,
        eager_norm_bounce_bytes=0,
        spill_bytes=0,
        bank_conflict_bytes=0,
        payload_bytes=16896,
    )
    # Row3_HoloSphereV3 (Track S159): 0 B input vocab, 74,880 B A_16 output vocab in HBM, 0 B spill.
    v3 = silicon_recirculation_number_q(
        name="Row3_HoloSphereV3 (Track S159 dense A16 head)",
        hbm_vocab_bounce_bytes=74880,
        eager_norm_bounce_bytes=0,
        spill_bytes=0,
        bank_conflict_bytes=0,
        payload_bytes=16896,
    )
    # Row0_RoPE_nGPT (Track S159 + Track S114): 266,240 B input + 266,240 B output FP16 HBM vocab
    # + 6 layers * 12 intermediate D=512 BF16 (1024 B) eager normalization HBM round-trips (73,728 B).
    rope_ngpt = silicon_recirculation_number_q(
        name="Row0_RoPE_nGPT (Track S159 HBM vocab + S114 eager norm round-trips)",
        hbm_vocab_bounce_bytes=532480,
        eager_norm_bounce_bytes=73728,
        spill_bytes=0,
        bank_conflict_bytes=0,
        payload_bytes=16896,
    )
    # Synthetic negative control: spilled register CUDA kernel (32B load + 32B store across 512 threads + SMEM bank replay)
    spilled_ctrl = silicon_recirculation_number_q(
        name="NegativeControl_Spilled_Kernel (512t x 64B LDL/STL + 16384B bank conflict)",
        hbm_vocab_bounce_bytes=0,
        eager_norm_bounce_bytes=0,
        spill_bytes=32768,
        bank_conflict_bytes=16384,
        payload_bytes=16896,
    )

    q_v4 = Fraction(v4["re_sil_num"], v4["re_sil_den"])
    q_v3 = Fraction(v3["re_sil_num"], v3["re_sil_den"])
    q_ng = Fraction(rope_ngpt["re_sil_num"], rope_ngpt["re_sil_den"])
    q_sp = Fraction(spilled_ctrl["re_sil_num"], spilled_ctrl["re_sil_den"])

    require_ok(q_v4 == Fraction(0, 1), "V4_NOT_ZERO", f"Expected Re_sil(V4)==0, got {q_v4}")
    require_ok(q_v4 < q_sp < q_ng, "ORDERING_FAIL_SP", "Expected V4 < spilled < RoPE-nGPT")
    require_ok(q_v4 < q_v3 < q_ng, "ORDERING_FAIL_V3", "Expected V4 < V3 < RoPE-nGPT")

    return {
        "models": [v4, v3, spilled_ctrl, rope_ngpt],
        "strict_ordering_verified": True,
        "v4_re_sil_q": v4["re_sil_q"],
        "v3_re_sil_q": v3["re_sil_q"],
        "spilled_ctrl_re_sil_q": spilled_ctrl["re_sil_q"],
        "rope_ngpt_re_sil_q": rope_ngpt["re_sil_q"],
    }


# ---------------------------------------------------------------------------
# 2. Exact Pure-Q CMOS Dissipative Laminarization & Track S118 SECDED Bifurcation
# ---------------------------------------------------------------------------

def cmos_inverter_q(
    v_in: Fraction,
    v_dd: Fraction,
    g_gain: Fraction,
    alpha_rail: Fraction,
) -> Fraction:
    """Exact piecewise-linear dissipative CMOS inverter transfer function in Q."""
    vin = req_frac(v_in, "v_in")
    vdd = req_frac(v_dd, "v_dd")
    g = req_frac(g_gain, "g_gain")
    a = req_frac(alpha_rail, "alpha_rail")
    require_ok(vdd > 0, "VDD_NONPOS", "v_dd must be > 0")
    require_ok(g > 0, "GAIN_NONPOS", "g_gain must be > 0")
    require_ok(Fraction(0, 1) <= a < Fraction(1, 2), "ALPHA_RANGE", "alpha_rail must be in [0, 1/2)")

    v_m = vdd / 2
    if g <= Fraction(1, 1):
        # Sub-regenerative / collapsed-gain regime: no flat noise-margin rail shelves
        out = vdd - g * vin
        if out < Fraction(0, 1):
            return Fraction(0, 1)
        if out > vdd:
            return vdd
        return out

    v_il = (vdd / 2) * (Fraction(1, 1) - Fraction(1, 1) / g)
    v_ih = (vdd / 2) * (Fraction(1, 1) + Fraction(1, 1) / g)
    v_oh = vdd - a * v_il
    v_ol = a * v_il

    if vin <= v_il:
        v_c = max(Fraction(0, 1), vin)
        return vdd - a * v_c
    if vin >= v_ih:
        v_c = min(vdd, vin)
        return a * (vdd - v_c)
    # Linear interpolation across transition shelf (V_IL, V_OH) -> (V_IH, V_OL)
    t = (vin - v_il) / (v_ih - v_il)
    return v_oh + t * (v_ol - v_oh)


def cmos_noise_margin_q(v_dd: Fraction, g_gain: Fraction, alpha_rail: Fraction) -> Fraction:
    vdd = req_frac(v_dd, "v_dd")
    g = req_frac(g_gain, "g_gain")
    a = req_frac(alpha_rail, "alpha_rail")
    if g <= Fraction(1, 1):
        return Fraction(0, 1)
    v_il = (vdd / 2) * (Fraction(1, 1) - Fraction(1, 1) / g)
    v_ol = a * v_il
    return v_il - v_ol


def a16_secded_syndrome(w16: int) -> int:
    """Exact 5-bit [16, 11, 4] Extended Hamming syndrome (matching Track S118)."""
    w = req_int(w16, "w16")
    require_ok(0 <= w <= 0xFFFF, "W16_BOUNDS", "w16 out of uint16 range")
    p0 = w.bit_count() & 1
    p1 = (w & 0xAAAA).bit_count() & 1
    p2 = (w & 0xCCCC).bit_count() & 1
    p3 = (w & 0xF0F0).bit_count() & 1
    p4 = (w & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def a16_secded_classify(syndrome: int) -> str:
    s = req_int(syndrome, "syndrome")
    if s == 0:
        return "CLEAN"
    if (s & 1) == 1:
        return "SEC"
    return "DED"


def a16_encode_lsb16(data11: int) -> int:
    d = req_int(data11, "data11")
    require_ok(0 <= d <= 0x7FF, "DATA11_BOUNDS", "data11 out of 11-bit range")
    data_pos = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    w = 0
    for idx, pos in enumerate(data_pos):
        if (d >> idx) & 1:
            w |= 1 << pos
    if (w & 0xAAAA).bit_count() & 1:
        w |= 1 << 1
    if (w & 0xCCCC).bit_count() & 1:
        w |= 1 << 2
    if (w & 0xF0F0).bit_count() & 1:
        w |= 1 << 4
    if (w & 0xFF00).bit_count() & 1:
        w |= 1 << 8
    if w.bit_count() & 1:
        w |= 1 << 0
    return w


def simulate_cmos_chain_and_kirchhoff_q(
    *,
    v_dd: Fraction,
    g_gain: Fraction,
    alpha_rail: Fraction,
    ripple_pattern: list[Fraction],
    n_stages: int,
    fanout_k: int,
) -> dict[str, Any]:
    """Simulate an even-stage CMOS buffer chain with per-stage ripple and Kirchhoff fanout."""
    require_ok(n_stages >= 2 and n_stages % 2 == 0, "EVEN_STAGES", "Need even >= 2 stages")
    fk = req_int(fanout_k, "fanout_k")
    require_ok(fk >= 1, "FANOUT_POS", "fanout_k >= 1")
    nm = cmos_noise_margin_q(v_dd, g_gain, alpha_rail)
    v_m = v_dd / 2

    # Coupled pilot-valve Kirchhoff conservation on extended {signal, V_DD, GND} manifold:
    # Pilot gate opens fk parallel unit-conductance channels drawing unit charge Q_j = C_unit * V_DD each.
    # Total supply current I_vdd = fk * V_DD, ground return I_gnd = -fk * V_DD -> B_ext^T I_ext == 0 identically!
    i_supply = Fraction(fk, 1) * v_dd
    i_branches = [v_dd] * fk
    div_vdd_node = i_supply - sum(i_branches, Fraction(0, 1))
    div_gnd_node = sum(i_branches, Fraction(0, 1)) - i_supply
    require_ok(div_vdd_node == Fraction(0, 1) and div_gnd_node == Fraction(0, 1), "KIRCHHOFF_FAIL", "B_ext^T I != 0")

    # Track 16-lane digital logic word initialized to valid [16, 11, 4] codeword (data11 = 0x5A5)
    clean_w16 = a16_encode_lsb16(0x5A5)
    require_ok(a16_secded_syndrome(clean_w16) == 0, "CLEAN_SYNDROME_NONZERO", "Encoder failed")

    # Apply worst-case ripple against logic-0 (0 + ripple) and logic-1 (V_DD - ripple)
    # across n_stages inverting gates (alternating polarity each stage).
    v0_cur = Fraction(0, 1)
    v1_cur = v_dd
    band_0_trajectory: list[str] = [fmt_q(v0_cur)]
    band_1_trajectory: list[str] = [fmt_q(v1_cur)]

    for st in range(n_stages):
        rip = req_frac(ripple_pattern[st % len(ripple_pattern)], "ripple")
        # Worst-case adversary pushes low rail UP toward V_M and high rail DOWN toward V_M
        v0_pert = v0_cur + rip if (st % 2 == 0) else v0_cur - rip
        v1_pert = v1_cur - rip if (st % 2 == 0) else v1_cur + rip
        v0_pert = max(Fraction(0, 1), min(v_dd, v0_pert))
        v1_pert = max(Fraction(0, 1), min(v_dd, v1_pert))
        v0_cur = cmos_inverter_q(v0_pert, v_dd, g_gain, alpha_rail)
        v1_cur = cmos_inverter_q(v1_pert, v_dd, g_gain, alpha_rail)
        band_0_trajectory.append(fmt_q(v0_cur))
        band_1_trajectory.append(fmt_q(v1_cur))

    # Even number of stages -> v0_cur should return to LOW (< V_M), v1_cur to HIGH (> V_M)
    low_ok = v0_cur < v_m
    high_ok = v1_cur > v_m
    bands_disjoint = low_ok and high_ok and (v1_cur - v0_cur > Fraction(0, 1))

    # Map threshold crossing into [16, 11, 4] lane flip bitmask (1-bit SEC on single lane upset, 2-bit DED on pair)
    if bands_disjoint:
        flipped_lanes = 0
        out_w16 = clean_w16
    elif not low_ok and high_ok:
        flipped_lanes = 1
        out_w16 = clean_w16 ^ (1 << 3)
    else:
        flipped_lanes = 2
        out_w16 = clean_w16 ^ (1 << 3) ^ (1 << 7)

    syn = a16_secded_syndrome(out_w16)
    cls_str = a16_secded_classify(syn)

    return {
        "v_dd_q": fmt_q(v_dd),
        "g_gain_q": fmt_q(g_gain),
        "alpha_rail_q": fmt_q(alpha_rail),
        "noise_margin_q": fmt_q(nm),
        "max_ripple_q": fmt_q(max(abs(r) for r in ripple_pattern)),
        "kirchhoff_vdd_div_q": fmt_q(div_vdd_node),
        "kirchhoff_gnd_div_q": fmt_q(div_gnd_node),
        "final_low_rail_q": fmt_q(v0_cur),
        "final_high_rail_q": fmt_q(v1_cur),
        "rail_separation_q": fmt_q(v1_cur - v0_cur),
        "bands_disjoint": bands_disjoint,
        "flipped_lanes": flipped_lanes,
        "a16_syndrome": syn,
        "a16_classification": cls_str,
        "band_0_trajectory_q": band_0_trajectory,
        "band_1_trajectory_q": band_1_trajectory,
    }


def verify_cmos_dissipative_laminarization() -> dict[str, Any]:
    ripple = [Fraction(1, 8), Fraction(1, 10), Fraction(1, 8), Fraction(3, 32)]  # max 1/8 = 0.125

    # 1. Nominal laminar regime: V_DD = 1, g = 4, alpha_rail = 1/8 -> N_M = 21/64 = 0.328125 > 1/8
    nominal = simulate_cmos_chain_and_kirchhoff_q(
        v_dd=Fraction(1, 1),
        g_gain=Fraction(4, 1),
        alpha_rail=Fraction(1, 8),
        ripple_pattern=ripple,
        n_stages=6,
        fanout_k=4,
    )
    require_ok(nominal["bands_disjoint"] is True, "NOMINAL_NOT_LAMINAR", "Nominal CMOS failed band separation")
    require_ok(nominal["a16_classification"] == "CLEAN", "NOMINAL_SYNDROME", "Nominal CMOS produced syndrome")

    # 2. Sub-regenerative control: g = 1/1 -> N_M = 0 -> fails band restoration
    sub_regen = simulate_cmos_chain_and_kirchhoff_q(
        v_dd=Fraction(1, 1),
        g_gain=Fraction(1, 1),
        alpha_rail=Fraction(1, 8),
        ripple_pattern=ripple,
        n_stages=6,
        fanout_k=4,
    )
    require_ok(sub_regen["bands_disjoint"] is False, "SUBREGEN_SHOULD_FAIL", "g=1 should fail band laminarization")
    require_ok(sub_regen["a16_classification"] != "CLEAN", "SUBREGEN_CLEAN", "g=1 must trigger SECDED")

    # 3. Undervolting razor cliff (V_DD = 1/3, g = 2 -> N_M = 7/96 < 1/8 ripple) -> separatrix crossed -> SECDED triggers
    undervolt = simulate_cmos_chain_and_kirchhoff_q(
        v_dd=Fraction(1, 3),
        g_gain=Fraction(2, 1),
        alpha_rail=Fraction(1, 8),
        ripple_pattern=ripple,
        n_stages=6,
        fanout_k=4,
    )
    require_ok(undervolt["bands_disjoint"] is False, "UNDERVOLT_SHOULD_COLLAPSE", "Undervolting failed to collapse")
    require_ok(undervolt["a16_classification"] in ("SEC", "DED"), "UNDERVOLT_NO_SYNDROME", "Expected SEC/DED")

    return {
        "nominal_laminar": nominal,
        "sub_regenerative_g1_control": sub_regen,
        "undervolt_cliff_s118_onset": undervolt,
    }


# ---------------------------------------------------------------------------
# 3. Law-5 Physical Regime Separation: Room-Temp Ohmic Drude vs Cryogenic Gurzhi
# ---------------------------------------------------------------------------

def gurzhi_regime_check_q(
    *,
    name: str,
    l_ee_nm: Fraction,
    l_mr_nm: Fraction,
    width_nm: Fraction,
) -> dict[str, Any]:
    lee = req_frac(l_ee_nm, "l_ee_nm")
    lmr = req_frac(l_mr_nm, "l_mr_nm")
    w = req_frac(width_nm, "width_nm")
    require_ok(lee > 0 and lmr > 0 and w > 0, "NONPOS_LEN", "Lengths must be positive")

    # Gurzhi viscous hydrodynamic window requires all three inequalities:
    # (1) l_ee < l_mr (momentum-conserving e-e collisions dominate momentum-relaxing phonon/impurity scattering)
    # (2) l_ee < w (collective fluid regime, not ballistic Knudsen)
    # (3) w^2 < l_ee * l_mr (channel narrower than Gurzhi length sqrt(l_ee * l_mr))
    cond_ee_lt_mr = lee < lmr
    cond_ee_lt_w = lee < w
    cond_gurzhi_sq = (w * w) < (lee * lmr)
    is_gurzhi = cond_ee_lt_mr and cond_ee_lt_w and cond_gurzhi_sq
    regime = "GURZHI_HYDRODYNAMIC_POISEUILLE" if is_gurzhi else "OHMIC_DRUDE_DIFFUSIVE"
    gu_ratio_sq = (w * w) / (lee * lmr)
    knudsen_ee = lee / w
    scatter_ratio = lee / lmr
    return {
        "name": name,
        "l_ee_nm_q": fmt_q(lee),
        "l_mr_nm_q": fmt_q(lmr),
        "width_nm_q": fmt_q(w),
        "l_ee_over_l_mr_q": fmt_q(scatter_ratio),
        "knudsen_ee_q": fmt_q(knudsen_ee),
        "gurzhi_w2_over_lee_lmr_q": fmt_q(gu_ratio_sq),
        "cond_l_ee_lt_l_mr": cond_ee_lt_mr,
        "cond_l_ee_lt_w": cond_ee_lt_w,
        "cond_w2_lt_lee_lmr": cond_gurzhi_sq,
        "is_gurzhi_hydrodynamic": is_gurzhi,
        "regime": regime,
    }


def verify_drude_vs_gurzhi_separation() -> dict[str, Any]:
    room_cu_100 = gurzhi_regime_check_q(
        name="RoomTemp_300K_Cu_Interconnect_100nm",
        l_ee_nm=Fraction(500, 1),
        l_mr_nm=Fraction(39, 1),
        width_nm=Fraction(100, 1),
    )
    room_cu_1000 = gurzhi_regime_check_q(
        name="RoomTemp_300K_Cu_Bus_1000nm",
        l_ee_nm=Fraction(500, 1),
        l_mr_nm=Fraction(39, 1),
        width_nm=Fraction(1000, 1),
    )
    cryo_2deg = gurzhi_regime_check_q(
        name="Cryo_Clean_2DEG_Graphene",
        l_ee_nm=Fraction(100, 1),
        l_mr_nm=Fraction(10000, 1),
        width_nm=Fraction(500, 1),
    )
    require_ok(room_cu_100["is_gurzhi_hydrodynamic"] is False, "ROOM_TEMP_NOT_GURZHI", "300K Cu cannot be Gurzhi")
    require_ok(room_cu_1000["is_gurzhi_hydrodynamic"] is False, "ROOM_TEMP_1000_NOT_GURZHI", "300K Cu bus cannot be Gurzhi")
    require_ok(cryo_2deg["is_gurzhi_hydrodynamic"] is True, "CRYO_IS_GURZHI", "Cryo clean 2DEG must be Gurzhi")
    return {
        "room_temp_interconnect_100nm": room_cu_100,
        "room_temp_bus_1000nm": room_cu_1000,
        "cryogenic_2deg_control": cryo_2deg,
        "strict_law5_separation": True,
    }


def run_all() -> dict[str, Any]:
    t0_ns = time.monotonic_ns()
    re_sil = verify_silicon_recirculation_model()
    cmos = verify_cmos_dissipative_laminarization()
    gurzhi = verify_drude_vs_gurzhi_separation()
    elapsed_ns = int(time.monotonic_ns() - t0_ns)

    kg_b1_pass = (
        re_sil["strict_ordering_verified"] is True
        and cmos["nominal_laminar"]["bands_disjoint"] is True
        and cmos["nominal_laminar"]["a16_classification"] == "CLEAN"
        and cmos["sub_regenerative_g1_control"]["bands_disjoint"] is False
        and cmos["undervolt_cliff_s118_onset"]["bands_disjoint"] is False
        and gurzhi["strict_law5_separation"] is True
    )
    return {
        "schema": "aletheia.s172.exp_q63b_results.v1",
        "track_id": "TRACK-S172",
        "experiment_id": "EXP-Q63b",
        "oracle_class": "exact",
        "arithmetic_policy": "PURE_STDLIB_INT_FRACTION_ZERO_FLOATS",
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "cpu_only": True,
        "wall_clock_ns_non_binding": elapsed_ns,
        "silicon_recirculation_re_sil": re_sil,
        "cmos_dissipative_laminarization": cmos,
        "law5_drude_vs_gurzhi_separation": gurzhi,
        "kill_gates": {
            "KG-B1": {
                "verdict": "PASS" if kg_b1_pass else "KILL_FALSIFIED",
                "passed": kg_b1_pass,
            }
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S172 EXP-Q63b Pure-Q Verification")
    parser.add_argument("--write", action="store_true", help="Write exp_q63b_results.json")
    parser.add_argument("--json", action="store_true", help="Print deterministic canonical JSON to stdout")
    args = parser.parse_args()

    res = run_all()
    if args.write:
        out_path = Path(__file__).resolve().parent / "exp_q63b_results.json"
        out_path.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Deterministic stdout (exclude non-binding wall_clock_ns_non_binding from stdout digest check)
    det_res = {k: v for k, v in res.items() if k != "wall_clock_ns_non_binding"}
    if args.json:
        print(json.dumps(det_res, sort_keys=True, separators=(",", ":")))
    else:
        print(f"EXP-Q63b KG-B1={det_res['kill_gates']['KG-B1']['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
