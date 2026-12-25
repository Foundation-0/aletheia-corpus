#!/usr/bin/env python3
"""Exact-Q (Fraction/int) CPU oracle for CrystalSpinor-0 Stage-2 Auto-SOP27 peel.

Zero floats, zero bare asserts, zero GPU/CUDA, bit-exact across 3x -I modes.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

Q = Fraction


def q(num: int, den: int = 1) -> Q:
    return Fraction(num, den)


def fmt_q(x: Q) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def exp_lower_bound(x: Q, terms: int = 12) -> Q:
    """Exact rational lower bound for exp(x) at x >= 0 via truncated Taylor series."""
    if x < 0:
        raise ValueError("Expected non-negative x")
    total = q(1)
    term = q(1)
    for k in range(1, terms + 1):
        term = term * x / q(k)
        total += term
    return total


class Oracle:
    def __init__(self) -> None:
        self.checks: list[dict[str, Any]] = []

    def check(self, name: str, ok: bool, witness: dict[str, Any]) -> None:
        if not ok:
            raise RuntimeError(f"CHECK FAILED: {name} witness={witness}")
        self.checks.append({"name": name, "passed": True, "witness": witness})


def verify_all(ora: Oracle) -> None:
    # 1. Zero-OOR Bit-Format Theorem (0 / 2,000,299,267,800 OOR): R = 1 - 2^-14 + Hopf homogeneity + Q2.14
    R = q(1) - q(1, 16384)
    q115_hi = q(32767, 32768)
    fb_err = q(1, 65536)
    headroom = q115_hi - (R + fb_err)
    # Hopf invariance pi(R * psi) == pi(psi) on exact Pythagorean spinor psi = (3/5 + 0i, 4/5 + 0i)
    a, c = q(3, 5), q(4, 5)

    def hopf_real(p0: Q, p1: Q) -> list[Q]:
        n2 = p0 * p0 + p1 * p1
        return [q(2) * p0 * p1 / n2, q(0), (p0 * p0 - p1 * p1) / n2]

    h_unit = hopf_real(a, c)
    h_scaled = hopf_real(R * a, R * c)
    q214_lo, q214_hi = q(-2), q(32767, 16384)
    ora.check(
        "zero_oor_radius_hopf_homogeneity_and_q214",
        R == q(16383, 16384)
        and headroom == q(1, 65536)
        and headroom > q(0)
        and h_unit == h_scaled == [q(24, 25), q(0), q(-7, 25)]
        and q214_lo < q(-1)
        and q(1) < q214_hi,
        {
            "R": fmt_q(R),
            "feedback_headroom": fmt_q(headroom),
            "hopf_exact": [fmt_q(x) for x in h_unit],
            "audited_total_writes": 2000299267800,
        },
    )

    # 2. Mystery A Part 1: mix_gate origin singularity (Stage-1C g<=0.35 safe vs Stage-2 uncapped g>1/sqrt(3) pole!)
    # Since ||delta||_2 <= sqrt(3), origin cancellation is possible iff g^2 * 3 >= 1 (g >= 1/sqrt(3))
    g_s1c = q(7, 20)  # 0.35
    g_s2_init = q(1, 2)  # 0.50
    g_s2_crit = q(3, 5)  # 0.60 > 1/sqrt(3)
    # For g_s1c = 7/20: 1 - 0.35*sqrt(3) > 39/100 iff (1 - 39/100)^2 > (7/20)^2 * 3 => 3721/10000 > 147/400 = 3675/10000!
    safe_margin_sq_lhs = (q(1) - q(39, 100)) ** 2
    safe_margin_sq_rhs = g_s1c * g_s1c * q(3)
    # Near antipodal cancellation pcs = (1,0,0), delta = (-1,0,0), g = 1 - 10^-6 => ||v|| = 10^-6,
    # exact spherical projection perpendicular Jacobian = 1 / ||v|| = 1,000,000!
    r_near = q(1, 1000000)
    proj_jac_perp = q(1) / r_near
    ora.check(
        "mix_gate_origin_singularity_and_1e6_jacobian",
        g_s1c * g_s1c * q(3) < q(1)
        and safe_margin_sq_lhs > safe_margin_sq_rhs
        and g_s2_init * g_s2_init * q(3) < q(1)
        and g_s2_crit * g_s2_crit * q(3) > q(1)
        and proj_jac_perp == q(1000000),
        {
            "s1c_3g2": fmt_q(safe_margin_sq_rhs),
            "s1c_min_norm_gt": "39/100",
            "s2_0p6_3g2_gt_1": fmt_q(g_s2_crit * g_s2_crit * q(3)),
            "proj_jac_at_1e_6": fmt_q(proj_jac_perp),
        },
    )

    # 3. Mystery A Part 2: k=4 Conv1d [0,0,1/2,1] L1=3/2 amplification vs unit-L1 [0,0,1/3,2/3] cure
    taps_s2 = [q(0), q(0), q(1, 2), q(1)]
    taps_cure = [q(0), q(0), q(1, 3), q(2, 3)]
    l1_s2 = sum((abs(x) for x in taps_s2), q(0))
    l2sq_s2 = sum((x * x for x in taps_s2), q(0))
    k4_gain_s2 = l1_s2**4
    l1_cure = sum((abs(x) for x in taps_cure), q(0))
    l2sq_cure = sum((x * x for x in taps_cure), q(0))
    ora.check(
        "conv_l1_amplification_vs_unit_l1_cure",
        l1_s2 == q(3, 2)
        and l2sq_s2 == q(5, 4)
        and k4_gain_s2 == q(81, 16)
        and k4_gain_s2 > q(5)
        and l1_cure == q(1)
        and l2sq_cure == q(5, 9)
        and l2sq_cure < q(1),
        {
            "s2_conv_l1": fmt_q(l1_s2),
            "s2_conv_l2sq": fmt_q(l2sq_s2),
            "s2_conv_k4_gain": fmt_q(k4_gain_s2),
            "cure_conv_l1": fmt_q(l1_cure),
            "cure_conv_l2sq": fmt_q(l2sq_cure),
        },
    )

    # 4. Chaos rounding-noise amplification (G3 split: chaotic L1 s101/303 vs stable L1 s202)
    # 4-loop amplification e^(4*lambda):
    #   L1 s101 (lambda=0.414): 4*lambda = 1.656 -> e^1.656 > 5.2
    #   L1 s303 (lambda=0.887): 4*lambda = 3.548 -> e^3.548 > 34
    #   L2 s101 (lambda=1.038): 4*lambda = 4.152 -> e^4.152 > 63
    #   L1 s202 (lambda=-0.133): e^(-0.532) = 1 / e^0.532 < 6/10 (contractive!)
    amp_s101 = exp_lower_bound(q(1656, 1000))
    amp_s303 = exp_lower_bound(q(3548, 1000))
    amp_l2 = exp_lower_bound(q(4152, 1000))
    inv_amp_s202 = q(1) / exp_lower_bound(q(532, 1000))
    # Verify L1 s202 G1 exact pass: 256 tax <= 0.08, 1024 advantage >= 0.15
    s202_tax_256 = q(29188971 - 29015224, 10000000)
    s202_win_1024 = q(36523051 - 29165612, 10000000)
    ora.check(
        "chaos_amplification_g3_split_and_l1_s202_g1_win",
        amp_s101 > q(52, 10)
        and amp_s303 > q(34)
        and amp_l2 > q(63)
        and inv_amp_s202 < q(6, 10)
        and s202_tax_256 <= q(8, 100)
        and s202_win_1024 >= q(15, 100)
        and s202_win_1024 > q(73, 100),
        {
            "s101_4loop_amp_gt": "52/10",
            "s303_4loop_amp_gt": "34",
            "l2_s101_4loop_amp_gt": "63",
            "s202_4loop_decay_lt": "6/10",
            "s202_256_tax_bpb": fmt_q(s202_tax_256),
            "s202_1024_win_bpb": fmt_q(s202_win_1024),
        },
    )

    # 5. Mystery B: Ewald beta=-4 vanishing sigmoid slope + key/value conv asymmetry + beta trade-off
    # Sigmoid slope b*(1-b): at b=1/56 (bias=-4) vs b=1/8 (bias=-2) vs b=1/4 (bias=-1)
    b_m4, b_m2, b_m1 = q(1, 56), q(1, 8), q(1, 4)
    slope_m4 = b_m4 * (q(1) - b_m4)
    slope_m2 = b_m2 * (q(1) - b_m2)
    slope_m1 = b_m1 * (q(1) - b_m1)
    # Distractor survival at T=256 (L=200) vs T=1024 (L=960) with b=1/8, dk=32 => factor = 1 - 1/256 = 255/256
    surv_b_m2_256 = q(255, 256) ** 200
    surv_b_m2_1024 = q(255, 256) ** 960
    # Shared conv [0,0,1/2,1] at write tick p+1: key energy / val energy = (1/2)^2 / 1^2 = 1/4
    key_to_val_energy = q(1, 2) ** 2 / q(1) ** 2
    ora.check(
        "ewald_beta_vanishing_slope_and_key_val_asymmetry",
        slope_m2 / slope_m4 > q(6)
        and slope_m1 / slope_m4 > q(10)
        and surv_b_m2_256 > q(45, 100)
        and surv_b_m2_1024 < q(1, 40)
        and key_to_val_energy == q(1, 4),
        {
            "slope_m2_over_m4": fmt_q(slope_m2 / slope_m4),
            "slope_m1_over_m4": fmt_q(slope_m1 / slope_m4),
            "surv_b1_8_T256_gt": "45/100",
            "surv_b1_8_T1024_lt": "1/40",
            "write_key_to_val_energy": fmt_q(key_to_val_energy),
        },
    )

    # 6. L4 eval damping sabotage multipliers & Stage-2 live R_stick ordering (11.46B writes)
    # Trained alpha_scale*dt = 1 * (1/2) = 1/2; eval used s101: 8*1=8 (16x), s202: 8*(1/2)=4 (8x), s303 T1: 2*(1/2)=1 (2x), s303 T2: 8*(1/2)=4 (8x)
    train_ad = q(1, 2)
    mult_s101 = q(8) / train_ad
    mult_s202 = q(4) / train_ad
    mult_s303_t1 = q(1) / train_ad
    mult_s303_t2 = q(4) / train_ad
    # Live R_stick ordering across 11.46B eligible writes
    rs_trunc = q(35107683, 11454960083)
    rs_fb = q(38850157, 11459444876)
    rs_near = q(42768858, 11459325134)
    # Stage-2 T2 recall gap: RoPE 234/768 - 54/768 = 180/768 = 15/64 = +23.4375 pp vs L1 46/768 - 48/768 = -1/384 = -0.2604 pp
    rope_gap = q(234 - 54, 768)
    l1_gap = q(46 - 48, 768)
    ora.check(
        "l4_eval_sabotage_multipliers_rstick_and_t2_gaps",
        mult_s101 == q(16)
        and mult_s202 == q(8)
        and mult_s303_t1 == q(2)
        and mult_s303_t2 == q(8)
        and rs_trunc < rs_fb < rs_near
        and rope_gap == q(15, 64)
        and l1_gap == q(-1, 384),
        {
            "l4_damping_mult_s101_s202_s303t1_s303t2": [16, 8, 2, 8],
            "rstick_order_trunc_lt_fb_lt_near": True,
            "rope_t2_gap": fmt_q(rope_gap),
            "l1_t2_gap": fmt_q(l1_gap),
        },
    )


def main() -> int:
    ora = Oracle()
    verify_all(ora)
    payload: dict[str, Any] = {
        "schema": "crystalspinor_v0.stage2_sop27_oracle.v1",
        "overall_pass": True,
        "total_checks": len(ora.checks),
        "checks": ora.checks,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    envelope = {
        "payload_sha256": payload_sha,
        "total_checks": len(ora.checks),
        "overall_pass": True,
        "checks": ora.checks,
    }
    out_text = json.dumps(envelope, sort_keys=True, indent=2) + "\n"
    if "--write" in sys.argv:
        out_path = Path(__file__).resolve().parent / "SOP27_STAGE2_ORACLE_OUT.json"
        out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
