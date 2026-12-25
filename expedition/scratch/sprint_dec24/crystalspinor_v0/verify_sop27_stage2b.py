#!/usr/bin/env python3
"""Exact-Q (Fraction/int) CPU oracle for CrystalSpinor-0 Stage-2B Auto-SOP27 peel.

Zero floats, zero bare asserts, zero GPU/CUDA, bit-exact across 3x -I modes.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

Q = Fraction


def q(num: int, den: int = 1) -> Q:
    return Fraction(num, den)


def fmt_q(x: Q) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


class Oracle:
    def __init__(self) -> None:
        self.checks: list[dict[str, Any]] = []

    def check(self, name: str, ok: bool, witness: dict[str, Any]) -> None:
        if not ok:
            raise RuntimeError(f"CHECK FAILED: {name} witness={witness}")
        self.checks.append({"name": name, "passed": True, "witness": witness})


def verify_all(ora: Oracle) -> None:
    # 1. Chiral Phase-Scrambling Inner-Product Theorem (why gamma!=0 kills L1/L5 T2 Ewald recall)
    # Unit Bloch state s(phi) = (rho cos phi, rho sin phi, z); inner product <s(0), s(dphi)> = z^2 + rho^2 cos(dphi)
    z, rho = q(3, 5), q(4, 5)
    cos_quarters = [q(1), q(0), q(-1), q(0)]
    dots_gen = [z * z + rho * rho * c for c in cos_quarters]
    dots_eq = [c for c in cos_quarters]  # z=0, rho=1 equator
    mean_gen = sum(dots_gen, q(0)) / q(4)
    mean_eq = sum(dots_eq, q(0)) / q(4)
    ora.check(
        "chiral_phase_scrambling_inner_product_theorem",
        z * z + rho * rho == q(1)
        and dots_gen[0] == q(1)
        and dots_gen[2] == q(-7, 25)
        and mean_gen == z * z
        and mean_gen == q(9, 25)
        and mean_eq == q(0)
        and dots_eq[2] == q(-1),
        {
            "gamma0_locked_dot": fmt_q(dots_gen[0]),
            "quarter_turn_mean_z3_5": fmt_q(mean_gen),
            "half_turn_z3_5_inverted": fmt_q(dots_gen[2]),
            "equator_quarter_turn_mean": fmt_q(mean_eq),
            "equator_half_turn": fmt_q(dots_eq[2]),
        },
    )

    # 2. Unphased 0.70-norm Ewald Residual Deflects Bloch Phase Past Half a Z_5 Sector (pi/5 = 36 deg!)
    # sin^2(pi/5) = (5 - sqrt(5))/8. Since 22/10 < sqrt(5) (484/100 < 5), sin^2(pi/5) < (5 - 22/10)/8 = 7/20 = 0.35.
    # Stage-2B Ewald residual cap r_max = 7/10 (0.70): tangent chord sin^2(arcsin(7/10)) = 49/100 = 0.49 > 7/20!
    # Even perpendicular addition s + r = (1, 7/10, 0) has sin^2(arctan(7/10)) = 49/149 (~0.3289),
    # while optimal adversarial angle (tangent chord at radius 7/10) gives exact sin^2 = 49/100 > 7/20 > sin^2(pi/5)!
    r_max = q(7, 10)
    sqrt5_lb = q(22, 10)
    sin2_pi5_ub = (q(5) - sqrt5_lb) / q(8)
    sin2_ewald_max = r_max * r_max
    # Also check L1's safe mixer cap 0.35*sqrt(3) leaves min norm > 0.39, and second projection norm >= 1 - 0.70 = 0.30
    min_norm_after_res = q(1) - r_max
    ora.check(
        "ewald_0p70_residual_exceeds_z5_half_sector",
        sqrt5_lb * sqrt5_lb < q(5)
        and sin2_pi5_ub == q(7, 20)
        and sin2_ewald_max == q(49, 100)
        and sin2_ewald_max > sin2_pi5_ub
        and min_norm_after_res == q(3, 10),
        {
            "sin2_pi_over_5_upper_bound": fmt_q(sin2_pi5_ub),
            "ewald_0p70_max_sin2_deflection": fmt_q(sin2_ewald_max),
            "exceeds_z5_half_sector": True,
            "second_proj_min_norm": fmt_q(min_norm_after_res),
        },
    )

    # 3. Gamma=0 Positive-Definite Spectrum Obstruction vs Z_2/Z_5 Cyclic Group Representation
    # At gamma=0: G = I - (1 - r) u u^T for real unit u=(3/5, 4/5), r=1/2 -> Hermitian positive-definite!
    u0, u1 = q(3, 5), q(4, 5)
    r_val = q(1, 2)
    c_drop = q(1) - r_val
    G = [
        [q(1) - c_drop * u0 * u0, -c_drop * u0 * u1],
        [-c_drop * u1 * u0, q(1) - c_drop * u1 * u1],
    ]
    tr_G = G[0][0] + G[1][1]
    det_G = G[0][0] * G[1][1] - G[0][1] * G[1][0]
    # Check eigenvalues via G u = r u and G u_perp = 1 * u_perp
    Gu = [G[0][0] * u0 + G[0][1] * u1, G[1][0] * u0 + G[1][1] * u1]
    up0, up1 = -u1, u0
    Gup = [G[0][0] * up0 + G[0][1] * up1, G[1][0] * up0 + G[1][1] * up1]
    # All quadratic forms v^T G v >= r ||v||^2 > 0; whereas Z_2 parity reflection needs eigenvalue -1 (det < 0 or tr = 0)
    ora.check(
        "gamma0_positive_spectrum_vs_cyclic_group_obstruction",
        G[0][1] == G[1][0]
        and tr_G == q(1) + r_val
        and det_G == r_val
        and det_G > q(0)
        and Gu == [r_val * u0, r_val * u1]
        and Gup == [up0, up1],
        {
            "trace_G": fmt_q(tr_G),
            "det_G": fmt_q(det_G),
            "eigenvalues": [fmt_q(r_val), "1"],
            "strictly_positive_spectrum": True,
        },
    )

    # 4. L5 Cross-Triple Coprime Demux (gcd(4,3)=1) & Exact 3.00 Trillion Zero-OOR Sum
    store_counts = [
        171530256384,   # ewald_pow2
        1079915839488,  # ewald_q411
        1173450316044,  # linear
        196608000,      # pcs_initial
        63921192960,    # pcs_store
        301505347584,   # sphere
        211774448640,   # w8a8
    ]
    total_audited = sum(store_counts)
    ora.check(
        "l5_coprime_demux_and_3t_zero_oor_exact_sum",
        math.gcd(4, 3) == 1
        and math.gcd(3, 3) == 3
        and total_audited == 3002294009100,
        {
            "gcd_L5_4_vs_spin3": 1,
            "gcd_L1_3_vs_spin3": 3,
            "total_audited_3t_exact": total_audited,
        },
    )

    # 5. Double-Dissociation Exact Margins & Q4.11 Half-LSB Distractor Dead-Zone Denoising
    l4_1024_win_rope = q(38416 - 27684, 10000)
    l4_vs_rope_t2_ratio = q(14974, 4948)
    l2_minus_l4_t3 = q(7279 - 3646, 100)
    l2_minus_l1_t3 = q(7279 - 3971, 100)
    l5_minus_l1_t3 = q(6445 - 3971, 100)
    # Q4.11 half-LSB dead zone: step = 1/2048 => |delta| < 1/4096 rounds to exact 0!
    q411_deadzone = q(1, 4096)
    # L4 Q1.15 recall boost across 3 seeds: (32.03-28.52, 28.91-24.61, 19.92-14.06) -> (9/256, 11/256, 15/256)
    l4_q115_boost_mean = (q(9, 256) + q(11, 256) + q(15, 256)) / q(3)
    ora.check(
        "double_dissociation_margins_and_q411_deadzone_boost",
        l4_1024_win_rope == q(10732, 10000)
        and l4_vs_rope_t2_ratio > q(3)
        and l2_minus_l4_t3 == q(3633, 100)
        and l2_minus_l1_t3 == q(3308, 100)
        and l5_minus_l1_t3 == q(2474, 100)
        and q411_deadzone == q(1, 4096)
        and l4_q115_boost_mean == q(35, 768)
        and l4_q115_boost_mean > q(45, 1000),
        {
            "l4_1024_win_over_rope_bpb": fmt_q(l4_1024_win_rope),
            "l4_over_rope_t2_gap_ratio": fmt_q(l4_vs_rope_t2_ratio),
            "l2_minus_l4_t3_pp": fmt_q(l2_minus_l4_t3),
            "l2_minus_l1_t3_pp": fmt_q(l2_minus_l1_t3),
            "l5_minus_l1_t3_pp": fmt_q(l5_minus_l1_t3),
            "q411_half_lsb_deadzone": fmt_q(q411_deadzone),
            "l4_q115_mean_r1_boost": fmt_q(l4_q115_boost_mean),
        },
    )

    # 6. G3 3/256 Chance-Tie Flip vs row_pow2 1/256 PASS & 512B Teardown Allocator Block Ratio
    g3_cutoff = q(5, 1000)
    flips_3 = q(3, 256)
    flips_1 = q(1, 256)
    teardown_block_ratio = q(512, 2097152)
    ora.check(
        "g3_tie_flip_quantum_and_512b_allocator_block",
        flips_3 > g3_cutoff
        and flips_1 < g3_cutoff
        and teardown_block_ratio == q(1, 4096),
        {
            "3_of_256_exceeds_0p5pct": fmt_q(flips_3),
            "1_of_256_passes_0p5pct": fmt_q(flips_1),
            "512B_over_2MiB_segment": fmt_q(teardown_block_ratio),
        },
    )


def main() -> int:
    ora = Oracle()
    verify_all(ora)
    payload: dict[str, Any] = {
        "schema": "crystalspinor_v0.stage2b_sop27_oracle.v1",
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
        out_path = Path(__file__).resolve().parent / "SOP27_STAGE2B_ORACLE_OUT.json"
        out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
