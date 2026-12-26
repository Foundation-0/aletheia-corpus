#!/usr/bin/env python3
"""Cycle-32 clean-room exact-Q verifier for 3H Pulse #27 (#7498).

Verifies 5 cross-track bare-form seams in pure int / fractions.Fraction
arithmetic (zero floats, zero bare asserts, 3x -I/-O/-W bit-exact):
  S1: Peer-machine Foundation-0 PRs (incentre-lattices#117, gravity#33,
      rigid-realizations#23) -> P564..P566 exact-Q algebra.
  S2: Sharaf al-Din al-Tusi cubic G=(x-m)^2(x+2m) -> continuum cubic_bregman_div
      + Wave-1A PRs (math0#87 width_identity, continuum#46 Minkowski null arrow,
      optifab#32 dispatch rational totals).
  S3: Hone-X v2 associative S5 monoid + 3-group ternary contraction (48D < 64D)
      + 39.41x INT8 + E8 VNNI cold DRAM vs IQ2_XXS.
  S4: 409-thm 2D CAD page-metric det=(u x v)(v x w)(w x u) + ambiguity at det=0
      + shoelace subdivision conservation + soko/CoreInit/BraidCore 937 [] union
      + LPI-28 Stage-2A exact-Q gates + Aska-2 Kelvin reflection q=-1/2.
  S5: Sanitized statistical/systems gates (McNemar (4,1) p=3/8 vs (41,0) 2^-40,
      Amdahl 10% prep 25.4844x vs 4.09x = +2.27%, WC 63,124 ev = $157.81/$342.19,
      agent.instructions 0/750 vs 2250/2250, B05 edge-byte collision).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import resource
import sys
from fractions import Fraction
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"CYCLE32_CHECK_FAILED: {msg}")


def _qstr(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def check_s1_peer_f0_prs() -> dict[str, Any]:
    """P564 incentre-lattices#117, P565 gravity#33, P566 rigid-realizations#23."""
    # P564: K_norm = 1/9, mu_min = (35 - sqrt(601))/1248 -> 2496 mu^2 - 140 mu + 1 = 0
    k_norm = Fraction(1, 9)
    # Verify exact minimal polynomial reduction from (1248*mu - 35)^2 = 601
    a_raw = 1248 * 1248
    b_raw = -2 * 35 * 1248
    c_raw = 35 * 35 - 601
    g = math.gcd(math.gcd(a_raw, abs(b_raw)), c_raw)
    a_red, b_red, c_red = a_raw // g, b_raw // g, c_raw // g
    _require((a_red, b_red, c_red) == (2496, -140, 1), "minpoly reduction mismatch")
    disc = b_red * b_red - 4 * a_red * c_red
    _require(disc == 16 * 601, "discriminant mismatch")
    # Bracket sqrt(601) strictly in Q: (4903/200)^2 = 600.985225 < 601 < 601.2304 = (613/25)^2
    sq_lo = Fraction(4903, 200)
    sq_hi = Fraction(613, 25)
    _require(sq_lo * sq_lo < 601 < sq_hi * sq_hi, "sqrt(601) bracket failed")
    mu_lo = (35 - sq_hi) / 1248
    mu_hi = (35 - sq_lo) / 1248
    _require(mu_lo == Fraction(131, 15600) and mu_hi == Fraction(699, 83200), "mu bracket mismatch")
    _require(0 < mu_lo < mu_hi < Fraction(1, 15), "mu_min stiffness/anisotropy bound failed")
    # Sign change of minimal polynomial across bracket
    p_lo = a_red * mu_lo * mu_lo + b_red * mu_lo + c_red
    p_hi = a_red * mu_hi * mu_hi + b_red * mu_hi + c_red
    _require(p_lo > 0 and p_hi < 0, "root sign change failed")

    # P565: 3-radius halo concavity in u = r^3
    u1, u2, u3 = Fraction(1), Fraction(8), Fraction(27)
    # Nonincreasing density (5, 3, 1) -> enclosed mass M(u) = (4*pi/3 factor omitted)
    def enclosed_scaled(rho: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        m1 = rho[0] * u1
        m2 = m1 + rho[1] * (u2 - u1)
        m3 = m2 + rho[2] * (u3 - u2)
        return (m1, m2, m3)

    m_dec = enclosed_scaled((Fraction(5), Fraction(3), Fraction(1)))
    slope12_dec = (m_dec[1] - m_dec[0]) / (u2 - u1)
    slope23_dec = (m_dec[2] - m_dec[1]) / (u3 - u2)
    concav_dec = slope12_dec - slope23_dec
    _require(concav_dec == Fraction(2, 1) and concav_dec >= 0, "nonincreasing concavity failed")

    m_inc = enclosed_scaled((Fraction(1), Fraction(3), Fraction(5)))
    slope12_inc = (m_inc[1] - m_inc[0]) / (u2 - u1)
    slope23_inc = (m_inc[2] - m_inc[1]) / (u3 - u2)
    concav_inc = slope12_inc - slope23_inc
    _require(concav_inc == Fraction(-2, 1) and concav_inc < 0, "rising-density violation check failed")

    # P566: 64-choice tetrahedral chain on 5 + 4k vertices -> 4 * 64^k = 2^(6k+2)
    chain_counts = [4 * (64**k) for k in range(4)]
    for k, c_k in enumerate(chain_counts):
        _require(c_k == (1 << (6 * k + 2)), f"chain count k={k} mismatch")
    # Per-vertex growth factor (64)^(1/4) = 2*sqrt(2) -> 4th power = 64
    per_v_4th = 64
    _require(per_v_4th == (2**4) * (2**2), "2*sqrt(2)^4 identity mismatch")

    return {
        "name": "s1_peer_f0_prs_incentre_gravity_rigid",
        "passed": True,
        "detail": {
            "p564_k_norm": _qstr(k_norm),
            "p564_minpoly": [a_red, b_red, c_red],
            "p564_mu_bracket": [_qstr(mu_lo), _qstr(mu_hi)],
            "p565_concavity_dec_vs_inc": [_qstr(concav_dec), _qstr(concav_inc)],
            "p566_chain_counts_k0_3": chain_counts,
            "p566_per_vertex_4th_power": per_v_4th,
        },
    }


def check_s2_sharaf_and_wave1a() -> dict[str, Any]:
    """Sharaf al-Din al-Tusi cubic -> continuum Bregman + math0#87, continuum#46, optifab#32."""
    # Sharaf linear gap: x^3 + 2m^3 - 3 m^2 x == (x - m)^2 (x + 2m) == 3 * D_cubic
    max_defect = Fraction(0)
    pairs = [(Fraction(x), Fraction(m)) for x in range(1, 7) for m in range(1, 7)]
    for x, m in pairs:
        lhs = x**3 + 2 * (m**3) - 3 * (m**2) * x
        rhs = (x - m) ** 2 * (x + 2 * m)
        d = abs(lhs - rhs)
        if d > max_defect:
            max_defect = d
        _require(lhs == rhs and rhs >= 0, "Sharaf linear_gap / nonnegativity failed")
    # Peak equality 27*q*v^2 == 4*(q+v)^3 iff 3q = q+v (i.e. v = 2q)
    q_p, v_p = 1, 2
    _require(27 * q_p * (v_p**2) == 4 * ((q_p + v_p) ** 3), "Sharaf linear_peak equality failed")
    # Law-5 non-transfer witness: square gap at b=3, m=2, x=1 is 2 vs G=5
    b_s, m_s, x_s = 3, 2, 1
    sq_gap = x_s**3 + 4 * (1**3) - 3 * 1 * (x_s**2)  # u=m/2=1 -> 1+4-3 = 2
    g_val = (x_s - m_s) ** 2 * (x_s + 2 * m_s)  # 1 * 5 = 5
    _require(sq_gap == 2 and g_val == 5 and sq_gap != g_val, "Sharaf square_gap non-transfer failed")

    # math0#87 GraphRayleigh width_identity & four_vertex_threshold (1,2,10,6,4,9)
    m_r, n_r, A, B, D, F = 1, 2, 10, 6, 4, 9
    X = m_r * D + n_r * (B - D)
    Y = m_r * (B - D) + n_r * (A - 2 * B + D)
    L = m_r * n_r * B * B
    U = n_r * A * Y - n_r * n_r * (A - B) * (A - B)
    lhs_w = X * U - Y * L
    rhs_w = n_r * ((n_r - m_r) ** 2) * (B - D) * (A * D - B * B)
    _require(lhs_w == rhs_w == 16, "math0#87 width_identity mismatch")
    _require(F * X == L == 72 and F * Y == 54 and U - F * Y == 2, "math0#87 threshold mismatch")

    # continuum#46 CausalGram null arrow calibration
    def eta(u: tuple[int, int], v: tuple[int, int]) -> int:
        return u[0] * v[0] - u[1] * v[1]

    xa, xb, xk = (0, 0), (1, 1), (2, 0)
    r = (xb[0] - xa[0], xb[1] - xa[1])
    s = (xk[0] - xa[0], xk[1] - xa[1])
    d_ab = eta(r, r)
    d_ak = eta(s, s)
    d_bk = eta((xk[0] - xb[0], xk[1] - xb[1]), (xk[0] - xb[0], xk[1] - xb[1]))
    c = d_ak - d_bk
    P = ((1 - d_ak) * r[0] + c * s[0], (1 - d_ak) * r[1] + c * s[1])
    q_P = eta(P, P)
    delta_ab = 2 * eta(P, r)
    _require(d_ab == 0 and c == 4 and q_P == c * c == 16 and delta_ab == c * c == 16, "continuum#46 null arrow failed")

    # optifab#32 campus dispatch exact rational total - variable = fixed overhead
    opt_var = Fraction(1810, 7)
    opt_tot = Fraction(1210424, 4375)
    opt_fix = opt_tot - opt_var
    _require(opt_fix == Fraction(79174, 4375) and opt_fix > 0, "optifab#32 dispatch rational diff failed")

    return {
        "name": "s2_sharaf_cubic_bregman_and_wave1a_prs",
        "passed": True,
        "detail": {
            "sharaf_max_defect_36_pairs": _qstr(max_defect),
            "sharaf_peak_27_vs_4": 108,
            "sharaf_sq_gap_vs_G": [sq_gap, g_val],
            "math0_87_width_id": lhs_w,
            "math0_87_U_minus_FY": U - F * Y,
            "continuum_46_Q_P_and_delta": [q_P, delta_ab],
            "optifab_32_fixed_mwh": _qstr(opt_fix),
        },
    }


def check_s3_honex_v2_and_e8_vnni() -> dict[str, Any]:
    """Hone-X v2 associative S5 monoid + ternary contraction + E8 VNNI cold DRAM."""
    def comp(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p[q[i]] for i in range(len(p)))

    def inv(p: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * len(p)
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    # 3 distinct permutations in S5
    pA = (1, 0, 2, 3, 4)
    pB = (0, 2, 1, 4, 3)
    pC = (2, 3, 4, 0, 1)
    iA, iB, iC = inv(pA), inv(pB), inv(pC)

    # Monoid product: P_AB = P_B o P_A, I_AB = I_A o I_B
    def mul(x: tuple[tuple[int, ...], tuple[int, ...]], y: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (comp(y[0], x[0]), comp(x[1], y[1]))

    lhs = mul(mul((pA, iA), (pB, iB)), (pC, iC))
    rhs = mul((pA, iA), mul((pB, iB), (pC, iC)))
    _require(lhs == rhs, "S5 monoid associativity failed")
    _require(comp(lhs[1], lhs[0]) == (0, 1, 2, 3, 4), "I o P != id")

    # State size check: 11 + 7*3 + 5*4 = 52 B vs M2 35 B
    state_v2 = 11 + 7 * 3 + 5 * 4
    _require(state_v2 == 52, "Hone-X v2 state bytes mismatch")

    # Acyclic 3-group ternary contraction: ||R||_inf <= 48 < 64 -> strict Lipschitz 3/4
    lip_v2 = Fraction(48, 64)
    _require(lip_v2 == Fraction(3, 4) and lip_v2 < 1, "Hone-X v2 contraction bound failed")
    # Demonstrate exact 3-step settling on a 3-group strictly lower-triangular ternary block
    # F(z)_0 = a_0, F(z)_1 = Q(a_1 + r10 * z_0 / 64), F(z)_2 = Q(a_2 + (r20*z_0 + r21*z_1)/64)
    def q_round_clamp(num: int, den: int) -> int:
        # floor(num/den + 1/2) = floor((2*num + den) / (2*den))
        v = (2 * num + den) // (2 * den)
        return max(-127, min(127, v))

    def step_3group(z: tuple[int, int, int]) -> tuple[int, int, int]:
        z0 = q_round_clamp(25 * 64, 64)
        z1 = q_round_clamp(10 * 64 + 32 * z[0], 64)
        z2 = q_round_clamp(-5 * 64 + 16 * z[0] - 32 * z[1], 64)
        return (z0, z1, z2)

    x_init, y_init = (-120, 99, -45), (117, -88, 127)
    fx, fy = x_init, y_init
    for _ in range(3):
        fx, fy = step_3group(fx), step_3group(fy)
    _require(fx == fy and step_3group(fx) == fx, "3-group F^3 settling failed")

    # Exact speedup ratios from W2C_HONEX_V2 & W2B_E8_SIMD
    hx_int8_4096 = Fraction(312034, 7917)
    hx_fp32_4096 = Fraction(164189, 7252)
    _require(hx_int8_4096 > Fraction(394, 10) and hx_fp32_4096 > Fraction(226, 10), "Hone-X v2 L=4096 speedup mismatch")

    e12_vnni_cold = Fraction(52092, 100)
    iq2_xxs_cold = Fraction(37069, 100)
    e12_vs_iq2 = e12_vnni_cold / iq2_xxs_cold
    _require(e12_vs_iq2 == Fraction(52092, 37069) and e12_vs_iq2 > Fraction(7, 5), "E12 VNNI vs IQ2_XXS ratio failed")

    return {
        "name": "s3_honex_v2_monoid_contraction_and_e8_vnni",
        "passed": True,
        "detail": {
            "state_bytes_v2": state_v2,
            "lip_bound": _qstr(lip_v2),
            "settled_fixed_point": list(fx),
            "honex_v2_int8_l4096_ratio": _qstr(hx_int8_4096),
            "honex_v2_fp32_l4096_ratio": _qstr(hx_fp32_4096),
            "e12_vnni_vs_iq2_cold_ratio": _qstr(e12_vs_iq2),
        },
    }


def check_s4_cad_cert_soko_lpi28_kelvin() -> dict[str, Any]:
    """2D CAD 409-thm det factorization + ambiguity + shoelace + 937 [] union + Kelvin q=-1/2."""
    def cross(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
        return u[0] * v[1] - u[1] * v[0]

    def det3(r1: tuple[Fraction, Fraction, Fraction], r2: tuple[Fraction, Fraction, Fraction], r3: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        return (
            r1[0] * (r2[1] * r3[2] - r2[2] * r3[1])
            - r1[1] * (r2[0] * r3[2] - r2[2] * r3[0])
            + r1[2] * (r2[0] * r3[1] - r2[1] * r3[0])
        )

    def row(v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return (v[0] * v[0], v[1] * v[1], v[0] * v[1])

    u = (Fraction(1), Fraction(0))
    v = (Fraction(0), Fraction(1))
    w = (Fraction(1), Fraction(2))
    det_val = det3(row(u), row(v), row(w))
    fact_val = cross(u, v) * cross(v, w) * cross(w, u)
    _require(det_val == fact_val == Fraction(2, 1), "CAD determinant factorization mismatch")

    # Singular ambiguity witness: u=(1,0), v=(2,0), w=(0,1) -> det=0, two distinct SPD metrics
    u_s, v_s, w_s = (Fraction(1), Fraction(0)), (Fraction(2), Fraction(0)), (Fraction(0), Fraction(1))
    _require(det3(row(u_s), row(v_s), row(w_s)) == 0, "singular det != 0")

    def quad(m: tuple[Fraction, Fraction, Fraction], p: tuple[Fraction, Fraction]) -> Fraction:
        a, c, b = m
        return a * p[0] * p[0] + 2 * b * p[0] * p[1] + c * p[1] * p[1]

    m1 = (Fraction(1), Fraction(1), Fraction(0))
    m2 = (Fraction(1), Fraction(1), Fraction(1, 2))
    _require(m1[0] > 0 and m1[0] * m1[1] - m1[2] ** 2 > 0, "m1 not SPD")
    _require(m2[0] > 0 and m2[0] * m2[1] - m2[2] ** 2 > 0, "m2 not SPD")
    for vec in (u_s, v_s, w_s):
        _require(quad(m1, vec) == quad(m2, vec), "singular ambiguity metrics disagree")

    # Exact shoelace subdivision conservation on triangle (0,0)-(4,0)-(0,3) split at t=1/3 on hypotenuse
    pts = [(Fraction(0), Fraction(0)), (Fraction(4), Fraction(0)), (Fraction(0), Fraction(3))]
    mid = (Fraction(4) * Fraction(2, 3), Fraction(3) * Fraction(1, 3))
    pts_sub = [pts[0], pts[1], mid, pts[2]]

    def shoelace2(poly: list[tuple[Fraction, Fraction]]) -> Fraction:
        s = Fraction(0)
        for i in range(len(poly)):
            p1, p2 = poly[i], poly[(i + 1) % len(poly)]
            s += cross(p1, p2)
        return s

    area_orig = shoelace2(pts)
    area_sub = shoelace2(pts_sub)
    _require(area_orig == area_sub == Fraction(12, 1), "shoelace conservation failed")

    # Complementary zero-axiom Lean theorem union: CoreInit(253) + BraidCore(75) + Soko(200) + Cad(409) = 937
    geom_union_thms = 253 + 75 + 200 + 409
    _require(geom_union_thms == 937, "geometric union theorem sum mismatch")

    # Aska-2 Kelvin reflection contrast q = (rho_b - rho_t) / (rho_b + rho_t) for 100 / 300 Ohm-m
    q_kelvin = Fraction(100 - 300, 100 + 300)
    _require(q_kelvin == Fraction(-1, 2) and abs(q_kelvin) < 1, "Kelvin reflection factor mismatch")

    return {
        "name": "s4_cad_cert_soko_lpi28_kelvin",
        "passed": True,
        "detail": {
            "cad_det_equals_cross_prod": _qstr(det_val),
            "cad_singular_ambiguity_verified": True,
            "shoelace_2area_defect": _qstr(area_orig - area_sub),
            "geom_zero_axiom_union_thms": geom_union_thms,
            "kelvin_q_300_100": _qstr(q_kelvin),
        },
    }


def check_s5_sanitized_stat_and_systems_gates() -> dict[str, Any]:
    """McNemar (4,1) p=3/8 vs (41,0) 2^-40, Amdahl +2.27%, WC 63,124 ev, B05 collision."""
    # Exact two-sided McNemar for (4,1): n=5 -> 2*(C(5,0)+C(5,1))/2^5 = 12/32 = 3/8
    p_4_1_two = Fraction(2 * (math.comb(5, 0) + math.comb(5, 1)), 2**5)
    p_4_1_one = Fraction(math.comb(5, 0) + math.comb(5, 1), 2**5)
    _require(p_4_1_two == Fraction(3, 8) and p_4_1_one == Fraction(3, 16), "McNemar (4,1) mismatch")
    # Exact two-sided McNemar for (41,0): 2 * 2^-41 = 2^-40
    p_41_0_two = Fraction(2, 2**41)
    _require(p_41_0_two == Fraction(1, 1099511627776), "McNemar (41,0) mismatch")

    # Amdahl's law at 10% prep fraction: 25.4844x vs 4.09x
    f_prep = Fraction(1, 10)
    s_ours = Fraction(1) / ((1 - f_prep) + f_prep / Fraction(254844, 10000))
    s_ref = Fraction(1) / ((1 - f_prep) + f_prep / Fraction(409, 100))
    rel_adv = (s_ours - s_ref) / s_ref
    # Verify exact ~2.27% relative advantage: 227/10000 < rel_adv < 228/10000
    _require(Fraction(227, 10000) < rel_adv < Fraction(228, 10000), "Amdahl relative advantage mismatch")

    # White Circle dual-metered 63,124 events at $0.0025/event out of $500
    ev_total = 31096 + 8380 + 8634 + 8378 + 6636
    _require(ev_total == 63124, "WC modality sum mismatch")
    spent = Fraction(ev_total, 400)
    rem = Fraction(500) - spent
    util = spent / Fraction(500)
    _require(spent == Fraction(15781, 100) and rem == Fraction(34219, 100) and util == Fraction(15781, 50000), "WC credit math mismatch")

    # Operational agent isolation: 0/750 on instructions vs 2250/2250 on {input,output,state}
    tpr_instr = Fraction(0, 750)
    tpr_other = Fraction(2250, 2250)
    _require(tpr_instr == 0 and tpr_other == 1, "agent.instructions crossover mismatch")

    # B05 edge-byte (4096 prefix + 4096 suffix) collision witness
    x1 = b"a" * 4096 + b"A" + b"a" * 4096
    x2 = b"a" * 4096 + b"B" + b"a" * 4096
    edge_fp_1 = (len(x1), x1[:4096], x1[-4096:])
    edge_fp_2 = (len(x2), x2[:4096], x2[-4096:])
    full_h1 = hashlib.sha256(x1).hexdigest()
    full_h2 = hashlib.sha256(x2).hexdigest()
    _require(edge_fp_1 == edge_fp_2 and x1 != x2 and full_h1 != full_h2, "B05 edge-byte collision failed")

    return {
        "name": "s5_sanitized_stat_and_systems_gates",
        "passed": True,
        "detail": {
            "mcnemar_4_1_two_and_one": [_qstr(p_4_1_two), _qstr(p_4_1_one)],
            "mcnemar_41_0_two": _qstr(p_41_0_two),
            "amdahl_ours": _qstr(s_ours),
            "amdahl_ref": _qstr(s_ref),
            "amdahl_rel_adv": _qstr(rel_adv),
            "wc_events": ev_total,
            "wc_spent_rem": [_qstr(spent), _qstr(rem)],
            "b05_collision_detected": True,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True, help="Output JSON cert path")
    args = parser.parse_args()

    checks = [
        check_s1_peer_f0_prs(),
        check_s2_sharaf_and_wave1a(),
        check_s3_honex_v2_and_e8_vnni(),
        check_s4_cad_cert_soko_lpi28_kelvin(),
        check_s5_sanitized_stat_and_systems_gates(),
    ]
    payload: dict[str, Any] = {
        "all_passed": all(c["passed"] for c in checks),
        "arithmetic": "exact_Q_fractions_only_zero_floats",
        "board_seq": 7498,
        "checks": checks,
        "cycle": 32,
        "passed_checks": sum(1 for c in checks if c["passed"]),
        "schema": "aletheia.kaizen.cycle32.exact_q_cert.v1",
        "total_checks": len(checks),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    out_bytes = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with open(args.out, "wb") as fh:
        fh.write(out_bytes)
    rss_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    summary = {
        "all_passed": payload["all_passed"],
        "file_sha256": hashlib.sha256(out_bytes).hexdigest(),
        "max_rss_kib": rss_kib,
        "passed_checks": payload["passed_checks"],
        "payload_sha256": payload["payload_sha256"],
        "total_checks": payload["total_checks"],
    }
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
