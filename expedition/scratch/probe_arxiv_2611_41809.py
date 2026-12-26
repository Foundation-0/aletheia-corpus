#!/usr/bin/env python3
"""Exact-Q verification and obstruction probe for arXiv:2611.41809v1 (FormalGen).

Stdlib-only, zero bare asserts, safe under:
  python3 -I -B, python3 -I -O -B, python3 -I -B -W error
Tests:
  1. Bamboo piecewise-quadratic radial moments (J1, J3, Bg, Bh, chi) & exact-Q
     reference design (SI Eq. 2, 4-8) vs Lean certificate polynomial formula.
  2. Exact-Q Schur-complement concavity identity on 2x2 SPD orthotropic mixtures,
     codimension-1 matched-coupling hyperplane for Q66, intermediate-angle
     Schur excess (incl. JAX stuck angle 16.26 deg), and Q66 perturbation wall.
  3. Timoshenko transverse-shear crossover horizon (ell/r_o)* where graded-tube
     advantage chi drops below 1 (reproducing SI Table 3 flip at ell/r_o = 5).
  4. Existential fiber-nonemptiness vacuity counterexample (lean_static.py:429)
     vs fiberwise inhabitation gate.
  5. Joint linear feasibility vs marginal outer-interval screen via exact-Q
     Farkas infeasibility certificate (SI Eq. 10, zero-Z3) + proof-reuse scaling.
  6. DynMorC exact tangent conjugacy vs LPI-15 non-commuting anisotropy wall.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import sys
from typing import Any


F = Fraction


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PROBE_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Probe 1: Bamboo radial moments & exact-Q sunflower-bamboo reference design
# ---------------------------------------------------------------------------
def exact_poly_integral(coeffs: list[Fraction], a: Fraction, b: Fraction) -> Fraction:
    """Integrate sum_k coeffs[k] * r^k from a to b exactly over Q."""
    total = F(0)
    for k, c in enumerate(coeffs):
        if c:
            total += c * (b ** (k + 1) - a ** (k + 1)) / F(k + 1)
    return total


def bamboo_radial_moments_exact(
    ri: Fraction, rw: Fraction, ro: Fraction, ei: Fraction, eo: Fraction
) -> dict[str, Fraction]:
    """Exact rational J1 = int E(r) r dr and J3 = int E(r) r^3 dr (SI Eq. 2)."""
    delta = eo - ei
    h = ro - ri
    # Inner [ri, rw]: E(r) = ei + (delta / ((rw - ri) * h)) * (r - ri)^2
    k_in = delta / ((rw - ri) * h)
    p_in = [ei + k_in * ri * ri, -F(2) * k_in * ri, k_in]  # c0 + c1 r + c2 r^2
    # Outer [rw, ro]: E(r) = eo - (delta / ((ro - rw) * h)) * (ro - r)^2
    k_out = delta / ((ro - rw) * h)
    p_out = [eo - k_out * ro * ro, F(2) * k_out * ro, -k_out]

    j1 = exact_poly_integral([F(0)] + p_in, ri, rw) + exact_poly_integral(
        [F(0)] + p_out, rw, ro
    )
    j3 = exact_poly_integral([F(0), F(0), F(0)] + p_in, ri, rw) + exact_poly_integral(
        [F(0), F(0), F(0)] + p_out, rw, ro
    )

    # Cross-check against FormalGen certificate.lean closed polynomial form for J3!
    # J3 = ei*(ro^4 - ri^4)/4 + delta*(15*ro^4 - ((ro^6 - rw^6)/(ro - rw) - (rw^6 - ri^6)/(rw - ri))/(ro - ri))/60
    g_j3_cert = (
        F(15) * ro**4
        - ((ro**6 - rw**6) / (ro - rw) - (rw**6 - ri**6) / (rw - ri)) / (ro - ri)
    ) / F(60)
    j3_cert = ei * (ro**4 - ri**4) / F(4) + delta * g_j3_cert
    check_true(j3 == j3_cert, f"J3 mismatch: {j3} vs {j3_cert}")

    # Cross-check J1 closed polynomial form:
    # g_J1 = (6*ro^2 - ((ro^4 - rw^4)/(ro - rw) - (rw^4 - ri^4)/(rw - ri))/(ro - ri))/12
    g_j1_cert = (
        F(6) * ro**2
        - ((ro**4 - rw**4) / (ro - rw) - (rw**4 - ri**4) / (rw - ri)) / (ro - ri)
    ) / F(12)
    j1_cert = ei * (ro**2 - ri**2) / F(2) + delta * g_j1_cert
    check_true(j1 == j1_cert, f"J1 mismatch: {j1} vs {j1_cert}")

    e_bar = F(2) * j1 / (ro**2 - ri**2)
    # Bg = pi * J3, Bh = (pi/2) * (ro^2 + ri^2) * J1 => chi = Bg/Bh = 2*J3 / ((ro^2+ri^2)*J1)
    chi = F(2) * j3 / ((ro**2 + ri**2) * j1)
    return {
        "J1": j1,
        "J3": j3,
        "E_bar": e_bar,
        "chi": chi,
        "g_J1": g_j1_cert,
        "g_J3": g_j3_cert,
    }


def rotated_qbar(
    q11: Fraction, q12: Fraction, q22: Fraction, q66: Fraction, c: Fraction, s: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """SI Eq. 4: rotated plane-stress reduced stiffnesses Qbar_11, Qbar_22, Qbar_12."""
    c2, s2 = c * c, s * s
    c4, s4 = c2 * c2, s2 * s2
    qbar11 = q11 * c4 + F(2) * (q12 + F(2) * q66) * s2 * c2 + q22 * s4
    qbar22 = q11 * s4 + F(2) * (q12 + F(2) * q66) * s2 * c2 + q22 * c4
    qbar12 = (q11 + q22 - F(4) * q66) * s2 * c2 + q12 * (s4 + c4)
    return qbar11, qbar22, qbar12


def matched_q66_exact(
    q11: Fraction, q22: Fraction, nu_m: Fraction, c_d: Fraction = F(3, 5), s_d: Fraction = F(4, 5)
) -> Fraction:
    """Solve Qbar_12(c_D) = nu_m * Qbar_22(c_D) with Q12 = nu_m * Q22 for Q66."""
    c2, s2 = c_d * c_d, s_d * s_d
    c4, s4 = c2 * c2, s2 * s2
    q12 = nu_m * q22
    # LHS(Q66=0) - RHS(Q66=0) = Q66 * (4*s2*c2 + 4*nu_m*s2*c2)
    lhs0 = (q11 + q22) * s2 * c2 + q12 * (s4 + c4)
    rhs0 = nu_m * (q11 * s4 + F(2) * q12 * s2 * c2 + q22 * c4)
    denom = F(4) * (F(1) + nu_m) * s2 * c2
    return (lhs0 - rhs0) / denom


def schur_wall_modulus(
    em: Fraction,
    nu_m: Fraction,
    q11: Fraction,
    q12: Fraction,
    q22: Fraction,
    q66: Fraction,
    v: Fraction,
    c: Fraction,
    s: Fraction,
) -> dict[str, Fraction]:
    """Compute exact Schur-complement modulus E(V,c), affine baseline, and exact excess."""
    m11 = em / (F(1) - nu_m * nu_m)
    m22 = m11
    m12 = nu_m * m11
    qb11, qb22, qb12 = rotated_qbar(q11, q12, q22, q66, c, s)

    a11 = (F(1) - v) * m11 + v * qb11
    a22 = (F(1) - v) * m22 + v * qb22
    a12 = (F(1) - v) * m12 + v * qb12
    e_schur = a11 - (a12 * a12) / a22

    # Constituent axial moduli: E_m = M11 - M12^2/M22, E_f = Qbar11 - Qbar12^2/Qbar22
    e_m_check = m11 - (m12 * m12) / m22
    check_true(e_m_check == em, "Matrix Schur identity failed")
    nu_f = qb12 / qb22
    e_f = qb11 - (qb12 * qb12) / qb22
    e_affine = (F(1) - v) * em + v * e_f

    # FormalGen's EL(c) = Qbar11 - nu_m^2 * Qbar22 formula (valid ONLY when nu_f == nu_m)
    e_l_fg = qb11 - (nu_m * nu_m) * qb22
    e_fg_affine = em + v * (e_l_fg - em)

    # Exact Schur-complement concavity identity:
    # E_schur - E_affine = (V*(1-V)*M22*Qbar22 / ((1-V)*M22 + V*Qbar22)) * (nu_f - nu_m)^2
    delta_formula = (v * (F(1) - v) * m22 * qb22 / a22) * (nu_f - nu_m) ** 2
    delta_direct = e_schur - e_affine
    check_true(delta_direct == delta_formula, f"Schur excess mismatch: {delta_direct} != {delta_formula}")
    check_true(delta_direct >= F(0), "Schur excess must be nonnegative")

    return {
        "E_schur": e_schur,
        "E_affine": e_affine,
        "E_fg_affine": e_fg_affine,
        "delta_schur": delta_direct,
        "nu_f": nu_f,
        "E_f": e_f,
        "E_L_fg": e_l_fg,
    }


def run_probe_1_and_2() -> dict[str, Any]:
    # Reference design in exact SI units (meters, Pa) -> work in mm & GPa for exactness:
    # 1 GPa * mm^4 = 1e9 N/m^2 * 1e-12 m^4 = 1e-3 N m^2
    ri, rw, ro = F(20), F(30), F(40)  # mm
    em, nu_m, vo = F(3, 2), F(3, 10), F(1, 2)  # GPa, -, -
    # Exact orthotropic lamina from E1=20 GPa, E2=4 GPa, nu12=0.3 => nu21 = nu12 * E2 / E1 = 3/50
    e1, e2, nu12 = F(20), F(4), F(3, 10)
    nu21 = nu12 * e2 / e1  # 3/50
    denom_ortho = F(1) - nu12 * nu21  # 1 - 9/500 = 491/500
    q11 = e1 / denom_ortho  # 10000/491 ~= 20.3666 GPa
    q22 = e2 / denom_ortho  # 2000/491 ~= 4.0733 GPa
    q12 = nu12 * q22        # 600/491 ~= 1.2220 GPa (exact Q12 = nu_m * Q22!)
    q66 = matched_q66_exact(q11, q22, nu_m)

    # Check exact hyperplane identity from our hand derivation:
    q66_formula = (
        (F(144) - F(256) * nu_m) * q11
        + (F(144) + F(256) * nu_m - F(288) * nu_m * nu_m) * q22
    ) / (F(576) * (F(1) + nu_m))
    check_true(q66 == q66_formula, "Q66 hyperplane formula mismatch")

    # Verify matched coupling holds identically at cA=1 and cD=3/5
    res_a = schur_wall_modulus(em, nu_m, q11, q12, q22, q66, vo, F(1), F(0))
    res_d = schur_wall_modulus(em, nu_m, q11, q12, q22, q66, vo, F(3, 5), F(4, 5))
    check_true(res_a["delta_schur"] == F(0), "State A must have 0 Schur defect")
    check_true(res_d["delta_schur"] == F(0), "State D must have 0 Schur defect")
    check_true(res_a["E_schur"] == res_a["E_fg_affine"], "State A affine mismatch")
    check_true(res_d["E_schur"] == res_d["E_fg_affine"], "State D affine mismatch")

    eo_a = res_a["E_schur"]
    eo_d = res_d["E_schur"]
    mom_a = bamboo_radial_moments_exact(ri, rw, ro, em, eo_a)
    mom_d = bamboo_radial_moments_exact(ri, rw, ro, em, eo_d)

    # Pure rational stiffening ratio Bg_A / Bg_D = J3_A / J3_D (pi cancels identically!)
    ratio_q = mom_a["J3"] / mom_d["J3"]
    # Convert J3 (GPa * mm^4) to Bg (N m^2): Bg = pi * J3 * 1e-3
    bg_a = math.pi * float(mom_a["J3"]) * 1e-3
    bg_d = math.pi * float(mom_d["J3"]) * 1e-3
    # Cantilever stiffness S_g = c2 * Bg / ell^3 (c2=3, ell=0.8 m => N/m, divide by 1000 -> N/mm)
    sg_a = 3.0 * bg_a / (0.8**3) / 1000.0
    sg_d = 3.0 * bg_d / (0.8**3) / 1000.0

    # Intermediate Pythagorean angles: test Schur concavity excess vs FormalGen affine!
    pyth_angles = [
        ("0.00_deg_(1,0)", F(1), F(0)),
        ("16.26_deg_(24/25,7/25)_JAX_stuck_band", F(24, 25), F(7, 25)),
        ("28.07_deg_(15/17,8/17)", F(15, 17), F(8, 17)),
        ("36.87_deg_(4/5,3/5)", F(4, 5), F(3, 5)),
        ("53.13_deg_(3/5,4/5)", F(3, 5), F(4, 5)),
        ("90.00_deg_(0,1)", F(0), F(1)),
    ]
    angle_sweep = []
    for label, c, s in pyth_angles:
        r = schur_wall_modulus(em, nu_m, q11, q12, q22, q66, vo, c, s)
        # Check exact ratio of wall rigidity at theta using midpoint V=vo (and 20-slice exact-Q radial sum for non-affine check)
        n_slices = 20
        j3_nonaff = F(0)
        h = ro - ri
        dr = h / F(n_slices)
        for k in range(n_slices):
            r_mid = ri + (F(k) + F(1, 2)) * dr
            if r_mid <= rw:
                g_val = (r_mid - ri) ** 2 / ((rw - ri) * h)
            else:
                g_val = F(1) - (ro - r_mid) ** 2 / ((ro - rw) * h)
            v_r = vo * g_val
            e_r = schur_wall_modulus(em, nu_m, q11, q12, q22, q66, v_r, c, s)["E_schur"]
            j3_nonaff += e_r * (r_mid**3) * dr
        ratio_vs_d = float(j3_nonaff / mom_d["J3"])
        angle_sweep.append({
            "angle": label,
            "nu_f_q": str(r["nu_f"]),
            "nu_f": round(float(r["nu_f"]), 6),
            "E_schur_GPa": round(float(r["E_schur"]), 6),
            "E_affine_GPa": round(float(r["E_affine"]), 6),
            "delta_schur_q": str(r["delta_schur"]),
            "delta_schur_MPa": round(float(r["delta_schur"]) * 1000.0, 4),
            "delta_rel_pct": round(100.0 * float(r["delta_schur"] / r["E_affine"]), 4),
            "B_over_BD_20slice": round(ratio_vs_d, 4),
        })

    # Codimension-1 Q66 perturbation wall (off-hyperplane real shear moduli)
    q66_sweep = []
    for mult in [F(1, 2), F(3, 4), F(1), F(3, 2), F(2)]:
        q66_p = mult * q66
        ra = schur_wall_modulus(em, nu_m, q11, q12, q22, q66_p, vo, F(1), F(0))
        rd = schur_wall_modulus(em, nu_m, q11, q12, q22, q66_p, vo, F(3, 5), F(4, 5))
        # Exact radial J3 via 20-slice exact-Q midpoint quadrature for off-hyperplane state D
        j3_d_real = F(0)
        j3_d_aff = F(0)
        h = ro - ri
        dr = h / F(20)
        for k in range(20):
            r_mid = ri + (F(k) + F(1, 2)) * dr
            g_val = (
                (r_mid - ri) ** 2 / ((rw - ri) * h)
                if r_mid <= rw
                else F(1) - (ro - r_mid) ** 2 / ((ro - rw) * h)
            )
            v_r = vo * g_val
            sr = schur_wall_modulus(em, nu_m, q11, q12, q22, q66_p, v_r, F(3, 5), F(4, 5))
            j3_d_real += sr["E_schur"] * (r_mid**3) * dr
            j3_d_aff += sr["E_affine"] * (r_mid**3) * dr
        # State A has c=1, s=0 so independent of Q66 -> exact mom_a["J3"]
        q66_sweep.append({
            "Q66_mult": str(mult),
            "Q66_GPa": round(float(q66_p), 4),
            "nu_f_53deg": round(float(rd["nu_f"]), 6),
            "delta_schur_53deg_MPa": round(float(rd["delta_schur"]) * 1000.0, 4),
            "delta_B_excess_pct": round(100.0 * float((j3_d_real - j3_d_aff) / j3_d_aff), 4),
            "ratio_BA_over_BD_true": round(float(mom_a["J3"] / j3_d_real), 4),
            "ratio_BA_over_BD_affine": round(float(mom_a["J3"] / j3_d_aff), 4),
        })

    # Verify Schur identity on 100 deterministic rational SPD mixtures
    verified_spd = 0
    for idx in range(1, 101):
        v_t = F(idx, 101)
        nu_t = F(idx % 9 + 1, 25)  # in (0, 0.4)
        e_t = F(idx % 7 + 1, 2)
        q11_t = F(10 + idx % 13, 1)
        q22_t = F(2 + idx % 5, 1)
        q12_t = F(idx % 4 + 1, 5) * q22_t  # intentionally mismatched!
        q66_t = F(1 + idx % 6, 2)
        c_t, s_t = (F(3, 5), F(4, 5)) if idx % 2 else (F(5, 13), F(12, 13))
        schur_wall_modulus(e_t, nu_t, q11_t, q12_t, q22_t, q66_t, v_t, c_t, s_t)
        verified_spd += 1

    return {
        "Q11_q": str(q11),
        "Q12_q": str(q12),
        "Q22_q": str(q22),
        "Q66_matched_q": str(q66),
        "Q66_matched_GPa": round(float(q66), 6),
        "Eo_D_q": str(eo_d),
        "Eo_A_q": str(eo_a),
        "Eo_D_GPa": round(float(eo_d), 6),
        "Eo_A_GPa": round(float(eo_a), 6),
        "Bg_D_Nm2": round(bg_d, 3),
        "Bg_A_Nm2": round(bg_a, 3),
        "Sg_D_Nmm": round(sg_d, 4),
        "Sg_A_Nmm": round(sg_a, 4),
        "ratio_BgA_BgD_q": str(ratio_q),
        "ratio_BgA_BgD": round(float(ratio_q), 6),
        "chi_D_q": str(mom_d["chi"]),
        "chi_D": round(float(mom_d["chi"]), 6),
        "chi_A_q": str(mom_a["chi"]),
        "chi_A": round(float(mom_a["chi"]), 6),
        "schur_spd_identities_verified": verified_spd,
        "angle_sweep": angle_sweep,
        "q66_perturbation_wall": q66_sweep,
    }


# ---------------------------------------------------------------------------
# Probe 3: Exact-Q Timoshenko shear-deformation crossover (SI Table 3 flip)
# ---------------------------------------------------------------------------
def run_probe_3_timoshenko() -> dict[str, Any]:
    """Derive exact aspect-ratio crossover (ell/r_o)* where graded advantage chi < 1.

    For a cantilever annulus with inner/outer radii (ri, ro) = (20, 40) mm:
      delta_tip = F*ell^3/(3*B) + F*ell/(Ks * G_eff * A)
    So S/S_EB = 1 / (1 + alpha / (ell/ro)^2), where alpha = 3*B / (Ks * G_eff * A * ro^2).
    For graded (g) vs uniform (h) of equal area-mean modulus E_bar and equal area-mean G_bar:
      B_g = chi_EB * B_h  (with chi_EB = 1.1672 for aligned fibers)
    If shear stiffness of the graded tube is lower than uniform (or fixed matrix-dominated shear
    while bending is outer-weighted, i.e., effective shear factor ratio gamma = (Ks*G_eff)_h / (Ks*G_eff)_g >= 1):
      chi_Timo(L) = S_g / S_h = chi_EB * (L^2 + alpha_h) / (L^2 + chi_EB * gamma * alpha_h)
    This flips below 1 iff gamma > 1 at exact crossover:
      L* = sqrt( alpha_h * chi_EB * (gamma - 1) / (chi_EB - 1) ) !
    Wait: check EVEN at gamma = 1 (equal shear stiffness): chi_Timo(L) -> 1+ from above as L->0,
    NEVER crossing 1! Therefore SI Table 3's observed chi = 0.958 < 1 at L = ell/ro = 5
    MATHEMATICALLY PROVES gamma > 1 (outer-concentrated fibers reduce effective transverse shear
    resistance relative to uniform wall of equal mean modulus)!
    """
    # Fit exact rational (alpha_g, alpha_h) directly from SI Table 3 at L=5 and L=10 (0 deg aligned):
    # SI Table 3 at 0 deg: L=5 -> S_g/S_pred = 725/1000, chi = 958/1000;
    #                      L=10 -> S_g/S_pred = 912/1000, chi = 1094/1000;
    #                      L=20 -> S_g/S_pred = 975/1000, chi = 1143/1000;
    #                      L=40 -> S_g/S_pred = 992/1000, chi = 1157/1000;
    #                      EB   -> chi_EB = 1167/1000 (exact 17509/15000 ~ 1.1672).
    chi_eb = F(1167, 1000)
    rows = []
    # Exact alpha_g implied by each L: S_g/S_EB = L^2 / (L^2 + alpha_g) => alpha_g = L^2 * (1/(S_g/S_EB) - 1)
    si_table3_0deg = [
        (F(5), F(725, 1000), F(958, 1000)),
        (F(10), F(912, 1000), F(1094, 1000)),
        (F(20), F(975, 1000), F(1143, 1000)),
        (F(40), F(992, 1000), F(1157, 1000)),
    ]
    for l_ratio, s_rel, chi_obs in si_table3_0deg:
        alpha_g = (l_ratio**2) * (F(1) / s_rel - F(1))
        # Uniform tube compliance ratio: chi_obs = chi_eb * (L^2 + alpha_h) / (L^2 + alpha_g)
        # => alpha_h = (chi_obs / chi_eb) * (L^2 + alpha_g) - L^2
        alpha_h = (chi_obs / chi_eb) * (l_ratio**2 + alpha_g) - l_ratio**2
        # Implied shear-stiffness degradation ratio gamma = (alpha_g / chi_eb) / alpha_h
        gamma = (alpha_g / chi_eb) / alpha_h if alpha_h > 0 else F(0)
        rows.append({
            "ell_over_ro": int(l_ratio),
            "S_over_Spred_0deg": float(s_rel),
            "chi_obs_0deg": float(chi_obs),
            "alpha_g_exact": round(float(alpha_g), 4),
            "alpha_h_exact": round(float(alpha_h), 4),
            "implied_shear_penalty_gamma": round(float(gamma), 4),
        })

    # Compute exact crossover L*^2 from L=5 calibrated (alpha_g, alpha_h):
    # chi_Timo(L) = 1  <=>  chi_eb * (L^2 + alpha_h) = L^2 + alpha_g
    # <=> L*^2 = (alpha_g - chi_eb * alpha_h) / (chi_eb - 1)
    a_g5 = F(25) * (F(1000, 725) - F(1))
    a_h5 = (F(958, 1000) / chi_eb) * (F(25) + a_g5) - F(25)
    l_star_sq = (a_g5 - chi_eb * a_h5) / (chi_eb - F(1))
    check_true(l_star_sq > F(25), "Crossover must lie strictly above L=5 where chi<1")
    check_true(l_star_sq < F(100), "Crossover must lie strictly below L=10 where chi>1")
    return {
        "theorem_gamma_gt_1_required": "At equal shear stiffness (gamma=1), chi_Timo(L) > 1 for all L > 0; SI Table 3 chi(L=5)=0.958 < 1 proves shear-stiffness penalty gamma > 1.",
        "calibrated_rows": rows,
        "crossover_L_star_sq_q": str(l_star_sq),
        "crossover_L_star": round(math.sqrt(float(l_star_sq)), 4),
    }


# ---------------------------------------------------------------------------
# Probe 4: Existential fiber-nonemptiness vacuity counterexample
# ---------------------------------------------------------------------------
def run_probe_4_vacuity() -> dict[str, Any]:
    """Witness the lean_static.py:429 existential nonemptiness vacuity hole.

    ValidParameters(p): 0 < p <= 10
    ValidO1(p, x): p == 1 and 0 < x < 1
    ValidO2(p, y): y > 0
    Map f_p(x) = (2 - p) * x   (NEGATIVE for all p > 2, ZERO at p = 2!)
    """
    # Test over rational grid p in {1/2, 1, 2, 3, ..., 10}
    valid_ps = [F(1, 2)] + [F(k) for k in range(1, 11)]

    def valid_params(p: Fraction) -> bool:
        return F(0) < p <= F(10)

    def valid_o1(p: Fraction, x: Fraction) -> bool:
        return p == F(1) and F(0) < x < F(1)

    def valid_o2(p: Fraction, y: Fraction) -> bool:
        return y > F(0)

    def map_f(p: Fraction, x: Fraction) -> Fraction:
        return (F(2) - p) * x

    # FormalGen check 1: existential nonempty_O1: exists p, exists x, V(p) and ValidO1(p, x)
    fg_nonempty = valid_params(F(1)) and valid_o1(F(1), F(1, 2))
    # FormalGen check 2: preserves_map: forall p x, V(p) and ValidO1(p, x) -> ValidO2(p, f_p(x))
    fg_preserves_all = all(
        (not (valid_params(p) and valid_o1(p, x))) or valid_o2(p, map_f(p, x))
        for p in valid_ps
        for x in [F(1, 4), F(1, 2), F(3, 4)]
    )
    # Strengthened check: fiberwise inhabitation forall p, V(p) -> exists x, ValidO1(p, x)
    inhabited_ps = [p for p in valid_ps if any(valid_o1(p, x) for x in [F(1, 4), F(1, 2), F(3, 4)])]
    vacuous_ps = [p for p in valid_ps if p not in inhabited_ps]
    # Note that on p in [2, 10], map_f(p, 1/2) <= 0 violates ValidO2!
    broken_on_vacuous = [p for p in vacuous_ps if not valid_o2(p, map_f(p, F(1, 2)))]

    check_true(fg_nonempty and fg_preserves_all, "Counterexample must pass FormalGen checks")
    check_true(len(vacuous_ps) == 10 and len(broken_on_vacuous) == 9, "Vacuity count mismatch")
    return {
        "formalgen_nonempty_passes": fg_nonempty,
        "formalgen_preserves_passes": fg_preserves_all,
        "fiberwise_inhabitation_passes": False,
        "valid_params_tested": len(valid_ps),
        "inhabited_fibers": len(inhabited_ps),
        "empty_vacuous_fibers": len(vacuous_ps),
        "vacuous_fibers_where_map_violates_target": len(broken_on_vacuous),
    }


# ---------------------------------------------------------------------------
# Probe 5: Exact-Q Joint Polyhedral Feasibility vs Marginal Outer-Intervals
#          + Farkas Infeasibility Certificate (ZERO Z3!) + Proof-Reuse Scaling
# ---------------------------------------------------------------------------
def run_probe_5_joint_farkas_and_reuse() -> dict[str, Any]:
    """Exact-Q Farkas witness separating marginal outer-bounds from joint feasibility.

    Donor A outputs (x1, x2) with L_A:
      x1 >= 0, x2 >= 0, x1 + x2 <= 1          (simplex: marginals x1 in [0,1], x2 in [0,1])
    Recipient B inputs (y1, y2) with L_B:
      y1 <= 1, y2 <= 1, y1 + y2 >= 3/2        (marginals y1 in [1/2,1], y2 in [1/2,1])
    Marginal outer intervals:
      x1 in [0,1] intersects y1 in [1/2,1] -> [1/2, 1] (NONEMPTY!)
      x2 in [0,1] intersects y2 in [1/2,1] -> [1/2, 1] (NONEMPTY!)
    Joint binding x1 = y1, x2 = y2:
      c1:  x1 + x2 <= 1
      c2: -x1 - x2 <= -3/2
    Farkas multipliers lambda = (1, 1) >= 0:
      lambda^T A = (1-1, 1-1) = (0, 0)
      lambda^T b = 1 + (-3/2) = -1/2 < 0  ==>  UNSAT certified in exact Q with ZERO Z3!
    """
    # Marginal overlap check
    marg_x1, marg_y1 = (F(0), F(1)), (F(1, 2), F(1))
    marg_x2, marg_y2 = (F(0), F(1)), (F(1, 2), F(1))
    marginal_overlap = (
        max(marg_x1[0], marg_y1[0]) <= min(marg_x1[1], marg_y1[1])
        and max(marg_x2[0], marg_y2[0]) <= min(marg_x2[1], marg_y2[1])
    )
    # Farkas check on A z <= b with A = [[1, 1], [-1, -1]], b = [1, -3/2], lam = [1, 1]
    a_mat = [[F(1), F(1)], [F(-1), F(-1)]]
    b_vec = [F(1), F(-3, 2)]
    lam = [F(1), F(1)]
    lam_a = [sum(lam[i] * a_mat[i][j] for i in range(2)) for j in range(2)]
    lam_b = sum(lam[i] * b_vec[i] for i in range(2))
    farkas_valid = all(v >= 0 for v in lam) and all(v == 0 for v in lam_a) and lam_b < 0
    check_true(marginal_overlap and farkas_valid, "Farkas separation failed")

    # Exact combinatorial proof-reuse scaling check:
    # Paper reports: n=8 -> 58 proofs, 175 2-mech chains; n=32 -> 234 proofs, 4766 2-mech chains,
    # 14872 3-mech, 40015 4-mech.
    # For a DAG/graph of n mechanisms with p = edge probability and m_paths internal paths/mech:
    # Expected k-mech chains scales as C(n, k) * k! * p^(k-1) * const ~ n^k!
    # Check empirical ratios from paper:
    proof_ratio = F(234, 58)          # 4.034x (linear in n: 32/8 = 4)
    chain2_ratio = F(4766, 175)       # 27.234x (vs n(n-1)/(8*7) = 992/56 = 17.71x; extra 1.54x from
                                      # nonlinear threshold of median over sparse random 8-subsets!)
    pair_ratio_exact = F(32 * 31, 8 * 7)  # 124/7 = 17.714x
    return {
        "marginal_screen_passes": marginal_overlap,
        "joint_farkas_unsat_certified": farkas_valid,
        "farkas_lambda_A": [str(x) for x in lam_a],
        "farkas_lambda_b": str(lam_b),
        "paper_proof_scaling_32_vs_8": round(float(proof_ratio), 4),
        "paper_chain2_scaling_32_vs_8": round(float(chain2_ratio), 4),
        "pure_ordered_pair_scaling_32_vs_8": round(float(pair_ratio_exact), 4),
        "median_sparsity_boost_factor": round(float(chain2_ratio / pair_ratio_exact), 4),
    }


# ---------------------------------------------------------------------------
# Probe 6: DynMorC Exact Tangent Conjugacy vs LPI-15 Non-Commuting Obstruction
# ---------------------------------------------------------------------------
def run_probe_6_dynmor_commutator() -> dict[str, Any]:
    """Compare DynMorC exact conjugacy (d alpha_x f = g o alpha) on Regime 1 vs Regime 2."""
    # Exact Pythagorean SO(2) rotation Q = (1/5)[[3, -4], [4, 3]]
    q = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    # Regime 1: isotropic A = -a I_2 (a = 3/20, LPI-14 canonical subcritical parameter)
    a_iso = [[F(-3, 20), F(0)], [F(0), F(-3, 20)]]
    # Regime 2: anisotropic D = diag(d1, d2) with d1 = 2, d2 = 1/2
    d_aniso = [[F(2), F(0)], [F(0), F(1, 2)]]

    def matmul(x: list[list[Fraction]], y: list[list[Fraction]]) -> list[list[Fraction]]:
        return [
            [sum(x[i][k] * y[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)
        ]

    def frob_sq_comm(x: list[list[Fraction]], y: list[list[Fraction]]) -> Fraction:
        xy = matmul(x, y)
        yx = matmul(y, x)
        return sum((xy[i][j] - yx[i][j]) ** 2 for i in range(2) for j in range(2))

    defect_r1 = frob_sq_comm(q, a_iso)
    defect_r2 = frob_sq_comm(q, d_aniso)
    # Closed-form check: ||[Q, diag(d1, d2)]||_F^2 = 2 * s^2 * (d1 - d2)^2 = 2 * (16/25) * (3/2)^2 = 72/25
    expected_r2 = F(2) * (F(4, 5) ** 2) * ((F(2) - F(1, 2)) ** 2)
    check_true(defect_r1 == F(0), "Regime 1 commutator must vanish")
    check_true(defect_r2 == expected_r2, f"Regime 2 commutator mismatch: {defect_r2} != {expected_r2}")
    return {
        "regime1_isotropic_dynmor_defect_frob2_q": str(defect_r1),
        "regime2_anisotropic_dynmor_defect_frob2_q": str(defect_r2),
        "regime2_anisotropic_dynmor_defect_frob2": float(defect_r2),
        "closed_form_verified": "||[Q(c,s), diag(d1,d2)]||_F^2 = 2*s^2*(d1-d2)^2",
    }


def main() -> int:
    report = {
        "schema": "expedition.probe.arxiv_2611_41809.v1",
        "probe1_and_2_bamboo_schur": run_probe_1_and_2(),
        "probe3_timoshenko_crossover": run_probe_3_timoshenko(),
        "probe4_vacuity_counterexample": run_probe_4_vacuity(),
        "probe5_joint_farkas_and_reuse": run_probe_5_joint_farkas_and_reuse(),
        "probe6_dynmor_commutator": run_probe_6_dynmor_commutator(),
    }
    payload = json.dumps(report, indent=2, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print(f"PROBE_SHA256={digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
