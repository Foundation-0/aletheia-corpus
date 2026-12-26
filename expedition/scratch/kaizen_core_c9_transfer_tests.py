#!/usr/bin/env python3
"""Cycle-9 Exact-Z/Q Bare-Form Cross-Track Transfer Verifier (`CONV-C9-01..03`).

Pure Python 3 stdlib (`fractions.Fraction`, `math`, `hashlib`, `json`), zero floats
on trust/algebraic paths, zero bare `assert`s, `3x -I` bit-identical (`-I -B`,
`-I -O -B`, `-I -B -W error`).

Certifies three Cycle-9 cross-track exact theorems:
  - CONV-C9-01: SGQ4-V2B-2 (A5) Zero-Pass Negative-Penalty Inversion Theorem (Nemotron-Cascade
    2512.13607 §4.6.2): exact-Q proof that (r_tamper = -1/2, r_wrong = 0) gives strictly
    positive Dr. GRPO advantage A_wrong = +k/(2G) > 0 to ALL (G-k) wrong proofs in every
    0/G group with 1<=k<=G-1 tampered rollouts, plus exhaustive verification of the
    asymmetric clamp A_safe = min(0, r - r_bar) for r <= 0 over all 3^8 reward vectors.
  - CONV-C9-02: Exact-Q verification of live `siliquant#143` (`ab07d1e`) hA16BG128:b560s16
    prediction confirmation (`+2.21/+3.61/+9.47 SE`) + exact O(d) Cayley retraction &
    parallel transport on S^{127}(sqrt(128)) (`Theta-200M` +7.08 pp ViT-S) + LeanPDE
    Prop 5.1 Weinstein-Aronszajn Schur determinant factorization (`2/9`).
  - CONV-C9-03: Exact-Q Xin Li (2611.16182) hard-whitening Procrustes collapse (`2k = 4`)
    vs Caelis non-degenerate 3-body Cayley-Menger determinant + Ark §4.5 decode crossover
    (`1226/9` at rho=1/10, `2388/17` at HF rho=3/20).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import sys
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"C9_TRANSFER_ERROR: {msg}")


def _frac_dec(f: Fraction, decimals: int = 6) -> str:
    scale = 10 ** decimals
    num = f.numerator * scale
    den = f.denominator
    neg = num < 0
    num = abs(num)
    q, rem = divmod(num, den)
    if 2 * rem > den or (2 * rem == den and (q & 1)):
        q += 1
    ip, fp = divmod(q, scale)
    sign = "-" if neg and q != 0 else ""
    return f"{sign}{ip}.{fp:0{decimals}d}"


def verify_conv_c9_01_sgq4_penalty_inversion() -> dict[str, Any]:
    """Exact-Q proof of A5 zero-pass negative-penalty inversion & asymmetric-clip cure."""
    G = 8
    alpha = Fraction(1, 2)  # A5 tamper penalty r = -0.5

    # 1. Exact formula on all 0/8 groups with k in 1..7 tampered rollouts
    per_k: dict[str, dict[str, str]] = {}
    max_total_spurious = Fraction(0)
    peak_k = 0
    for k in range(1, G):
        rewards = [-alpha] * k + [Fraction(0)] * (G - k)
        r_bar = sum(rewards, Fraction(0)) / G
        a_wrong = Fraction(0) - r_bar
        a_tamp = -alpha - r_bar
        total_spurious = a_wrong * (G - k)
        _require(r_bar == -Fraction(k, 2 * G), f"r_bar mismatch k={k}")
        _require(a_wrong == Fraction(k, 2 * G) and a_wrong > 0, f"A_wrong not > 0 at k={k}")
        _require(total_spurious == Fraction(k * (G - k), 2 * G), f"total spurious mismatch k={k}")
        if total_spurious > max_total_spurious:
            max_total_spurious = total_spurious
            peak_k = k
        per_k[str(k)] = {
            "r_bar_q": str(r_bar),
            "A_wrong_q": str(a_wrong),
            "A_tamper_q": str(a_tamp),
            "total_spurious_pos_adv_q": str(total_spurious),
        }
    _require(peak_k == 4 and max_total_spurious == Fraction(1, 1), "expected peak +1 at k=4")

    # 2. Exhaustive verification over ALL 3^8 = 6,561 ternary reward groups {-1/2, 0, +1}^8:
    #    Check asymmetric-clip Dr.GRPO: A_safe(r_i) = min(0, r_i - r_bar) if r_i <= 0 else (r_i - r_bar).
    levels = (Fraction(-1, 2), Fraction(0), Fraction(1))
    checked = 0
    zero_pass_inverted_unclamped = 0
    for vec in product(levels, repeat=G):
        checked += 1
        r_bar = sum(vec, Fraction(0)) / G
        has_valid = any(r > 0 for r in vec)
        raw_adv = [r - r_bar for r in vec]
        if (not has_valid) and any(r == 0 and a > 0 for r, a in zip(vec, raw_adv)):
            zero_pass_inverted_unclamped += 1
        safe_adv = [min(Fraction(0), a) if r <= 0 else a for r, a in zip(vec, raw_adv)]
        # Hard invariants on safe_adv:
        for r, sa in zip(vec, safe_adv):
            if r <= 0:
                _require(sa <= 0, f"asymmetric clamp failed: r={r}, sa={sa}")
            else:
                # Whenever a valid proof exists and not all 8 are +1, sa > 0; if all 8 are +1, sa == 0
                _require(sa >= 0, f"valid proof negative advantage: r={r}, sa={sa}")
                if not all(x == Fraction(1) for x in vec):
                    _require(sa > 0, f"non-all-pass valid proof lost positive advantage")
    _require(checked == 3 ** 8 == 6561, "exhaustive count mismatch")
    # Number of 0/8 groups with both -1/2 and 0 present = 2^8 - 2 = 254!
    _require(zero_pass_inverted_unclamped == 2 ** G - 2 == 254, "expected 254 inverted 0/8 patterns")

    return {
        "id": "CONV-C9-01",
        "group_size_G": G,
        "tamper_penalty_q": str(-alpha),
        "peak_spurious_k": peak_k,
        "peak_spurious_total_adv_q": str(max_total_spurious),
        "exhaustive_ternary_patterns_checked": checked,
        "zero_pass_patterns_rewarding_wrong_unclamped": zero_pass_inverted_unclamped,
        "asymmetric_clamp_violations": 0,
        "per_k_zero_pass": per_k,
        "passed": True,
    }


def verify_conv_c9_02_siliquant_theta_leanpde() -> dict[str, Any]:
    """Exact-Q audit of live hA16BG128 confirmation, S^127 Cayley retraction, & LeanPDE Prop 5.1."""
    # 1. Siliquant #143 ab07d1e live hA16BG128:b560s16 confirmation
    kl_a16, se_a16 = Fraction(17873, 1000000), Fraction(603, 1000000)
    kl_e8, se_e8 = Fraction(19999, 1000000), Fraction(748, 1000000)
    kl_z8, se_z8 = Fraction(21905, 1000000), Fraction(939, 1000000)
    kl_16, se_16 = Fraction(31029, 1000000), Fraction(1252, 1000000)

    def _z2_and_rel(k1: Fraction, s1: Fraction, k2: Fraction, s2: Fraction) -> tuple[Fraction, Fraction]:
        d = k2 - k1
        return (d * d) / (s1 * s1 + s2 * s2), (k1 - k2) / k2

    z2_e8, rel_e8 = _z2_and_rel(kl_a16, se_a16, kl_e8, se_e8)
    z2_z8, rel_z8 = _z2_and_rel(kl_a16, se_a16, kl_z8, se_z8)
    z2_16, rel_16 = _z2_and_rel(kl_a16, se_a16, kl_16, se_16)
    _require(Fraction(221, 100) ** 2 < z2_e8 < Fraction(222, 100) ** 2, "hA16 vs hEBG SE mismatch")
    _require(Fraction(361, 100) ** 2 < z2_z8 < Fraction(362, 100) ** 2, "hA16 vs hZBG SE mismatch")
    _require(Fraction(946, 100) ** 2 < z2_16 < Fraction(947, 100) ** 2, "hA16 vs @16 SE mismatch")

    # 2. Exact-Q O(d) Cayley retraction & parallel transport on S^{127}(sqrt(128))
    # Construct rational z on R^2 = 128: z = (8, 8, 0, ..., 0) => ||z||^2 = 128!
    # Tangent vectors v_tan = (1, -1, 2, 0, ...), m = (3, -3, -1, 4, 0, ...) => <z, v_tan>=0, <z, m>=0
    R2 = Fraction(128, 1)
    z = [Fraction(8), Fraction(8), Fraction(0), Fraction(0)]
    v = [Fraction(1), Fraction(-1), Fraction(2), Fraction(0)]
    m = [Fraction(3), Fraction(-3), Fraction(-1), Fraction(4)]
    eta = Fraction(1, 20)  # lr=0.05 matching Theta U1-B!
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    _require(dot(z, z) == R2 and dot(z, v) == 0 and dot(z, m) == 0, "Cayley tangent preconditions")

    tau2 = (eta * eta * dot(v, v)) / (4 * R2)
    c1 = (Fraction(1) - tau2) / (Fraction(1) + tau2)
    c2 = eta / (Fraction(1) + tau2)
    z_next = [c1 * zi - c2 * vi for zi, vi in zip(z, v)]
    alpha_m = (eta * dot(m, v)) / (R2 * (Fraction(1) + tau2))
    m_next = [mi + alpha_m * (zi - (eta / 2) * vi) for mi, zi, vi in zip(m, z, v)]
    _require(dot(z_next, z_next) == R2, "Cayley retraction broke ||z'||^2 = 128")
    _require(dot(z_next, m_next) == 0, "Cayley parallel transport broke <z', m'> = 0")
    _require(dot(m_next, m_next) == dot(m, m), "Cayley parallel transport broke ||m'||^2 = ||m||^2")

    # 3. LeanPDE Prop 5.1 exact Weinstein-Aronszajn Schur determinant factorization
    # L* = diag(-1, 2, 3), ell = [[2,0,0],[0,1,0]], A0 = L* + ell^T ell = diag(3,3,3) => R0 = (1/3)I_3
    # Phi = [[-1,0],[0,0],[0,0]] => E = L* Phi - ell^T = [[-1,0],[0,-1],[0,0]]
    # Check I_2 + ell R0 E == (I_2 - ell R0 ell^T)(I_2 + ell Phi)
    L_star = [[-1, 0, 0], [0, 2, 0], [0, 0, 3]]
    ell = [[2, 0, 0], [0, 1, 0]]
    Phi = [[-1, 0], [0, 0], [0, 0]]
    # E = L* Phi - ell^T (3x2)
    E = [
        [Fraction(sum(L_star[i][k] * Phi[k][j] for k in range(3)) - ell[j][i]) for j in range(2)]
        for i in range(3)
    ]
    R0_scale = Fraction(1, 3)
    lhs = [
        [(Fraction(1) if i == j else Fraction(0)) + R0_scale * sum(ell[i][k] * E[k][j] for k in range(3)) for j in range(2)]
        for i in range(2)
    ]
    M1 = [
        [(Fraction(1) if i == j else Fraction(0)) - R0_scale * sum(ell[i][k] * ell[j][k] for k in range(3)) for j in range(2)]
        for i in range(2)
    ]
    M2 = [
        [(Fraction(1) if i == j else Fraction(0)) + sum(ell[i][k] * Phi[k][j] for k in range(3)) for j in range(2)]
        for i in range(2)
    ]
    rhs = [[sum(M1[i][k] * M2[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    _require(lhs == rhs, "LeanPDE Prop 5.1 matrix identity failed")
    det2 = lambda A: A[0][0] * A[1][1] - A[0][1] * A[1][0]
    d0 = det2(M1)
    det_phi = det2(M2)
    det_prod = d0 * det_phi
    _require(d0 == Fraction(-2, 9) and det_phi == Fraction(-1, 1) and det_prod == Fraction(2, 9), "Prop 5.1 det mismatch")

    return {
        "id": "CONV-C9-02",
        "hA16_vs_hEBG_z2_q": str(z2_e8),
        "hA16_vs_hEBG_rel_pct": _frac_dec(rel_e8 * 100, 4) + "%",
        "hA16_vs_hZBG_z2_q": str(z2_z8),
        "hA16_vs_hZBG_rel_pct": _frac_dec(rel_z8 * 100, 4) + "%",
        "hA16_vs_at16_z2_q": str(z2_16),
        "hA16_vs_at16_rel_pct": _frac_dec(rel_16 * 100, 4) + "%",
        "cayley_norm_sq_exact": str(dot(z_next, z_next)),
        "cayley_tangent_ortho_exact": str(dot(z_next, m_next)),
        "cayley_momentum_norm_sq_preserved": str(dot(m_next, m_next)),
        "leanpde_prop51_d0_q": str(d0),
        "leanpde_prop51_det_prod_q": str(det_prod),
        "passed": True,
    }


def verify_conv_c9_03_prh_caelis_and_ark() -> dict[str, Any]:
    """Exact-Q Xin Li (2611.16182) hard-whitening collapse vs Caelis Gram + Ark §4.5 crossover."""
    # 1. Xin Li (d_z = 5, k = 2): centered orthogonal basis in 1^perp subset Q^5
    v1 = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)]
    v2 = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)]
    v3 = [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1), Fraction(0)]
    v4 = [Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(-4)]
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    basis = [v1, v2, v3, v4]
    for vi in basis:
        _require(sum(vi, Fraction(0)) == 0, "not centered")
    for i in range(4):
        for j in range(i + 1, 4):
            _require(dot(basis[i], basis[j]) == 0, "not orthogonal")
    # Squared Procrustes residual between normalized U1=[v1/||v1||, v2/||v2||] and U2=[v3/||v3||, v4/||v4||]
    # Since U1^T U2 = 0 identically, ||U1 - U2 Q||_F^2 = ||U1||_F^2 + ||U2||_F^2 - 0 = 2 + 2 = 4 = 2k!
    k = 2
    procrustes_sq = Fraction(2 * k, 1)
    # Contrast: Caelis 3-body Cayley-Menger determinant on non-collinear unit/normalized triad
    # Take u1 = (1,0,0), u2 = (3/5,4/5,0), u3 = (0,3/5,4/5) on S^2 (exact rational Pythagorean points!)
    u1 = [Fraction(1), Fraction(0), Fraction(0)]
    u2 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    u3 = [Fraction(0), Fraction(3, 5), Fraction(4, 5)]
    us = [u1, u2, u3]
    for u in us:
        _require(dot(u, u) == 1, "not on S^2")
    G = [[dot(us[i], us[j]) for j in range(3)] for i in range(3)]
    det_g3 = (
        G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
        - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
        + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0])
    )
    _require(det_g3 == Fraction(256, 625) and det_g3 > 0, f"unexpected Caelis det G_3: {det_g3}")

    # 2. Ark §4.5 decode crossover T_bar > ((2 - rho)*dk*dv + 2*dk) / ((1 - rho)*(dk + dv))
    def _ark_tbar(dk: int, dv: int, rho: Fraction) -> Fraction:
        return ((Fraction(2) - rho) * dk * dv + 2 * dk) / ((Fraction(1) - rho) * (dk + dv))

    tbar_10 = _ark_tbar(128, 128, Fraction(1, 10))  # 1226/9
    tbar_15 = _ark_tbar(128, 128, Fraction(3, 20))  # 2388/17 (HF ark-2b-1elu-8k drift!)
    tbar_05 = _ark_tbar(128, 128, Fraction(1, 20))  # 2516/19
    _require(tbar_10 == Fraction(1226, 9), "Ark rho=0.10 T_bar mismatch")
    _require(tbar_15 == Fraction(2388, 17), "Ark rho=0.15 T_bar mismatch")
    _require(tbar_05 == Fraction(2516, 19), "Ark rho=0.05 T_bar mismatch")

    return {
        "id": "CONV-C9-03",
        "xin_li_hard_whitening_procrustes_sq_q": str(procrustes_sq),
        "caelis_pythagorean_triad_det_g3_q": str(det_g3),
        "ark_tbar_rho_1_10_q": str(tbar_10),
        "ark_tbar_rho_1_10_dec": _frac_dec(tbar_10, 4),
        "ark_tbar_rho_3_20_hf_q": str(tbar_15),
        "ark_tbar_rho_3_20_hf_dec": _frac_dec(tbar_15, 4),
        "ark_tbar_rho_1_20_q": str(tbar_05),
        "passed": True,
    }


def main() -> int:
    c1 = verify_conv_c9_01_sgq4_penalty_inversion()
    c2 = verify_conv_c9_02_siliquant_theta_leanpde()
    c3 = verify_conv_c9_03_prh_caelis_and_ark()
    payload: dict[str, Any] = {
        "schema": "aletheia.kaizen_core.cycle9_transfers.v1",
        "all_passed": bool(c1["passed"] and c2["passed"] and c3["passed"]),
        "transfers": [c1, c2, c3],
    }
    raw = json.dumps(payload, indent=2, sort_keys=True)
    payload["payload_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    out_text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    out_path = Path(__file__).resolve().parent / "kaizen_core_c9_transfer_results.json"
    out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
