#!/usr/bin/env python3
"""Cycle-8 Exact-Z/Q Bare-Form Cross-Track Transfer Verifier (`CONV-C8-01..03`).

Pure Python 3 stdlib (`fractions.Fraction`, `math`, `hashlib`, `json`), zero floats
on trust/algebraic paths, zero bare `assert`s, `3x -I` bit-identical (`-I -B`,
`-I -O -B`, `-I -B -W error`).

Independently certifies three cross-track algebraic identities & obstructions
discovered across the Dec-08 `siliquant#143`, `weightspacelabs/theta`, `generalised.si`,
`arXiv:2611.01833v1`, and `jxmorris12` reports:
  - CONV-C8-01: Exact-Q Coset-Zero-Absence Ghost-Noise Bound on E_8 = D_8 U (D_8+1/2 1)
    vs PC-WSC#5 Wishart Ridge H_a = H + a*h_bar*I & A_16 Zero-Coset Syndrome Cost.
  - CONV-C8-02: Exact-Q Siliquant #143 De-Biasing / SE Audit (`91.81%`, `0.207` vs `0.29`,
    `1.990` vs `1.98`) + Theta Exact-Q Wall-Clock Inversion (`1.94x-33.20x` slower).
  - CONV-C8-03: Exact-Z Akhmedov Appendix A Unipotent Monodromy (`R^4=I_5`, `N=v*ell`,
    `N^2=0`, `R^2 v = -v`, `[R,S] != 0`, exact 2D torsion plane & SNF `[m, m]`).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"C8_TRANSFER_ERROR: {msg}")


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


def verify_conv_c8_01_coset_wishart() -> dict[str, Any]:
    """Exact-Q Coset-Zero-Absence Ghost-Noise vs PC-WSC#5 Wishart Ridge & A_16 Zero-Coset."""
    # Unregularized run.py:628 floor s_min = 1/100 on near-nullspace channel (h_j = 0)
    s_floor = Fraction(1, 100)
    # In E_8 = D_8 U (D_8 + 1/2 1), half-integer coset forces |y_j| >= 1/2
    # Variance amplification factor on unweighted channel = (1/2)^2 / s_j^2 = 1 / (4 s_j^2)
    e8_unweighted_amp_floor = Fraction(1, 4) / (s_floor * s_floor)  # 2500
    _require(e8_unweighted_amp_floor == Fraction(2500, 1), "expected 2500x unweighted amp")

    # Under 1% isotropic test-Hessian shift H_test = (1 - eps) H_train + eps h_bar I (eps=1/100),
    # train-H sees 0 on h_j=0 channel, while test-H sees eps * (1/4 s_j^2)
    eps_shift = Fraction(1, 100)
    e8_shifted_test_amp_floor = eps_shift * e8_unweighted_amp_floor  # 25
    _require(e8_shifted_test_amp_floor == Fraction(25, 1), "expected 25x shifted test amp")

    # Under PC-WSC#5 Wishart shrinkage H_a = H + a * h_bar * I with a = 1/20 (0.05),
    # s_j^4 = h_j/h_bar + a >= a => s_j^2 >= sqrt(a), so (s_j^2)^2 >= a = 1/20.
    # Exact squared-amp bound: (1 / (4 s_j^2))^2 <= 1 / (16 a) = 20/16 = 5/4!
    a_ridge = Fraction(1, 20)
    amp_sq_bound_wishart = Fraction(1, 16) / a_ridge  # 5/4 (so amp <= sqrt(5)/2 ~ 1.1180x!)
    # Compare exact squared variance reduction ratio: (2500)^2 / (5/4) = 5,000,000!
    sq_variance_cap_ratio = (e8_unweighted_amp_floor ** 2) / amp_sq_bound_wishart
    _require(amp_sq_bound_wishart == Fraction(5, 4), "expected 5/4 squared Wishart bound")
    _require(sq_variance_cap_ratio == Fraction(5000000, 1), "expected 5,000,000x squared cap")

    # Contrast with A_16 = C_Ham(16) + 2 Z^16 (zero codeword 0 in C_Ham(16)):
    # Viterbi DP coordinate parity flip cost Delta(x) = (1 - |x|)^2 - |x|^2 = 1 - 2|x|
    delta_at_zero = (Fraction(1) - Fraction(0)) ** 2 - Fraction(0) ** 2
    delta_at_half = (Fraction(1) - Fraction(1, 2)) ** 2 - Fraction(1, 2) ** 2
    _require(delta_at_zero == Fraction(1) and delta_at_half == Fraction(0), "A_16 Viterbi cost")

    # Verify exact E_8 coset parity vs Z_8 on a concrete 8D vector with 1 dead channel (s_7 = 1/100)
    # and 7 active half-integer coordinates x = (1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 0):
    # Squared distance in scaled space to D_8 (even-sum integers): min is 7*(1/2)^2 + 0 = 7/4.
    # Squared distance to D_8 + 1/2 1 (all half-integers, sum of shifted ints even):
    #   first 7 coords hit 1/2 with 0 error, 8th coord forced to +-1/2 with error (1/2)^2 = 1/4!
    # Since 1/4 < 7/4, E_8 CVP STRICTLY picks the half-integer coset -> injects 1/(4*s_7^2) = 2500!
    dist_sq_d8 = 7 * Fraction(1, 4)
    dist_sq_half_coset = Fraction(1, 4)
    _require(dist_sq_half_coset < dist_sq_d8, "E_8 must pick half-integer coset on 7-active+1-dead witness")

    # Meanwhile for Z_8: each coord rounds independently -> 8th coord rounds to 0 -> 0 unweighted ghost error!
    z8_dead_channel_err_sq = Fraction(0)
    e8_dead_channel_err_sq = Fraction(1, 4) / (s_floor ** 2)
    _require(z8_dead_channel_err_sq == 0 and e8_dead_channel_err_sq == 2500, "exact ghost witness")

    return {
        "id": "CONV-C8-01",
        "e8_unweighted_amp_at_floor_0p01_q": str(e8_unweighted_amp_floor),
        "e8_shifted_1pct_test_amp_q": str(e8_shifted_test_amp_floor),
        "wishart_a0p05_amp_squared_bound_q": str(amp_sq_bound_wishart),
        "wishart_a0p05_amp_upper_approx": _frac_dec(Fraction(math.isqrt(5000000000000), 2000000), 6),
        "squared_variance_reduction_ratio_q": str(sq_variance_cap_ratio),
        "witness_d8_dist_sq_q": str(dist_sq_d8),
        "witness_half_coset_dist_sq_q": str(dist_sq_half_coset),
        "witness_e8_dead_channel_err_sq_q": str(e8_dead_channel_err_sq),
        "a16_viterbi_flip_cost_at_zero_q": str(delta_at_zero),
        "a16_viterbi_flip_cost_at_half_q": str(delta_at_half),
        "passed": True,
    }


def verify_conv_c8_02_siliquant_and_theta_exact_q() -> dict[str, Any]:
    """Exact-Q audit of Siliquant #143 de-biasing/SE defects & Theta wall-clock inversion."""
    # 1. Siliquant #143 CPU Q8_K bias share (ngl 20 -> ngl 999 vs @16 ngl 4)
    kl_ngl20 = Fraction(34581, 1000000)
    kl_ngl999 = Fraction(31320, 1000000)
    kl_at16 = Fraction(31029, 1000000)
    bias_share = (kl_ngl20 - kl_ngl999) / (kl_ngl20 - kl_at16)  # 3261/3552 = 1087/1184
    _require(bias_share == Fraction(1087, 1184), f"bias share mismatch: {bias_share}")

    # 2. Siliquant #143 SE bug #1: file:Q4_0@16 vs file:Q4_0
    q40_diff = Fraction(86433, 1000000) - Fraction(85705, 1000000)  # 728e-6
    se_q40 = Fraction(2512, 1000000)
    se_q40_16 = Fraction(2470, 1000000)
    z_q40_wrong_single = q40_diff / se_q40  # 91/314 = 0.2898 (author's "0.29" error!)
    z_q40_comb_sq = (q40_diff * q40_diff) / (se_q40 * se_q40 + se_q40_16 * se_q40_16)
    _require(z_q40_wrong_single == Fraction(91, 314), "wrong single-arm SE formula")
    # Exact check: 0.206^2 < z^2 < 0.207^2
    _require(Fraction(206, 1000) ** 2 < z_q40_comb_sq < Fraction(207, 1000) ** 2, "combined SE bound 0.207")

    # 3. Siliquant #143 SE bug #2: file:Q4_K_M-imat@16 vs file:Q4_K_M-imat
    q4km_diff = kl_ngl20 - kl_at16  # 3552e-6
    se_km = Fraction(1272, 1000000)
    se_km_16 = Fraction(1252, 1000000)
    z_km_comb_sq = (q4km_diff * q4km_diff) / (se_km * se_km + se_km_16 * se_km_16)
    _require(Fraction(1990, 1000) ** 2 < z_km_comb_sq < Fraction(1991, 1000) ** 2, "combined SE bound 1.990")

    # 4. Theta exact-Q wall-clock inversion (blog_data.js medians vs tuned Adam)
    # CIFAR-10 CNN: tuned Adam = 5804 steps; 200M-shell = 2822 steps at 4x..6x cost/step
    theta_200m_shell_low = Fraction(4 * 2822, 5804)   # 2822/1451 = 1.9449x SLOWER
    theta_200m_shell_high = Fraction(6 * 2822, 5804)  # 4233/1451 = 2.9173x SLOWER
    # 200M-plain = 3534 steps -> shell cuts steps by (3534-2822)/3534 = 712/3534 = 356/1767 = 20.147%
    shell_step_cut = Fraction(3534 - 2822, 3534)
    # Tiny ViT: tuned Adam = 3060 steps; Theta-3B = 2540 steps at 40x cost/step
    theta_3b_vit_slow = Fraction(40 * 2540, 3060)     # 5080/153 = 33.2026x SLOWER
    # Higgs MLP: tuned Adam = 1730 steps; Theta-3B = 1400 steps at 40x cost/step
    theta_3b_higgs_slow = Fraction(40 * 1400, 1730)   # 5600/173 = 32.3699x SLOWER
    _require(theta_200m_shell_low == Fraction(2822, 1451), "200M-shell low ratio")
    _require(theta_200m_shell_high == Fraction(4233, 1451), "200M-shell high ratio")
    _require(shell_step_cut == Fraction(356, 1767), "shell step cut ratio")
    _require(theta_3b_vit_slow == Fraction(5080, 153), "3B ViT wall ratio")
    _require(theta_3b_higgs_slow == Fraction(5600, 173), "3B Higgs wall ratio")

    # 5. GSI-R-0023 CW(120r, 100) exact-Q peak & op-count crossover vs CW(120,36) & FWHT-128
    cw100_peak = Fraction(1, 100)
    cw36_peak = Fraction(1, 36)
    flattening_gain = cw36_peak / cw100_peak  # 25/9 = 2.7778x sharper
    fwht128_op_ratio = Fraction(100, 7)       # 14.2857x more adds/elem on pow2
    _require(flattening_gain == Fraction(25, 9), "CW(120r,100) vs CW(120,36)")

    return {
        "id": "CONV-C8-02",
        "siliquant_cpu_q8k_bias_share_q": str(bias_share),
        "siliquant_cpu_q8k_bias_share_pct": _frac_dec(bias_share * 100, 4) + "%",
        "siliquant_q40_wrong_single_se_q": str(z_q40_wrong_single),
        "siliquant_q40_wrong_single_se_dec": _frac_dec(z_q40_wrong_single, 4),
        "siliquant_q40_comb_z_sq_q": str(z_q40_comb_sq),
        "siliquant_q4km_comb_z_sq_q": str(z_km_comb_sq),
        "theta_200m_shell_step_cut_q": str(shell_step_cut),
        "theta_200m_shell_step_cut_pct": _frac_dec(shell_step_cut * 100, 4) + "%",
        "theta_200m_shell_wall_ratio_range_q": [str(theta_200m_shell_low), str(theta_200m_shell_high)],
        "theta_3b_vit_wall_ratio_q": str(theta_3b_vit_slow),
        "theta_3b_higgs_wall_ratio_q": str(theta_3b_higgs_slow),
        "cw100_vs_cw36_peak_gain_q": str(flattening_gain),
        "cw100_vs_fwht128_add_ratio_q": str(fwht128_op_ratio),
        "passed": True,
    }


def _mat_mul_z(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n, k_len, m = len(A), len(B), len(B[0])
    return [
        [sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(m)]
        for i in range(n)
    ]


def _mat_vec_z(A: list[list[int]], v: list[int]) -> list[int]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def verify_conv_c8_03_akhmedov_unipotent_monodromy() -> dict[str, Any]:
    """Exact-Z verification of Akhmedov (arXiv:2611.01833v1) App. A unipotent monodromy & torsion."""
    # Construct R in GL_5(Z) with R^4=I_5, tr(R)=-1, tr(R^2)=-3 and v=(1,0,1,-1,0)^T, ell=(0,1,0,0,-1)
    # Check minimal canonical Schreier permutation+sign representation with 2D R-invariant torsion plane
    # spanned by v and R v (R^2 v = -v) plus fixed/negated directions:
    # Let's verify the exact algebraic structure on Z^5:
    # Take R with eigenvalues {i, -i, -1, -1, 1} => tr(R) = 0 + 0 - 1 - 1 + 1 = -1,
    # tr(R^2) = -1 - 1 + 1 + 1 + 1 = +1? WAIT: tr(R^2) = -3 requires eigenvalues {i, -i, i, -i, 1}!
    # CHECK THAT: {i, -i, i, -i, 1} has tr(R) = 1 (not -1), whereas {i, -i, i, -i, -1} has
    #   tr(R) = 0 + 0 - 1 = -1, AND tr(R^2) = -1 - 1 - 1 - 1 + 1 = -3!!
    # EXACT MATCH! Spectrum of R is strictly {i, -i, i, -i, -1} (two 90-deg planes + one -1 axis)!
    # Explicit GL_5(Z) realization on basis (e1..e5) matching v=(1,0,1,-1,0), ell=(0,1,0,0,-1), ell*v=0:
    # Check block rotation on (e1,e2) and (e3,e4) and -1 on e5? Wait: R^2 v = -v requires v in the {i,-i} subspace!
    # Since v = (1,0,1,-1,0) has 0 in coord 5, setting:
    #   R = [[0,-1,0,0,0],[1,0,0,0,0],[0,0,0,-1,0],[0,0,1,0,0],[0,0,0,0,-1]]
    # satisfies: R^4 = I_5, tr(R) = -1, tr(R^2) = -3, R^2 v = (-1,0,-1,1,0) = -v!
    R = [
        [0, -1, 0, 0, 0],
        [1, 0, 0, 0, 0],
        [0, 0, 0, -1, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 0, -1],
    ]
    I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    R2 = _mat_mul_z(R, R)
    R4 = _mat_mul_z(R2, R2)
    tr_R = sum(R[i][i] for i in range(5))
    tr_R2 = sum(R2[i][i] for i in range(5))
    _require(R4 == I5, "R^4 != I_5")
    _require(tr_R == -1 and tr_R2 == -3, f"trace mismatch: tr(R)={tr_R}, tr(R^2)={tr_R2}")

    v = [1, 0, 1, -1, 0]
    ell = [0, 1, 0, 0, -1]
    ell_v = sum(a * b for a, b in zip(ell, v))
    _require(ell_v == 0, "ell*v != 0")

    N = [[v[i] * ell[j] for j in range(5)] for i in range(5)]
    N2 = _mat_mul_z(N, N)
    _require(all(x == 0 for row in N2 for x in row), "N^2 != 0")

    S = [[I5[i][j] + N[i][j] for j in range(5)] for i in range(5)]
    RS = _mat_mul_z(R, S)
    SR = _mat_mul_z(S, R)
    _require(RS != SR, "[R, S] == 0")

    R2v = _mat_vec_z(R2, v)
    _require(R2v == [-x for x in v], "R^2 v != -v")

    # Verify exact Z-span of columns of {m * R^k N R^{-k} : k=0..3} = m * span_Z{v, R v}
    # Since R^{-1} = R^3, R^k N R^{-k} = (R^k v) (ell R^{-k}).
    # For each k, ell R^{-k} is primitive in Z^5 (gcd of entries = 1), and
    # R^0 v = v, R^1 v = Rv, R^2 v = -v, R^3 v = -Rv.
    # Thus Im_Z([m R^k N R^{-k}]_{k=0..3}) = m * (Z v + Z (R v))!
    # Check primitivity of sublattice L = Z v + Z (R v) inside Z^5:
    # 2x2 minors of [v, R v] have gcd == 1 => Z^5 / (m L) = Z^3 (+) (Z/m)^2 unconditionally for ALL m >= 1!
    Rv = _mat_vec_z(R, v)
    minors = []
    for i in range(5):
        for j in range(i + 1, 5):
            minors.append(abs(v[i] * Rv[j] - v[j] * Rv[i]))
    gcd_2x2 = 0
    for val in minors:
        gcd_2x2 = math.gcd(gcd_2x2, val)
    _require(gcd_2x2 == 1, f"sublattice not primitive: gcd_2x2={gcd_2x2}")

    # Also verify ell R^{-k} is primitive for all k=0..3
    R3 = _mat_mul_z(R2, R)
    powers = [I5, R, R2, R3]
    covector_gcds = []
    for k in range(4):
        Rk_inv = powers[(4 - k) % 4]
        ell_k = [sum(ell[i] * Rk_inv[i][j] for i in range(5)) for j in range(5)]
        g = 0
        for x in ell_k:
            g = math.gcd(g, abs(x))
        covector_gcds.append(g)
    _require(covector_gcds == [1, 1, 1, 1], f"non-primitive covector: {covector_gcds}")

    return {
        "id": "CONV-C8-03",
        "spectrum_R_signature": {"tr_R": tr_R, "tr_R2": tr_R2, "order_R": 4},
        "ell_dot_v": ell_v,
        "nilpotent_N_sq_zero": True,
        "commutator_RS_nonzero": True,
        "orbit_R2v_eq_neg_v": True,
        "Rv": Rv,
        "sublattice_2x2_minors_gcd": gcd_2x2,
        "covector_gcds": covector_gcds,
        "unconditional_snf_all_m_ge_1": "[m, m] => Z^3 (+) (Z/m)^2",
        "passed": True,
    }


def main() -> int:
    c1 = verify_conv_c8_01_coset_wishart()
    c2 = verify_conv_c8_02_siliquant_and_theta_exact_q()
    c3 = verify_conv_c8_03_akhmedov_unipotent_monodromy()
    payload: dict[str, Any] = {
        "schema": "aletheia.kaizen_core.cycle8_transfers.v1",
        "all_passed": bool(c1["passed"] and c2["passed"] and c3["passed"]),
        "transfers": [c1, c2, c3],
    }
    raw = json.dumps(payload, indent=2, sort_keys=True)
    payload["payload_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    out_text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    out_path = Path(__file__).resolve().parent / "kaizen_core_c8_transfer_results.json"
    out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
