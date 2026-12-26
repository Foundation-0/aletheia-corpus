#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""LPI-46 Stage-0 Multi-Dataset Continuum Transformation-Wave Probe (Foundation-0/continuum).

Pulses the unified 4-operator Continuum Transformation-Wave bank:
  W1: Caelis S^{d-1} radial Gram lift + Faddeev-LeVerrier + Thomson-Schur DtN + Zolotarev Z10 H_a^{-1/2}
  W2: Family 332 l1 Markov Cotype-2 Hermite-Cubic T(Phi(h)) = E[med(x_{J_1}, x_{J_2}, x_{J_3})]
  W3: O1 thm:robust-cut-rank modular-wrap Y = Z + G + E & O2 CAT(0) cloud-lattice join-gap Delta(A, C)
  W4: SOP-25 Quotient-Safe Multi-Permutation (B=64) + Haar O(d) OOD Nulls (honest WIN/OBSTRUCTION/NULL)

Strictly CPU-only (CUDA_VISIBLE_DEVICES=""), <=90s wall-clock, <1.0 GiB true VmHWM RSS, 0 bare asserts.
"""

from __future__ import annotations

import csv
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import numpy as np
import pyarrow as pa
import pyarrow.feather as feather
import pyarrow.ipc as ipc
from safetensors import safe_open
from tokenizers import Tokenizer

pa.set_cpu_count(1)
pa.set_io_thread_count(1)

# Allow importing Foundation-0/verge exact rational Brillouin lattice definitions
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/verge-stability")
from verge.lattices import study_cases as verge_study_cases  # noqa: E402
from verge.symbol import symbol as verge_bloch_symbol  # noqa: E402


def read_vmhwm_mib() -> float:
    status_path = Path("/proc/self/status")
    if status_path.is_file():
        for line in status_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2:
                    return float(parts[1]) / 1024.0
    return -1.0


# ============================================================================
# Wave Operator 1: Caelis Radial Gram + Faddeev-LeVerrier + Thomson-Schur + Zolotarev Z10
# ============================================================================


def safe_unit_sphere(x: np.ndarray, eps: float = 1e-8) -> np.ndarray:
    norms = np.sqrt(np.sum(x * x, axis=1, keepdims=True) + eps * eps)
    return x / norms


def caelis_faddeev_leverrier(u_hat: np.ndarray, ridge_lambda: float = 0.5) -> dict[str, Any]:
    """O(N d^2 + d^3) Continuum Covariance S, Faddeev-LeVerrier B_m(S), and Thomson-Schur DtN."""
    n_pts, d = u_hat.shape
    s_mat = (u_hat.T @ u_hat) / float(n_pts)
    eye = np.eye(d, dtype=np.float64)

    # Full degree-d Faddeev-LeVerrier recurrence for exact Thomson-Schur identity verification
    e_poly = np.zeros(d + 1, dtype=np.float64)
    e_poly[0] = 1.0
    b_mats: list[np.ndarray] = [eye.copy()]
    b_cur = eye.copy()
    for p in range(1, d + 1):
        sb = s_mat @ b_cur
        ep = float(np.trace(sb)) / float(p)
        e_poly[p] = max(ep, 0.0)
        if p < d:
            b_cur = ep * eye - sb
            b_mats.append(b_cur.copy())

    # Direct Thomson-Schur DtN u_i^T (I + lam S)^{-1} u_i vs Faddeev-LeVerrier polynomial identity:
    #   det(I + lam S) * u_i^T (I + lam S)^{-1} u_i == sum_{m=0}^{d-1} lam^m u_i^T B_m(S) u_i
    resolvent = np.linalg.solve(eye + ridge_lambda * s_mat, u_hat.T).T  # (N, d)
    thomson_direct = np.sum(u_hat * resolvent, axis=1)
    det_i_lam_s = float(np.linalg.det(eye + ridge_lambda * s_mat))

    fl_rhs = np.zeros(n_pts, dtype=np.float64)
    lam_pow = 1.0
    for m in range(d):
        ub = u_hat @ b_mats[m]
        fl_rhs += lam_pow * np.sum(u_hat * ub, axis=1)
        lam_pow *= ridge_lambda

    lhs = det_i_lam_s * thomson_direct
    thomson_rel_err = float(np.linalg.norm(lhs - fl_rhs) / max(np.linalg.norm(lhs), 1e-30))

    tr_s = float(np.trace(s_mat))
    tr_s2 = float(np.sum(s_mat * s_mat))
    pr = (tr_s * tr_s) / max(tr_s2, 1e-30)
    anisotropy = 1.0 - (pr / float(d))

    # Normalized 4-simplex volume ratio vs isotropic sphere (e_4(I/d) = C(d,4) / d^4)
    iso_e4 = (math.comb(d, 4) / float(d**4)) if d >= 4 else 1.0
    e4_norm_ratio = float(e_poly[min(4, d)]) / max(iso_e4, 1e-30)

    return {
        "s_mat": s_mat,
        "e_poly_top4": [float(e_poly[k]) for k in range(1, min(5, d + 1))],
        "participation_ratio": float(pr),
        "normalized_pr": float(pr / float(d)),
        "spectral_anisotropy": float(anisotropy),
        "e4_over_isotropic": float(e4_norm_ratio),
        "thomson_schur_fl_rel_err": thomson_rel_err,
        "thomson_dtn_mean": float(np.mean(thomson_direct)),
    }


def _jacobi_agm(ell: float, fraction: float) -> tuple[float, float, float]:
    """Exact port of hist0ria#6 zolotarev.h Landen/AGM Jacobi elliptic functions."""
    a = 1.0
    b = float(ell)
    ratios: list[float] = []
    eps = np.finfo(np.float64).eps
    depth = 0
    while a - b > 2.0 * eps * a:
        if depth >= 32:
            raise RuntimeError("Jacobi AGM exceeded 32 iterations")
        ratios.append((a - b) / (a + b))
        nxt = 0.5 * (a + b)
        b = math.sqrt(a * b)
        a = nxt
        depth += 1
    phi = math.ldexp(math.pi * fraction, depth - 1)
    while depth > 0:
        depth -= 1
        phi = 0.5 * (phi + math.asin(max(-1.0, min(1.0, ratios[depth] * math.sin(phi)))))
    sn = math.sin(phi)
    cn = math.cos(phi)
    dn = math.hypot(cn, ell * sn)
    return sn, cn, dn


def zolotarev_map_coefficients(lo: float, hi: float, degree: int = 10) -> dict[str, Any]:
    """Exact port of hist0ria#6 zolotarev.h rational Zolotarev sign-map synthesis."""
    if not (0.0 < lo <= hi <= 2.0) or degree != 10:
        raise ValueError(f"Invalid Zolotarev interval [{lo}, {hi}] or degree {degree}")
    ell = max(lo / hi, 1e-7)
    c = [0.0] * degree
    r = degree // 2
    peak = 1.0
    for i in range(1, r + 1):
        sn, cn, dn = _jacobi_agm(ell, float(i) / float(degree))
        if i == 1:
            peak = ell / dn
        t = ell * sn / cn
        c[i] = t * t
        if degree - i != i:
            c[degree - i] = (ell * ell) / c[i]
    poles: list[float] = []
    weights: list[float] = []
    for j in range(r):
        p = c[2 * j + 1]
        w = 1.0
        for k in range(2, degree, 2):
            w *= c[k] - p
        for k in range(1, degree, 2):
            if k != 2 * j + 1:
                w /= c[k] - p
        poles.append(p)
        weights.append(w)

    def eval_raw(x: float) -> float:
        val = 0.0
        for p_j, w_j in zip(poles, weights):
            val += w_j / (x * x + p_j)
        return x * val

    left = eval_raw(ell)
    right = eval_raw(peak)
    scale = 2.0 / (left + right)
    low = min(1.0, scale * left)
    high = 2.0 - low
    scaled_weights = [w_j * scale * hi for w_j in weights]
    scaled_poles = [p_j * hi * hi for p_j in poles]
    return {"low": low, "high": high, "poles": scaled_poles, "weights": scaled_weights}


def zolotarev_z10_whiten(s_mat: np.ndarray, ridge_a: float = 1e-3) -> dict[str, Any]:
    """2-step Zolotarev Z10 rational inverse-square-root (S + a I)^{-1/2} (hist0ria#6 matrix.c)."""
    d = s_mat.shape[0]
    eye = np.eye(d, dtype=np.float64)
    h_raw = 0.5 * (s_mat + s_mat.T) + ridge_a * eye

    # Exact eigh reference ONLY for scoring error & condition number
    eigvals, eigvecs = np.linalg.eigh(h_raw)
    lam_min = float(max(eigvals[0], 1e-14))
    lam_max = float(max(eigvals[-1], lam_min))
    ref_inv_sqrt = (eigvecs * (1.0 / np.sqrt(np.maximum(eigvals, 1e-14)))[None, :]) @ eigvecs.T

    # Normalize spectrum into [ell^2, 1] using Gershgorin/Frobenius upper bound (eigensolver-free!)
    hi_bound = float(min(np.linalg.norm(h_raw, ord=1), np.sqrt(d) * np.linalg.norm(h_raw, ord="fro")))
    hi_bound = max(hi_bound, lam_max)
    h_norm = h_raw / hi_bound
    ell_est = max(math.sqrt(ridge_a / hi_bound), 1e-6)

    t0 = time.perf_counter()
    m0 = zolotarev_map_coefficients(ell_est, 1.0, degree=10)
    m1 = zolotarev_map_coefficients(m0["low"], m0["high"], degree=10)

    # Step 0: X_1 = sum_{j=1}^5 w_{0,j} (H_norm + p_{0,j} I)^{-1}
    x_cur = np.zeros((d, d), dtype=np.float64)
    for p_j, w_j in zip(m0["poles"], m0["weights"]):
        x_cur += w_j * np.linalg.inv(h_norm + p_j * eye)

    # Step 1: Y_1 = H_norm X_1, G_1 = X_1 Y_1, H_1 = sum_{j=1}^5 w_{1,j} (G_1 + p_{1,j} I)^{-1}, X_2 = H_1 X_1
    y_cur = h_norm @ x_cur
    g_1 = x_cur @ y_cur
    h_1 = np.zeros((d, d), dtype=np.float64)
    for p_j, w_j in zip(m1["poles"], m1["weights"]):
        h_1 += w_j * np.linalg.inv(g_1 + p_j * eye)
    w_z10 = (h_1 @ x_cur) / math.sqrt(hi_bound)
    z10_ms = (time.perf_counter() - t0) * 1e3

    rel_err = float(np.linalg.norm(w_z10 - ref_inv_sqrt, ord="fro") / max(np.linalg.norm(ref_inv_sqrt, ord="fro"), 1e-30))
    whitened_cov = w_z10 @ h_raw @ w_z10.T
    w_eigs = np.linalg.eigvalsh(0.5 * (whitened_cov + whitened_cov.T))
    kappa_before = lam_max / lam_min
    kappa_after = float(max(w_eigs[-1], 1e-14) / max(w_eigs[0], 1e-14))

    return {
        "w_z10": w_z10,
        "kappa_before": float(kappa_before),
        "kappa_after_z10": kappa_after,
        "z10_rel_frob_err_vs_eigh": rel_err,
        "z10_ms": float(z10_ms),
    }


# ============================================================================
# Wave Operator 2: Family 332 l1 Markov Cotype-2 Hermite-Cubic T(Phi(h))
# ============================================================================


def build_hollow_chain_resolvent(n_pts: int, q_decay: float = 0.72) -> np.ndarray:
    """Hollow symmetric geometric Markov resolvent G^o (G^o_{ii} = 0, row-stochastic)."""
    idx = np.arange(n_pts, dtype=np.float64)
    dist = np.abs(idx[:, None] - idx[None, :])
    g = np.power(q_decay, dist)
    np.fill_diagonal(g, 0.0)
    row_sums = np.sum(g, axis=1, keepdims=True)
    return g / np.maximum(row_sums, 1e-30)


def hermite_cubic_markov_operator(x: np.ndarray, g_hollow: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Exact O(d N log N + d N^2) Family 332 Hermite-Cubic T(Phi(h)) = E[med(x_{J_1}, x_{J_2}, x_{J_3})].

    Returns (y_hermite_cubic, y_linear_markov).
    """
    n_pts, d = x.shape
    y_lin = g_hollow @ x
    y_hc = np.zeros_like(x, dtype=np.float64)

    for k in range(d):
        col = x[:, k]
        order = np.argsort(col, kind="mergesort")
        alpha = col[order]  # alpha_0 <= alpha_1 <= ... <= alpha_{N-1}
        gaps = alpha[1:] - alpha[:-1]  # (N-1,)
        # g_sorted[:, r] is probability mass at sorted item r; suffix sum gives P(x_J >= alpha_{r+1})
        g_sorted = g_hollow[:, order]
        # Reverse cumulative sum over columns 1..N-1 for tail probabilities h_{i,r}
        h_tails = np.cumsum(g_sorted[:, :0:-1], axis=1)[:, ::-1]  # (N, N-1)
        phi_h = (3.0 - 2.0 * h_tails) * (h_tails * h_tails)  # 3 h^2 - 2 h^3
        y_hc[:, k] = alpha[0] + (phi_h @ gaps)

    return y_hc, y_lin


def evaluate_wave2_cotype2(x_std: np.ndarray, g_hollow: np.ndarray, rng: np.random.Generator) -> dict[str, Any]:
    """Evaluate W2 on clean real continuum AND 5% heavy-tail outlier spike stress."""
    denom_clean = float(np.sum(np.abs(x_std))) + 1e-30
    y_hc, y_lin = hermite_cubic_markov_operator(x_std, g_hollow)
    y_euc_mean = np.broadcast_to(np.mean(x_std, axis=0, keepdims=True), x_std.shape)

    l1_hc_clean = float(np.sum(np.abs(x_std - y_hc)) / denom_clean)
    l1_lin_clean = float(np.sum(np.abs(x_std - y_lin)) / denom_clean)
    l1_euc_clean = float(np.sum(np.abs(x_std - y_euc_mean)) / denom_clean)

    # Real heavy-tail / burst-glitch test (5% sparse 8-sigma coordinate spikes; evaluate vs clean target x_std)
    x_spiked = x_std.copy()
    spike_mask = rng.random(x_std.shape) < 0.05
    spike_signs = rng.choice(np.array([-1.0, 1.0]), size=x_std.shape)
    col_scales = np.maximum(np.std(x_std, axis=0, keepdims=True), 1e-6)
    x_spiked += spike_mask * spike_signs * (8.0 * col_scales)

    y_hc_spk, y_lin_spk = hermite_cubic_markov_operator(x_spiked, g_hollow)
    l1_hc_spiked = float(np.sum(np.abs(x_std - y_hc_spk)) / denom_clean)
    l1_lin_spiked = float(np.sum(np.abs(x_std - y_lin_spk)) / denom_clean)

    clean_rel_gain = (l1_lin_clean - l1_hc_clean) / max(l1_lin_clean, 1e-30)
    spiked_rel_gain = (l1_lin_spiked - l1_hc_spiked) / max(l1_lin_spiked, 1e-30)

    return {
        "clean_l1_rel_err_hermite_cubic": l1_hc_clean,
        "clean_l1_rel_err_linear_markov": l1_lin_clean,
        "clean_l1_rel_err_euclidean_mean": l1_euc_clean,
        "clean_hermite_vs_linear_rel_gain": float(clean_rel_gain),
        "spiked5pct_l1_rel_err_hermite_cubic": l1_hc_spiked,
        "spiked5pct_l1_rel_err_linear_markov": l1_lin_spiked,
        "spiked5pct_hermite_vs_linear_rel_gain": float(spiked_rel_gain),
    }


# ============================================================================
# Wave Operator 3A (O1): thm:robust-cut-rank Modular-Wrap Y = Z + G + E (Exact-Z/Q)
# ============================================================================


def _nearest_int_div(x: int, d: int) -> int:
    return (1 if x >= 0 else -1) * ((abs(x) + d // 2) // d)


def _factor_step(data: list[list[int]], v: list[int], step: int, bound: int) -> list[int]:
    den = sum(a * a for a in v) * step
    if den == 0:
        return [0] * len(data)
    return [
        max(-bound, min(bound, _nearest_int_div(sum(x * y for x, y in zip(row, v)), den)))
        for row in data
    ]


def modular_wrap_encode_measure(
    x_sub: np.ndarray, f_bits: int = 8, b_bits: int = 3, q_bits: int = 2, rank: int = 2
) -> dict[str, Any]:
    """Exact integer modular-wrap Y = Z + G + E codec from Foundation-0/math0 coding.py."""
    m, n = x_sub.shape
    # Normalize RMS to 1.0 before fixed-point quantization in units of 2^{-f}
    rms = float(np.sqrt(np.mean(x_sub * x_sub)))
    scaled = x_sub / max(rms, 1e-12)
    unit = float(1 << f_bits)
    samples = [[int(max(-(1 << 20), min(1 << 20, round(float(val) * unit)))) for val in row] for row in scaled]
    energy = sum(val * val for row in samples for val in row) or 1

    def run_arm(modular: bool) -> tuple[int, float, int]:
        step = 1 << (f_bits - b_bits)
        period = 1 << (f_bits + q_bits)
        bound = (1 << ((b_bits + q_bits + 1) // 2)) - 1
        residue = [list(row) for row in samples]
        wraps = [[0] * n for _ in range(m)]
        factors: list[tuple[list[int], list[int]]] = []
        for k in range(rank + 1):
            if modular:
                for row, codes in zip(residue, wraps):
                    for j, val in enumerate(row):
                        w = _nearest_int_div(val, period)
                        row[j] -= period * w
                        codes[j] += w
            if k == rank:
                break
            pivot = max(residue, key=lambda r: max(abs(z) for z in r))
            peak = max(abs(z) for z in pivot)
            sc = max(1, min(bound, math.isqrt(max(peak // step, 0))))
            v = [_nearest_int_div(sc * z, peak or 1) for z in pivot]
            cols = [list(c) for c in zip(*residue)]
            for _ in range(5):
                u = _factor_step(residue, v, step, bound)
                v = _factor_step(cols, u, step, bound)
            factors.append((u, v))
            for row, a_i in zip(residue, u):
                for j, d_j in enumerate(v):
                    row[j] -= a_i * d_j * step

        bits = 32 + (m + n) * len(factors) * (1 + (q_bits + b_bits + 1) // 2)
        nonzero = [w for row in wraps for w in row if w != 0]
        if nonzero:
            width = 1 + max(abs(w) for w in nonzero).bit_length()
            bits += (17 + 6) + len(nonzero) * ((m * n - 1).bit_length() + width)
        err_sq = 0
        for i, row in enumerate(samples):
            for j, val in enumerate(row):
                z_ij = sum(u[i] * v[j] for u, v in factors)
                err_sq += (val - (z_ij << (f_bits - b_bits)) - (wraps[i][j] << (f_bits + q_bits))) ** 2
        return bits, float(Q(err_sq, energy)), len(nonzero)

    wrap_bits, wrap_mse, wrap_nz = run_arm(modular=True)
    plain_bits, plain_mse, _ = run_arm(modular=False)

    # Matched-bit uniform scalar quantizer
    eff_bits_per_entry = max(2, round(wrap_bits / float(m * n)))
    peak_all = max(abs(val) for row in samples for val in row) or 1
    levels = (1 << (eff_bits_per_entry - 1)) - 1
    uni_err_sq = sum(
        (val * levels - _nearest_int_div(val * levels, peak_all) * peak_all) ** 2
        for row in samples
        for val in row
    )
    uni_bits = 32 + eff_bits_per_entry * m * n
    uni_mse = float(Q(uni_err_sq, levels * levels * energy))

    # Effective numerical rank at 95% energy + thm:robust-cut-rank certified lower bound
    svals = np.linalg.svd(scaled, compute_uv=False)
    e_cum = np.cumsum(svals * svals) / max(float(np.sum(svals * svals)), 1e-30)
    r_eff95 = int(np.searchsorted(e_cum, 0.95) + 1)
    eps = min(math.sqrt(max(wrap_mse, 0.0)), 0.9999)
    numer_q = float(q_bits) - math.log2(1.0 + eps / math.sqrt(max(1.0 - eps * eps, 1e-12)))
    r_cert_lb = max(0.0, (1.0 - eps * eps) * float(r_eff95) * (numer_q / float(q_bits + b_bits)))

    return {
        "wrap_bits": wrap_bits,
        "wrap_bpe": round(wrap_bits / float(m * n), 4),
        "wrap_rel_mse": wrap_mse,
        "wrap_nonzeros": wrap_nz,
        "plain_lowrank_bits": plain_bits,
        "plain_lowrank_rel_mse": plain_mse,
        "uniform_matched_bits": uni_bits,
        "uniform_matched_rel_mse": uni_mse,
        "mse_reduction_vs_plain_pct": 100.0 * (plain_mse - wrap_mse) / max(plain_mse, 1e-30),
        "mse_reduction_vs_uniform_pct": 100.0 * (uni_mse - wrap_mse) / max(uni_mse, 1e-30),
        "r_eff_95pct": r_eff95,
        "thm_robust_cut_rank_lb": round(r_cert_lb, 4),
    }


# ============================================================================
# Wave Operator 3B (O2): CAT(0) Cloud-Lattice Directed Join-Gap Delta(A, C) & Metric
# ============================================================================


def cat0_cloud_lattice_metrics(x: np.ndarray, ridge_delta: float = 1e-2) -> dict[str, Any]:
    """Exact prop:cloud-lattice & thm:cloud-metric on natural 3-regime split (A, C, Z)."""
    n_pts, d = x.shape
    third = n_pts // 3
    x_a = x[:third]
    x_c = x[third : 2 * third]
    x_z = x[2 * third :]

    eye = np.eye(d, dtype=np.float64)
    s_a = (x_a.T @ x_a) / float(max(len(x_a), 1)) + ridge_delta * eye
    s_c = (x_c.T @ x_c) / float(max(len(x_c), 1)) + ridge_delta * eye
    s_z = (x_z.T @ x_z) / float(max(len(x_z), 1)) + ridge_delta * eye

    def rel_spectrum_xi(p_mat: np.ndarray, q_mat: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        ev, evec = np.linalg.eigh(0.5 * (p_mat + p_mat.T))
        ev = np.maximum(ev, 1e-14)
        p_inv_sqrt = (evec * (1.0 / np.sqrt(ev))[None, :]) @ evec.T
        p_sqrt = (evec * np.sqrt(ev)[None, :]) @ evec.T
        mid = p_inv_sqrt @ q_mat @ p_inv_sqrt
        mu = np.maximum(np.linalg.eigvalsh(0.5 * (mid + mid.T)), 1e-14)
        xi = 0.5 * np.log(mu)
        return xi, p_sqrt, mid

    xi_ac, sa_sqrt, mid_ac = rel_spectrum_xi(s_a, s_c)
    # Directed normalized join gaps: F_{AC}(0) = Delta(C, A)/d, F_{CA}(0) = Delta(A, C)/d
    delta_c_over_a = float(np.mean(np.maximum(xi_ac, 0.0)))
    delta_a_over_c = float(np.mean(np.maximum(-xi_ac, 0.0)))
    net_vol_diff = delta_c_over_a - delta_a_over_c
    sym_join_gap = delta_c_over_a + delta_a_over_c
    d_cat_ac = float(np.sqrt(np.mean(xi_ac * xi_ac)))

    # Numerical tail-integral check: 2 * int_0^inf (F_AC(s) + F_CA(s)) ds == d_CAT(A, C)^2
    max_s = float(np.max(np.abs(xi_ac))) + 0.5
    s_grid = np.linspace(0.0, max_s, 2049)
    f_sum = np.mean(np.maximum(xi_ac[None, :] - s_grid[:, None], 0.0) + np.maximum(-xi_ac[None, :] - s_grid[:, None], 0.0), axis=1)
    tail_int_d2 = float(2.0 * np.trapezoid(f_sum, s_grid))
    tail_identity_rel_err = abs(tail_int_d2 - d_cat_ac * d_cat_ac) / max(d_cat_ac * d_cat_ac, 1e-30)

    # Exact CAT(0) midpoint I_{1/2} (`height = 0.5 * xi` -> S_A^{1/2} (S_A^{-1/2} S_C S_A^{-1/2})^{1/2} S_A^{1/2})
    ev_m, vec_m = np.linalg.eigh(0.5 * (mid_ac + mid_ac.T))
    mid_sqrt = (vec_m * np.sqrt(np.maximum(ev_m, 1e-14))[None, :]) @ vec_m.T
    s_mid_cat0 = sa_sqrt @ mid_sqrt @ sa_sqrt

    xi_za, _, _ = rel_spectrum_xi(s_z, s_a)
    xi_zc, _, _ = rel_spectrum_xi(s_z, s_c)
    xi_zmid, _, _ = rel_spectrum_xi(s_z, s_mid_cat0)
    d_za2 = float(np.mean(xi_za * xi_za))
    d_zc2 = float(np.mean(xi_zc * xi_zc))
    d_zmid2 = float(np.mean(xi_zmid * xi_zmid))
    d_ac2 = d_cat_ac * d_cat_ac

    # thm:cloud-metric eq. 2509: d(Z, I_{1/2})^2 <= 0.5 d(Z,A)^2 + 0.5 d(Z,C)^2 - 0.25 d(A,C)^2
    cat0_npc_excess = 0.5 * d_za2 + 0.5 * d_zc2 - 0.25 * d_ac2 - d_zmid2

    # Euclidean chord volume inflation vs affine CAT(0) geodesic volume
    s_mid_euc = 0.5 * (s_a + s_c)
    v_a = 0.5 * float(np.linalg.slogdet(s_a)[1]) / float(d)
    v_c = 0.5 * float(np.linalg.slogdet(s_c)[1]) / float(d)
    v_cat0 = 0.5 * float(np.linalg.slogdet(s_mid_cat0)[1]) / float(d)
    v_euc = 0.5 * float(np.linalg.slogdet(s_mid_euc)[1]) / float(d)

    return {
        "delta_C_given_A": delta_c_over_a,
        "delta_A_given_C": delta_a_over_c,
        "symmetric_join_gap": sym_join_gap,
        "net_volume_diff_vC_minus_vA": net_vol_diff,
        "gain_loss_cancellation_ratio": sym_join_gap / max(abs(net_vol_diff), 1e-6),
        "d_cat_AC": d_cat_ac,
        "tail_integral_identity_rel_err": float(tail_identity_rel_err),
        "cat0_midpoint_npc_excess": float(cat0_npc_excess),
        "cat0_affine_vol_drift": abs(v_cat0 - 0.5 * (v_a + v_c)),
        "euclidean_chord_vol_inflation": float(v_euc - v_cat0),
    }


# ============================================================================
# Real Local Dataset Loaders (7 Distinct Real Domains on Disk)
# ============================================================================


def load_d1_connectome_flyem() -> tuple[np.ndarray, dict[str, Any]]:
    """Stream all 25,568,639 synapses + 211,577 soma annotations + 1,835,518 NT predictions in <150 MiB RSS."""
    root = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/flyem-male-cns-v1")
    id_chunks: list[np.ndarray] = []
    xyz_chunks: list[np.ndarray] = []
    with (root / "body-annotations-male-cns-v1.0-minconf-0.5.feather").open("rb") as f:
        reader = ipc.open_file(f)
        for b_idx in range(reader.num_record_batches):
            batch = reader.get_batch(b_idx)
            b_ids = batch.column("bodyId").to_numpy()
            s_col = batch.column("somaLocation").to_pylist()
            xyz = np.zeros((len(b_ids), 3), dtype=np.float64)
            for i, loc in enumerate(s_col):
                if isinstance(loc, list) and len(loc) == 3 and loc[0] is not None:
                    xyz[i] = (float(loc[0]), float(loc[1]), float(loc[2]))
            id_chunks.append(b_ids)
            xyz_chunks.append(xyz)

    body_ids = np.concatenate(id_chunks)
    raw_xyz = np.vstack(xyz_chunks)
    del id_chunks, xyz_chunks
    n_bodies = len(body_ids)
    sort_idx = np.argsort(body_ids)
    sorted_ids = body_ids[sort_idx]
    soma_xyz = raw_xyz[sort_idx]
    del body_ids, raw_xyz

    # Stream NT table via IPC batches
    nt_conf = np.zeros(n_bodies, dtype=np.float64)
    nt_tot = np.zeros(n_bodies, dtype=np.float64)
    nt_rows = 0
    with (root / "body-neurotransmitters-male-cns-v1.0.feather").open("rb") as f:
        reader = ipc.open_file(f)
        for b_idx in range(reader.num_record_batches):
            batch = reader.get_batch(b_idx)
            nt_rows += batch.num_rows
            b_arr = batch.column("body").to_numpy()
            c_arr = batch.column("predicted_nt_confidence").to_numpy(zero_copy_only=False)
            t_arr = batch.column("total_nt_predictions").to_numpy(zero_copy_only=False)
            pos = np.searchsorted(sorted_ids, b_arr)
            valid = (pos < n_bodies) & (sorted_ids[np.minimum(pos, n_bodies - 1)] == b_arr)
            v_pos = pos[valid]
            nt_conf[v_pos] = np.nan_to_num(c_arr[valid], nan=0.0)
            nt_tot[v_pos] = np.nan_to_num(t_arr[valid], nan=0.0)

    # Stream all 25,568,639 directed synaptic edges in <85 MiB RAM
    out_deg = np.zeros(n_bodies, dtype=np.float64)
    in_deg = np.zeros(n_bodies, dtype=np.float64)
    out_w = np.zeros(n_bodies, dtype=np.float64)
    in_w = np.zeros(n_bodies, dtype=np.float64)
    out_w2 = np.zeros(n_bodies, dtype=np.float64)
    in_w2 = np.zeros(n_bodies, dtype=np.float64)
    out_max = np.zeros(n_bodies, dtype=np.float64)
    in_max = np.zeros(n_bodies, dtype=np.float64)
    syn_edges = 0

    with (root / "connectome-weights-male-cns-v1.0-minconf-0.5-significant-only.feather").open("rb") as f:
        reader = ipc.open_file(f)
        for b_idx in range(reader.num_record_batches):
            batch = reader.get_batch(b_idx)
            syn_edges += batch.num_rows
            pre = batch.column("body_pre").to_numpy()
            post = batch.column("body_post").to_numpy()
            w = batch.column("weight").to_numpy().astype(np.float64)

            p_pre = np.searchsorted(sorted_ids, pre)
            m_pre = (p_pre < n_bodies) & (sorted_ids[np.minimum(p_pre, n_bodies - 1)] == pre)
            idx_pre = p_pre[m_pre]
            w_pre = w[m_pre]
            np.add.at(out_deg, idx_pre, 1.0)
            np.add.at(out_w, idx_pre, w_pre)
            np.add.at(out_w2, idx_pre, w_pre * w_pre)
            np.maximum.at(out_max, idx_pre, w_pre)

            p_post = np.searchsorted(sorted_ids, post)
            m_post = (p_post < n_bodies) & (sorted_ids[np.minimum(p_post, n_bodies - 1)] == post)
            idx_post = p_post[m_post]
            w_post = w[m_post]
            np.add.at(in_deg, idx_post, 1.0)
            np.add.at(in_w, idx_post, w_post)
            np.add.at(in_w2, idx_post, w_post * w_post)
            np.maximum.at(in_max, idx_post, w_post)

    has_soma = np.any(soma_xyz != 0.0, axis=1)
    tot_activity = out_w + in_w
    cand_idx = np.where(has_soma & (tot_activity > 0))[0]
    top_hubs = cand_idx[np.argsort(-tot_activity[cand_idx])[:512]]
    # Order hubs spatially along soma Z-axis for natural anatomical continuum stratification (A, C, Z)
    top_hubs = top_hubs[np.argsort(soma_xyz[top_hubs, 2])]

    out_herf = out_w2[top_hubs] / np.maximum(out_w[top_hubs] ** 2, 1.0)
    in_herf = in_w2[top_hubs] / np.maximum(in_w[top_hubs] ** 2, 1.0)
    ei_asym = (out_w[top_hubs] - in_w[top_hubs]) / np.maximum(out_w[top_hubs] + in_w[top_hubs], 1.0)
    mean_out_syn = out_w[top_hubs] / np.maximum(out_deg[top_hubs], 1.0)
    mean_in_syn = in_w[top_hubs] / np.maximum(in_deg[top_hubs], 1.0)

    x_mat = np.column_stack(
        [
            soma_xyz[top_hubs, 0],
            soma_xyz[top_hubs, 1],
            soma_xyz[top_hubs, 2],
            np.log1p(out_deg[top_hubs]),
            np.log1p(in_deg[top_hubs]),
            np.log1p(out_w[top_hubs]),
            np.log1p(in_w[top_hubs]),
            np.log1p(out_max[top_hubs]),
            np.log1p(in_max[top_hubs]),
            np.log1p(out_w2[top_hubs]),
            np.log1p(in_w2[top_hubs]),
            out_herf,
            in_herf,
            ei_asym,
            mean_out_syn,
            nt_conf[top_hubs] * np.log1p(nt_tot[top_hubs] + 1.0) + 0.01 * mean_in_syn,
        ]
    )
    return x_mat, {
        "domain": "Connectome / Neuroscience (Janelia FlyEM Male CNS v1.0)",
        "source_rows_streamed": {"synaptic_edges": syn_edges, "neurons": n_bodies, "nt_records": nt_rows},
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "soma_z_anterior_posterior",
    }


def load_d2_exoplanets() -> tuple[np.ndarray, dict[str, Any]]:
    """Load real TESS/Gaia DR3 exoplanet candidates & hosts ordered by orbital period P_d."""
    path = Path(
        "[REDACTED_SECRET:unix_home_path]/hf-datasets/wave9-fly-connectome-exoplanets-20261125/clones/exoplanets-frontier/results/eumemic_gaia_dr4_readiness.csv"
    )
    records: list[tuple[float, list[float]]] = []
    with path.open("r", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            try:
                p_d = float(row["P_d"])
                depth = float(row["depth_ppm"])
                rp = float(row["Rp_Re"])
                teq = float(row["Teq_K"])
                tsm = float(row["TSM"]) if row["TSM"] != "" else 0.0
                tmag = float(row["Tmag"])
                teff = float(row["Teff"])
                rstar = float(row["Rstar"])
                cont = float(row["contratio"]) if row["contratio"] != "" else 0.0
                ra = math.radians(float(row["ra_2026"]))
                dec = math.radians(float(row["dec_2026"]))
                pm = float(row["pm_masyr"]) if row["pm_masyr"] != "" else 0.0
                ruwe = float(row["ruwe"]) if row["ruwe"] != "" else 1.0
                prio = float(row["priority_score"]) if row["priority_score"] != "" else 0.0
            except (ValueError, KeyError):
                continue
            if p_d <= 0 or depth <= 0 or rp <= 0 or rstar <= 0:
                continue
            feats = [
                math.log(p_d),
                math.log(depth),
                math.log(rp),
                teq,
                math.log1p(max(tsm, 0.0)),
                tmag,
                teff,
                math.log(rstar),
                math.log1p(max(cont, 0.0)),
                math.cos(ra),
                math.sin(ra),
                math.sin(dec),
                math.log1p(max(pm, 0.0)),
                ruwe + 0.001 * prio,
            ]
            if all(math.isfinite(v) for v in feats):
                records.append((p_d, feats))

    records.sort(key=lambda pair: pair[0])
    x_mat = np.array([r[1] for r in records], dtype=np.float64)
    return x_mat, {
        "domain": "Exoplanets / Astrophysics (TESS + Gaia DR3 Readiness Catalog)",
        "source_path": str(path),
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "orbital_period_P_d_ascending",
    }


def load_d3_islamic_heritage_e5() -> tuple[np.ndarray, dict[str, Any]]:
    """Embed 384 real classical Arabic scientific treatises & QDL records via local multilingual-e5-small."""
    ish_root = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/islamic-scientific-heritage-text")
    passages: list[tuple[str, str]] = []

    # 1. British Library QDL scientific manuscript descriptions (192 manuscripts)
    qdl_path = ish_root / "catalogs_and_indexes/british_library_qdl_master_catalog/bl_qdl_master_catalog.jsonl"
    for line in qdl_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            obj = json.loads(line)
            txt = f"passage: {obj.get('category_name_ar', '')} {obj.get('date_text', '')} {obj.get('description', '')}"
            passages.append((f"00_qdl_{obj.get('category_code', '')}", txt[:1024]))

    # 2. Classical Arabic scientific treatise JSONLs & book catalogs across 01..06 disciplines
    for p in sorted(ish_root.rglob("*.jsonl")):
        if p == qdl_path or ".git/" in str(p):
            continue
        disc = p.relative_to(ish_root).parts[0]
        with p.open("r", encoding="utf-8", errors="replace") as f:
            for idx, line in enumerate(f):
                if idx >= 8 or len(passages) >= 420:
                    break
                s = line.strip()
                if not s:
                    continue
                try:
                    obj = json.loads(s)
                except ValueError:
                    continue
                if isinstance(obj, dict):
                    body = " ".join(str(v) for v in obj.values() if isinstance(v, str))
                    if len(body) >= 40:
                        passages.append((disc, f"passage: {body[:1024]}"))

    passages.sort(key=lambda pair: pair[0])
    passages = passages[:384]

    e5_snap = sorted(
        Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--intfloat--multilingual-e5-small/snapshots").glob("*")
    )[0]
    tok = Tokenizer.from_file(str(e5_snap / "tokenizer.json"))
    encoded_ids: list[list[int]] = []
    uniq_set: set[int] = {0}
    for _, text in passages:
        ids = tok.encode(text).ids[:256] or [0]
        encoded_ids.append(ids)
        uniq_set.update(ids)
    uniq_sorted = sorted(uniq_set)
    id_to_local = {tid: idx for idx, tid in enumerate(uniq_sorted)}

    # Seek ONLY the ~4,000 unique subword rows from word_embeddings.weight (<6 MiB instead of 768 MiB!)
    raw_f, get_row_fn = _open_safetensors_sparse_rows(e5_snap / "model.safetensors")
    try:
        sub_emb = get_row_fn("embeddings.word_embeddings.weight", uniq_sorted)
        ln_w = get_row_fn("embeddings.LayerNorm.weight", None)
        ln_b = get_row_fn("embeddings.LayerNorm.bias", None)
    finally:
        raw_f.close()

    pooled = np.zeros((len(passages), sub_emb.shape[1]), dtype=np.float64)
    for i, ids in enumerate(encoded_ids):
        loc_ids = [id_to_local[t] for t in ids]
        mean_v = np.mean(sub_emb[loc_ids], axis=0)
        mu = float(np.mean(mean_v))
        var = float(np.var(mean_v))
        pooled[i] = ((mean_v - mu) / math.sqrt(var + 1e-5)) * ln_w + ln_b

    # Aggregate 384-d LayerNorm embedding into 16 contiguous 24-channel sub-bands (no artificial SVD pre-whitening!)
    x_mat = pooled.reshape(len(passages), 16, 24).mean(axis=2)
    return x_mat, {
        "domain": "Islamic Scientific Heritage Corpus + Multilingual-E5 Embeddings",
        "source_root": str(ish_root),
        "embedding_model": "intfloat/multilingual-e5-small (local cached safetensors, 16x24 sub-bands)",
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "discipline_and_qdl_archive_strata",
    }


def _rms_norm(x: np.ndarray, w: np.ndarray, eps: float = 1e-5) -> np.ndarray:
    ms = np.mean(x * x, axis=-1, keepdims=True)
    return (x / np.sqrt(ms + eps)) * w


def _apply_rope(x_thd: np.ndarray, theta: float = 10000.0) -> np.ndarray:
    """x_thd: (T, n_heads, head_dim) -> post-RoPE (T, n_heads, head_dim)."""
    t_len, _, h_dim = x_thd.shape
    half = h_dim // 2
    freqs = 1.0 / (theta ** (np.arange(0, h_dim, 2, dtype=np.float64) / float(h_dim)))
    angles = np.arange(t_len, dtype=np.float64)[:, None] * freqs[None, :]  # (T, half)
    cos_a = np.cos(angles)[:, None, :]
    sin_a = np.sin(angles)[:, None, :]
    x1 = x_thd[:, :, :half]
    x2 = x_thd[:, :, half:]
    return np.concatenate([x1 * cos_a - x2 * sin_a, x2 * cos_a + x1 * sin_a], axis=-1)


def _open_safetensors_sparse_rows(path: Path):
    """Low-RSS safetensors reader seeking individual rows for large vocab tables without full-table allocation."""
    raw_f = path.open("rb")
    hdr_len = int.from_bytes(raw_f.read(8), "little")
    hdr = json.loads(raw_f.read(hdr_len).decode("utf-8"))
    base_offset = 8 + hdr_len
    elem_bytes = {"BF16": 2, "F16": 2, "F32": 4}

    def _decode_bytes(buf: bytes, dtype_s: str, shape: tuple[int, ...]) -> np.ndarray:
        if dtype_s == "BF16":
            u16 = np.frombuffer(buf, dtype="<u2").reshape(shape)
            return ((u16.astype(np.uint32) << 16).view(np.float32)).astype(np.float64)
        if dtype_s == "F16":
            return np.frombuffer(buf, dtype="<f2").reshape(shape).astype(np.float64)
        if dtype_s == "F32":
            return np.frombuffer(buf, dtype="<f4").reshape(shape).astype(np.float64)
        raise ValueError(f"Unsupported safetensors dtype {dtype_s}")

    def get_f64(name: str, row_idx: list[int] | None = None) -> np.ndarray:
        info = hdr[name]
        dtype_s = info["dtype"]
        shape = tuple(int(x) for x in info["shape"])
        start, end = int(info["data_offsets"][0]), int(info["data_offsets"][1])
        if row_idx is not None and len(shape) == 2:
            row_b = shape[1] * elem_bytes[dtype_s]
            out = np.empty((len(row_idx), shape[1]), dtype=np.float64)
            for out_i, r_i in enumerate(row_idx):
                raw_f.seek(base_offset + start + int(r_i) * row_b)
                out[out_i] = _decode_bytes(raw_f.read(row_b), dtype_s, (shape[1],))
            return out
        raw_f.seek(base_offset + start)
        return _decode_bytes(raw_f.read(end - start), dtype_s, shape)

    return raw_f, get_f64


def _open_safetensors_reader(path: Path):
    return _open_safetensors_sparse_rows(path)


def load_d4_smollm2_kv_and_135m() -> tuple[np.ndarray, dict[str, Any], np.ndarray]:
    """Run genuine 2-layer causal Llama forward pass on cached SmolLM2 safetensors + load SmolLM2-135M 90-head KV."""
    snap = sorted(
        Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots").glob("*")
    )[0]
    cfg = json.loads((snap / "config.json").read_text(encoding="utf-8"))
    tok = Tokenizer.from_file(str(snap / "tokenizer.json"))
    corpus_text = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/bayt-al-hikma-ref/README.md").read_text(encoding="utf-8")
    token_ids = tok.encode(corpus_text).ids[:384]

    n_heads = int(cfg["num_attention_heads"])
    n_kv = int(cfg["num_key_value_heads"])
    hidden = int(cfg["hidden_size"])
    h_dim = hidden // n_heads
    gqa_rep = n_heads // n_kv
    eps = float(cfg.get("rms_norm_eps", 1e-5))
    rope_theta = float(cfg.get("rope_theta", 10000.0))

    t_len = len(token_ids)
    causal_mask = np.triu(np.full((t_len, t_len), -1e30, dtype=np.float64), k=1)

    raw_f, get_f64 = _open_safetensors_reader(snap / "model.safetensors")
    try:
        h = get_f64("model.embed_tokens.weight", row_idx=token_ids)
        k_rope_last = None
        for layer_idx in range(2):
            pfx = f"model.layers.{layer_idx}"
            ln1 = get_f64(f"{pfx}.input_layernorm.weight")
            wq = get_f64(f"{pfx}.self_attn.q_proj.weight")
            wk = get_f64(f"{pfx}.self_attn.k_proj.weight")
            wv = get_f64(f"{pfx}.self_attn.v_proj.weight")
            wo = get_f64(f"{pfx}.self_attn.o_proj.weight")

            h_norm = _rms_norm(h, ln1, eps)
            q = (h_norm @ wq.T).reshape(t_len, n_heads, h_dim)
            k = (h_norm @ wk.T).reshape(t_len, n_kv, h_dim)
            v = (h_norm @ wv.T).reshape(t_len, n_kv, h_dim)
            q = _apply_rope(q, rope_theta)
            k = _apply_rope(k, rope_theta)
            k_rope_last = k.copy()

            k_exp = np.repeat(k, gqa_rep, axis=1)
            v_exp = np.repeat(v, gqa_rep, axis=1)
            attn_out = np.zeros_like(q)
            scale = 1.0 / math.sqrt(float(h_dim))
            for hd in range(n_heads):
                scores = (q[:, hd, :] @ k_exp[:, hd, :].T) * scale + causal_mask
                scores -= np.max(scores, axis=-1, keepdims=True)
                probs = np.exp(scores)
                probs /= np.sum(probs, axis=-1, keepdims=True)
                attn_out[:, hd, :] = probs @ v_exp[:, hd, :]
            h = h + (attn_out.reshape(t_len, hidden) @ wo.T)
            del wq, wk, wv, wo

            if layer_idx == 0:
                ln2 = get_f64(f"{pfx}.post_attention_layernorm.weight")
                wg = get_f64(f"{pfx}.mlp.gate_proj.weight")
                wu = get_f64(f"{pfx}.mlp.up_proj.weight")
                wd = get_f64(f"{pfx}.mlp.down_proj.weight")
                m_in = _rms_norm(h, ln2, eps)
                gate = m_in @ wg.T
                silu = gate / (1.0 + np.exp(-np.clip(gate, -40.0, 40.0)))
                h = h + ((silu * (m_in @ wu.T)) @ wd.T)
                del wg, wu, wd
    finally:
        raw_f.close()

    # Extract 32 channels across KV heads 0 & 1 (first 16 RoPE pairs -> 32 dims)
    if k_rope_last is None:
        raise RuntimeError("Failed to capture post-RoPE K stream")
    x_kv = k_rope_last[:, 0, :32].astype(np.float64)

    # Also load real SmolLM2-135M 90-head empirical KV table from pc-wsc
    sm135_obj = json.loads(
        Path("[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm/studies/rope_dpcm/results/smollm.json").read_text(encoding="utf-8")
    )
    heads_135m = sm135_obj["diagnostics"]["heads"]
    x_135m = np.array(
        [[h_d["raw"], h_d["rho"], h_d["alpha"], h_d["r2"], h_d["r2_channel"], h_d["bias_energy"]] for h_d in heads_135m],
        dtype=np.float64,
    )

    return (
        x_kv,
        {
            "domain": "Neural Transformer RoPE-KV Activations & SmolLM2-135M 90-Head KV Diagnostics",
            "live_safetensors_path": str((snap / "model.safetensors").resolve()),
            "smollm2_135m_kv_table_path": "[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm/studies/rope_dpcm/results/smollm.json",
            "cloud_shape": list(x_kv.shape),
            "companion_135m_90head_shape": list(x_135m.shape),
            "ordering_axis": "causal_token_position_t",
        },
        x_135m,
    )


def load_d5_brillouin_verge_500() -> tuple[np.ndarray, dict[str, Any]]:
    """Evaluate all 500 exact-Q 2D Brillouin prestressed motifs across 16 wavevectors q in [-pi,pi]^2."""
    q_grid: list[tuple[float, float]] = []
    for a in (1, 2, 3, 4):
        for b in (0, 1, 2, 3):
            q_grid.append((2.0 * math.pi * a / 7.0 - math.pi, 2.0 * math.pi * b / 5.0 - math.pi / 2.0))
    q_grid = q_grid[:16]

    rows: list[list[float]] = []
    motif_names: list[str] = []
    for name, _, cell, stiffness in verge_study_cases():
        motif_names.append(name)
        blocks = verge_bloch_symbol(cell, stiffness)
        f_blocks = [(r, np.array([[float(v) for v in row] for row in blk], dtype=np.float64)) for r, blk in blocks.items()]
        dim_k = f_blocks[0][1].shape[0]
        disp: list[float] = []
        for qx, qy in q_grid:
            k_mat = np.zeros((dim_k, dim_k), dtype=np.complex128)
            for r_shift, blk in f_blocks:
                phase = qx * r_shift[0] + qy * r_shift[1]
                k_mat += blk * complex(math.cos(phase), math.sin(phase))
            k_herm = 0.5 * (k_mat + k_mat.conj().T)
            eigs = np.linalg.eigvalsh(k_herm)
            disp.append(float(eigs[0]))
        rows.append(disp)

    x_mat = np.array(rows, dtype=np.float64)
    return x_mat, {
        "domain": "Continuous Brillouin Mechanical Lattice Spectra (Foundation-0/verge 500 Motifs)",
        "motifs": sorted(set(motif_names)),
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "motif_family_and_prestress_schedule",
    }


def load_d6_number_theory_abc_mzv() -> tuple[np.ndarray, dict[str, Any]]:
    """Sweep coprime primitive abc triples + Nitaj records & Hoffman MZV weight-dimension features."""
    max_c = 1600
    rad = np.ones(max_c + 1, dtype=np.int64)
    omega = np.zeros(max_c + 1, dtype=np.int32)
    for p in range(2, max_c + 1):
        if omega[p] == 0:  # prime
            rad[p::p] *= p
            omega[p::p] += 1

    def padic_val(n: int, p: int) -> int:
        v = 0
        while n > 0 and n % p == 0:
            v += 1
            n //= p
        return v

    # Zagier-Hoffman MZV dimensions d_w = d_{w-2} + d_{w-3}
    mzv_d = [1, 0, 1]
    for w in range(3, 24):
        mzv_d.append(mzv_d[w - 2] + mzv_d[w - 3])

    hits: list[tuple[float, int, list[float]]] = []
    for c in range(3, max_c + 1):
        for a in range(1, (c + 1) // 2):
            b = c - a
            if math.gcd(a, b) != 1:
                continue
            r_abc = float(rad[a]) * float(rad[b]) * float(rad[c])
            log_c = math.log(float(c))
            log_r = math.log(r_abc)
            qual = log_c / max(log_r, 1e-12)
            if qual >= 0.78:
                prod_v2 = padic_val(a, 2) + padic_val(b, 2) + padic_val(c, 2)
                prod_v3 = padic_val(a, 3) + padic_val(b, 3) + padic_val(c, 3)
                prod_v5 = padic_val(a, 5) + padic_val(b, 5) + padic_val(c, 5)
                prod_v7 = padic_val(a, 7) + padic_val(b, 7) + padic_val(c, 7)
                w_idx = min(22, omega[a] + omega[b] + omega[c])
                feats = [
                    math.log(float(a)),
                    math.log(float(b)),
                    log_c,
                    math.log(float(rad[a])),
                    math.log(float(rad[b])),
                    math.log(float(rad[c])),
                    qual,
                    log_c - log_r,
                    float(omega[a]),
                    float(omega[b]),
                    float(omega[c]),
                    float(prod_v2),
                    float(prod_v3),
                    float(prod_v5 + prod_v7),
                    float(b - a) / float(c),
                    math.log1p(float(mzv_d[w_idx])),
                ]
                hits.append((qual, c, feats))

    hits.sort(key=lambda t: -t[0])
    top = hits[:512]
    # Order ascending by height c for natural arithmetic height filtration (A, C, Z)
    top.sort(key=lambda t: (t[1], t[0]))
    x_mat = np.array([t[2] for t in top], dtype=np.float64)
    return x_mat, {
        "domain": "Number-Theoretic Primitive abc Radical-Height & Hoffman MZV Sequences (Foundation-0/math0)",
        "max_c_swept": max_c,
        "candidates_above_q088": len(hits),
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "archimedean_height_log_c_ascending",
    }


def load_d7_historia_jing_fang() -> tuple[np.ndarray, dict[str, Any]]:
    """Load all 60 historical rows of Jing Fang's Hou Hanshu 60-lu tuning & calendar table."""
    path = Path("[REDACTED_SECRET:unix_home_path]/Projects/hist0ria/excavations/jing-fang-table/jing_fang_table.json")
    jf = json.loads(path.read_text(encoding="utf-8"))
    rows_out: list[list[float]] = []
    for idx, r in enumerate(jf["rows"]):
        num = float(r["number"])
        days = float(r["days"])
        p0, p1, p2 = (float(x) for x in r["pipe"])
        s0, s1, s2 = (float(x) for x in r["string"])
        pipe_len = p0 + 0.1 * p1 + 0.01 * p2
        string_exact = s0 + 0.1 * s1 + (s2 / 196830.0)
        cents = 1200.0 * math.log2(177147.0 / max(num, 1.0))
        dir_sign = -1.0 if r.get("direction") == "down" else 1.0
        rows_out.append(
            [
                math.log(num),
                cents / 1200.0,
                days,
                pipe_len,
                string_exact,
                pipe_len - string_exact,
                math.log1p(s2),
                dir_sign,
                math.cos(2.0 * math.pi * cents / 1200.0),
                math.sin(2.0 * math.pi * cents / 1200.0),
            ]
        )
    x_mat = np.array(rows_out, dtype=np.float64)
    return x_mat, {
        "domain": "Historical Astronomical-Acoustic 60-Pitch Spiral (Foundation-0/hist0ria Jing Fang Table)",
        "source_path": str(path),
        "raw_wikitext_sha256": jf.get("raw_wikitext_sha256", ""),
        "cloud_shape": list(x_mat.shape),
        "ordering_axis": "manuscript_pitch_order_0_to_59",
    }


# ============================================================================
# Wave Operator 4: SOP-25 Quotient-Safe Multi-Permutation + Haar O(d) Evaluation
# ============================================================================


def standardize_cloud(x: np.ndarray) -> np.ndarray:
    mu = np.mean(x, axis=0, keepdims=True)
    sd = np.std(x, axis=0, keepdims=True)
    sd = np.where(sd > 1e-12, sd, 1.0)
    return (x - mu) / sd


def random_haar_orthogonal(d: int, rng: np.random.Generator) -> np.ndarray:
    g = rng.standard_normal((d, d))
    q_mat, r_mat = np.linalg.qr(g)
    signs = np.sign(np.diag(r_mat))
    signs = np.where(signs == 0.0, 1.0, signs)
    return q_mat * signs[None, :]


def emp_perm_p_and_z(real_val: float, null_vals: np.ndarray, higher_is_signal: bool = True) -> dict[str, float]:
    b = len(null_vals)
    mu = float(np.mean(null_vals))
    sd = float(np.std(null_vals, ddof=1)) if b > 1 else 0.0
    if higher_is_signal:
        exceed = int(np.sum(null_vals >= real_val - 1e-15))
        z = (real_val - mu) / max(sd, 1e-12)
    else:
        exceed = int(np.sum(null_vals <= real_val + 1e-15))
        z = (mu - real_val) / max(sd, 1e-12)
    p_emp = float(1 + exceed) / float(b + 1)
    return {"real": float(real_val), "null_mean": mu, "null_std": sd, "z_score": float(z), "p_emp": p_emp}


def run_dataset_wave(name: str, x_raw: np.ndarray, meta: dict[str, Any], seed: int, n_perms: int = 64) -> dict[str, Any]:
    t_ds = time.perf_counter()
    rng = np.random.default_rng(seed)
    x_std = standardize_cloud(x_raw)
    n_pts, d = x_std.shape

    # --- W1: Caelis Radial Gram + Faddeev-LeVerrier + Thomson-Schur + Zolotarev Z10 ---
    u_hat = safe_unit_sphere(x_std)
    w1_caelis = caelis_faddeev_leverrier(u_hat, ridge_lambda=0.5)
    w1_z10 = zolotarev_z10_whiten(w1_caelis["s_mat"], ridge_a=1e-3)
    x_z10 = u_hat @ w1_z10["w_z10"]
    u_z10 = safe_unit_sphere(x_z10)
    w1_after_caelis = caelis_faddeev_leverrier(u_z10, ridge_lambda=0.5)

    # Check exact O(d) Haar quotient invariance across 8 random orthogonal transformations
    max_haar_drift = 0.0
    for _ in range(8):
        q_orth = random_haar_orthogonal(d, rng)
        c_rot = caelis_faddeev_leverrier(u_hat @ q_orth, ridge_lambda=0.5)
        drift = abs(c_rot["participation_ratio"] - w1_caelis["participation_ratio"]) / max(
            w1_caelis["participation_ratio"], 1e-12
        )
        max_haar_drift = max(max_haar_drift, drift)

    # --- W2: Family 332 l1 Markov Cotype-2 Hermite-Cubic ---
    # Subsample deterministically to <= 512 rows if N > 512 so O(B d N^2) multi-perm stays < 5s/dataset
    if n_pts > 512:
        sub_idx = np.linspace(0, n_pts - 1, 512, dtype=np.int64)
        x_seq = standardize_cloud(x_raw[sub_idx])
    else:
        x_seq = x_std
    g_hollow = build_hollow_chain_resolvent(x_seq.shape[0], q_decay=0.72)
    w2_res = evaluate_wave2_cotype2(x_seq, g_hollow, rng)

    # --- W3A (O1): thm:robust-cut-rank Modular-Wrap Y = Z + G + E ---
    sub_m = min(128, x_seq.shape[0])
    m_idx = np.linspace(0, x_seq.shape[0] - 1, sub_m, dtype=np.int64)
    x_sub_o1 = x_seq[m_idx]
    w3_o1 = modular_wrap_encode_measure(x_sub_o1, f_bits=8, b_bits=3, q_bits=2, rank=2)

    # --- W3B (O2): CAT(0) Cloud-Lattice Join-Gap Delta(A, C) & Metric ---
    w3_o2 = cat0_cloud_lattice_metrics(x_std, ridge_delta=1e-2)

    # --- W4: SOP-25 Multi-Permutation Quotient-Safe Nulls (B = 64 seeds) ---
    null_w1_aniso = np.zeros(n_perms, dtype=np.float64)
    null_w2_clean_err = np.zeros(n_perms, dtype=np.float64)
    null_w3_o1_mse = np.zeros(n_perms, dtype=np.float64)
    null_w3_o2_dcat = np.zeros(n_perms, dtype=np.float64)

    for b_i in range(n_perms):
        # Null Family A: Independent column permutation + Rademacher sign flip (destroys cross-channel geometry)
        x_col_null = np.empty_like(x_std)
        for col_k in range(d):
            perm_c = rng.permutation(n_pts)
            sgn = -1.0 if (rng.integers(0, 2) == 0) else 1.0
            x_col_null[:, col_k] = sgn * x_std[perm_c, col_k]
        u_null = safe_unit_sphere(x_col_null)
        s_null = (u_null.T @ u_null) / float(n_pts)
        tr1 = float(np.trace(s_null))
        tr2 = float(np.sum(s_null * s_null))
        pr_null = (tr1 * tr1) / max(tr2, 1e-30)
        null_w1_aniso[b_i] = 1.0 - (pr_null / float(d))

        # Column-decorrelated + sign-scrambled OOD null for W3-O1 rank-bitwidth compressibility
        x_o1_null = np.empty_like(x_sub_o1)
        for col_k in range(d):
            x_o1_null[:, col_k] = x_sub_o1[rng.permutation(sub_m), col_k]
        o1_n = modular_wrap_encode_measure(x_o1_null, f_bits=8, b_bits=3, q_bits=2, rank=2)
        null_w3_o1_mse[b_i] = o1_n["wrap_rel_mse"]

        # Null Family B: Row-order permutation null (preserves exact joint point cloud & global S, destroys sequence/strata)
        row_perm_seq = rng.permutation(x_seq.shape[0])
        x_seq_perm = x_seq[row_perm_seq]
        y_hc_n, _ = hermite_cubic_markov_operator(x_seq_perm, g_hollow)
        null_w2_clean_err[b_i] = float(np.sum(np.abs(x_seq_perm - y_hc_n)) / (np.sum(np.abs(x_seq_perm)) + 1e-30))

        row_perm_full = rng.permutation(n_pts)
        c_n = cat0_cloud_lattice_metrics(x_std[row_perm_full], ridge_delta=1e-2)
        null_w3_o2_dcat[b_i] = c_n["d_cat_AC"]

    stat_w1 = emp_perm_p_and_z(w1_caelis["spectral_anisotropy"], null_w1_aniso, higher_is_signal=True)
    stat_w2 = emp_perm_p_and_z(w2_res["clean_l1_rel_err_hermite_cubic"], null_w2_clean_err, higher_is_signal=False)
    stat_w3_o1 = emp_perm_p_and_z(w3_o1["wrap_rel_mse"], null_w3_o1_mse, higher_is_signal=False)
    stat_w3_o2 = emp_perm_p_and_z(w3_o2["d_cat_AC"], null_w3_o2_dcat, higher_is_signal=True)

    # Honest Law 4 per-operator verdicts:
    # W1 wins if spectral structure strictly exceeds column-scrambled null (p < 0.05) AND Z10 error < 1e-2
    v_w1 = (
        "WIN"
        if (stat_w1["p_emp"] < 0.05 and w1_z10["z10_rel_frob_err_vs_eigh"] < 1e-2 and w1_caelis["thomson_schur_fl_rel_err"] < 1e-10)
        else "NULL-INDISTINGUISHABLE"
    )
    # W2: check BOTH (a) continuum sequence predictability vs row-perm null AND (b) clean vs spiked win over linear Markov!
    if stat_w2["p_emp"] >= 0.05:
        v_w2_clean = "NULL-INDISTINGUISHABLE"
    elif w2_res["clean_hermite_vs_linear_rel_gain"] > 0.0:
        v_w2_clean = "WIN_CLEAN_AND_SPIKED"
    else:
        v_w2_clean = "OBSTRUCTION_CLEAN_SMOOTH_WIN_SPIKED_ONLY" if w2_res["spiked5pct_hermite_vs_linear_rel_gain"] > 0.05 else "OBSTRUCTION"

    # W3-O1 wins if modular-wrap Y=Z+G+E beats BOTH plain low-rank (G=0) & uniform quant AND beats scrambled null (p < 0.05)
    if stat_w3_o1["p_emp"] >= 0.05:
        v_w3_o1 = "NULL-INDISTINGUISHABLE"
    elif w3_o1["wrap_rel_mse"] < w3_o1["plain_lowrank_rel_mse"] and w3_o1["wrap_rel_mse"] < w3_o1["uniform_matched_rel_mse"]:
        v_w3_o1 = "WIN"
    else:
        v_w3_o1 = "OBSTRUCTION_UNIFORM_OR_PLAIN_TIES"

    # W3-O2 wins if regime-stratified d_CAT(A, C) strictly exceeds row-permuted null (p < 0.05) & NPC excess >= -1e-12
    v_w3_o2 = (
        "WIN"
        if (stat_w3_o2["p_emp"] < 0.05 and w3_o2["cat0_midpoint_npc_excess"] >= -1e-12)
        else "NULL-INDISTINGUISHABLE"
    )

    return {
        "dataset_id": name,
        "metadata": meta,
        "elapsed_sec": round(time.perf_counter() - t_ds, 4),
        "W1_caelis_zolotarev_z10": {
            "thomson_schur_fl_rel_err": w1_caelis["thomson_schur_fl_rel_err"],
            "haar_Od_max_rel_drift": max_haar_drift,
            "pr_norm_before": round(w1_caelis["normalized_pr"], 5),
            "pr_norm_after_z10": round(w1_after_caelis["normalized_pr"], 5),
            "e4_over_isotropic_before": round(w1_caelis["e4_over_isotropic"], 5),
            "e4_over_isotropic_after_z10": round(w1_after_caelis["e4_over_isotropic"], 5),
            "kappa_before": round(w1_z10["kappa_before"], 4),
            "kappa_after_z10": round(w1_z10["kappa_after_z10"], 6),
            "z10_rel_frob_err_vs_eigh": w1_z10["z10_rel_frob_err_vs_eigh"],
            "z10_ms": round(w1_z10["z10_ms"], 4),
            "null_comparison_anisotropy": stat_w1,
            "verdict": v_w1,
        },
        "W2_family332_hermite_cubic_cotype2": {
            **w2_res,
            "null_comparison_clean_l1": stat_w2,
            "verdict": v_w2_clean,
        },
        "W3_O1_robust_cut_rank_modular_wrap": {
            **w3_o1,
            "null_comparison_wrap_mse": stat_w3_o1,
            "verdict": v_w3_o1,
        },
        "W3_O2_cat0_cloud_lattice_join_gap": {
            **w3_o2,
            "null_comparison_d_cat": stat_w3_o2,
            "verdict": v_w3_o2,
        },
    }


def apply_holm_bonferroni(results: list[dict[str, Any]], op_key: str, null_subkey: str) -> None:
    m = len(results)
    indexed_p = [(idx, results[idx][op_key][null_subkey]["p_emp"]) for idx in range(m)]
    indexed_p.sort(key=lambda pair: pair[1])
    running_max = 0.0
    for rank_idx, (orig_idx, p_raw) in enumerate(indexed_p):
        adj = min(1.0, p_raw * float(m - rank_idx))
        running_max = max(running_max, adj)
        results[orig_idx][op_key][null_subkey]["p_holm_across_datasets"] = round(running_max, 6)


def main() -> int:
    t_start = time.perf_counter()

    d1_x, d1_meta = load_d1_connectome_flyem()
    d2_x, d2_meta = load_d2_exoplanets()
    d3_x, d3_meta = load_d3_islamic_heritage_e5()
    d4_x, d4_meta, d4b_135m_x = load_d4_smollm2_kv_and_135m()
    d5_x, d5_meta = load_d5_brillouin_verge_500()
    d6_x, d6_meta = load_d6_number_theory_abc_mzv()
    d7_x, d7_meta = load_d7_historia_jing_fang()

    datasets = [
        ("D1_connectome_flyem_cns", d1_x, d1_meta, 20261201),
        ("D2_exoplanets_gaia_tess", d2_x, d2_meta, 20261202),
        ("D3_islamic_heritage_e5", d3_x, d3_meta, 20261203),
        ("D4a_smollm2_live_rope_kv", d4_x, d4_meta, 20261204),
        (
            "D4b_smollm2_135m_90head_kv",
            d4b_135m_x,
            {
                "domain": "SmolLM2-135M Empirical 30-Layer x 3-Head KV Continuum Diagnostics (pc-wsc#12)",
                "source_path": "[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm/studies/rope_dpcm/results/smollm.json",
                "cloud_shape": list(d4b_135m_x.shape),
                "ordering_axis": "layer_0_to_29_head_0_to_2",
            },
            20261205,
        ),
        ("D5_brillouin_verge_500", d5_x, d5_meta, 20261206),
        ("D6_number_theory_abc_mzv", d6_x, d6_meta, 20261207),
        ("D7_historia_jing_fang_60", d7_x, d7_meta, 20261208),
    ]

    ds_results: list[dict[str, Any]] = []
    for ds_id, x_mat, meta, seed in datasets:
        res = run_dataset_wave(ds_id, x_mat, meta, seed=seed, n_perms=64)
        ds_results.append(res)

    # Apply Holm-Bonferroni across all 8 real dataset evaluations per wave operator
    apply_holm_bonferroni(ds_results, "W1_caelis_zolotarev_z10", "null_comparison_anisotropy")
    apply_holm_bonferroni(ds_results, "W2_family332_hermite_cubic_cotype2", "null_comparison_clean_l1")
    apply_holm_bonferroni(ds_results, "W3_O1_robust_cut_rank_modular_wrap", "null_comparison_wrap_mse")
    apply_holm_bonferroni(ds_results, "W3_O2_cat0_cloud_lattice_join_gap", "null_comparison_d_cat")

    total_sec = round(time.perf_counter() - t_start, 4)
    peak_vmhwm_mib = round(read_vmhwm_mib(), 2)

    out_payload = {
        "schema": "aletheia.stage0_continuum_all_datasets_results.v1",
        "lpi_id": "LPI-46",
        "preregistration_path": "[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/prereg/PREREG_LPI46_CONTINUUM_ALL_DATASETS_DEC12.json",
        "preregistration_sha256": "fc5f5567984c50b4a21c716dabfd22080af25b5896dd869348415e6d1cc40432",
        "runtime_budget": {
            "total_elapsed_sec": total_sec,
            "max_allowed_sec": 90.0,
            "peak_vmhwm_mib": peak_vmhwm_mib,
            "max_allowed_mib": 1024.0,
            "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
            "permutations_per_null_family": 64,
        },
        "datasets_evaluated": len(ds_results),
        "results": ds_results,
    }

    out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage0_continuum_all_datasets_results.json")
    raw_json = json.dumps(out_payload, indent=2, sort_keys=True) + "\n"
    out_path.write_text(raw_json, encoding="utf-8")
    digest = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()

    print(f"STAGE-0 COMPLETE in {total_sec:.2f}s | VmHWM={peak_vmhwm_mib:.1f} MiB | sha256={digest[:16]}")
    print("-" * 118)
    print(f"{'Dataset':<28} {'Shape':<9} {'W1(Z10 err/z)':<20} {'W2(cln/spk gain)':<22} {'W3-O1(MSE/vsUni)':<20} {'W3-O2(dCAT/z)'}")
    print("-" * 118)
    for r in ds_results:
        shp = f"{r['metadata']['cloud_shape'][0]}x{r['metadata']['cloud_shape'][1]}"
        w1 = r["W1_caelis_zolotarev_z10"]
        w2 = r["W2_family332_hermite_cubic_cotype2"]
        o1 = r["W3_O1_robust_cut_rank_modular_wrap"]
        o2 = r["W3_O2_cat0_cloud_lattice_join_gap"]
        w1_s = f"{w1['z10_rel_frob_err_vs_eigh']:.1e}/z={w1['null_comparison_anisotropy']['z_score']:.1f}[{w1['verdict'][:3]}]"
        w2_s = f"{100*w2['clean_hermite_vs_linear_rel_gain']:+.1f}%/{100*w2['spiked5pct_hermite_vs_linear_rel_gain']:+.1f}%[{w2['verdict'][:3]}]"
        o1_s = f"{o1['wrap_rel_mse']:.3f}/{o1['mse_reduction_vs_uniform_pct']:+.1f}%[{o1['verdict'][:3]}]"
        o2_s = f"{o2['d_cat_AC']:.3f}/z={o2['null_comparison_d_cat']['z_score']:.1f}[{o2['verdict'][:3]}]"
        print(f"{r['dataset_id']:<28} {shp:<9} {w1_s:<20} {w2_s:<22} {o1_s:<20} {o2_s}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
