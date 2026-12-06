#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-MATH2STAT-WSP-V1: Empirical Runner (Tier 1 Synthetic + Tier 2 Live Offline Qwen2.5-0.5B).

Implements all three preregistered empirical protocols without shared code with
math2stat_oracle.py:
  - H-M2S-1 (Tier 1 Synthetic): Gauge-Aligned Benign-Nullspace Compilation (M3)
    vs Base (M0), Unaligned Graft (M1), Unconstrained Regression (M2), and
    Matched-Norm Random Null (M4) across 3 exact mathematical operators
    (mod7_fourier_add, lin_recurrence_fib, parity_carry_walsh) + Spectral Overlap
    Pareto sweep rho in {0.0, 0.25, 0.5, 0.75, 1.0}.
  - H-M2S-2 (Tier 1 Synthetic & Tier 2 Live Offline Qwen/Qwen2.5-0.5B):
    One-Shot Closed-Form Verifier-Covariance Compilation
      Delta W* = (G_benign + lambda G_fail + alpha I)^(-1) (C_+ - gamma C_-)
    using ONLY discrete PASS/FAIL verifier outcomes on model top-K candidates
    (ZERO backprop, ZERO test_eval peeking, ZERO ground-truth answer smuggling
    on failing candidates), vs M0 Base, M6_shuf Shuffled-Verifier Null,
    M7_benign_only Verifier-Blind Null, plus hybrid M5_hybrid vs M0_gd1,
    internal layers[23].mlp.down_proj diagnostic, and SiliGoedel-Qwen4 transfer
    diagnostics (effective rank, subspace overlap, Ledoit-Wolf shrinkage sweep).
  - H-M2S-3 (Tier 1 Synthetic): Statistical-Rank Obstruction Law (N_cal < r=16
    phase transition) with strictly cal-only spectral rank/condition certificate.
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os
import pathlib
import resource
import sys
from typing import Any

import numpy as np


STUDY_DIR = pathlib.Path(__file__).resolve().parent
PREREG_PATH = STUDY_DIR / "prereg_math2stat_wsp_v1.json"


class RunnerError(RuntimeError):
    """Fail-closed runner error with stable semantic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise RunnerError(code, message)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def finite_float(val: float, name: str) -> float:
    f = float(val)
    if not math.isfinite(f):
        raise RunnerError("NONFINITE_METRIC", f"Non-finite metric {name}: {val!r}")
    if f == 0.0:
        return 0.0
    return f


def round_metric(val: float, digits: int = 8) -> float:
    f = finite_float(val, "metric")
    r = round(f, digits)
    return 0.0 if r == 0.0 else r


def get_peak_rss_mib() -> float:
    """Measure process peak RSS in MiB via Linux /proc/self/status VmHWM + rusage."""
    ru_mib = float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0
    hwm_mib = ru_mib
    status_path = pathlib.Path("/proc/self/status")
    if status_path.exists():
        for line in status_path.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    hwm_mib = float(int(parts[1])) / 1024.0
                    break
    return round_metric(max(ru_mib, hwm_mib), 4)


def _reject_const(s: str) -> Any:
    raise RunnerError("JSON_NONFINITE", f"Disallowed non-finite JSON constant: {s!r}")


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise RunnerError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def load_prereg(path: pathlib.Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    data = json.loads(raw, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)
    require_ok(isinstance(data, dict) and data["study_id"] == "EXP-MATH2STAT-WSP-V1",
               "PREREG_INVALID", "Invalid preregistration JSON")
    return data


def _softmax_rows(logits: np.ndarray) -> np.ndarray:
    shifted = logits - np.max(logits, axis=1, keepdims=True)
    ex = np.exp(shifted)
    return ex / np.sum(ex, axis=1, keepdims=True)


def _logsumexp_rows(logits: np.ndarray) -> np.ndarray:
    m = np.max(logits, axis=1, keepdims=True)
    return (m + np.log(np.sum(np.exp(logits - m), axis=1, keepdims=True))).reshape(-1)


def _benign_kl_and_ppl_ratio(
    base_logits: np.ndarray,
    edit_logits: np.ndarray,
    benign_targets: np.ndarray,
) -> tuple[float, float, float, float]:
    lse0 = _logsumexp_rows(base_logits)
    lse1 = _logsumexp_rows(edit_logits)
    logp0 = base_logits - lse0[:, None]
    logp1 = edit_logits - lse1[:, None]
    p0 = np.exp(logp0)
    kl = float(np.mean(np.sum(p0 * (logp0 - logp1), axis=1)))
    idx = np.arange(base_logits.shape[0])
    nll0 = float(-np.mean(logp0[idx, benign_targets]))
    nll1 = float(-np.mean(logp1[idx, benign_targets]))
    ppl0 = math.exp(nll0)
    ppl1 = math.exp(nll1)
    return kl, ppl1 / ppl0, ppl0, ppl1


def _effective_rank_and_pr(svals: np.ndarray) -> tuple[float, float]:
    pos = svals[svals > 1e-12]
    if pos.size == 0:
        return 0.0, 0.0
    p = pos / np.sum(pos)
    ent = float(-np.sum(p * np.log(p)))
    erank = math.exp(ent)
    pr = float((np.sum(pos) ** 2) / np.sum(pos ** 2))
    return erank, pr


def _ledoit_wolf_oracle_tau(X: np.ndarray) -> float:
    """Analytical Ledoit-Wolf shrinkage intensity toward scaled identity (OAS / LW formula)."""
    n, d = X.shape
    if n <= 1:
        return 1.0
    S = (X.T @ X) / float(n)
    tr_s = float(np.trace(S))
    mu = tr_s / float(d)
    if mu <= 1e-15:
        return 1.0
    F = mu * np.eye(d, dtype=np.float64)
    delta_sq = float(np.sum((S - F) ** 2))
    if delta_sq <= 1e-15:
        return 0.0
    # Sample estimate of E[||x_i x_i^T - S||_F^2] / n
    norms_sq = np.sum(X * X, axis=1)
    term1 = float(np.mean(norms_sq ** 2))
    term2 = float(np.sum(S * S))
    beta_sq = max(0.0, (term1 - term2) / float(n))
    tau = min(1.0, max(0.0, beta_sq / delta_sq))
    return tau


# =============================================================================
# TIER 1: H-M2S-1 (Gauge-Aligned Benign-Nullspace Algebraic Weight Compilation)
# =============================================================================

def _build_exact_math_operator(
    op_name: str,
    rng: np.random.Generator,
    n_cal: int,
    n_eval: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, str]:
    """Return (T_math [k_out, k_in], Psi_cal [n_cal, k_in], y_cal, Psi_eval [n_eval, k_in], y_eval, eval_kind)."""
    if op_name == "mod7_fourier_add":
        p = 7
        # 7D real Fourier basis on Z_7: [1, cos(2pi*1*s/7), sin(2pi*1*s/7), ..., sin(2pi*3*s/7)]
        # Layer-1 computes character product chi_k(a)*chi_k(b) = chi_k(a+b); T_math is exact IDFT -> 6 * e_{(a+b) mod 7}
        F_mat = np.zeros((p, p), dtype=np.float64)
        for s in range(p):
            F_mat[s, 0] = 1.0 / math.sqrt(float(p))
            for k in range(1, 4):
                ang = 2.0 * math.pi * float(k * s) / float(p)
                F_mat[s, 2 * k - 1] = math.sqrt(2.0 / float(p)) * math.cos(ang)
                F_mat[s, 2 * k] = math.sqrt(2.0 / float(p)) * math.sin(ang)
        # F_mat is orthogonal: F_mat @ F_mat.T = I_7. Exact IDFT operator T_math = 6.0 * F_mat
        T_math = 6.0 * F_mat  # (7, 7)

        def sample_pairs(n: int) -> tuple[np.ndarray, np.ndarray]:
            a = rng.integers(0, p, size=n)
            b = rng.integers(0, p, size=n)
            s = (a + b) % p
            # Build character products from individual cos/sin(a) and cos/sin(b)
            psi = np.zeros((n, p), dtype=np.float64)
            psi[:, 0] = 1.0 / math.sqrt(float(p))
            for k in range(1, 4):
                aa = 2.0 * math.pi * float(k) * a / float(p)
                bb = 2.0 * math.pi * float(k) * b / float(p)
                psi[:, 2 * k - 1] = math.sqrt(2.0 / float(p)) * (np.cos(aa) * np.cos(bb) - np.sin(aa) * np.sin(bb))
                psi[:, 2 * k] = math.sqrt(2.0 / float(p)) * (np.sin(aa) * np.cos(bb) + np.cos(aa) * np.sin(bb))
            return psi, s

        psi_cal, y_cal = sample_pairs(n_cal)
        psi_eval, y_eval = sample_pairs(n_eval)
        return T_math, psi_cal, y_cal, psi_eval, y_eval, "argmax_class"

    if op_name == "lin_recurrence_fib":
        # Exact 8D integer linear recurrence operator:
        # input state u = [x_0, x_1, u_0, u_1, u_2, u_3, u_4, u_5] in {-2..2}^8
        # recurrence: x_{t+2} = x_{t+1} + x_t + u_t for t = 0..5 -> output [x_2..x_7, x_2-x_1, x_7-x_6]
        k = 8
        T_math = np.zeros((k, k), dtype=np.float64)
        # x_2 = x_0 + x_1 + u_0
        # Compute exact transition rows symbolically via basis evaluation
        for j in range(k):
            e = np.zeros(k, dtype=np.float64)
            e[j] = 1.0
            seq = [e[0], e[1]]
            for t in range(6):
                seq.append(seq[-1] + seq[-2] + e[2 + t])
            # Normalize step rows moderately so output integers stay well-scaled
            out_vec = np.array([
                seq[2],
                seq[3],
                seq[4],
                seq[5],
                seq[2] - seq[1],
                seq[3] - seq[2],
                seq[4] - seq[3],
                seq[5] - seq[4],
            ], dtype=np.float64)
            T_math[:, j] = out_vec

        def sample_rec(n: int) -> tuple[np.ndarray, np.ndarray]:
            U = rng.integers(-2, 3, size=(n, k)).astype(np.float64)
            Y = U @ T_math.T
            return U, Y

        psi_cal, y_cal = sample_rec(n_cal)
        psi_eval, y_eval = sample_rec(n_eval)
        return T_math, psi_cal, y_cal, psi_eval, y_eval, "exact_int_vec"

    if op_name == "parity_carry_walsh":
        # Exact 4-bit binary parity-carry operator via 16D Walsh-Hadamard basis -> 5-class Hamming sum (sum + carry bits)
        k_in = 16
        k_out = 5
        # Build all 16 4-bit patterns and their 16 Walsh-Hadamard basis vectors (orthogonal!)
        bits = np.array([[(m >> b) & 1 for b in range(4)] for m in range(16)], dtype=np.int64)
        signs = 1.0 - 2.0 * bits.astype(np.float64)  # +1 for 0, -1 for 1
        W_mat = np.zeros((16, 16), dtype=np.float64)
        for m in range(16):
            for mask in range(16):
                val = 1.0
                for b in range(4):
                    if (mask >> b) & 1:
                        val *= signs[m, b]
                W_mat[m, mask] = val / 4.0  # orthonormal: W_mat @ W_mat.T = I_16
        # Target 5-class logits (Hamming weight in {0..4}, encodes exact sum bit & carry bits)
        Y_all = np.zeros((16, k_out), dtype=np.float64)
        labels_all = np.sum(bits, axis=1)
        for m in range(16):
            Y_all[m, labels_all[m]] = 6.0
        # Exact Walsh-Hadamard inverse compiler: T_math @ W_mat[m] = Y_all[m]
        T_math = Y_all.T @ W_mat  # (5, 16)

        def sample_bits(n: int) -> tuple[np.ndarray, np.ndarray]:
            idx = rng.integers(0, 16, size=n)
            return W_mat[idx].copy(), labels_all[idx].copy()

        psi_cal, y_cal = sample_bits(n_cal)
        psi_eval, y_eval = sample_bits(n_eval)
        return T_math, psi_cal, y_cal, psi_eval, y_eval, "argmax_class"

    raise RunnerError("UNKNOWN_OP", f"Unknown synthetic operator: {op_name}")


def run_tier1_h_m2s_1(cfg: dict[str, Any]) -> dict[str, Any]:
    """H-M2S-1: Gauge-Aligned Benign-Nullspace Compilation + Spectral Overlap Pareto Sweep."""
    seed = int(cfg["seed"])
    d_in = int(cfg["d_in"])
    d_out = int(cfg["d_out"])
    r_b = int(cfg["r_benign"])
    n_b_cal = int(cfg["n_benign_cal"])
    n_b_eval = int(cfg["n_benign_eval"])
    n_m_cal = int(cfg["n_math_cal"])
    n_m_eval = int(cfg["n_math_eval"])
    sigma_ctx = float(cfg["benign_context_sigma"])
    rand_seeds = [int(s) for s in cfg["rand_seeds"]]
    operators = list(cfg["operators"])
    overlap_rhos = [float(r) for r in cfg["overlap_sweep_rhos"]]

    rng = np.random.default_rng(seed)
    Q_in, _ = np.linalg.qr(rng.standard_normal((d_in, d_in)))
    Q_out, _ = np.linalg.qr(rng.standard_normal((d_out, d_out)))
    U_b_in = Q_in[:, :r_b]
    U_m_in = Q_in[:, r_b:]
    U_b_out = Q_out[:, :r_b]
    U_m_out = Q_out[:, r_b:]

    # Base model W0: structured linear map on benign subspace S_b -> S_b_out, random uncompiled on math subspace
    B_map = rng.standard_normal((r_b, r_b)) * (1.8 / math.sqrt(float(r_b)))
    M_rand0 = rng.standard_normal((d_out - r_b, d_in - r_b)) * (0.35 / math.sqrt(float(d_in - r_b)))
    W0 = U_b_out @ B_map @ U_b_in.T + U_m_out @ M_rand0 @ U_m_in.T

    # Benign 10-class readout head acting strictly on U_b_out
    C_benign = rng.standard_normal((10, r_b)) * (2.5 / math.sqrt(float(r_b))) @ U_b_out.T

    # Benign cal & eval datasets (strictly disjoint)
    X_b_cal = rng.standard_normal((n_b_cal, r_b)) @ U_b_in.T
    X_b_eval = rng.standard_normal((n_b_eval, r_b)) @ U_b_in.T
    base_b_logits = (X_b_eval @ W0.T) @ C_benign.T
    benign_eval_targets = np.argmax(base_b_logits, axis=1)

    # Empirical benign Gram & nullspace projector estimated STRICTLY from benign_cal
    G_b_hat = (X_b_cal.T @ X_b_cal) / float(n_b_cal)
    eigvals, eigvecs = np.linalg.eigh(G_b_hat)
    tol = 1e-8 * float(np.max(eigvals))
    null_mask = eigvals <= tol
    V_null = eigvecs[:, null_mask]
    P_null_hat = V_null @ V_null.T
    est_null_dim = int(np.sum(null_mask))

    op_results: dict[str, Any] = {}
    for op_idx, op_name in enumerate(operators):
        op_rng = np.random.default_rng(seed + 1000 * (op_idx + 1))
        T_math, psi_cal, y_cal, psi_eval, y_eval, eval_kind = _build_exact_math_operator(
            op_name, op_rng, n_m_cal, n_m_eval
        )
        k_out, k_in = T_math.shape
        # Orthonormal gauge frames embedded inside non-conflicting math subspace
        Phi_in = U_m_in[:, :k_in]
        Phi_in_pinv = Phi_in.T  # exact since orthonormal columns
        Phi_out = U_m_out[:, :k_out]
        Phi_out_pinv = Phi_out.T

        # Realistic math inputs contain ambient benign prompt context: x = Phi_in psi + sigma_ctx x_b
        X_ctx_cal = op_rng.standard_normal((n_m_cal, r_b)) @ U_b_in.T
        X_ctx_eval = op_rng.standard_normal((n_m_eval, r_b)) @ U_b_in.T
        X_m_cal = psi_cal @ Phi_in.T + sigma_ctx * X_ctx_cal
        X_m_eval = psi_eval @ Phi_in.T + sigma_ctx * X_ctx_eval

        # Residual algebraic target delta T_math on math gauge
        delta_T = T_math - (Phi_out_pinv @ W0 @ Phi_in)

        # M0: Base
        dW_m0 = np.zeros((d_out, d_in), dtype=np.float64)

        # M1: Unaligned algebraic graft (random orthogonal gauge misalignment Q_mis != I)
        Q_mis, _ = np.linalg.qr(op_rng.standard_normal((d_in, d_in)))
        Phi_in_mis = Q_mis @ Phi_in
        dW_m1 = Phi_out @ delta_T @ Phi_in_mis.T

        # M2: Unconstrained OLS regression on ambient-mixed calibration pairs (X_m_cal -> target Phi_out T_math psi_cal)
        Y_m_cal_target = (psi_cal @ T_math.T) @ Phi_out.T
        Y_m_cal_resid = Y_m_cal_target - (X_m_cal @ W0.T)
        # Unconstrained minimum-norm least squares solution
        dW_m2 = (np.linalg.pinv(X_m_cal, rcond=1e-6) @ Y_m_cal_resid).T

        # M3: Gauge-Aligned Benign-Nullspace Compiled (ours)
        dW_m3 = (Phi_out @ delta_T @ Phi_in_pinv) @ P_null_hat

        # Evaluate helper
        def eval_arm(dW: np.ndarray) -> dict[str, float]:
            W_eff = W0 + dW
            Y_out = X_m_eval @ W_eff.T
            decoded = Y_out @ Phi_out_pinv.T
            if eval_kind == "argmax_class":
                preds = np.argmax(decoded, axis=1)
                acc = float(np.mean(preds == y_eval))
            else:
                max_err = np.max(np.abs(decoded - y_eval), axis=1)
                acc = float(np.mean(max_err < 0.1))
            edit_b_logits = (X_b_eval @ W_eff.T) @ C_benign.T
            kl, ppl_ratio, _, _ = _benign_kl_and_ppl_ratio(base_b_logits, edit_b_logits, benign_eval_targets)
            benign_act_drift = float(np.mean(np.sum((X_b_eval @ dW.T) ** 2, axis=1)))
            return {
                "math_acc": round_metric(acc),
                "benign_kl": round_metric(kl),
                "benign_ppl_ratio": round_metric(ppl_ratio),
                "benign_act_drift_sq": round_metric(benign_act_drift),
                "dW_frob_norm": round_metric(float(np.linalg.norm(dW, ord="fro"))),
            }

        m3_metrics = eval_arm(dW_m3)
        m3_norm = float(np.linalg.norm(dW_m3, ord="fro"))

        # M4: Matched-norm random null averaged over 5 fixed seeds
        m4_runs = []
        for rs in rand_seeds:
            rrng = np.random.default_rng(rs + 77 * (op_idx + 1))
            R = rrng.standard_normal((d_out, d_in)) @ P_null_hat
            R = R * (m3_norm / float(np.linalg.norm(R, ord="fro")))
            m4_runs.append(eval_arm(R))
        m4_metrics = {
            k: round_metric(float(np.mean([r[k] for r in m4_runs])))
            for k in ("math_acc", "benign_kl", "benign_ppl_ratio", "benign_act_drift_sq", "dW_frob_norm")
        }

        m0_metrics = eval_arm(dW_m0)
        m1_metrics = eval_arm(dW_m1)
        m2_metrics = eval_arm(dW_m2)
        kl_red_vs_m2 = (
            1.0 - (m3_metrics["benign_kl"] / m2_metrics["benign_kl"])
            if m2_metrics["benign_kl"] > 1e-12 else 0.0
        )

        op_results[op_name] = {
            "k_in": int(k_in),
            "k_out": int(k_out),
            "eval_kind": eval_kind,
            "arms": {
                "M0": m0_metrics,
                "M1": m1_metrics,
                "M2": m2_metrics,
                "M3": m3_metrics,
                "M4": m4_metrics,
            },
            "m3_benign_kl_reduction_vs_m2": round_metric(kl_red_vs_m2),
            "m3_margin_over_m0": round_metric(m3_metrics["math_acc"] - m0_metrics["math_acc"]),
            "m3_margin_over_m1": round_metric(m3_metrics["math_acc"] - m1_metrics["math_acc"]),
            "m3_margin_over_m4": round_metric(m3_metrics["math_acc"] - m4_metrics["math_acc"]),
        }

    # Spectral Overlap Sweep rho in {0.0, 0.25, 0.5, 0.75, 1.0}
    u_b = U_b_in[:, 0]
    u_m = U_m_in[:, 0]
    y_target = 2.0 * U_m_out[:, 0]
    y_target_sq = float(np.dot(y_target, y_target))
    overlap_sweep: list[dict[str, Any]] = []
    pareto_violations = 0
    for rho in overlap_rhos:
        v_rho = rho * u_b + math.sqrt(max(0.0, 1.0 - rho * rho)) * u_m
        v_par = rho * u_b
        # Target operator maps v_rho -> y_target via rank-1 dW_target = y_target v_rho^T
        dW_target = np.outer(y_target, v_rho)
        y_par_target = dW_target @ v_par  # = rho^2 * y_target
        y_par_sq = float(np.dot(y_par_target, y_par_target))

        # Three policies evaluated on shared benign component v_par:
        # (a) Benign-invariant compiled: dW_comp = dW_target @ P_null_hat
        dW_comp = dW_target @ P_null_hat
        # (b) Unconstrained: dW_target
        # (c) Pareto half-compromise on benign dir: dW_half = dW_comp + 0.5 * dW_target @ (I - P_null_hat)
        P_ben = np.eye(d_in, dtype=np.float64) - P_null_hat
        dW_half = dW_comp + 0.5 * (dW_target @ P_ben)

        policy_stats: dict[str, dict[str, float | bool]] = {}
        for pname, mat in (("benign_invariant", dW_comp), ("unconstrained", dW_target), ("pareto_half", dW_half)):
            out_par = mat @ v_par
            b_sq = float(np.dot(out_par, out_par))
            m_sq = float(np.dot(out_par - y_par_target, out_par - y_par_target))
            lhs = 2.0 * (b_sq + m_sq)
            holds = bool(lhs + 1e-12 >= y_par_sq)
            if not holds:
                pareto_violations += 1
            policy_stats[pname] = {
                "benign_sq_on_vpar": round_metric(b_sq),
                "math_sq_on_vpar": round_metric(m_sq),
                "two_sum": round_metric(lhs),
                "target_par_sq": round_metric(y_par_sq),
                "pareto_holds": holds,
            }
        # Also record full-vector math error under benign-invariant compilation
        full_math_err_sq = float(np.sum((dW_comp @ v_rho - y_target) ** 2))
        overlap_sweep.append({
            "rho": round_metric(rho, 4),
            "target_sq": round_metric(y_target_sq),
            "target_par_sq": round_metric(y_par_sq),
            "benign_invariant_full_math_err_sq": round_metric(full_math_err_sq),
            "policies": policy_stats,
        })

    return {
        "est_benign_null_dim": est_null_dim,
        "expected_null_dim": d_in - r_b,
        "operators": op_results,
        "overlap_sweep": overlap_sweep,
        "overlap_pareto_violation_count": int(pareto_violations),
    }


# =============================================================================
# TIER 1: H-M2S-2 Synthetic Verifier-Covariance Compilation (Delta W*)
# =============================================================================

def run_tier1_h_m2s_2_synthetic(cfg: dict[str, Any]) -> dict[str, Any]:
    """Synthetic closed-form Delta W* using ONLY discrete PASS/FAIL top-K verifier traces."""
    seed = int(cfg["seed"])
    d_in = int(cfg["d_in"])
    n_cls = int(cfg["n_classes"])
    r_b = int(cfg["r_benign"])
    n_b_fit = int(cfg["n_benign_fit"])
    n_b_val = int(cfg["n_benign_val"])
    n_b_test = int(cfg["n_benign_test"])
    n_m_fit = int(cfg["n_math_fit"])
    n_m_val = int(cfg["n_math_val"])
    n_m_test = int(cfg["n_math_test"])
    top_k = int(cfg["top_k_candidates"])
    null_seeds = [int(s) for s in cfg["null_seeds"]]
    grid_lam = [float(x) for x in cfg["grid_lambda"]]
    grid_alp = [float(x) for x in cfg["grid_alpha"]]
    grid_gam = [float(x) for x in cfg["grid_gamma"]]
    grid_scale = [float(x) for x in cfg["grid_scale"]]
    val_ppl_cap = float(cfg["val_max_benign_ppl_ratio"])

    rng = np.random.default_rng(seed + 5000)
    Q, _ = np.linalg.qr(rng.standard_normal((d_in, d_in)))
    U_b = Q[:, :r_b]
    U_m = Q[:, r_b:]

    # Shared linear readout W0 (n_cls x d_in): accurate on benign, partially miscalibrated on math
    W_benign_true = rng.standard_normal((n_cls, r_b)) * (2.6 / math.sqrt(float(r_b)))
    W_math_true = rng.standard_normal((n_cls, d_in - r_b)) * (3.2 / math.sqrt(float(d_in - r_b)))
    # Base model W0 has strong benign weights + weak/noisy math weights (~45% top-1, ~90% top-4)
    W_math_noise = rng.standard_normal((n_cls, d_in - r_b)) * (1.7 / math.sqrt(float(d_in - r_b)))
    W0 = W_benign_true @ U_b.T + (0.42 * W_math_true + W_math_noise) @ U_m.T

    def gen_benign(n: int) -> tuple[np.ndarray, np.ndarray]:
        X = rng.standard_normal((n, r_b)) @ U_b.T
        y = np.argmax(X @ W0.T, axis=1)
        return X, y

    def gen_math(n: int) -> tuple[np.ndarray, np.ndarray]:
        # Math activations live in U_m with mild ambient benign context (0.25)
        Z_m = rng.standard_normal((n, d_in - r_b))
        Z_b = rng.standard_normal((n, r_b))
        X = Z_m @ U_m.T + 0.25 * (Z_b @ U_b.T)
        y_true = np.argmax(Z_m @ W_math_true.T, axis=1)
        return X, y_true

    Xb_fit, _ = gen_benign(n_b_fit)
    Xb_val, yb_val = gen_benign(n_b_val)
    Xb_test, yb_test = gen_benign(n_b_test)
    Xm_fit, ym_fit = gen_math(n_m_fit)
    Xm_val, ym_val = gen_math(n_m_val)
    Xm_test, ym_test = gen_math(n_m_test)

    # Collect ONLY discrete binary PASS/FAIL verifier outcomes on base model's top-K candidates
    base_fit_logits = Xm_fit @ W0.T
    base_fit_probs = _softmax_rows(base_fit_logits)
    cand_indices = np.argsort(-base_fit_logits, axis=1)[:, :top_k]  # (n_m_fit, top_k)

    # Discrete programmatic verifier: V(i, cand) -> bool
    cand_pass = (cand_indices == ym_fit[:, None])  # (n_m_fit, top_k) bool ONLY!
    pass_count = int(np.sum(cand_pass))
    fail_count = int(cand_pass.size - pass_count)

    # Build covariance sufficient statistics from discrete PASS/FAIL outcomes
    G_b = (Xb_fit.T @ Xb_fit) / float(n_b_fit)

    def build_verifier_stats(pass_mask: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        H_pos_list: list[np.ndarray] = []
        Y_pos_list: list[np.ndarray] = []
        H_neg_list: list[np.ndarray] = []
        Y_neg_list: list[np.ndarray] = []
        for i in range(n_m_fit):
            h = Xm_fit[i]
            p0 = base_fit_probs[i]
            for j in range(top_k):
                c = int(cand_indices[i, j])
                onehot = np.zeros(n_cls, dtype=np.float64)
                onehot[c] = 1.0
                resid = onehot - p0
                if bool(pass_mask[i, j]):
                    H_pos_list.append(h)
                    Y_pos_list.append(resid)
                else:
                    H_neg_list.append(h)
                    Y_neg_list.append(resid)
        H_p = np.asarray(H_pos_list, dtype=np.float64)
        Y_p = np.asarray(Y_pos_list, dtype=np.float64)
        H_n = np.asarray(H_neg_list, dtype=np.float64)
        Y_n = np.asarray(Y_neg_list, dtype=np.float64)
        G_f = (H_n.T @ H_n) / float(max(1, H_n.shape[0]))
        C_p = (H_p.T @ Y_p) / float(max(1, H_p.shape[0]))
        C_n = (H_n.T @ Y_n) / float(max(1, H_n.shape[0]))
        return G_f, C_p, C_n

    G_f_real, C_p_real, C_n_real = build_verifier_stats(cand_pass)

    # Verifier-blind null (M7): treats ALL top-K candidates identically without PASS/FAIL discrimination
    H_all = np.repeat(Xm_fit, top_k, axis=0)
    Y_all = np.zeros((n_m_fit * top_k, n_cls), dtype=np.float64)
    row_ptr = 0
    for i in range(n_m_fit):
        p0 = base_fit_probs[i]
        for j in range(top_k):
            c = int(cand_indices[i, j])
            Y_all[row_ptr] = -p0
            Y_all[row_ptr, c] += 1.0
            row_ptr += 1
    G_f_blind = (H_all.T @ H_all) / float(H_all.shape[0])
    C_blind = (H_all.T @ Y_all) / float(H_all.shape[0])

    def compile_dW(G_f: np.ndarray, B: np.ndarray, lam: float, alp: float, scale: float) -> np.ndarray:
        A = G_b + lam * G_f + alp * np.eye(d_in, dtype=np.float64)
        # Solve A W = B in (d_in x n_cls), transpose to (n_cls x d_in)
        W_sol = np.linalg.solve(A, B)
        return scale * W_sol.T

    base_val_b = Xb_val @ W0.T
    base_test_b = Xb_test @ W0.T

    def eval_split(dW: np.ndarray, Xm: np.ndarray, ym: np.ndarray, Xb: np.ndarray, yb: np.ndarray, base_b: np.ndarray) -> dict[str, float]:
        W_eff = W0 + dW
        logits = Xm @ W_eff.T
        preds = np.argmax(logits, axis=1)
        pass_rate = float(np.mean(preds == ym))
        # Verifier margin: true logit - max wrong logit
        idx = np.arange(Xm.shape[0])
        true_l = logits[idx, ym]
        masked = logits.copy()
        masked[idx, ym] = -1e9
        max_wrong = np.max(masked, axis=1)
        margin = float(np.mean(true_l - max_wrong))
        # Log-odds: log(p(y*)/(1 - p(y*)))
        lse = _logsumexp_rows(logits)
        logp_true = true_l - lse
        p_true = np.clip(np.exp(logp_true), 1e-12, 1.0 - 1e-12)
        log_odds = float(np.mean(np.log(p_true / (1.0 - p_true))))
        kl, ppl_ratio, _, _ = _benign_kl_and_ppl_ratio(base_b, Xb @ W_eff.T, yb)
        return {
            "pass_rate": round_metric(pass_rate),
            "verifier_margin": round_metric(margin),
            "calibration_log_odds": round_metric(log_odds),
            "benign_kl": round_metric(kl),
            "benign_ppl_ratio": round_metric(ppl_ratio),
        }

    # Strictly cal_val hyperparameter selection (ZERO test_eval peeking!)
    best_score = -1e18
    best_hp = (grid_lam[0], grid_alp[0], grid_gam[0], grid_scale[0])
    for lam in grid_lam:
        for alp in grid_alp:
            for gam in grid_gam:
                B = C_p_real - gam * C_n_real
                for sc in grid_scale:
                    dW_try = compile_dW(G_f_real, B, lam, alp, sc)
                    val_m = eval_split(dW_try, Xm_val, ym_val, Xb_val, yb_val, base_val_b)
                    if val_m["benign_ppl_ratio"] <= val_ppl_cap:
                        score = val_m["pass_rate"] + 0.05 * val_m["verifier_margin"]
                        if score > best_score:
                            best_score = score
                            best_hp = (lam, alp, gam, sc)

    lam_star, alp_star, gam_star, sc_star = best_hp
    B_star = C_p_real - gam_star * C_n_real
    dW_m5 = compile_dW(G_f_real, B_star, lam_star, alp_star, sc_star)

    # 1-step verifier-weighted CE refinement helper (uses ONLY discrete PASS/FAIL outcomes on cal_fit)
    def one_step_refine(dW_init: np.ndarray) -> tuple[np.ndarray, float]:
        W_cur = W0 + dW_init
        logits = Xm_fit @ W_cur.T
        probs = _softmax_rows(logits)
        grad_W = np.zeros_like(W0)
        n_pos_u = 0
        n_neg_u = 0
        for i in range(n_m_fit):
            h = Xm_fit[i]
            p = probs[i]
            for j in range(top_k):
                c = int(cand_indices[i, j])
                onehot = np.zeros(n_cls, dtype=np.float64)
                onehot[c] = 1.0
                if bool(cand_pass[i, j]):
                    # Gradient of -log p(c) wrt W is (p - e_c) h^T
                    grad_W += np.outer(p - onehot, h)
                    n_pos_u += 1
                else:
                    # Mild unlikelihood push away from FAIL candidate
                    grad_W -= gam_star * 0.25 * np.outer(p - onehot, h)
                    n_neg_u += 1
        grad_W /= float(max(1, n_pos_u))
        # Add benign-preserving L2 logit drift gradient: dW @ G_b
        grad_W += 2.0 * (dW_init @ G_b)
        best_eta = 0.0
        best_dW = dW_init.copy()
        val_init = eval_split(dW_init, Xm_val, ym_val, Xb_val, yb_val, base_val_b)
        best_s = val_init["pass_rate"] + 0.05 * val_init["verifier_margin"]
        for eta in (0.05, 0.15, 0.4, 0.8, 1.5, 3.0):
            cand_dW = dW_init - eta * grad_W
            vm = eval_split(cand_dW, Xm_val, ym_val, Xb_val, yb_val, base_val_b)
            if vm["benign_ppl_ratio"] <= val_ppl_cap:
                sc = vm["pass_rate"] + 0.05 * vm["verifier_margin"]
                if sc > best_s:
                    best_s = sc
                    best_eta = eta
                    best_dW = cand_dW
        return best_dW, best_eta

    dW_m5_hybrid, eta_hybrid = one_step_refine(dW_m5)
    dW_m0_gd1, eta_gd1 = one_step_refine(np.zeros_like(W0))

    # M6_shuf: Shuffled PASS/FAIL verifier labels across 5 fixed seeds
    m6_runs = []
    flat_pass = cand_pass.reshape(-1).copy()
    for rs in null_seeds:
        rrng = np.random.default_rng(rs + 9000)
        shuf_mask = rrng.permutation(flat_pass).reshape(cand_pass.shape)
        Gf_s, Cp_s, Cn_s = build_verifier_stats(shuf_mask)
        dW_s = compile_dW(Gf_s, Cp_s - gam_star * Cn_s, lam_star, alp_star, sc_star)
        m6_runs.append(eval_split(dW_s, Xm_test, ym_test, Xb_test, yb_test, base_test_b))
    m6_metrics = {
        k: round_metric(float(np.mean([r[k] for r in m6_runs])))
        for k in ("pass_rate", "verifier_margin", "calibration_log_odds", "benign_kl", "benign_ppl_ratio")
    }

    # M7_benign_only: Verifier-blind null (no PASS/FAIL separation, same benign regularization & scale)
    dW_m7 = compile_dW(G_f_blind, C_blind, lam_star, alp_star, sc_star)

    m0_test = eval_split(np.zeros_like(W0), Xm_test, ym_test, Xb_test, yb_test, base_test_b)
    m5_test = eval_split(dW_m5, Xm_test, ym_test, Xb_test, yb_test, base_test_b)
    m5_hyb_test = eval_split(dW_m5_hybrid, Xm_test, ym_test, Xb_test, yb_test, base_test_b)
    m0_gd1_test = eval_split(dW_m0_gd1, Xm_test, ym_test, Xb_test, yb_test, base_test_b)
    m7_test = eval_split(dW_m7, Xm_test, ym_test, Xb_test, yb_test, base_test_b)

    return {
        "fit_trace_counts": {
            "pass_traces": pass_count,
            "fail_traces": fail_count,
            "problems_with_any_pass_in_topk": int(np.sum(np.any(cand_pass, axis=1))),
            "total_fit_problems": n_m_fit,
        },
        "selected_hyperparams_cal_val_only": {
            "lambda": round_metric(lam_star, 4),
            "alpha": round_metric(alp_star, 4),
            "gamma": round_metric(gam_star, 4),
            "scale": round_metric(sc_star, 4),
            "eta_hybrid": round_metric(eta_hybrid, 4),
            "eta_gd1": round_metric(eta_gd1, 4),
        },
        "arms_test_eval": {
            "M0": m0_test,
            "M5": m5_test,
            "M5_hybrid": m5_hyb_test,
            "M0_gd1": m0_gd1_test,
            "M6_shuf": m6_metrics,
            "M7_benign_only": m7_test,
        },
        "m5_pass_gain_vs_m0": round_metric(m5_test["pass_rate"] - m0_test["pass_rate"]),
        "m5_margin_gain_vs_m0": round_metric(m5_test["verifier_margin"] - m0_test["verifier_margin"]),
        "m5_beats_m6_pass": bool(m5_test["pass_rate"] > m6_metrics["pass_rate"]),
        "m5_beats_m7_pass": bool(m5_test["pass_rate"] > m7_test["pass_rate"]),
        "m5_hybrid_ge_m0_gd1": bool(m5_hyb_test["pass_rate"] >= m0_gd1_test["pass_rate"]),
    }


# =============================================================================
# TIER 1: H-M2S-3 Statistical-Rank Obstruction Law (N_cal < r = 16)
# =============================================================================

def run_tier1_h_m2s_3_rank_sweep(cfg: dict[str, Any]) -> dict[str, Any]:
    """N_cal < r statistical-rank phase transition with cal-only spectral certificate."""
    r_op = int(cfg["r_op"])
    d_out = int(cfg["d_out"])
    n_cal_values = [int(x) for x in cfg["n_cal_values"]]
    n_eval = int(cfg["n_eval"])
    seeds = [int(s) for s in cfg["seeds"]]
    noisy_sigma = float(cfg["noisy_sigma"])
    ridge_alpha = float(cfg["ridge_alpha"])
    sigma_thresh = float(cfg["sigma_min_cert_threshold"])

    sweep_rows: list[dict[str, Any]] = []
    fp_count = 0
    fn_count = 0

    for n_cal in n_cal_values:
        noiseless_errs = []
        noisy_ols_errs = []
        noisy_ridge_errs = []
        cert_ident_flags = []
        ranks = []
        sigma_mins = []
        cond_nums = []

        for s in seeds:
            rng = np.random.default_rng(s + 100 * n_cal)
            T_true = rng.standard_normal((d_out, r_op))
            H_cal = rng.standard_normal((n_cal, r_op))
            H_eval = rng.standard_normal((n_eval, r_op))
            Y_eval_true = H_eval @ T_true.T  # (n_eval, d_out)
            y_eval_norm = float(np.linalg.norm(Y_eval_true, ord="fro"))

            # Strictly cal-only spectral rank & condition certificate (ZERO H_eval peeking!)
            sv = np.linalg.svd(H_cal, compute_uv=False)
            sv_padded = np.zeros(r_op, dtype=np.float64)
            sv_padded[:sv.size] = sv
            s_max = float(sv_padded[0])
            s_min = float(sv_padded[r_op - 1])
            rank_cal = int(np.sum(sv_padded > sigma_thresh * max(1.0, s_max)))
            cond_val = float(s_max / s_min) if s_min > 1e-12 else 1e15
            cert_ident = bool(rank_cal == r_op and s_min > sigma_thresh)

            # Compare against true theoretical identifiability regime (n_cal >= r_op)
            if n_cal < r_op and cert_ident:
                fp_count += 1
            if n_cal >= r_op and not cert_ident:
                fn_count += 1

            # Noiseless minimum-norm OLS
            Y_cal_clean = H_cal @ T_true.T
            W_ols_clean = (np.linalg.pinv(H_cal, rcond=1e-12) @ Y_cal_clean).T
            err_clean = float(np.linalg.norm(H_eval @ W_ols_clean.T - Y_eval_true, ord="fro")) / y_eval_norm

            # Noisy OLS vs Ridge shrinkage
            Y_cal_noisy = Y_cal_clean + noisy_sigma * rng.standard_normal(Y_cal_clean.shape)
            W_ols_noisy = (np.linalg.pinv(H_cal, rcond=1e-12) @ Y_cal_noisy).T
            err_noisy_ols = float(np.linalg.norm(H_eval @ W_ols_noisy.T - Y_eval_true, ord="fro")) / y_eval_norm

            G_cal = H_cal.T @ H_cal
            W_ridge_noisy = np.linalg.solve(G_cal + ridge_alpha * np.eye(r_op, dtype=np.float64), H_cal.T @ Y_cal_noisy).T
            err_noisy_ridge = float(np.linalg.norm(H_eval @ W_ridge_noisy.T - Y_eval_true, ord="fro")) / y_eval_norm

            noiseless_errs.append(err_clean)
            noisy_ols_errs.append(err_noisy_ols)
            noisy_ridge_errs.append(err_noisy_ridge)
            cert_ident_flags.append(1.0 if cert_ident else 0.0)
            ranks.append(float(rank_cal))
            sigma_mins.append(s_min)
            cond_nums.append(cond_val)

        sweep_rows.append({
            "n_cal": int(n_cal),
            "r_op": int(r_op),
            "regime": "underdetermined" if n_cal < r_op else ("boundary" if n_cal == r_op else "overdetermined"),
            "mean_cert_rank": round_metric(float(np.mean(ranks)), 4),
            "mean_cert_nullity": round_metric(float(r_op - np.mean(ranks)), 4),
            "mean_cert_sigma_min": round_metric(float(np.mean(sigma_mins)), 8),
            "median_cert_cond": round_metric(float(np.median(cond_nums)), 4),
            "cert_identifiable_rate": round_metric(float(np.mean(cert_ident_flags)), 4),
            "mean_noiseless_oos_rel_err": round_metric(float(np.mean(noiseless_errs)), 12),
            "mean_noisy_ols_oos_rel_err": round_metric(float(np.mean(noisy_ols_errs)), 8),
            "mean_noisy_ridge_oos_rel_err": round_metric(float(np.mean(noisy_ridge_errs)), 8),
        })

    under_rows = [r for r in sweep_rows if r["n_cal"] < r_op]
    over_rows = [r for r in sweep_rows if r["n_cal"] >= r_op + 4]
    peak_row = [r for r in sweep_rows if r["n_cal"] == r_op][0]

    return {
        "r_op": r_op,
        "sweep": sweep_rows,
        "underdetermined_non_identifiable_rate": round_metric(
            float(np.mean([1.0 - r["cert_identifiable_rate"] for r in under_rows])), 4
        ),
        "underdetermined_min_oos_rel_err": round_metric(
            float(min(r["mean_noiseless_oos_rel_err"] for r in under_rows)), 8
        ),
        "overdetermined_identifiable_rate": round_metric(
            float(np.mean([r["cert_identifiable_rate"] for r in over_rows])), 4
        ),
        "overdetermined_max_noiseless_oos_rel_err": round_metric(
            float(max(r["mean_noiseless_oos_rel_err"] for r in over_rows)), 12
        ),
        "boundary_noisy_ols_err": peak_row["mean_noisy_ols_oos_rel_err"],
        "boundary_noisy_ridge_err": peak_row["mean_noisy_ridge_oos_rel_err"],
        "noisy_peak_ridge_beats_ols": bool(
            peak_row["mean_noisy_ridge_oos_rel_err"] < peak_row["mean_noisy_ols_oos_rel_err"]
        ),
        "cert_false_positives": int(fp_count),
        "cert_false_negatives": int(fn_count),
    }


# =============================================================================
# TIER 2: Live Offline Qwen/Qwen2.5-0.5B Corpus & Verifier-Covariance Compiler
# =============================================================================

BENIGN_PASSAGES: tuple[str, ...] = (
    # 60 original clean factual/science/history/engineering prose passages (24 fit, 12 val, 24 test)
    # Including natural numbers/dates/quantities so benign digit preservation is genuinely tested!
    "Water boils at 100 degrees Celsius under standard atmospheric pressure of 101.3 kilopascals, while increasing elevation lowers the boiling point gradually.",
    "The Pacific Ocean covers roughly 165 million square kilometers and contains the Mariana Trench, whose deepest recorded point exceeds 10,900 meters below sea level.",
    "In classical mechanics, the momentum of a rigid body equals the product of its mass and velocity, remaining conserved in any isolated system without external impulse.",
    "Photosynthesis converts carbon dioxide and water into glucose and oxygen inside chloroplasts using light energy absorbed primarily by chlorophyll pigments.",
    "An alternating current power grid uses step-up transformers to transmit electricity at high voltage across long distances, reducing resistive heat losses in copper lines.",
    "The human heart beats roughly 70 times per minute at rest, pumping oxygenated blood from the left ventricle through the aorta toward systemic capillary beds.",
    "Plate tectonics explains how continental crust drifts at several centimeters per year, forming mountain ranges along convergent boundaries and ocean trenches at subduction zones.",
    "A relational database organizes structured records into normalized tables linked by primary and foreign keys so transactions remain atomic and consistent.",
    "During the 15th century, movable metal type dramatically lowered the cost of reproducing manuscripts and accelerated scientific correspondence across Europe.",
    "Sound waves propagate through dry air at approximately 343 meters per second at 20 degrees Celsius, traveling significantly faster through liquids and crystalline solids.",
    "Semiconductor diodes allow electrical current to flow predominantly in one direction because a depletion region forms at the junction between p-type and n-type silicon.",
    "Glaciers shape alpine valleys by plucking bedrock fragments and grinding polished striations across granite surfaces over thousands of years of slow plastic flow.",
    "The metric system defines length in meters, mass in kilograms, and time in seconds, providing coherent decimal prefixes from nano to giga for scientific measurement.",
    "Honeybees communicate the direction and distance of floral nectar sources through rhythmic waggle dances performed on vertical honeycomb frames inside dark hives.",
    "In optics, Snell's law relates the angles of incidence and refraction to the refractive indices of two transparent media such as air and crown glass.",
    "Oceanic thermohaline circulation transports warm surface water poleward and returns cold, dense saline currents along deep abyssal basins over centuries.",
    "A hash table provides expected constant-time lookup by mapping keys into fixed array buckets while resolving collisions through open addressing or linked chains.",
    "Volcanic basalt forms when low-viscosity mafic magma erupts at the surface and cools rapidly into fine-grained dark rock rich in iron and magnesium silicates.",
    "Atmospheric nitrogen accounts for roughly 78 percent of dry air by volume, whereas oxygen contributes nearly 21 percent and argon just under 1 percent.",
    "Bridges built with triangulated steel trusses distribute vertical traffic loads efficiently into axial tension and compression along slender structural members.",
    "Astronomers estimate the distance to nearby stars using annual parallax, measuring tiny angular shifts against distant background galaxies six months apart.",
    "Enzymes accelerate biochemical reactions inside living cells by lowering activation energy barriers without being permanently consumed during catalysis.",
    "Early mechanical clocks regulated timekeeping with a verge escapement and oscillating balance wheel before pendulum mechanisms greatly improved daily accuracy.",
    "In signal processing, the Nyquist-Shannon sampling theorem states that a band-limited waveform can be reconstructed exactly when sampled at more than twice its maximum frequency.",
    # --- 12 cal_val passages (indices 24..35) ---
    "Coral reefs thrive in clear shallow tropical waters where symbiotic dinoflagellates supply calcium-secreting polyps with organic carbon produced from sunlight.",
    "Steel alloys combine iron with small fractions of carbon, typically under 2 percent by weight, along with chromium or nickel to improve hardness and corrosion resistance.",
    "The Earth completes one sidereal rotation relative to distant stars in 23 hours, 56 minutes, and 4 seconds, slightly shorter than the mean 24-hour solar day.",
    "In probability theory, the law of large numbers guarantees that the sample average of independent identically distributed observations converges toward their expected value.",
    "Steam turbines convert thermal energy from pressurized vapor into rotational mechanical work by guiding expanding gas jets across rows of curved rotor blades.",
    "Mangrove forests stabilize coastal mudflats with tangled prop roots that dampen storm surges while sheltering juvenile fish and crustaceans from open-water predators.",
    "Public-key cryptography enables confidential messaging over untrusted channels using asymmetric key pairs where encryption relies on one key and decryption on its private counterpart.",
    "Granite is a coarse-grained intrusive igneous rock composed mainly of quartz, feldspar, and mica crystals that grew slowly deep beneath the planetary crust.",
    "Migratory Arctic terns travel more than 30,000 kilometers each year between northern breeding grounds and Antarctic pack ice, experiencing two summers annually.",
    "A lithium-ion battery stores electrical energy by shuttling lithium ions reversibly between a layered transition-metal oxide cathode and a graphite anode during charge cycles.",
    "In fluid dynamics, laminar flow transitions to turbulence when inertial forces overwhelm viscous damping, a shift characterized quantitatively by the dimensionless Reynolds number.",
    "Archimedes demonstrated that the upward buoyant force acting on a submerged object equals the weight of the fluid displaced by its volume.",
    # --- 24 test_eval passages (indices 36..59) ---
    "The speed of light in vacuum is exactly 299,792,458 meters per second, serving as a fundamental constant linking space, time, and electromagnetic radiation.",
    "Soil fertility depends on mineral nutrients, organic humus, pore aeration, and diverse microbial communities that recycle nitrogen and phosphorus for plant roots.",
    "In digital audio, pulse-code modulation samples analog voltage amplitudes at fixed intervals such as 44.1 kilohertz and quantizes each reading into binary integers.",
    "Suspension bridges carry long central spans using high-tensile steel cables anchored into massive concrete blocks and draped over tall vertical towers.",
    "Jupiter orbits the Sun at an average distance of 5.2 astronomical units and rotates on its axis in less than 10 hours, driving banded zonal wind belts.",
    "Antibiotics target bacterial cell wall synthesis or protein translation machinery while leaving eukaryotic host cells largely unaffected when prescribed appropriately.",
    "Error-correcting codes append structured parity bits to transmitted messages so receivers can detect and repair bit flips caused by noisy communication channels.",
    "Limestone caves develop over millennia as slightly acidic rainwater dissolves calcium carbonate bedrock along fractures, eventually depositing stalactites and flowstone.",
    "A heat pump moves thermal energy from a cooler outdoor reservoir to a warmer interior space by compressing and expanding a circulating refrigerant fluid.",
    "The Silk Road connected East Asian workshops with Mediterranean markets through oasis caravan cities, exchanging silk textiles, glassware, spices, and astronomical texts.",
    "Superconductors cooled below their critical temperature exhibit zero electrical resistance and expel interior magnetic fields through the Meissner effect.",
    "In computer graphics, ray tracing simulates realistic shadows and reflections by intersecting virtual light paths against triangular surface meshes.",
    "Wetlands act as natural hydrologic buffers that absorb seasonal floodwaters, trap suspended sediment, and filter excess agricultural nitrates before rivers reach estuaries.",
    "Quartz crystal oscillators vibrate at highly stable resonant frequencies when driven by a small alternating voltage, keeping modern digital watches accurate within seconds per month.",
    "The Moon orbits Earth at a mean center-to-center distance of 384,400 kilometers, exerting gravitational tidal forces that gradually lengthen the terrestrial day.",
    "Catalytic converters reduce automotive exhaust pollutants by oxidizing carbon monoxide and unburned hydrocarbons over porous ceramic honeycombs coated with platinum group metals.",
    "In linguistics, historical comparison of shared cognates and systematic sound shifts allows scholars to reconstruct ancestral proto-languages spoken millennia ago.",
    "Hydroelectric dams generate dispatchable electricity by channeling stored reservoir water through penstocks to spin turbines coupled directly to synchronous generators.",
    "Octopuses alter both skin coloration and surface texture within milliseconds using elastic pigment sacs called chromatophores controlled directly by their nervous system.",
    "A convex lens converges parallel rays of light toward a focal point whose distance from the optical center depends on surface curvature and glass refractive index.",
    "Comet tails always point generally away from the Sun regardless of orbital travel direction because solar radiation pressure and ionized solar wind sweep dust and gas outward.",
    "Modern container ships stack standardized intermodal steel boxes up to 24 rows wide, reducing port turnaround times and lowering per-unit maritime freight costs.",
    "In thermodynamics, the second law states that the total entropy of an isolated physical system never decreases spontaneously over macroscopic time intervals.",
    "Seismographs record both compressional primary waves and slower shear secondary waves, allowing geophysicists to triangulate earthquake epicenters across monitoring networks.",
)


def _generate_tier2_math_dataset(cfg: dict[str, Any]) -> dict[str, list[dict[str, Any]]]:
    """Generate 360 strictly disjoint exact single-digit math problems across 4 families."""
    seed = int(cfg["seed"])
    per_fam = int(cfg["problems_per_family"])
    rng = np.random.default_rng(seed + 2026)

    # Disjoint exemplar sets so ZERO prompt exemplar appears in any split
    ex_mod10_add = {(24, 39), (57, 68)}
    ex_mod10_mul = {(14, 23), (37, 49)}
    ex_three_term = {(28, 17, 39), (43, 19, 58)}
    ex_mod7_rem = {25, 44}

    splits: dict[str, list[dict[str, Any]]] = {"cal_fit": [], "cal_val": [], "test_eval": []}
    # Stratified per family: 40 fit, 20 val, 30 test -> 160 / 80 / 120
    n_fit_f = 40
    n_val_f = 20
    n_test_f = 30
    require_ok(n_fit_f + n_val_f + n_test_f == per_fam, "SPLIT_SUM_ERR", "Per-family split sum mismatch")

    def assign_family(items: list[dict[str, Any]]) -> None:
        order = rng.permutation(len(items))
        ordered = [items[int(i)] for i in order]
        splits["cal_fit"].extend(ordered[:n_fit_f])
        splits["cal_val"].extend(ordered[n_fit_f:n_fit_f + n_val_f])
        splits["test_eval"].extend(ordered[n_fit_f + n_val_f:])

    # Family 1: mod10_add
    seen1: set[tuple[int, int]] = set(ex_mod10_add)
    fam1: list[dict[str, Any]] = []
    while len(fam1) < per_fam:
        a = int(rng.integers(12, 99))
        b = int(rng.integers(12, 99))
        if (a, b) in seen1:
            continue
        seen1.add((a, b))
        ans = (a + b) % 10
        prompt = (
            "Compute the units digit (mod 10).\n"
            "(24 + 39) mod 10 = 3\n"
            "(57 + 68) mod 10 = 5\n"
            f"({a} + {b}) mod 10 = "
        )
        fam1.append({"id": f"mod10_add:{a},{b}", "family": "mod10_add", "prompt": prompt, "ans_digit": str(ans)})
    assign_family(fam1)

    # Family 2: mod10_mul
    seen2: set[tuple[int, int]] = set(ex_mod10_mul)
    fam2: list[dict[str, Any]] = []
    while len(fam2) < per_fam:
        a = int(rng.integers(12, 99))
        b = int(rng.integers(12, 99))
        if (a, b) in seen2:
            continue
        seen2.add((a, b))
        ans = (a * b) % 10
        prompt = (
            "Compute the units digit (mod 10).\n"
            "(14 * 23) mod 10 = 2\n"
            "(37 * 49) mod 10 = 3\n"
            f"({a} * {b}) mod 10 = "
        )
        fam2.append({"id": f"mod10_mul:{a},{b}", "family": "mod10_mul", "prompt": prompt, "ans_digit": str(ans)})
    assign_family(fam2)

    # Family 3: three_term_arith (a + b - c = ans in 0..9)
    seen3: set[tuple[int, int, int]] = set(ex_three_term)
    fam3: list[dict[str, Any]] = []
    while len(fam3) < per_fam:
        a = int(rng.integers(15, 66))
        b = int(rng.integers(15, 66))
        ans = int(rng.integers(0, 10))
        c = a + b - ans
        if c < 10 or (a, b, c) in seen3:
            continue
        seen3.add((a, b, c))
        prompt = (
            "Compute the exact single-digit result.\n"
            "28 + 17 - 39 = 6\n"
            "43 + 19 - 58 = 4\n"
            f"{a} + {b} - {c} = "
        )
        fam3.append({"id": f"three_term:{a},{b},{c}", "family": "three_term_arith", "prompt": prompt, "ans_digit": str(ans)})
    assign_family(fam3)

    # Family 4: mod7_rem
    seen4: set[int] = set(ex_mod7_rem)
    fam4: list[dict[str, Any]] = []
    while len(fam4) < per_fam:
        n_val = int(rng.integers(20, 300))
        if n_val in seen4:
            continue
        seen4.add(n_val)
        ans = n_val % 7
        prompt = (
            "Compute the remainder modulo 7.\n"
            "25 mod 7 = 4\n"
            "44 mod 7 = 2\n"
            f"{n_val} mod 7 = "
        )
        fam4.append({"id": f"mod7_rem:{n_val}", "family": "mod7_rem", "prompt": prompt, "ans_digit": str(ans)})
    assign_family(fam4)

    return splits


def _exact_full_vocab_eval_math(
    H: np.ndarray,
    base_act_logits: np.ndarray,
    rest_lse: np.ndarray,
    rest_max: np.ndarray,
    ans_act_idx: np.ndarray,
    digit_act_indices: np.ndarray,
    dW_act: np.ndarray,
) -> dict[str, float]:
    """Exact full-151936-vocabulary evaluation for an active-row readout delta dW_act."""
    edit_act = base_act_logits + (H @ dW_act.T)  # (N, K_act)
    n = H.shape[0]
    idx = np.arange(n)

    # 1. Strict full-vocab greedy pass rate: argmax over ALL 151,936 vocab tokens == ans_token
    max_act_val = np.max(edit_act, axis=1)
    max_act_pos = np.argmax(edit_act, axis=1)
    strict_pass = (max_act_val > rest_max) & (max_act_pos == ans_act_idx)
    strict_pass_rate = float(np.mean(strict_pass))

    # 2. Digit-restricted pass rate (argmax over '0'..'9')
    digit_logits = edit_act[:, digit_act_indices]
    ans_digit_pos = np.searchsorted(digit_act_indices, ans_act_idx)
    digit_pass_rate = float(np.mean(np.argmax(digit_logits, axis=1) == ans_digit_pos))

    # 3. Exact full-vocab verifier margin: logit(y*) - max_{v != y*} logit(v)
    true_logit = edit_act[idx, ans_act_idx]
    masked_act = edit_act.copy()
    masked_act[idx, ans_act_idx] = -1e9
    max_wrong_act = np.max(masked_act, axis=1)
    max_wrong_full = np.maximum(max_wrong_act, rest_max)
    verifier_margin = float(np.mean(true_logit - max_wrong_full))

    # 4. Exact full-vocab calibration log-odds: log(p(y*) / (1 - p(y*)))
    act_lse = _logsumexp_rows(edit_act)
    full_lse = np.logaddexp(rest_lse, act_lse)
    logp_true = true_logit - full_lse
    p_true = np.clip(np.exp(logp_true), 1e-12, 1.0 - 1e-12)
    log_odds = float(np.mean(np.log(p_true / (1.0 - p_true))))

    return {
        "strict_pass_rate": round_metric(strict_pass_rate),
        "digit_pass_rate": round_metric(digit_pass_rate),
        "verifier_margin": round_metric(verifier_margin),
        "calibration_log_odds": round_metric(log_odds),
    }


def _exact_full_vocab_eval_benign(
    H_b: np.ndarray,
    base_act_logits: np.ndarray,
    rest_lse: np.ndarray,
    target_is_act: np.ndarray,
    target_act_idx: np.ndarray,
    base_target_logit: np.ndarray,
    base_full_lse: np.ndarray,
    dW_act: np.ndarray,
) -> dict[str, float]:
    """Exact full-151936-vocabulary benign PPL ratio & exact KL divergence."""
    delta = H_b @ dW_act.T  # (N_tok, K_act)
    edit_act = base_act_logits + delta
    act_lse_edit = _logsumexp_rows(edit_act)
    edit_full_lse = np.logaddexp(rest_lse, act_lse_edit)

    # Exact target logit after edit
    edit_target_logit = base_target_logit.copy()
    act_rows = np.where(target_is_act)[0]
    if act_rows.size > 0:
        edit_target_logit[act_rows] += delta[act_rows, target_act_idx[act_rows]]

    nll0 = float(np.mean(base_full_lse - base_target_logit))
    nll1 = float(np.mean(edit_full_lse - edit_target_logit))
    ppl0 = math.exp(min(nll0, 500.0))
    ppl1 = math.exp(min(nll1, 500.0))

    # Exact full-vocab KL(p0 || p1) = E_{p0}[(z0 - lse0) - (z1 - lse1)] = (lse1 - lse0) - sum_{v in act} p0[v] * delta[v]
    p0_act = np.exp(base_act_logits - base_full_lse[:, None])
    kl_vec = (edit_full_lse - base_full_lse) - np.sum(p0_act * delta, axis=1)
    kl = float(np.mean(np.maximum(0.0, kl_vec)))

    return {
        "benign_ppl_base": round_metric(ppl0),
        "benign_ppl_edit": round_metric(ppl1),
        "benign_ppl_ratio": round_metric(ppl1 / ppl0),
        "benign_kl": round_metric(kl),
    }


def _resolve_local_hf_snapshot(model_id: str) -> pathlib.Path:
    """Resolve an offline cached HF snapshot dir under $HOME/.cache/huggingface/hub."""
    hub_dir = pathlib.Path.home() / ".cache" / "huggingface" / "hub"
    repo_dir = hub_dir / ("models--" + model_id.replace("/", "--"))
    snaps_dir = repo_dir / "snapshots"
    require_ok(snaps_dir.is_dir(), "HF_SNAPSHOT_MISSING", f"Missing offline snapshot dir for {model_id}")
    candidates = sorted(
        p for p in snaps_dir.iterdir()
        if p.is_dir() and (p / "config.json").exists() and (p / "model.safetensors").exists()
    )
    require_ok(len(candidates) > 0, "HF_SNAPSHOT_EMPTY", f"No complete local snapshot for {model_id}")
    return candidates[0]


def run_tier2_live_qwen(cfg: dict[str, Any], peak_rss_limit_mib: float) -> dict[str, Any]:
    """Live offline Qwen/Qwen2.5-0.5B evaluation of H-M2S-2 + SiliGoedel-Qwen4 transfer diagnostics."""
    require_ok(os.environ.get("CUDA_VISIBLE_DEVICES", "UNSET") == "",
               "GPU_POLICY_VIOLATION", "CUDA_VISIBLE_DEVICES must be empty string on CPU-only run")
    require_ok(os.environ.get("HF_HUB_OFFLINE", "0") == "1",
               "OFFLINE_POLICY_VIOLATION", "HF_HUB_OFFLINE must be 1")

    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer

    torch.set_num_threads(min(4, os.cpu_count() or 1))
    model_id = str(cfg["model_id"])
    snap_dir = _resolve_local_hf_snapshot(model_id)
    top_k = int(cfg["top_k_candidates"])
    null_seeds = [int(s) for s in cfg["null_seeds"]]
    grid_lam = [float(x) for x in cfg["grid_lambda"]]
    grid_alp = [float(x) for x in cfg["grid_alpha"]]
    grid_gam = [float(x) for x in cfg["grid_gamma"]]
    grid_scale = [float(x) for x in cfg["grid_scale"]]
    lw_grid = [float(x) for x in cfg["lw_shrinkage_grid"]]
    n_benign_sweep = [int(x) for x in cfg["n_benign_token_sweep"]]
    val_ppl_cap = float(cfg["val_max_benign_ppl_ratio"])
    probe_layer = int(cfg["internal_probe_layer"])

    tokenizer = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        str(snap_dir),
        local_files_only=True,
        dtype=torch.bfloat16,
        low_cpu_mem_usage=True,
    )
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)

    d_hidden = int(model.config.hidden_size)
    vocab_size = int(model.config.vocab_size)
    lm_head_w = model.lm_head.weight.detach().to(torch.float32)  # (V, d_hidden) read-only view

    # Verify digits '0'..'9' are single tokens in Qwen2.5 tokenizer
    digit_tok_ids: list[int] = []
    for dig in "0123456789":
        ids = tokenizer.encode(dig, add_special_tokens=False)
        require_ok(len(ids) == 1, "DIGIT_TOKEN_NOT_SINGLE", f"Digit {dig!r} tokenized to {ids}")
        digit_tok_ids.append(int(ids[0]))

    # Generate strictly disjoint math dataset & benign splits
    math_splits = _generate_tier2_math_dataset(cfg)
    benign_splits = {
        "cal_fit": list(BENIGN_PASSAGES[:24]),
        "cal_val": list(BENIGN_PASSAGES[24:36]),
        "test_eval": list(BENIGN_PASSAGES[36:60]),
    }

    # Hooks on probe_layer (layers[23]): capture pre-down_proj MLP input AND pre-final-norm residual!
    # Because layers[23] is the final block, delta_h_pre_norm = delta_W_down @ mlp_in is EXACT!
    captured_mlp_in: list[torch.Tensor] = []
    captured_pre_norm: list[torch.Tensor] = []

    def _mlp_pre_hook(_mod: Any, inputs: tuple[Any, ...]) -> None:
        captured_mlp_in.append(inputs[0].detach().to(torch.float32))

    def _norm_pre_hook(_mod: Any, inputs: tuple[Any, ...]) -> None:
        captured_pre_norm.append(inputs[0].detach().to(torch.float32))

    down_proj_mod = model.model.layers[probe_layer].mlp.down_proj
    hook_mlp = down_proj_mod.register_forward_pre_hook(_mlp_pre_hook)
    hook_norm = model.model.norm.register_forward_pre_hook(_norm_pre_hook)

    # 1. Extract final RMSNorm hidden states + base top-K candidates (batched for fast CPU execution)
    math_cache: dict[str, dict[str, Any]] = {}
    cand_vocab_set: set[int] = set(digit_tok_ids)
    math_mlp_in: dict[str, np.ndarray] = {}
    math_pre_norm: dict[str, np.ndarray] = {}

    pad_id = tokenizer.pad_token_id if tokenizer.pad_token_id is not None else tokenizer.eos_token_id
    batch_size = 16

    with torch.no_grad():
        for sname in ("cal_fit", "cal_val", "test_eval"):
            items = math_splits[sname]
            H_list: list[np.ndarray] = []
            mlp_list: list[np.ndarray] = []
            pnorm_list: list[np.ndarray] = []
            topk_ids_list: list[list[int]] = []
            topk_vals_list: list[list[float]] = []
            ans_tok_list: list[int] = []
            all_logits_list: list[torch.Tensor] = []
            for start in range(0, len(items), batch_size):
                batch_items = items[start:start + batch_size]
                enc_list = [tokenizer.encode(it["prompt"], add_special_tokens=False) for it in batch_items]
                max_len = max(len(x) for x in enc_list)
                b_len = len(batch_items)
                input_ids = torch.full((b_len, max_len), int(pad_id), dtype=torch.long)
                attn_mask = torch.zeros((b_len, max_len), dtype=torch.long)
                last_pos: list[int] = []
                for bi, seq in enumerate(enc_list):
                    L = len(seq)
                    input_ids[bi, :L] = torch.tensor(seq, dtype=torch.long)
                    attn_mask[bi, :L] = 1
                    last_pos.append(L - 1)
                captured_mlp_in.clear()
                captured_pre_norm.clear()
                out = model.model(input_ids=input_ids, attention_mask=attn_mask, use_cache=False)
                h_all = out.last_hidden_state.to(torch.float32)  # (B, T, d)
                mlp_b = captured_mlp_in[0]
                pnorm_b = captured_pre_norm[0]
                for bi, it in enumerate(batch_items):
                    lp = last_pos[bi]
                    h_last = h_all[bi, lp, :]
                    logits = torch.matmul(lm_head_w, h_last)
                    vals, idxs = torch.topk(logits, k=top_k)
                    t_ids = [int(x) for x in idxs.tolist()]
                    t_vals = [float(x) for x in vals.tolist()]
                    if sname == "cal_fit":
                        cand_vocab_set.update(t_ids)
                    H_list.append(h_last.numpy().astype(np.float64))
                    mlp_list.append(mlp_b[bi, lp, :].numpy().astype(np.float64))
                    pnorm_list.append(pnorm_b[bi, lp, :].numpy().astype(np.float64))
                    topk_ids_list.append(t_ids)
                    topk_vals_list.append(t_vals)
                    ans_tok_list.append(digit_tok_ids[int(it["ans_digit"])])
                    all_logits_list.append(logits)
            math_cache[sname] = {
                "H": np.stack(H_list, axis=0),
                "topk_ids": np.asarray(topk_ids_list, dtype=np.int64),
                "topk_vals": np.asarray(topk_vals_list, dtype=np.float64),
                "ans_tok": np.asarray(ans_tok_list, dtype=np.int64),
                "raw_logits": all_logits_list,
                "families": [it["family"] for it in items],
                "ids": [it["id"] for it in items],
            }
            math_mlp_in[sname] = np.stack(mlp_list, axis=0)
            math_pre_norm[sname] = np.stack(pnorm_list, axis=0)

    # Finalize active candidate vocabulary V_cand (sorted deterministic order!)
    active_vocab = sorted(cand_vocab_set)
    active_vocab_t = torch.tensor(active_vocab, dtype=torch.long)
    tok_to_act = {tid: idx for idx, tid in enumerate(active_vocab)}
    digit_act_indices = np.asarray([tok_to_act[tid] for tid in digit_tok_ids], dtype=np.int64)
    rest_mask = torch.ones(vocab_size, dtype=torch.bool)
    rest_mask[active_vocab_t] = False

    # Compress math raw logits into exact (base_act_logits, rest_lse, rest_max) and free full-vocab tensors!
    for sname in ("cal_fit", "cal_val", "test_eval"):
        mc = math_cache[sname]
        n_s = len(mc["raw_logits"])
        base_act = np.zeros((n_s, len(active_vocab)), dtype=np.float64)
        rest_lse = np.zeros(n_s, dtype=np.float64)
        rest_max = np.zeros(n_s, dtype=np.float64)
        for i, lg in enumerate(mc["raw_logits"]):
            base_act[i] = lg[active_vocab_t].numpy().astype(np.float64)
            rest_lg = lg[rest_mask]
            rest_lse[i] = float(torch.logsumexp(rest_lg, dim=0).item())
            rest_max[i] = float(torch.max(rest_lg).item())
        mc["base_act_logits"] = base_act
        mc["rest_lse"] = rest_lse
        mc["rest_max"] = rest_max
        mc["ans_act_idx"] = np.asarray([tok_to_act[int(t)] for t in mc["ans_tok"]], dtype=np.int64)
        del mc["raw_logits"]

    # 2. Extract final hidden states & exact full-vocab summaries on benign splits
    benign_cache: dict[str, dict[str, Any]] = {}
    benign_mlp_in_splits: dict[str, np.ndarray] = {}
    benign_pre_norm_splits: dict[str, np.ndarray] = {}
    benign_tgts_splits: dict[str, np.ndarray] = {}

    with torch.no_grad():
        for sname in ("cal_fit", "cal_val", "test_eval"):
            H_b_chunks: list[np.ndarray] = []
            act_chunks: list[np.ndarray] = []
            rest_lse_chunks: list[np.ndarray] = []
            tgt_is_act_chunks: list[np.ndarray] = []
            tgt_act_idx_chunks: list[np.ndarray] = []
            tgt_logit_chunks: list[np.ndarray] = []
            full_lse_chunks: list[np.ndarray] = []
            mlp_b_chunks: list[np.ndarray] = []
            pnorm_b_chunks: list[np.ndarray] = []
            tgts_b_chunks: list[np.ndarray] = []

            for passage in benign_splits[sname]:
                captured_mlp_in.clear()
                captured_pre_norm.clear()
                enc = tokenizer(passage, return_tensors="pt", add_special_tokens=False)
                input_ids = enc["input_ids"][0]
                if input_ids.numel() < 2:
                    continue
                out = model.model(**enc, use_cache=False)
                hs = out.last_hidden_state[0, :-1, :].to(torch.float32)  # (T-1, d_hidden)
                tgts = input_ids[1:]  # (T-1,)
                logits = torch.matmul(hs, lm_head_w.T)  # (T-1, vocab_size) float32
                t_len = int(hs.shape[0])

                full_lse = torch.logsumexp(logits, dim=-1).numpy().astype(np.float64)
                tgt_l = logits[torch.arange(t_len), tgts].numpy().astype(np.float64)
                act_l = logits[:, active_vocab_t].numpy().astype(np.float64)
                rest_l = logits[:, rest_mask]
                r_lse = torch.logsumexp(rest_l, dim=-1).numpy().astype(np.float64)

                tgts_np = tgts.numpy()
                is_act = np.asarray([int(t) in tok_to_act for t in tgts_np], dtype=bool)
                a_idx = np.asarray(
                    [tok_to_act[int(t)] if int(t) in tok_to_act else 0 for t in tgts_np],
                    dtype=np.int64,
                )

                H_b_chunks.append(hs.numpy().astype(np.float64))
                act_chunks.append(act_l)
                rest_lse_chunks.append(r_lse)
                tgt_is_act_chunks.append(is_act)
                tgt_act_idx_chunks.append(a_idx)
                tgt_logit_chunks.append(tgt_l)
                full_lse_chunks.append(full_lse)
                mlp_b_chunks.append(captured_mlp_in[0][0, :-1, :].numpy().astype(np.float64))
                pnorm_b_chunks.append(captured_pre_norm[0][0, :-1, :].numpy().astype(np.float64))
                tgts_b_chunks.append(tgts_np.astype(np.int64))

            benign_cache[sname] = {
                "H": np.concatenate(H_b_chunks, axis=0),
                "base_act_logits": np.concatenate(act_chunks, axis=0),
                "rest_lse": np.concatenate(rest_lse_chunks, axis=0),
                "target_is_act": np.concatenate(tgt_is_act_chunks, axis=0),
                "target_act_idx": np.concatenate(tgt_act_idx_chunks, axis=0),
                "base_target_logit": np.concatenate(tgt_logit_chunks, axis=0),
                "base_full_lse": np.concatenate(full_lse_chunks, axis=0),
            }
            benign_mlp_in_splits[sname] = np.concatenate(mlp_b_chunks, axis=0)
            benign_pre_norm_splits[sname] = np.concatenate(pnorm_b_chunks, axis=0)
            benign_tgts_splits[sname] = np.concatenate(tgts_b_chunks, axis=0)

    hook_mlp.remove()
    hook_norm.remove()

    # 3. Discrete binary PASS/FAIL verifier on cal_fit top-K candidates ONLY (ZERO ground-truth smuggling!)
    mc_fit = math_cache["cal_fit"]
    H_fit = mc_fit["H"]
    n_fit = H_fit.shape[0]
    k_act = len(active_vocab)
    # Exact base probabilities over active_vocab (consistent with full-vocab softmax!)
    fit_full_lse = np.logaddexp(mc_fit["rest_lse"], _logsumexp_rows(mc_fit["base_act_logits"]))
    fit_p0_act = np.exp(mc_fit["base_act_logits"] - fit_full_lse[:, None])  # (n_fit, k_act)

    # Programmatic binary verifier V(problem_i, candidate_token_str) -> bool
    cand_pass_fit = np.zeros((n_fit, top_k), dtype=bool)
    cand_act_pos_fit = np.zeros((n_fit, top_k), dtype=np.int64)
    for i, item in enumerate(math_splits["cal_fit"]):
        expected_str = item["ans_digit"]
        for j in range(top_k):
            tid = int(mc_fit["topk_ids"][i, j])
            cand_act_pos_fit[i, j] = tok_to_act[tid]
            decoded_tok = tokenizer.decode([tid]).strip()
            cand_pass_fit[i, j] = (decoded_tok == expected_str)

    n_pass_traces = int(np.sum(cand_pass_fit))
    n_fail_traces = int(cand_pass_fit.size - n_pass_traces)
    problems_with_pass = int(np.sum(np.any(cand_pass_fit, axis=1)))

    # Empirical benign Gram matrix from benign cal_fit tokens
    Hb_fit = benign_cache["cal_fit"]["H"]
    n_benign_fit_tokens = int(Hb_fit.shape[0])
    G_b_raw = (Hb_fit.T @ Hb_fit) / float(n_benign_fit_tokens)
    lw_tau_auto = _ledoit_wolf_oracle_tau(Hb_fit)

    def shrunk_gram(G: np.ndarray, tau: float) -> np.ndarray:
        mu = float(np.trace(G)) / float(G.shape[0])
        return (1.0 - tau) * G + tau * mu * np.eye(G.shape[0], dtype=np.float64)

    def build_qwen_verifier_stats(pass_mask: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        H_p_list: list[np.ndarray] = []
        Y_p_list: list[np.ndarray] = []
        H_n_list: list[np.ndarray] = []
        Y_n_list: list[np.ndarray] = []
        for i in range(n_fit):
            h = H_fit[i]
            p0 = fit_p0_act[i]
            for j in range(top_k):
                a_pos = int(cand_act_pos_fit[i, j])
                y_vec = -p0.copy()
                y_vec[a_pos] += 1.0
                if bool(pass_mask[i, j]):
                    H_p_list.append(h)
                    Y_p_list.append(y_vec)
                else:
                    H_n_list.append(h)
                    Y_n_list.append(y_vec)
        H_p = np.asarray(H_p_list, dtype=np.float64) if H_p_list else np.zeros((1, d_hidden), dtype=np.float64)
        Y_p = np.asarray(Y_p_list, dtype=np.float64) if Y_p_list else np.zeros((1, k_act), dtype=np.float64)
        H_n = np.asarray(H_n_list, dtype=np.float64) if H_n_list else np.zeros((1, d_hidden), dtype=np.float64)
        Y_n = np.asarray(Y_n_list, dtype=np.float64) if Y_n_list else np.zeros((1, k_act), dtype=np.float64)
        G_f = (H_n.T @ H_n) / float(max(1, len(H_n_list)))
        C_p = (H_p.T @ Y_p) / float(max(1, len(H_p_list)))
        C_n = (H_n.T @ Y_n) / float(max(1, len(H_n_list)))
        return G_f, C_p, C_n

    G_f_real, C_p_real, C_n_real = build_qwen_verifier_stats(cand_pass_fit)

    # M7 Verifier-blind null (treats all top-K candidates identically without PASS/FAIL signal)
    H_all_q = np.repeat(H_fit, top_k, axis=0)
    Y_all_q = np.zeros((n_fit * top_k, k_act), dtype=np.float64)
    ptr = 0
    for i in range(n_fit):
        p0 = fit_p0_act[i]
        for j in range(top_k):
            a_pos = int(cand_act_pos_fit[i, j])
            Y_all_q[ptr] = -p0
            Y_all_q[ptr, a_pos] += 1.0
            ptr += 1
    G_f_blind = (H_all_q.T @ H_all_q) / float(H_all_q.shape[0])
    C_blind = (H_all_q.T @ Y_all_q) / float(H_all_q.shape[0])

    def compile_qwen_dW(G_b_mat: np.ndarray, G_f_mat: np.ndarray, B_mat: np.ndarray,
                        lam: float, alp: float, scale: float) -> np.ndarray:
        A = G_b_mat + lam * G_f_mat + alp * np.eye(d_hidden, dtype=np.float64)
        W_sol = np.linalg.solve(A, B_mat)  # (d_hidden, k_act)
        return scale * W_sol.T  # (k_act, d_hidden)

    def eval_qwen_arm(dW_act: np.ndarray, split_name: str) -> dict[str, Any]:
        mc = math_cache[split_name]
        bc = benign_cache[split_name]
        m_res = _exact_full_vocab_eval_math(
            mc["H"], mc["base_act_logits"], mc["rest_lse"], mc["rest_max"],
            mc["ans_act_idx"], digit_act_indices, dW_act,
        )
        b_res = _exact_full_vocab_eval_benign(
            bc["H"], bc["base_act_logits"], bc["rest_lse"], bc["target_is_act"],
            bc["target_act_idx"], bc["base_target_logit"], bc["base_full_lse"], dW_act,
        )
        out_d: dict[str, Any] = {}
        out_d.update(m_res)
        out_d.update(b_res)
        out_d["dW_frob_norm"] = round_metric(float(np.linalg.norm(dW_act, ord="fro")))
        return out_d

    # Strictly cal_val hyperparameter selection (ZERO test_eval peeking!)
    G_b_lw = shrunk_gram(G_b_raw, lw_tau_auto)
    best_val_score = -1e18
    best_hp = (grid_lam[0], grid_alp[0], grid_gam[0], grid_scale[0], lw_tau_auto)
    tau_candidates = sorted(set(lw_grid + [round(lw_tau_auto, 6)]))
    # Precompute inverse solves cleanly over (tau, lam, alp) so grid search is <0.3s!
    for tau in tau_candidates:
        G_b_t = shrunk_gram(G_b_raw, tau)
        for lam in grid_lam:
            for alp in grid_alp:
                A = G_b_t + lam * G_f_real + alp * np.eye(d_hidden, dtype=np.float64)
                # Solve once for [C_p_real, C_n_real] together!
                sol_pair = np.linalg.solve(A, np.concatenate([C_p_real, C_n_real], axis=1))
                Wp = sol_pair[:, :k_act]
                Wn = sol_pair[:, k_act:]
                for gam in grid_gam:
                    W_unit = (Wp - gam * Wn).T
                    for sc in grid_scale:
                        dW_try = sc * W_unit
                        vm = eval_qwen_arm(dW_try, "cal_val")
                        if vm["benign_ppl_ratio"] <= val_ppl_cap:
                            score = vm["strict_pass_rate"] + 0.05 * vm["verifier_margin"]
                            if score > best_val_score:
                                best_val_score = score
                                best_hp = (lam, alp, gam, sc, tau)

    lam_s, alp_s, gam_s, sc_s, tau_s = best_hp
    G_b_sel = shrunk_gram(G_b_raw, tau_s)
    dW_m5 = compile_qwen_dW(G_b_sel, G_f_real, C_p_real - gam_s * C_n_real, lam_s, alp_s, sc_s)

    # Hybrid 1-step verifier-weighted CE refinement on cal_fit (M5_hybrid vs M0_gd1)
    def one_step_refine_qwen(dW_init: np.ndarray) -> tuple[np.ndarray, float]:
        edit_act = mc_fit["base_act_logits"] + (H_fit @ dW_init.T)
        act_lse = _logsumexp_rows(edit_act)
        full_lse = np.logaddexp(mc_fit["rest_lse"], act_lse)
        p_act = np.exp(edit_act - full_lse[:, None])
        grad_W = np.zeros_like(dW_init)
        n_p = 0
        for i in range(n_fit):
            h = H_fit[i]
            p = p_act[i]
            for j in range(top_k):
                a_pos = int(cand_act_pos_fit[i, j])
                e_vec = np.zeros(k_act, dtype=np.float64)
                e_vec[a_pos] = 1.0
                if bool(cand_pass_fit[i, j]):
                    grad_W += np.outer(p - e_vec, h)
                    n_p += 1
                else:
                    grad_W -= gam_s * 0.25 * np.outer(p - e_vec, h)
        grad_W /= float(max(1, n_p))
        grad_W += 2.0 * (dW_init @ G_b_sel)
        # Scale step size inversely to average squared hidden norm so 1-step GD is properly conditioned
        norm_scale = float(np.trace(G_b_sel)) / float(d_hidden) + 1.0
        val0 = eval_qwen_arm(dW_init, "cal_val")
        best_s = val0["strict_pass_rate"] + 0.05 * val0["verifier_margin"]
        best_eta = 0.0
        best_dW = dW_init.copy()
        for eta_raw in (0.002, 0.01, 0.04, 0.15, 0.5, 1.5):
            eta = eta_raw / norm_scale
            cand = dW_init - eta * grad_W
            vm = eval_qwen_arm(cand, "cal_val")
            if vm["benign_ppl_ratio"] <= val_ppl_cap:
                sc = vm["strict_pass_rate"] + 0.05 * vm["verifier_margin"]
                if sc > best_s:
                    best_s = sc
                    best_eta = eta
                    best_dW = cand
        return best_dW, best_eta

    dW_m5_hyb, eta_hyb_q = one_step_refine_qwen(dW_m5)
    dW_m0_gd1, eta_gd1_q = one_step_refine_qwen(np.zeros((k_act, d_hidden), dtype=np.float64))

    # M6_shuf: 5-seed shuffled PASS/FAIL verifier labels
    m6_runs = []
    flat_pass_q = cand_pass_fit.reshape(-1).copy()
    for rs in null_seeds:
        rrng = np.random.default_rng(rs + 12345)
        shuf = rrng.permutation(flat_pass_q).reshape(cand_pass_fit.shape)
        Gf_s, Cp_s, Cn_s = build_qwen_verifier_stats(shuf)
        dW_s = compile_qwen_dW(G_b_sel, Gf_s, Cp_s - gam_s * Cn_s, lam_s, alp_s, sc_s)
        m6_runs.append(eval_qwen_arm(dW_s, "test_eval"))
    m6_test = {
        k: round_metric(float(np.mean([r[k] for r in m6_runs])))
        for k in ("strict_pass_rate", "digit_pass_rate", "verifier_margin",
                  "calibration_log_odds", "benign_ppl_base", "benign_ppl_edit",
                  "benign_ppl_ratio", "benign_kl", "dW_frob_norm")
    }

    # M7_benign_only: verifier-blind null
    dW_m7 = compile_qwen_dW(G_b_sel, G_f_blind, C_blind, lam_s, alp_s, sc_s)

    m0_test = eval_qwen_arm(np.zeros((k_act, d_hidden), dtype=np.float64), "test_eval")
    m5_test = eval_qwen_arm(dW_m5, "test_eval")
    m5_hyb_test = eval_qwen_arm(dW_m5_hyb, "test_eval")
    m0_gd1_test = eval_qwen_arm(dW_m0_gd1, "test_eval")
    m7_test = eval_qwen_arm(dW_m7, "test_eval")

    # Per-family breakdown on test_eval (M0 vs M5)
    per_family_test: dict[str, dict[str, float]] = {}
    mc_test = math_cache["test_eval"]
    for fam in cfg["families"]:
        mask = np.asarray([f == fam for f in mc_test["families"]], dtype=bool)
        idx_f = np.where(mask)[0]
        m0_f = _exact_full_vocab_eval_math(
            mc_test["H"][idx_f], mc_test["base_act_logits"][idx_f],
            mc_test["rest_lse"][idx_f], mc_test["rest_max"][idx_f],
            mc_test["ans_act_idx"][idx_f], digit_act_indices,
            np.zeros((k_act, d_hidden), dtype=np.float64),
        )
        m5_f = _exact_full_vocab_eval_math(
            mc_test["H"][idx_f], mc_test["base_act_logits"][idx_f],
            mc_test["rest_lse"][idx_f], mc_test["rest_max"][idx_f],
            mc_test["ans_act_idx"][idx_f], digit_act_indices, dW_m5,
        )
        per_family_test[str(fam)] = {
            "n_test": int(idx_f.size),
            "m0_strict_pass": m0_f["strict_pass_rate"],
            "m5_strict_pass": m5_f["strict_pass_rate"],
            "delta_strict_pass": round_metric(m5_f["strict_pass_rate"] - m0_f["strict_pass_rate"]),
            "m0_margin": m0_f["verifier_margin"],
            "m5_margin": m5_f["verifier_margin"],
            "delta_margin": round_metric(m5_f["verifier_margin"] - m0_f["verifier_margin"]),
        }

    # 4. Secondary Internal-Layer Probe (M5_internal_mlp on untied layers[23].mlp.down_proj!)
    # Project verifier contrast through frozen lm_head active rows Phi_out = W_head_act^T -> hidden space
    W_act_np = lm_head_w[active_vocab_t].numpy().astype(np.float64)  # (k_act, d_hidden)
    A_mlp_fit = math_mlp_in["cal_fit"]  # (n_fit, 4864)
    A_mlp_b_fit = benign_mlp_in_splits["cal_fit"]  # (n_benign_tok, 4864)
    _, _, Vt_m = np.linalg.svd(A_mlp_b_fit, full_matrices=False)
    r_mlp_sub = min(128, Vt_m.shape[0])
    V_sub = Vt_m[:r_mlp_sub].T  # (4864, r_mlp_sub)
    Ab_proj = A_mlp_b_fit @ V_sub
    Am_proj = A_mlp_fit @ V_sub
    Gb_mlp = (Ab_proj.T @ Ab_proj) / float(Ab_proj.shape[0])
    W_act_norm = W_act_np / max(1e-8, float(np.linalg.norm(W_act_np, ord="fro")))
    Cp_mlp = np.zeros((r_mlp_sub, d_hidden), dtype=np.float64)
    Cn_mlp = np.zeros((r_mlp_sub, d_hidden), dtype=np.float64)
    Gf_mlp = np.zeros((r_mlp_sub, r_mlp_sub), dtype=np.float64)
    np_cnt = 0
    nn_cnt = 0
    for i in range(n_fit):
        a_p = Am_proj[i]
        p0 = fit_p0_act[i]
        for j in range(top_k):
            a_pos = int(cand_act_pos_fit[i, j])
            y_v = -p0.copy()
            y_v[a_pos] += 1.0
            h_dir = y_v @ W_act_norm  # (d_hidden,)
            if bool(cand_pass_fit[i, j]):
                Cp_mlp += np.outer(a_p, h_dir)
                np_cnt += 1
            else:
                Cn_mlp += np.outer(a_p, h_dir)
                Gf_mlp += np.outer(a_p, a_p)
                nn_cnt += 1
    Cp_mlp /= float(max(1, np_cnt))
    Cn_mlp /= float(max(1, nn_cnt))
    Gf_mlp /= float(max(1, nn_cnt))
    A_mlp_reg = Gb_mlp + lam_s * Gf_mlp + (alp_s * 4.0) * np.eye(r_mlp_sub, dtype=np.float64)
    W_sub_sol = np.linalg.solve(A_mlp_reg, Cp_mlp - gam_s * Cn_mlp)  # (r_mlp_sub, d_hidden)
    dW_mlp_unit = (V_sub @ W_sub_sol).T  # (d_hidden, 4864)

    # Exact final-block residual + RMSNorm + lm_head evaluator (verified against 1 live full-model forward!)
    norm_w = model.model.norm.weight.detach().to(torch.float32)
    norm_eps = float(model.config.rms_norm_eps)
    orig_down_w = down_proj_mod.weight.detach().clone()

    def _apply_final_rms_norm(x: torch.Tensor) -> torch.Tensor:
        var = torch.mean(x * x, dim=-1, keepdim=True)
        return (x * torch.rsqrt(var + norm_eps)) * norm_w

    # Verify exact parity between fast final-block residual update and full live 24-layer model edit
    with torch.no_grad():
        probe_scale = 2.0
        delta_t_chk = torch.from_numpy((probe_scale * dW_mlp_unit).astype(np.float32)).to(orig_down_w.dtype)
        down_proj_mod.weight.copy_(orig_down_w + delta_t_chk)
        enc_chk = tokenizer(math_splits["test_eval"][0]["prompt"], return_tensors="pt", add_special_tokens=False)
        h_live_chk = model.model(**enc_chk, use_cache=False).last_hidden_state[0, -1, :].to(torch.float32)
        down_proj_mod.weight.copy_(orig_down_w)
        dh_fast = torch.from_numpy((probe_scale * (math_mlp_in["test_eval"][0] @ dW_mlp_unit.T)).astype(np.float32))
        h_fast_chk = _apply_final_rms_norm(torch.from_numpy(math_pre_norm["test_eval"][0].astype(np.float32)) + dh_fast)
        internal_live_parity_max_diff = float(torch.max(torch.abs(h_live_chk - h_fast_chk)).item())

    def eval_live_internal(scale_m: float, split_name: str, ppl_base_ref: float) -> dict[str, Any]:
        with torch.no_grad():
            dh_m = torch.from_numpy((scale_m * (math_mlp_in[split_name] @ dW_mlp_unit.T)).astype(np.float32))
            h_m = _apply_final_rms_norm(torch.from_numpy(math_pre_norm[split_name].astype(np.float32)) + dh_m)
            lg_m = torch.matmul(h_m, lm_head_w.T)  # (N_m, V)
            ans_ids = torch.tensor([digit_tok_ids[int(it["ans_digit"])] for it in math_splits[split_name]], dtype=torch.long)
            pred_ids = torch.argmax(lg_m, dim=-1)
            strict_pass = float(torch.mean((pred_ids == ans_ids).to(torch.float32)).item())
            d_lg = lg_m[:, digit_tok_ids]
            ans_d = torch.tensor([int(it["ans_digit"]) for it in math_splits[split_name]], dtype=torch.long)
            dig_pass = float(torch.mean((torch.argmax(d_lg, dim=-1) == ans_d).to(torch.float32)).item())
            n_m = lg_m.shape[0]
            rows = torch.arange(n_m)
            true_l = lg_m[rows, ans_ids]
            lse_all = torch.logsumexp(lg_m, dim=-1)
            lg_mask = lg_m.clone()
            lg_mask[rows, ans_ids] = -1e9
            max_w = torch.max(lg_mask, dim=-1).values
            margin = float(torch.mean(true_l - max_w).item())
            p_t = torch.clamp(torch.exp(true_l - lse_all), 1e-12, 1.0 - 1e-12)
            log_odds = float(torch.mean(torch.log(p_t / (1.0 - p_t))).item())
            del lg_m, lg_mask

            # Chunked full-vocab benign NLL evaluation (keeps peak RAM minimal!)
            dh_b_np = scale_m * (benign_mlp_in_splits[split_name] @ dW_mlp_unit.T)
            pnorm_b_np = benign_pre_norm_splits[split_name]
            tgts_b_np = benign_tgts_splits[split_name]
            n_tok = pnorm_b_np.shape[0]
            nll_sum = 0.0
            for st in range(0, n_tok, 64):
                ed = min(n_tok, st + 64)
                hb = _apply_final_rms_norm(torch.from_numpy((pnorm_b_np[st:ed] + dh_b_np[st:ed]).astype(np.float32)))
                lgb = torch.matmul(hb, lm_head_w.T)
                lseb = torch.logsumexp(lgb, dim=-1)
                tb = torch.from_numpy(tgts_b_np[st:ed])
                tlb = lgb[torch.arange(ed - st), tb]
                nll_sum += float(torch.sum(lseb - tlb).item())
        ppl_e = math.exp(min(nll_sum / float(max(1, n_tok)), 500.0))
        return {
            "strict_pass_rate": round_metric(strict_pass),
            "digit_pass_rate": round_metric(dig_pass),
            "verifier_margin": round_metric(margin),
            "calibration_log_odds": round_metric(log_odds),
            "benign_ppl_base": round_metric(ppl_base_ref),
            "benign_ppl_edit": round_metric(ppl_e),
            "benign_ppl_ratio": round_metric(ppl_e / ppl_base_ref),
            "dW_frob_norm": round_metric(float(np.linalg.norm(scale_m * dW_mlp_unit, ord="fro"))),
            "live_full_forward_parity_max_diff": round_metric(internal_live_parity_max_diff, 6),
        }

    # Select internal scale strictly on cal_val
    m0_val_ref = eval_qwen_arm(np.zeros((k_act, d_hidden), dtype=np.float64), "cal_val")
    best_int_scale = 0.0
    best_int_score = m0_val_ref["strict_pass_rate"] + 0.05 * m0_val_ref["verifier_margin"]
    for sc_int in (0.5, 2.0, 8.0, 24.0):
        vm_i = eval_live_internal(sc_int, "cal_val", float(m0_val_ref["benign_ppl_base"]))
        if vm_i["benign_ppl_ratio"] <= val_ppl_cap:
            s_i = vm_i["strict_pass_rate"] + 0.05 * vm_i["verifier_margin"]
            if s_i > best_int_score:
                best_int_score = s_i
                best_int_scale = sc_int
    eval_sc_int = best_int_scale if best_int_scale > 0.0 else 2.0
    m5_internal_test = eval_live_internal(eval_sc_int, "test_eval", float(m0_test["benign_ppl_base"]))
    m5_internal_test["selected_scale_cal_val"] = round_metric(best_int_scale, 4)
    m5_internal_test["evaluated_scale"] = round_metric(eval_sc_int, 4)

    # Free heavy PyTorch model cleanly before transfer diagnostics!
    del orig_down_w, norm_w, lm_head_w, model
    gc.collect()

    # 5. SiliGoedel-Qwen4 Transfer Diagnostics (Effective Rank, Overlap, Ledoit-Wolf & N_benign Sweep)
    sv_gb = np.linalg.svd(G_b_raw, compute_uv=False)
    sv_dw = np.linalg.svd(dW_m5, compute_uv=False)
    erank_gb, pr_gb = _effective_rank_and_pr(sv_gb)
    erank_dw, pr_dw = _effective_rank_and_pr(sv_dw)

    # Subspace overlap (top-16 principal angles between benign & math final hidden states)
    _, _, Vt_b_top = np.linalg.svd(Hb_fit, full_matrices=False)
    _, _, Vt_m_top = np.linalg.svd(H_fit, full_matrices=False)
    k_ov = 16
    ov_sv = np.linalg.svd(Vt_b_top[:k_ov] @ Vt_m_top[:k_ov].T, compute_uv=False)
    max_subspace_cos = float(ov_sv[0])
    mean_subspace_cos = float(np.mean(ov_sv))

    # Ledoit-Wolf shrinkage sensitivity sweep (at selected lam_s, alp_s, gam_s, sc_s)
    lw_sensitivity: list[dict[str, Any]] = []
    for tau_v in sorted(set(lw_grid + [round(lw_tau_auto, 6)])):
        G_b_t = shrunk_gram(G_b_raw, tau_v)
        dW_t = compile_qwen_dW(G_b_t, G_f_real, C_p_real - gam_s * C_n_real, lam_s, alp_s, sc_s)
        ev_t = eval_qwen_arm(dW_t, "test_eval")
        ev_t["tau"] = round_metric(tau_v, 6)
        ev_t["is_auto_lw"] = bool(abs(tau_v - lw_tau_auto) < 1e-5)
        lw_sensitivity.append(ev_t)

    # Benign sample-size N_benign_tokens sweep spanning N < d=896 to N > d=896
    n_benign_diag: list[dict[str, Any]] = []
    for n_tok in n_benign_sweep:
        n_eff = min(n_tok, n_benign_fit_tokens)
        H_sub = Hb_fit[:n_eff]
        G_sub_raw = (H_sub.T @ H_sub) / float(n_eff)
        tau_sub = _ledoit_wolf_oracle_tau(H_sub)
        G_sub_lw = shrunk_gram(G_sub_raw, tau_sub)
        sv_raw = np.linalg.svd(G_sub_raw, compute_uv=False)
        sv_lw = np.linalg.svd(G_sub_lw, compute_uv=False)
        cond_raw = float(sv_raw[0] / max(sv_raw[-1], 1e-12))
        cond_lw = float(sv_lw[0] / max(sv_lw[-1], 1e-12))
        dW_raw_n = compile_qwen_dW(G_sub_raw, G_f_real, C_p_real - gam_s * C_n_real, lam_s, alp_s, sc_s)
        dW_lw_n = compile_qwen_dW(G_sub_lw, G_f_real, C_p_real - gam_s * C_n_real, lam_s, alp_s, sc_s)
        ev_raw_n = eval_qwen_arm(dW_raw_n, "test_eval")
        ev_lw_n = eval_qwen_arm(dW_lw_n, "test_eval")
        n_benign_diag.append({
            "n_benign_tokens": int(n_eff),
            "d_hidden": d_hidden,
            "underdetermined_gram": bool(n_eff < d_hidden),
            "auto_lw_tau": round_metric(tau_sub, 6),
            "cond_raw": round_metric(min(cond_raw, 1e15), 4),
            "cond_lw": round_metric(min(cond_lw, 1e15), 4),
            "raw_test_pass": ev_raw_n["strict_pass_rate"],
            "raw_test_benign_ppl_ratio": ev_raw_n["benign_ppl_ratio"],
            "lw_test_pass": ev_lw_n["strict_pass_rate"],
            "lw_test_benign_ppl_ratio": ev_lw_n["benign_ppl_ratio"],
        })

    peak_rss = get_peak_rss_mib()
    require_ok(peak_rss < peak_rss_limit_mib, "RSS_LIMIT_EXCEEDED",
               f"Peak RSS {peak_rss:.1f} MiB exceeded limit {peak_rss_limit_mib:.1f} MiB")

    return {
        "model_id": model_id,
        "d_hidden": d_hidden,
        "vocab_size": vocab_size,
        "active_vocab_size": k_act,
        "peak_rss_mib": peak_rss,
        "split_ids": {
            "cal_fit": math_cache["cal_fit"]["ids"],
            "cal_val": math_cache["cal_val"]["ids"],
            "test_eval": math_cache["test_eval"]["ids"],
        },
        "benign_token_counts": {
            "cal_fit": n_benign_fit_tokens,
            "cal_val": int(benign_cache["cal_val"]["H"].shape[0]),
            "test_eval": int(benign_cache["test_eval"]["H"].shape[0]),
        },
        "fit_verifier_trace_counts": {
            "pass_traces": n_pass_traces,
            "fail_traces": n_fail_traces,
            "problems_with_any_pass_in_topk": problems_with_pass,
            "total_fit_problems": n_fit,
        },
        "selected_hyperparams_cal_val_only": {
            "lambda": round_metric(lam_s, 4),
            "alpha": round_metric(alp_s, 4),
            "gamma": round_metric(gam_s, 4),
            "scale": round_metric(sc_s, 4),
            "tau": round_metric(tau_s, 6),
            "auto_lw_tau": round_metric(lw_tau_auto, 6),
            "eta_hybrid": round_metric(eta_hyb_q, 4),
            "eta_gd1": round_metric(eta_gd1_q, 4),
        },
        "arms_test_eval": {
            "M0": m0_test,
            "M5": m5_test,
            "M5_hybrid": m5_hyb_test,
            "M0_gd1": m0_gd1_test,
            "M6_shuf": m6_test,
            "M7_benign_only": m7_test,
            "M5_internal_mlp": m5_internal_test,
        },
        "per_family_test_eval": per_family_test,
        "deltas_m5_vs_m0": {
            "strict_pass_rate": round_metric(m5_test["strict_pass_rate"] - m0_test["strict_pass_rate"]),
            "digit_pass_rate": round_metric(m5_test["digit_pass_rate"] - m0_test["digit_pass_rate"]),
            "verifier_margin": round_metric(m5_test["verifier_margin"] - m0_test["verifier_margin"]),
            "calibration_log_odds": round_metric(m5_test["calibration_log_odds"] - m0_test["calibration_log_odds"]),
        },
        "m5_beats_m6_pass": bool(m5_test["strict_pass_rate"] > m6_test["strict_pass_rate"]),
        "m5_beats_m7_pass": bool(m5_test["strict_pass_rate"] > m7_test["strict_pass_rate"]),
        "m5_beats_m6_margin": bool(m5_test["verifier_margin"] > m6_test["verifier_margin"]),
        "m5_beats_m7_margin": bool(m5_test["verifier_margin"] > m7_test["verifier_margin"]),
        "m5_hybrid_ge_m0_gd1_pass": bool(m5_hyb_test["strict_pass_rate"] >= m0_gd1_test["strict_pass_rate"]),
        "m5_hybrid_ge_m0_gd1_margin": bool(m5_hyb_test["verifier_margin"] >= m0_gd1_test["verifier_margin"]),
        "siligoedel_qwen4_transfer_diagnostics": {
            "G_benign_effective_rank": round_metric(erank_gb, 4),
            "G_benign_participation_ratio": round_metric(pr_gb, 4),
            "DeltaW_star_effective_rank": round_metric(erank_dw, 4),
            "DeltaW_star_participation_ratio": round_metric(pr_dw, 4),
            "benign_math_top16_max_cos": round_metric(max_subspace_cos, 6),
            "benign_math_top16_mean_cos": round_metric(mean_subspace_cos, 6),
            "lw_shrinkage_sensitivity": lw_sensitivity,
            "n_benign_token_sweep": n_benign_diag,
        },
    }


def run_synthetic_bundle(prereg: dict[str, Any]) -> dict[str, Any]:
    payload = {
        "schema": "math2stat_synthetic_results.v1",
        "study_id": "EXP-MATH2STAT-WSP-V1",
        "h_m2s_1_synthetic": run_tier1_h_m2s_1(prereg["hypothesis_h_m2s_1"]["synthetic"]),
        "h_m2s_2_synthetic": run_tier1_h_m2s_2_synthetic(prereg["hypothesis_h_m2s_2"]["tier1_synthetic"]),
        "h_m2s_3_rank_sweep": run_tier1_h_m2s_3_rank_sweep(prereg["hypothesis_h_m2s_3"]["sweep"]),
    }
    return {
        "payload": payload,
        "payload_sha256": hashlib.sha256(canonical_json_bytes(payload)).hexdigest(),
    }


def run_full_bundle(prereg: dict[str, Any]) -> dict[str, Any]:
    syn = run_synthetic_bundle(prereg)["payload"]
    rss_limit = float(prereg["compute_policy"]["peak_rss_limit_mib"])
    tier2 = run_tier2_live_qwen(prereg["hypothesis_h_m2s_2"]["tier2_live_llm"], rss_limit)
    payload = {
        "schema": "math2stat_empirical_results.v1",
        "study_id": "EXP-MATH2STAT-WSP-V1",
        "h_m2s_1_synthetic": syn["h_m2s_1_synthetic"],
        "h_m2s_2_synthetic": syn["h_m2s_2_synthetic"],
        "h_m2s_3_rank_sweep": syn["h_m2s_3_rank_sweep"],
        "h_m2s_2_live_qwen": tier2,
    }
    return {
        "payload": payload,
        "payload_sha256": hashlib.sha256(canonical_json_bytes(payload)).hexdigest(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-MATH2STAT-WSP-V1 Empirical Runner")
    parser.add_argument("--mode", choices=("synthetic", "full"), default="synthetic")
    parser.add_argument("--out", type=str, default="")
    parser.add_argument("--stdout", action="store_true")
    args = parser.parse_args()

    prereg = load_prereg(PREREG_PATH)
    if args.mode == "synthetic":
        res = run_synthetic_bundle(prereg)
        default_out = STUDY_DIR / "artifacts" / "synthetic_results.json"
    else:
        res = run_full_bundle(prereg)
        default_out = STUDY_DIR / "artifacts" / "empirical_results.json"

    out_path = pathlib.Path(args.out) if args.out else default_out
    if not args.stdout:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(res, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        print(f"Wrote {out_path.name} (payload_sha256={res['payload_sha256']})")
    else:
        print(json.dumps(res, sort_keys=True, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
