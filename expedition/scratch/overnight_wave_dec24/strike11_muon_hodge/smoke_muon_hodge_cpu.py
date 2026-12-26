#!/usr/bin/env python3
"""CPU-Only Empirical Smoke Suite for Strike 11: SOCA-Muon, Hodge-Muon, and Hybrid Polarizers.

Strictly CPU-only (CUDA_VISIBLE_DEVICES="" enforced). Zero bare asserts, zero em dashes.
Writes complete metrics to SMOKE_METRICS_STRIKE11.json.
"""

import json
import math
import os
import pathlib
import sys
import time

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

import numpy as np
import torch


# ---------------------------------------------------------------------------
# Polar / Newton-Schulz / Halley / Cayley Matrix Operators (float64 CPU)
# ---------------------------------------------------------------------------

MUON_A = 3.4445
MUON_B = -4.7750
MUON_C = 2.0315


def step_muon_quintic(X):
    A = X @ X.T
    B = MUON_B * A + MUON_C * (A @ A)
    return MUON_A * X + B @ X


def step_classical_ns(X):
    A = X @ X.T
    return 1.5 * X - 0.5 * (A @ X)


def step_taylor_g5(X):
    A = X @ X.T
    return 1.875 * X - 1.25 * (A @ X) + 0.375 * ((A @ A) @ X)


def step_halley_rational(X):
    m, n = X.shape
    if m <= n:
        A = X @ X.T
        I = torch.eye(m, dtype=X.dtype)
        rhs = (3.0 * I + A) @ X
        return torch.linalg.solve(I + 3.0 * A, rhs)
    else:
        A = X.T @ X
        I = torch.eye(n, dtype=X.dtype)
        rhs = X @ (3.0 * I + A)
        return torch.linalg.solve(I + 3.0 * A, rhs.T).T


def polarize_matrix(G, schedule, norm_mode="fro", eps=1e-12):
    """Apply a sequence of polar iteration steps with Frobenius or spectral normalization."""
    transposed = False
    X = G
    if X.shape[0] > X.shape[1]:
        X = X.T
        transposed = True
    if norm_mode == "fro":
        denom = torch.linalg.norm(X, ord="fro")
    elif norm_mode == "spec":
        denom = torch.linalg.norm(X, ord=2)
    else:
        raise ValueError(f"Unknown norm_mode: {norm_mode}")
    if float(denom) < eps:
        out = torch.zeros_like(X)
        return out.T if transposed else out
    X = X / (denom + eps)
    step_map = {
        "M": step_muon_quintic,
        "NS": step_classical_ns,
        "g5": step_taylor_g5,
        "H": step_halley_rational,
    }
    for code in schedule:
        X = step_map[code](X)
    return X.T if transposed else X


def cayley_exact(tau, J):
    n = J.shape[0]
    I = torch.eye(n, dtype=J.dtype)
    return torch.linalg.solve(I + tau * J, I - tau * J)


def cayley_rodrigues(tau, J):
    n = J.shape[0]
    I = torch.eye(n, dtype=J.dtype)
    denom = 1.0 + tau * tau
    s = (2.0 * tau) / denom
    one_m_c = (2.0 * tau * tau) / denom
    return I - s * J + one_m_c * (J @ J)


# ---------------------------------------------------------------------------
# Benchmark (a): Continual 2-Task Matrix Regression
# ---------------------------------------------------------------------------

def run_benchmark_a():
    torch.manual_seed(1101)
    d_in = 64
    d_out = 64
    r_A = 24
    r_free = d_in - r_A

    # Random orthogonal basis Q = [U_A, U_free] (non-diagonal!)
    Q_basis, _ = torch.linalg.qr(torch.randn(d_in, d_in, dtype=torch.float64))
    U_A = Q_basis[:, :r_A]
    U_free = Q_basis[:, r_A:]
    P_A = U_A @ U_A.T
    P_perp = torch.eye(d_in, dtype=torch.float64) - P_A

    # Task A: correlated low-rank activation covariance C_A (rank 24, condition number 25)
    eig_A = torch.logspace(math.log10(25.0), 0.0, r_A, dtype=torch.float64)
    eig_A = eig_A / torch.sum(eig_A) * float(d_in)
    Phi_A = torch.diag(torch.sqrt(eig_A)) @ U_A.T  # shape (r_A, d_in), C_A = Phi_A^T Phi_A
    C_A = Phi_A.T @ Phi_A
    W_A_star = torch.randn(d_out, d_in, dtype=torch.float64) / math.sqrt(d_in)

    # Task B: correlated features spanning BOTH U_A (high overlap) and U_free, ill-conditioned (kappa=50)
    eig_B_free = torch.logspace(math.log10(50.0), 0.0, r_free, dtype=torch.float64)
    eig_B_old = torch.logspace(math.log10(20.0), 0.0, r_A, dtype=torch.float64) * 1.2
    B_cross_raw = torch.randn(r_A, r_free, dtype=torch.float64) * 0.45
    Phi_B = torch.cat([
        torch.cat([torch.diag(torch.sqrt(eig_B_old)), B_cross_raw], dim=1),
        torch.cat([torch.zeros(r_free, r_A, dtype=torch.float64), torch.diag(torch.sqrt(eig_B_free))], dim=1),
    ], dim=0) @ Q_basis.T
    C_B = (Phi_B.T @ Phi_B)
    scale_B = float(d_in) / float(torch.trace(C_B))
    Phi_B = Phi_B * math.sqrt(scale_B)
    C_B = Phi_B.T @ Phi_B

    # Task B target differs from W_A_star on BOTH free and old subspaces
    delta_target_free = (torch.randn(d_out, d_in, dtype=torch.float64) / math.sqrt(d_in)) @ P_perp * 1.5
    delta_target_old = (torch.randn(d_out, d_in, dtype=torch.float64) / math.sqrt(d_in)) @ P_A * 1.2
    W_B_star = W_A_star + delta_target_free + delta_target_old

    def loss_A(W):
        D = (W - W_A_star) @ Phi_A.T
        return float(0.5 * torch.sum(D * D) / d_out)

    def loss_B(W):
        D = (W - W_B_star) @ Phi_B.T
        return float(0.5 * torch.sum(D * D) / d_out)

    def grad_B(W):
        return ((W - W_B_star) @ C_B) / d_out

    # Soft Schur-Tikhonov operators from C_A
    h_bar = float(torch.trace(C_A) / d_in)
    alpha = 0.05 * h_bar
    evals_A, evecs_A = torch.linalg.eigh(C_A)
    evals_A = torch.clamp(evals_A, min=0.0)
    s_eig = alpha / (evals_A + alpha)
    S_full = (evecs_A * s_eig.unsqueeze(0)) @ evecs_A.T
    S_half = (evecs_A * torch.sqrt(s_eig).unsqueeze(0)) @ evecs_A.T

    # Compute exact irreducible Task-B floor under hard zero-forgetting constraint (W - W_A^*) P_A = 0
    # Minimize 0.5 tr((D_f P_perp - Delta*) C_B (D_f P_perp - Delta*)^T)
    # Optimal D_f on U_free: D_f_U = (Delta* C_B U_free) (U_free^T C_B U_free)^(-1)
    Delta_star = W_B_star - W_A_star
    C_B_ff = U_free.T @ C_B @ U_free
    D_opt_free = (Delta_star @ C_B @ U_free) @ torch.linalg.inv(C_B_ff) @ U_free.T
    W_hard_opt = W_A_star + D_opt_free
    hard_floor_B = loss_B(W_hard_opt)
    init_B = loss_B(W_A_star)

    steps = 120
    lr_muon = 0.025
    lr_adam = 0.025
    beta_m = 0.9

    arms = [
        "adamw_bare",
        "adamw_grad_proj",
        "muon_bare",
        "muon_post_proj",
        "soca_muon_hard",
        "soca_muon_hard_4M1H",
        "soca_muon_soft_half",
        "soca_muon_soft_one",
    ]
    results_a1 = {}
    for arm in arms:
        W = W_A_star.clone()
        M_buf = torch.zeros_like(W)
        V_buf = torch.zeros_like(W)
        b1, b2, eps_a = 0.9, 0.999, 1e-8
        step_sv_spreads = []
        loss_B_step25 = None
        for t in range(1, steps + 1):
            G = grad_B(W)
            if arm == "adamw_bare":
                M_buf = b1 * M_buf + (1.0 - b1) * G
                V_buf = b2 * V_buf + (1.0 - b2) * (G * G)
                m_hat = M_buf / (1.0 - b1 ** t)
                v_hat = V_buf / (1.0 - b2 ** t)
                upd = m_hat / (torch.sqrt(v_hat) + eps_a)
                W = W - lr_adam * upd
            elif arm == "adamw_grad_proj":
                Gp = G @ P_perp
                M_buf = b1 * M_buf + (1.0 - b1) * Gp
                V_buf = b2 * V_buf + (1.0 - b2) * (Gp * Gp)
                m_hat = M_buf / (1.0 - b1 ** t)
                v_hat = V_buf / (1.0 - b2 ** t)
                upd = m_hat / (torch.sqrt(v_hat) + eps_a)
                W = W - lr_adam * upd
            elif arm == "muon_bare":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf, ["M"] * 5, norm_mode="fro")
                W = W - lr_muon * upd
            elif arm == "muon_post_proj":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf, ["M"] * 5, norm_mode="fro") @ P_perp
                if t == steps:
                    sv = torch.linalg.svdvals(upd @ U_free)
                    step_sv_spreads.append(float(sv.max() - sv.min()))
                W = W - lr_muon * upd
            elif arm == "soca_muon_hard":
                Gp = G @ P_perp
                M_buf = beta_m * M_buf + Gp
                upd = polarize_matrix(M_buf, ["M"] * 5, norm_mode="fro")
                if t == steps:
                    sv = torch.linalg.svdvals(upd @ U_free)
                    step_sv_spreads.append(float(sv.max() - sv.min()))
                W = W - lr_muon * upd
            elif arm == "soca_muon_hard_4M1H":
                Gp = G @ P_perp
                M_buf = beta_m * M_buf + Gp
                upd = polarize_matrix(M_buf, ["M"] * 4 + ["H"], norm_mode="fro")
                if t == steps:
                    sv = torch.linalg.svdvals(upd @ U_free)
                    step_sv_spreads.append(float(sv.max() - sv.min()))
                W = W - lr_muon * upd
            elif arm == "soca_muon_soft_half":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf @ S_half, ["M"] * 4 + ["H"], norm_mode="fro") @ S_half
                W = W - lr_muon * upd
            elif arm == "soca_muon_soft_one":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf @ S_full, ["M"] * 4 + ["H"], norm_mode="fro") @ S_full
                W = W - lr_muon * upd
            if t == 25:
                loss_B_step25 = loss_B(W)

        dW = W - W_A_star
        lA = loss_A(W)
        lB = loss_B(W)
        null_leak = float(torch.linalg.norm(dW @ U_A, ord="fro"))
        results_a1[arm] = {
            "taskA_forgetting_mse": lA,
            "taskB_step25_mse": loss_B_step25,
            "taskB_final_mse": lB,
            "taskB_excess_over_hard_floor": lB - hard_floor_B,
            "avg_mse": 0.5 * (lA + lB),
            "old_subspace_drift_fro": null_leak,
            "free_sv_spread_last_step": step_sv_spreads[0] if step_sv_spreads else None,
        }

    # Sub-benchmark (a2): Full-rank-tail Task A (top 24 heavy + 40 weak tail) where hard nullspace does NOT exist
    eig_A_full = torch.cat([
        torch.logspace(math.log10(50.0), math.log10(2.0), r_A, dtype=torch.float64),
        torch.full((r_free,), 0.04, dtype=torch.float64),
    ])
    C_A_full = Q_basis @ torch.diag(eig_A_full) @ Q_basis.T
    C_A_full = C_A_full / torch.trace(C_A_full) * float(d_in)
    h_bar2 = float(torch.trace(C_A_full) / d_in)
    alpha2 = 0.05 * h_bar2
    ev2, evec2 = torch.linalg.eigh(C_A_full)
    s2 = alpha2 / (torch.clamp(ev2, min=0.0) + alpha2)
    S2_full = (evec2 * s2.unsqueeze(0)) @ evec2.T
    S2_half = (evec2 * torch.sqrt(s2).unsqueeze(0)) @ evec2.T

    def loss_A_full(W):
        D = W - W_A_star
        return float(0.5 * torch.trace((D @ C_A_full) @ D.T) / d_out)

    results_a2 = {}
    for arm in ["adamw_bare", "muon_bare", "soca_muon_hard_top24", "soca_muon_soft_half", "soca_muon_soft_one"]:
        W = W_A_star.clone()
        M_buf = torch.zeros_like(W)
        V_buf = torch.zeros_like(W)
        b1, b2, eps_a = 0.9, 0.999, 1e-8
        for t in range(1, steps + 1):
            G = grad_B(W)
            if arm == "adamw_bare":
                M_buf = b1 * M_buf + (1.0 - b1) * G
                V_buf = b2 * V_buf + (1.0 - b2) * (G * G)
                upd = (M_buf / (1.0 - b1 ** t)) / (torch.sqrt(V_buf / (1.0 - b2 ** t)) + eps_a)
                W = W - lr_adam * upd
            elif arm == "muon_bare":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf, ["M"] * 5, norm_mode="fro")
                W = W - lr_muon * upd
            elif arm == "soca_muon_hard_top24":
                M_buf = beta_m * M_buf + (G @ P_perp)
                upd = polarize_matrix(M_buf, ["M"] * 4 + ["H"], norm_mode="fro")
                W = W - lr_muon * upd
            elif arm == "soca_muon_soft_half":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf @ S2_half, ["M"] * 4 + ["H"], norm_mode="fro") @ S2_half
                W = W - lr_muon * upd
            elif arm == "soca_muon_soft_one":
                M_buf = beta_m * M_buf + G
                upd = polarize_matrix(M_buf @ S2_full, ["M"] * 4 + ["H"], norm_mode="fro") @ S2_full
                W = W - lr_muon * upd
        lA2 = loss_A_full(W)
        lB2 = loss_B(W)
        results_a2[arm] = {
            "taskA_forgetting_mse": lA2,
            "taskB_final_mse": lB2,
            "avg_mse": 0.5 * (lA2 + lB2),
        }

    return {
        "d_in": d_in,
        "d_out": d_out,
        "rank_A": r_A,
        "steps": steps,
        "init_taskB_mse": init_B,
        "hard_zero_forgetting_taskB_floor": hard_floor_B,
        "low_rank_exact_nullspace": results_a1,
        "full_rank_tail_regime": results_a2,
    }


# ---------------------------------------------------------------------------
# Benchmark (b): Hodge Potential-Curl Operator Learning & Cross-Channel Audit
# ---------------------------------------------------------------------------

def run_benchmark_b():
    torch.manual_seed(1102)
    n = 32

    # (b1) Single-step cross-channel leakage audit:
    # G_K has curl ONLY in block [0:16, 0:16] (exact zero curl on [16:32, 16:32] and cross blocks!)
    # G_S is full dense symmetric coupling all 32 coordinates!
    A_s = torch.randn(n, n, dtype=torch.float64)
    G_S = 0.5 * (A_s + A_s.T)
    A_k = torch.randn(16, 16, dtype=torch.float64)
    K_top = 0.5 * (A_k - A_k.T)
    G_K = torch.zeros(n, n, dtype=torch.float64)
    G_K[:16, :16] = K_top
    G_mix = G_S + G_K

    # Monolithic Muon 5M & Exact Polar on G_mix
    P_mono_5M = polarize_matrix(G_mix, ["M"] * 5, norm_mode="fro")
    U_sv, _, Vt_sv = torch.linalg.svd(G_mix)
    P_mono_exact = U_sv @ Vt_sv

    # Hodge-Muon: separate symmetric NS(G_S) and skew NS(G_K)
    P_hodge_S = polarize_matrix(G_S, ["M"] * 4 + ["H"], norm_mode="fro")
    P_hodge_K = polarize_matrix(G_K, ["M"] * 4 + ["H"], norm_mode="fro")

    def skew_part(M):
        return 0.5 * (M - M.T)

    def sym_part(M):
        return 0.5 * (M + M.T)

    # Spurious curl energy outside the [0:16, 0:16] block
    mask_zero_curl = torch.ones(n, n, dtype=torch.float64)
    mask_zero_curl[:16, :16] = 0.0

    sk_mono_5M = skew_part(P_mono_5M)
    sk_mono_ex = skew_part(P_mono_exact)
    spurious_curl_5M = float(torch.linalg.norm(sk_mono_5M * mask_zero_curl, ord="fro"))
    spurious_curl_ex = float(torch.linalg.norm(sk_mono_ex * mask_zero_curl, ord="fro"))
    total_curl_ex = float(torch.linalg.norm(sk_mono_ex, ord="fro"))
    spurious_curl_hodge = float(torch.linalg.norm(skew_part(P_hodge_K) * mask_zero_curl, ord="fro"))
    sym_leak_into_skew_hodge = float(torch.linalg.norm(skew_part(P_hodge_S), ord="fro"))
    skew_leak_into_sym_hodge = float(torch.linalg.norm(sym_part(P_hodge_K), ord="fro"))

    # Also test pure-potential-censored case: G_S traceless saddle + stronger G_K
    cross_channel_audit = {
        "monolithic_exact_polar_spurious_curl_fro": spurious_curl_ex,
        "monolithic_exact_polar_spurious_curl_fraction": spurious_curl_ex / (total_curl_ex + 1e-12),
        "monolithic_5M_spurious_curl_fro": spurious_curl_5M,
        "hodge_muon_spurious_curl_fro": spurious_curl_hodge,
        "hodge_muon_sym_to_skew_leak_fro": sym_leak_into_skew_hodge,
        "hodge_muon_skew_to_sym_leak_fro": skew_leak_into_sym_hodge,
    }

    # (b2) Multi-step looped operator learning in TWO regimes:
    #   Regime 1 (well-damped, abundant data): sanity check (all methods stable)
    #   Regime 2 (near-boundary non-commuting oscillatory dynamics, sparse noisy short-horizon T=4 -> T=48):
    #     tests Strike-9 contraction guard & Cayley-Polar stability vs unguarded AdamW / monolithic Muon!
    def run_op_regime(regime_seed, eig_min, eig_max, beta_target, h_step, B_tr, T_tr, T_ex, noise_std, n_iters, lr_op):
        g = torch.Generator().manual_seed(regime_seed)
        Q_s, _ = torch.linalg.qr(torch.randn(n, n, generator=g, dtype=torch.float64))
        eig_S_star = torch.linspace(eig_min, eig_max, n, dtype=torch.float64)
        S_star = Q_s @ torch.diag(eig_S_star) @ Q_s.T
        R_k = torch.randn(n, n, generator=g, dtype=torch.float64)
        K_raw = 0.5 * (R_k - R_k.T)
        K_star = K_raw * (beta_target / float(torch.linalg.norm(K_raw, ord=2)))
        W_star = S_star + K_star
        T_star = torch.eye(n, dtype=torch.float64) - h_step * W_star

        m_star = float(eig_S_star.min())
        rho_star = float(eig_S_star.max() - eig_S_star.min())
        beta_star = float(torch.linalg.norm(K_star, ord=2))
        s9_star = 2.0 * m_star - h_step * (m_star ** 2 + m_star * rho_star + beta_star ** 2)

        X0_tr = torch.randn(n, B_tr, generator=g, dtype=torch.float64) / math.sqrt(n)
        X0_te = torch.randn(n, 64, generator=g, dtype=torch.float64) / math.sqrt(n)

        def rollout_targets(T_op, X0, steps_k):
            xs = [X0]
            cur = X0
            for _ in range(steps_k):
                cur = T_op @ cur
                xs.append(cur)
            return xs

        Y_tr = rollout_targets(T_star, X0_tr, T_tr)
        Y_te = rollout_targets(T_star, X0_te, T_ex)
        Y_tr_noisy = [Y_tr[0]] + [y + noise_std * torch.randn(y.shape, generator=g, dtype=torch.float64) for y in Y_tr[1:]]

        def rollout_loss_and_grad(W_mat):
            W_var = W_mat.detach().clone().requires_grad_(True)
            T_op = torch.eye(n, dtype=torch.float64) - h_step * W_var
            cur = X0_tr
            loss = torch.tensor(0.0, dtype=torch.float64)
            for t in range(1, T_tr + 1):
                cur = T_op @ cur
                diff = cur - Y_tr_noisy[t]
                loss = loss + torch.mean(diff * diff)
            loss = loss / float(T_tr)
            loss.backward()
            return float(loss.item()), W_var.grad.detach()

        def eval_operator(W_mat):
            T_op = torch.eye(n, dtype=torch.float64) - h_step * W_mat
            xs_te = rollout_targets(T_op, X0_te, T_ex)
            mse_tr_h = float(torch.mean((xs_te[T_tr] - Y_te[T_tr]) ** 2))
            mse_t48 = float(torch.mean((xs_te[T_ex] - Y_te[T_ex]) ** 2))
            op_err = float(torch.mean((W_mat - W_star) ** 2))
            spec_T = float(torch.linalg.norm(T_op, ord=2))
            S_p = sym_part(W_mat)
            K_p = skew_part(W_mat)
            ev_s = torch.linalg.eigvalsh(S_p)
            m_val = float(ev_s.min())
            rho_val = float(ev_s.max() - ev_s.min())
            beta_val = float(torch.linalg.norm(K_p, ord=2))
            s9_margin = 2.0 * m_val - h_step * (m_val ** 2 + m_val * rho_val + beta_val ** 2)
            return {
                "test_Ttrain_mse": mse_tr_h,
                "test_T48_extrap_mse": mse_t48,
                "operator_mse": op_err,
                "T_spectral_norm": spec_T,
                "strike9_margin": s9_margin,
            }

        W0_init = 0.35 * torch.eye(n, dtype=torch.float64) + 0.15 * torch.randn(n, n, generator=g, dtype=torch.float64) / math.sqrt(n)
        arms_out = {}

        # Arm 1: adamw_bare
        W = W0_init.clone()
        M_b = torch.zeros_like(W)
        V_b = torch.zeros_like(W)
        for t in range(1, n_iters + 1):
            _, G = rollout_loss_and_grad(W)
            M_b = 0.9 * M_b + 0.1 * G
            V_b = 0.999 * V_b + 0.001 * (G * G)
            W = W - lr_op * (M_b / (1.0 - 0.9 ** t)) / (torch.sqrt(V_b / (1.0 - 0.999 ** t)) + 1e-8)
        arms_out["adamw_bare"] = eval_operator(W)

        # Arm 2: muon_bare
        W = W0_init.clone()
        M_b = torch.zeros_like(W)
        for t in range(1, n_iters + 1):
            _, G = rollout_loss_and_grad(W)
            M_b = 0.9 * M_b + G
            W = W - lr_op * polarize_matrix(M_b, ["M"] * 5, norm_mode="fro")
        arms_out["muon_bare"] = eval_operator(W)

        # Arm 3: hodge_muon_split (decoupled Sym/Skew NS + Strike-9 contraction guard)
        S_cur = sym_part(W0_init).clone()
        K_cur = skew_part(W0_init).clone()
        M_S = torch.zeros_like(S_cur)
        M_K = torch.zeros_like(K_cur)
        for t in range(1, n_iters + 1):
            _, G = rollout_loss_and_grad(S_cur + K_cur)
            M_S = 0.9 * M_S + sym_part(G)
            M_K = 0.9 * M_K + skew_part(G)
            dS = polarize_matrix(M_S, ["M"] * 4 + ["H"], norm_mode="fro")
            dK = polarize_matrix(M_K, ["M"] * 4 + ["H"], norm_mode="fro")
            S_cur = sym_part(S_cur - lr_op * dS)
            K_cur = skew_part(K_cur - lr_op * dK)
            ev_s, U_s = torch.linalg.eigh(S_cur)
            ev_s = torch.clamp(ev_s, min=0.05, max=1.8 / h_step)
            S_cur = (U_s * ev_s.unsqueeze(0)) @ U_s.T
            m_c = float(ev_s.min())
            rho_c = float(ev_s.max() - ev_s.min())
            rhs_b2 = (2.0 * m_c / h_step) - (m_c * m_c + m_c * rho_c)
            beta_cap = math.sqrt(max(rhs_b2, 0.0)) * 0.99
            k_norm = float(torch.linalg.norm(K_cur, ord=2))
            if k_norm > beta_cap and k_norm > 1e-12:
                K_cur = K_cur * (beta_cap / k_norm)
        res_hodge = eval_operator(S_cur + K_cur)
        res_hodge["sym_skew_orthogonality_err"] = float(abs(torch.sum(S_cur * K_cur)))
        arms_out["hodge_muon_split"] = res_hodge

        # Arm 4: hodge_muon_cayley (multiplicative T = U * S_rad with U in SO(n) via exact Cayley-Polar retraction)
        U_cur = torch.eye(n, dtype=torch.float64)
        S_rad = torch.eye(n, dtype=torch.float64) - h_step * sym_part(W0_init)
        M_Om = torch.zeros_like(U_cur)
        M_Sr = torch.zeros_like(S_rad)
        for t in range(1, n_iters + 1):
            U_v = U_cur.detach().clone().requires_grad_(True)
            Sr_v = S_rad.detach().clone().requires_grad_(True)
            T_op = U_v @ Sr_v
            cur = X0_tr
            loss = torch.tensor(0.0, dtype=torch.float64)
            for step_k in range(1, T_tr + 1):
                cur = T_op @ cur
                diff = cur - Y_tr_noisy[step_k]
                loss = loss + torch.mean(diff * diff)
            loss = loss / float(T_tr)
            loss.backward()
            Omega = skew_part(U_v.grad.detach() @ U_cur.T)
            G_Sr = sym_part(Sr_v.grad.detach())
            M_Om = 0.9 * M_Om + Omega
            M_Sr = 0.9 * M_Sr + G_Sr
            J_pol = skew_part(polarize_matrix(M_Om, ["M"] * 4 + ["H"], norm_mode="fro"))
            dSr = sym_part(polarize_matrix(M_Sr, ["M"] * 4 + ["H"], norm_mode="fro"))
            U_cur = cayley_exact(0.5 * lr_op, J_pol) @ U_cur
            S_rad = sym_part(S_rad - lr_op * dSr)
            ev_r, U_r = torch.linalg.eigh(S_rad)
            ev_r = torch.clamp(ev_r, min=-0.99, max=0.99)
            S_rad = (U_r * ev_r.unsqueeze(0)) @ U_r.T
        T_cay = U_cur @ S_rad
        W_cay = (torch.eye(n, dtype=torch.float64) - T_cay) / h_step
        res_cay = eval_operator(W_cay)
        res_cay["U_orthogonality_err_fro"] = float(torch.linalg.norm(U_cur.T @ U_cur - torch.eye(n, dtype=torch.float64), ord="fro"))
        arms_out["hodge_muon_cayley"] = res_cay

        return {
            "ground_truth_T_spec": float(torch.linalg.norm(T_star, ord=2)),
            "ground_truth_strike9_margin": s9_star,
            "arms": arms_out,
        }

    op_well_damped = run_op_regime(
        regime_seed=1120, eig_min=0.45, eig_max=1.15, beta_target=0.70,
        h_step=0.5, B_tr=64, T_tr=8, T_ex=48, noise_std=0.015, n_iters=100, lr_op=0.035
    )
    op_boundary = run_op_regime(
        regime_seed=1121, eig_min=0.14, eig_max=0.55, beta_target=0.60,
        h_step=0.5, B_tr=18, T_tr=4, T_ex=48, noise_std=0.05, n_iters=150, lr_op=0.05
    )

    # (b3) SOCA-Hodge-Muon unification verification on n=32 with dim-12 preserved subspace
    Q_sh, _ = torch.linalg.qr(torch.randn(n, n, dtype=torch.float64))
    V_old = Q_sh[:, :12]
    P_perp_sh = torch.eye(n, dtype=torch.float64) - V_old @ V_old.T
    GS_c = P_perp_sh @ G_S @ P_perp_sh
    GK_c = P_perp_sh @ skew_part(torch.randn(n, n, dtype=torch.float64)) @ P_perp_sh
    JS_sh = polarize_matrix(GS_c, ["M"] * 4 + ["H"], norm_mode="fro")
    JK_sh = polarize_matrix(GK_c, ["M"] * 4 + ["H"], norm_mode="fro")
    C_sh = cayley_exact(0.25, JK_sh)
    soca_hodge_check = {
        "sym_drift_on_V_old_fro": float(torch.linalg.norm(JS_sh @ V_old, ord="fro")),
        "skew_drift_on_V_old_fro": float(torch.linalg.norm(JK_sh @ V_old, ord="fro")),
        "cayley_pointwise_fix_V_old_fro": float(torch.linalg.norm(C_sh @ V_old - V_old, ord="fro")),
        "cayley_SO_n_defect_fro": float(torch.linalg.norm(C_sh.T @ C_sh - torch.eye(n, dtype=torch.float64), ord="fro")),
    }

    return {
        "n": n,
        "cross_channel_audit": cross_channel_audit,
        "operator_well_damped_T8_to_T48": op_well_damped,
        "operator_boundary_noisy_T4_to_T48": op_boundary,
        "soca_hodge_unification": soca_hodge_check,
    }


# ---------------------------------------------------------------------------
# Benchmark (c): Condition-Number Stress Test (kappa = 10, 100, 1000)
# ---------------------------------------------------------------------------

def run_benchmark_c():
    torch.manual_seed(1103)
    n = 64
    U, _ = torch.linalg.qr(torch.randn(n, n, dtype=torch.float64))
    V, _ = torch.linalg.qr(torch.randn(n, n, dtype=torch.float64))

    # Skew orthogonal basis for Rodrigues orthogonality stress test (even n=64 => 32 2x2 blocks)
    Q_sk, _ = torch.linalg.qr(torch.randn(n, n, dtype=torch.float64))

    schedules = {
        "muon_5M": ["M"] * 5,
        "classical_5NS": ["NS"] * 5,
        "halley_5H": ["H"] * 5,
        "hybrid_4M_1NS": ["M"] * 4 + ["NS"],
        "hybrid_4M_1g5": ["M"] * 4 + ["g5"],
        "hybrid_4M_1H": ["M"] * 4 + ["H"],
        "hybrid_3M_2H": ["M"] * 3 + ["H"] * 2,
        "hybrid_5M_1H": ["M"] * 5 + ["H"],
    }

    out = {}
    for norm_mode in ["spec", "fro"]:
        out[norm_mode] = {}
        for kappa in [10, 100, 1000]:
            sig = torch.logspace(0.0, -math.log10(float(kappa)), n, dtype=torch.float64)
            G = U @ torch.diag(sig) @ V.T

            # Skew matrix with paired log-spaced singular values (32 pairs)
            sig_pairs = torch.logspace(0.0, -math.log10(float(kappa)), n // 2, dtype=torch.float64)
            K_blk = torch.zeros(n, n, dtype=torch.float64)
            for i in range(n // 2):
                s_i = float(sig_pairs[i])
                K_blk[2 * i, 2 * i + 1] = s_i
                K_blk[2 * i + 1, 2 * i] = -s_i
            Omega = Q_sk @ K_blk @ Q_sk.T

            kappa_res = {}
            for name, sched in schedules.items():
                t0 = time.perf_counter()
                X_pol = polarize_matrix(G, sched, norm_mode=norm_mode)
                dt_ms = (time.perf_counter() - t0) * 1000.0
                sv = torch.linalg.svdvals(X_pol)
                max_err = float(torch.max(torch.abs(sv - 1.0)))
                mean_err = float(torch.mean(torch.abs(sv - 1.0)))
                spread = float(sv.max() - sv.min())
                stiefel_err = float(torch.linalg.norm(X_pol.T @ X_pol - torch.eye(n, dtype=torch.float64), ord=2))

                # Skew polar -> inversion-free Cayley-Rodrigues defect at tau = 0.25
                J_pol = polarize_matrix(Omega, sched, norm_mode=norm_mode)
                R_rod = cayley_rodrigues(0.25, J_pol)
                rod_err = float(torch.linalg.norm(R_rod.T @ R_rod - torch.eye(n, dtype=torch.float64), ord=2))

                kappa_res[name] = {
                    "max_sv_err": max_err,
                    "mean_sv_err": mean_err,
                    "sv_spread": spread,
                    "sv_min": float(sv.min()),
                    "sv_max": float(sv.max()),
                    "stiefel_op_err": stiefel_err,
                    "rodrigues_orth_err_tau025": rod_err,
                    "cpu_ms": dt_ms,
                }
            out[norm_mode][f"kappa_{kappa}"] = kappa_res
    return out


def main():
    t_start = time.perf_counter()
    if torch.cuda.is_available():
        raise RuntimeError("GPU MUST NOT BE VISIBLE IN CPU-ONLY SMOKE RUN")

    metrics = {
        "cpu_only_verified": (not torch.cuda.is_available()),
        "torch_version": torch.__version__,
        "numpy_version": np.__version__,
        "benchmark_a_continual_regression": run_benchmark_a(),
        "benchmark_b_hodge_operator": run_benchmark_b(),
        "benchmark_c_condition_stress": run_benchmark_c(),
    }
    metrics["total_wall_seconds"] = time.perf_counter() - t_start

    out_path = pathlib.Path(__file__).resolve().parent / "SMOKE_METRICS_STRIKE11.json"
    out_path.write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Compact human-readable stdout summary
    print("=== STRIKE 11 CPU-ONLY SMOKE SUMMARY ===")
    print(f"Wall time: {metrics['total_wall_seconds']:.3f}s | GPU visible: {torch.cuda.is_available()}")

    print("\n[A1] Continual 2-Task Matrix Regression (Low-Rank Exact Nullspace):")
    a1 = metrics["benchmark_a_continual_regression"]["low_rank_exact_nullspace"]
    hfl = metrics["benchmark_a_continual_regression"]["hard_zero_forgetting_taskB_floor"]
    print(f"  (Hard zero-forgetting Task-B floor = {hfl:.5f})")
    for arm, d in a1.items():
        print(f"  {arm:22s}: forget_A={d['taskA_forgetting_mse']:.3e} | B@25={d['taskB_step25_mse']:.5f} | B@120={d['taskB_final_mse']:.5f} | avg={d['avg_mse']:.5f} | drift_fro={d['old_subspace_drift_fro']:.3e}")

    print("\n[A2] Continual 2-Task Matrix Regression (Full-Rank-Tail Regime):")
    a2 = metrics["benchmark_a_continual_regression"]["full_rank_tail_regime"]
    for arm, d in a2.items():
        print(f"  {arm:22s}: forget_A={d['taskA_forgetting_mse']:.5f} | taskB={d['taskB_final_mse']:.5f} | avg={d['avg_mse']:.5f}")

    print("\n[B1] Hodge Cross-Channel Audit:")
    b1 = metrics["benchmark_b_hodge_operator"]["cross_channel_audit"]
    print(f"  Monolithic exact spurious curl: {b1['monolithic_exact_polar_spurious_curl_fro']:.5f} ({100.0 * b1['monolithic_exact_polar_spurious_curl_fraction']:.1f}% of curl)")
    print(f"  Monolithic 5M spurious curl:    {b1['monolithic_5M_spurious_curl_fro']:.5f}")
    print(f"  Hodge-Muon spurious curl:       {b1['hodge_muon_spurious_curl_fro']:.3e} | sym<->skew leak: {b1['hodge_muon_sym_to_skew_leak_fro']:.3e}")

    print("\n[B2a] Hodge Operator Learning (Well-Damped T=8 -> T=48):")
    b2a = metrics["benchmark_b_hodge_operator"]["operator_well_damped_T8_to_T48"]["arms"]
    for arm, d in b2a.items():
        print(f"  {arm:20s}: T_tr={d['test_Ttrain_mse']:.5f} | T48={d['test_T48_extrap_mse']:.3e} | op_mse={d['operator_mse']:.5f} | ||T||2={d['T_spectral_norm']:.4f} | s9={d['strike9_margin']:.4f}")

    print("\n[B2b] Hodge Operator Learning (Boundary Noisy Sparse T=4 -> T=48):")
    b2b = metrics["benchmark_b_hodge_operator"]["operator_boundary_noisy_T4_to_T48"]["arms"]
    for arm, d in b2b.items():
        print(f"  {arm:20s}: T_tr={d['test_Ttrain_mse']:.5f} | T48={d['test_T48_extrap_mse']:.3e} | op_mse={d['operator_mse']:.5f} | ||T||2={d['T_spectral_norm']:.4f} | s9={d['strike9_margin']:.4f}")

    print("\n[B3] SOCA-Hodge-Muon Unification:")
    b3 = metrics["benchmark_b_hodge_operator"]["soca_hodge_unification"]
    print(f"  sym_drift={b3['sym_drift_on_V_old_fro']:.2e} | skew_drift={b3['skew_drift_on_V_old_fro']:.2e} | cayley_fix={b3['cayley_pointwise_fix_V_old_fro']:.2e} | SO(n)_err={b3['cayley_SO_n_defect_fro']:.2e}")

    print("\n[C] Condition-Number Stress Test (norm_mode=spec, kappa=100 & 1000):")
    for k_lbl in ["kappa_10", "kappa_100", "kappa_1000"]:
        print(f"  --- {k_lbl} (spec-norm) ---")
        for name, d in metrics["benchmark_c_condition_stress"]["spec"][k_lbl].items():
            print(f"    {name:15s}: max_err={d['max_sv_err']:.5f} | spread={d['sv_spread']:.5f} | stiefel={d['stiefel_op_err']:.5f} | rod_err={d['rodrigues_orth_err_tau025']:.2e}")
    print("\n  --- kappa_100 (fro-norm, realistic Muon scaling) ---")
    for name, d in metrics["benchmark_c_condition_stress"]["fro"]["kappa_100"].items():
        print(f"    {name:15s}: max_err={d['max_sv_err']:.5f} | spread={d['sv_spread']:.5f} | stiefel={d['stiefel_op_err']:.5f} | rod_err={d['rodrigues_orth_err_tau025']:.2e}")


if __name__ == "__main__":
    main()
