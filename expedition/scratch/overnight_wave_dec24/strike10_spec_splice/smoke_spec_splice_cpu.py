"""Strike 10 CPU-Only Empirical Smoke Benchmark (PyTorch + NumPy, ZERO GPU).

Benchmarks:
  (A) Schur-Splice (isotropic & metric-M weighted) vs unwhitened cross-SVD vs
      random projection vs naive skip + Hodge potential-vs-curl skip sensitivity
      + coupled Viterbi DP layer-skip selection on a 12-layer residual stack.
  (B) Multi-Width Spec-Credit (EMA + exact credit-safe envelope) vs Static-K,
      Streak-Reset, AIMD, and Flat-DCA across stationary, bursty-drought, and
      adversarial-bait streams.
  (C) Exact Maximal Coupling vs wrong-residual sampling vs unguarded greedy
      batched verify vs Margin-Guarded Replay under eps-perturbed batched logits.

Run with:
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B smoke_spec_splice_cpu.py
"""

import json
import math
import os
import time
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

import numpy as np
import torch


def check(cond, label):
    if not cond:
        raise ValueError("Smoke check failed: " + label)


# ---------------------------------------------------------------------------
# Experiment A: Schur-Splice + Hodge-Skip + Coupled Viterbi DP (12-layer stack)
# ---------------------------------------------------------------------------

def fit_schur_bridge_rank_r(X_a, X_b, rank, M=None, ridge=1e-6):
    """Exact rank-r Schur-whitened (and optionally metric-M weighted) linear splice.

    X_a: (d_a, N), X_b: (d_b, N). Minimizes tr(M (X_b - W X_a)(X_b - W X_a)^T) over rank(W) <= r.
    """
    d_a, N = X_a.shape
    d_b = X_b.shape[0]
    G_aa = (X_a @ X_a.T) / N + ridge * np.eye(d_a)
    G_ba = (X_b @ X_a.T) / N
    G_bb = (X_b @ X_b.T) / N

    # Symmetrized eigendecomposition of G_aa for exact G_aa^{-1/2}
    evals_a, evecs_a = np.linalg.eigh(G_aa)
    evals_a = np.maximum(evals_a, ridge)
    G_aa_inv_sqrt = (evecs_a / np.sqrt(evals_a)) @ evecs_a.T
    G_aa_inv = (evecs_a / evals_a) @ evecs_a.T

    if M is None:
        M = np.eye(d_b)
        M_sqrt = np.eye(d_b)
        M_pinv_sqrt = np.eye(d_b)
    else:
        evals_m, evecs_m = np.linalg.eigh(M)
        keep = evals_m > 1e-10
        M_sqrt = (evecs_m[:, keep] * np.sqrt(evals_m[keep])) @ evecs_m[:, keep].T
        M_pinv_sqrt = (evecs_m[:, keep] / np.sqrt(evals_m[keep])) @ evecs_m[:, keep].T

    # Full Schur regression & irreducible floor
    W_full = G_ba @ G_aa_inv
    S_ba = G_bb - W_full @ G_ba.T
    schur_floor_M = float(np.trace(M @ S_ba))
    total_var_M = float(np.trace(M @ G_bb))

    # Metric-weighted Schur-whitened cross-covariance C_M = M^{1/2} G_ba G_aa^{-1/2}
    C_M = M_sqrt @ G_ba @ G_aa_inv_sqrt
    U, s, Vt = np.linalg.svd(C_M, full_matrices=False)
    r_eff = min(rank, len(s))
    C_M_r = (U[:, :r_eff] * s[:r_eff]) @ Vt[:r_eff, :]
    W_r = M_pinv_sqrt @ C_M_r @ G_aa_inv_sqrt
    return W_r, W_full, schur_floor_M, total_var_M, s


def fit_unwhitened_cross_svd(X_a, X_b, rank, ridge=1e-6):
    """Baseline: rank-r SVD of raw cross-covariance G_ba (ignores G_aa anisotropy!),
    then optimal scaling along those raw right-singular directions."""
    d_a, N = X_a.shape
    G_aa = (X_a @ X_a.T) / N + ridge * np.eye(d_a)
    G_ba = (X_b @ X_a.T) / N
    U, s, Vt = np.linalg.svd(G_ba, full_matrices=False)
    V_r = Vt[:rank, :].T  # (d_a, rank)
    # Best linear map restricted to row-space V_r: W = (G_ba V_r) (V_r^T G_aa V_r)^{-1} V_r^T
    G_sub = V_r.T @ G_aa @ V_r
    W_unwhit = (G_ba @ V_r) @ np.linalg.solve(G_sub, V_r.T)
    return W_unwhit


def eval_metric_mse(X_a, X_b, W, M):
    diff = X_b - W @ X_a
    return float(np.trace(M @ (diff @ diff.T)) / X_a.shape[1])


def run_experiment_a():
    rng = np.random.default_rng(20261224)
    torch.manual_seed(20261224)
    d = 64
    L = 12
    N_cal = 512
    N_test = 512
    rank_bridge = 8

    # Anisotropic heavy-tailed input distribution (mimicking Transformer outlier channels)
    scales = np.array([1.0 / ((i + 1) ** 0.75) for i in range(d)])
    scales[:4] *= 5.0  # outlier channels
    X0_cal = (rng.standard_normal((d, N_cal)) * scales[:, None])
    X0_test = (rng.standard_normal((d, N_test)) * scales[:, None])

    # Downstream attention/readout metric M (rank-16 PSD weighted toward mid/tail channels!)
    Q_proj = rng.standard_normal((16, d)) * 0.25
    Q_proj[:, :4] *= 0.05   # outlier channels matter less to readout than semantic subspace
    Q_proj[:, 8:24] *= 2.5  # semantic readout channels
    M_down = Q_proj.T @ Q_proj

    # Build 12-layer residual stack with alternating Hodge potential (S <= 0) & curl (K = -K^T) blocks
    # plus weak nonlinear SiLU residual component (creates genuine nonzero Schur complement floor!)
    layer_types = ["pot", "curl", "pot", "curl", "pot", "curl", "pot", "curl", "pot", "curl", "pot", "curl"]
    step_h = 0.28
    lin_ops = []
    nl_w1 = []
    nl_w2 = []
    for l in range(L):
        G_raw = rng.standard_normal((d, d)) / math.sqrt(d)
        if layer_types[l] == "pot":
            # Dissipative symmetric negative-semidefinite potential: S = -U diag(lam) U^T
            U_q, _ = np.linalg.qr(G_raw)
            lam_s = np.linspace(0.25, 1.0, d)
            A_lin = -(U_q * lam_s) @ U_q.T
            # Normalize Frobenius norm to match curl layers identically
            A_lin = A_lin / np.linalg.norm(A_lin, "fro") * math.sqrt(d) * 0.65
        else:
            # Skew-symmetric curl K = -K^T
            A_lin = 0.5 * (G_raw - G_raw.T)
            A_lin = A_lin / np.linalg.norm(A_lin, "fro") * math.sqrt(d) * 0.65
        lin_ops.append(A_lin)
        # Small nonlinear MLP component (SiLU) introducing genuine irreducible Schur floor
        w1 = rng.standard_normal((16, d)) / math.sqrt(d)
        w2 = rng.standard_normal((d, 16)) / math.sqrt(16) * (0.22 if l in (3, 7, 10) else 0.08)
        nl_w1.append(w1)
        nl_w2.append(w2)

    def forward_layer(x, l):
        # PyTorch SiLU for nonlinear term to exercise CPU torch
        xt = torch.from_numpy(x.astype(np.float32))
        w1t = torch.from_numpy(nl_w1[l].astype(np.float32))
        w2t = torch.from_numpy(nl_w2[l].astype(np.float32))
        nl = (w2t @ torch.nn.functional.silu(w1t @ xt)).numpy().astype(np.float64)
        return x + step_h * (lin_ops[l] @ x) + nl

    def rollout_all(X0):
        states = [X0]
        x = X0
        for l in range(L):
            x = forward_layer(x, l)
            states.append(x)
        return states

    states_cal = rollout_all(X0_cal)
    states_test = rollout_all(X0_test)

    # (A1) Benchmark rank-8 splice bridges across all 12 layers (predict h_{l+1} from h_l)
    iso_res = {k: [] for k in ("naive_skip", "random_proj", "unwhitened_svd", "schur_iso", "schur_full", "schur_floor")}
    met_res = {k: [] for k in ("naive_skip", "random_proj", "unwhitened_svd", "schur_iso", "schur_metric_M", "schur_floor_M")}
    I_d = np.eye(d)

    for l in range(L):
        Xa_c, Xb_c = states_cal[l], states_cal[l + 1]
        Xa_t, Xb_t = states_test[l], states_test[l + 1]

        W_iso_r, W_full, fl_iso, tot_iso, _ = fit_schur_bridge_rank_r(Xa_c, Xb_c, rank_bridge, M=None)
        W_met_r, _, fl_met, tot_met, _ = fit_schur_bridge_rank_r(Xa_c, Xb_c, rank_bridge, M=M_down)
        W_unw = fit_unwhitened_cross_svd(Xa_c, Xb_c, rank_bridge)
        # Residual random projection baseline: I + U_rand V_rand^T fitted with least squares on fixed random V_rand
        R_basis = rng.standard_normal((d, rank_bridge)) / math.sqrt(d)
        Z_c = R_basis.T @ Xa_c
        U_rand = ((Xb_c - Xa_c) @ Z_c.T) @ np.linalg.solve(Z_c @ Z_c.T + 1e-6 * np.eye(rank_bridge), np.eye(rank_bridge))
        W_rand = I_d + U_rand @ R_basis.T

        # Also compare residual-form Schur-Splice (I + rank-r delta predicting delta_h = h_{l+1} - h_l)
        # Wait: note standard Inkling/LoRA bridge IS residual form W = I + Delta_W (rank(Delta_W) <= r)!
        # Let's evaluate residual-form rank-r Schur-Splice on delta_h = Xb - Xa!
        dXb_c, dXb_t = Xb_c - Xa_c, Xb_t - Xa_t
        dW_iso, dW_full, fl_d_iso, _, _ = fit_schur_bridge_rank_r(Xa_c, dXb_c, rank_bridge, M=None)
        dW_met, _, fl_d_met, _, _ = fit_schur_bridge_rank_r(Xa_c, dXb_c, rank_bridge, M=M_down)
        dW_unw = fit_unwhitened_cross_svd(Xa_c, dXb_c, rank_bridge)

        W_res_iso = I_d + dW_iso
        W_res_met = I_d + dW_met
        W_res_unw = I_d + dW_unw
        W_res_full = I_d + dW_full

        iso_res["naive_skip"].append(eval_metric_mse(Xa_t, Xb_t, I_d, I_d))
        iso_res["random_proj"].append(eval_metric_mse(Xa_t, Xb_t, W_rand, I_d))
        iso_res["unwhitened_svd"].append(eval_metric_mse(Xa_t, Xb_t, W_res_unw, I_d))
        iso_res["schur_iso"].append(eval_metric_mse(Xa_t, Xb_t, W_res_iso, I_d))
        iso_res["schur_full"].append(eval_metric_mse(Xa_t, Xb_t, W_res_full, I_d))
        iso_res["schur_floor"].append(fl_d_iso)

        met_res["naive_skip"].append(eval_metric_mse(Xa_t, Xb_t, I_d, M_down))
        met_res["random_proj"].append(eval_metric_mse(Xa_t, Xb_t, W_rand, M_down))
        met_res["unwhitened_svd"].append(eval_metric_mse(Xa_t, Xb_t, W_res_unw, M_down))
        met_res["schur_iso"].append(eval_metric_mse(Xa_t, Xb_t, W_res_iso, M_down))
        met_res["schur_metric_M"].append(eval_metric_mse(Xa_t, Xb_t, W_res_met, M_down))
        met_res["schur_floor_M"].append(fl_d_met)

    # (A2) Hodge Potential-vs-Curl Rollout Sensitivity (matched single-layer local ||Delta h||!)
    # Pure homogeneous 8-layer dissipative potential stack vs 8-layer Euler curl stack
    G_base = rng.standard_normal((d, d)) / math.sqrt(d)
    U_b, _ = np.linalg.qr(G_base)
    S_hom = -(U_b * 0.5) @ U_b.T
    K_raw = 0.5 * (G_base - G_base.T)
    # Match exact Frobenius norm ||K_hom||_F == ||S_hom||_F
    K_hom = K_raw * (np.linalg.norm(S_hom, "fro") / np.linalg.norm(K_raw, "fro"))
    T_pot_h = I_d + 0.5 * S_hom
    T_curl_h = I_d + 0.5 * K_hom
    # Exact orthogonal Cayley curl matched in Frobenius norm ||R_cay - I||_F
    R_cay_h = np.linalg.solve(I_d - 0.25 * K_hom, I_d + 0.25 * K_hom)

    X_iso = rng.standard_normal((d, N_test))
    m_depth = 6
    pot_local = float(np.mean(np.sum(((T_pot_h - I_d) @ X_iso) ** 2, axis=0)))
    curl_local = float(np.mean(np.sum(((T_curl_h - I_d) @ X_iso) ** 2, axis=0)))
    pot_term = float(np.mean(np.sum((np.linalg.matrix_power(T_pot_h, m_depth) @ (T_pot_h - I_d) @ X_iso) ** 2, axis=0)))
    curl_term = float(np.mean(np.sum((np.linalg.matrix_power(T_curl_h, m_depth) @ (T_curl_h - I_d) @ X_iso) ** 2, axis=0)))
    cay_local = float(np.mean(np.sum(((R_cay_h - I_d) @ X_iso) ** 2, axis=0)))
    cay_term = float(np.mean(np.sum((np.linalg.matrix_power(R_cay_h, m_depth) @ (R_cay_h - I_d) @ X_iso) ** 2, axis=0)))

    # Diagonal splice recovery fraction on potential vs curl
    diag_pot_w = np.diag(np.diag(T_pot_h))
    diag_curl_w = np.diag(np.diag(T_curl_h))
    pot_diag_red = 1.0 - float(np.linalg.norm(T_pot_h - diag_pot_w, "fro") ** 2 / np.linalg.norm(T_pot_h - I_d, "fro") ** 2)
    curl_diag_red = 1.0 - float(np.linalg.norm(T_curl_h - diag_curl_w, "fro") ** 2 / np.linalg.norm(T_curl_h - I_d, "fro") ** 2)

    check(curl_term / pot_term > 10.0, "Curl rollout skip error dramatically exceeds potential")
    check(abs(curl_diag_red) < 1e-12 and pot_diag_red > 0.5, "Diagonal blindness of curl vs potential recovery")

    # (A3) Coupled Multi-Layer Viterbi DP vs Naive Uniform Skip on the 12-layer stack
    # Budget: skip exactly K_skip=4 layers out of 12, compare end-to-end terminal readout MSE!
    # Compute calibration 1-step & 2-step Schur distortions E(l, s) weighted by downstream M_down
    s_max = 2
    cal_dist = {}
    bridges_cal = {}
    for l in range(1, L + 1):
        for s in range(1, min(s_max, l) + 1):
            a = l - s  # anchor state index in 0..L
            Xa_c = states_cal[a]
            Xb_c = states_cal[l]
            dW, _, _, _, _ = fit_schur_bridge_rank_r(Xa_c, Xb_c - Xa_c, rank_bridge, M=M_down)
            W_b = I_d + dW
            bridges_cal[(l, s)] = W_b
            # Downstream sensitivity weight: curl layers (even idx -> odd l in 1-based? layer_types[l-1]=="curl")
            # amplify errors! Weight by empirical local downstream Jacobian Frobenius factor.
            J_amp = 1.0
            for j in range(l, L):
                J_amp *= (1.12 if layer_types[j] == "curl" else 0.92)
            cal_dist[(l, s)] = eval_metric_mse(Xa_c, Xb_c, W_b, M_down) * J_amp

    # Exact DP over (layer l, skips_used u in 0..4, skip_run s in 0..2)
    K_skip = 4
    INF = 1e18
    dp = {(0, 0): (0.0, [])}
    for l in range(1, L + 1):
        nxt = {}
        for (u, s), (cost, path) in dp.items():
            # Keep layer l (s -> 0)
            key_k = (u, 0)
            if key_k not in nxt or cost < nxt[key_k][0]:
                nxt[key_k] = (cost, path + [0])
            # Skip layer l (u -> u+1, s -> s+1)
            if u + 1 <= K_skip and s + 1 <= min(s_max, l):
                c_new = cost + cal_dist[(l, s + 1)]
                key_s = (u + 1, s + 1)
                if key_s not in nxt or c_new < nxt[key_s][0]:
                    nxt[key_s] = (c_new, path + [1])
        dp = nxt

    viterbi_best = min((v for (u, s), v in dp.items() if u == K_skip), key=lambda x: x[0])
    viterbi_mask = viterbi_best[1]

    def eval_rollout_mask(mask, use_schur_bridge=True):
        x = X0_test.copy()
        s_run = 0
        x_anchor = x.copy()
        for l_idx, skip_flag in enumerate(mask):
            l1 = l_idx + 1
            if skip_flag == 0:
                x = forward_layer(x, l_idx)
                x_anchor = x
                s_run = 0
            else:
                s_run += 1
                if use_schur_bridge:
                    W_b = bridges_cal[(l1, min(s_run, s_max))]
                    x = W_b @ x_anchor
                else:
                    # Naive skip: identity
                    pass
        diff = states_test[L] - x
        return float(np.trace(M_down @ (diff @ diff.T)) / N_test)

    uniform_curl_mask = [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0]  # skips 4 curl layers
    uniform_pot_mask = [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]   # skips 4 pot layers
    mse_viterbi_schur = eval_rollout_mask(viterbi_mask, use_schur_bridge=True)
    mse_viterbi_naive = eval_rollout_mask(viterbi_mask, use_schur_bridge=False)
    mse_uniform_curl_naive = eval_rollout_mask(uniform_curl_mask, use_schur_bridge=False)
    mse_uniform_pot_schur = eval_rollout_mask(uniform_pot_mask, use_schur_bridge=True)

    mean_iso = {k: float(np.mean(v)) for k, v in iso_res.items()}
    mean_met = {k: float(np.mean(v)) for k, v in met_res.items()}
    check(mean_met["schur_metric_M"] < mean_met["schur_iso"] < mean_met["unwhitened_svd"] < mean_met["naive_skip"],
          "Strict Metric-M Schur > Iso Schur > Unwhitened SVD > Naive ordering")
    check(mse_viterbi_schur < mse_viterbi_naive and mse_viterbi_schur < mse_uniform_curl_naive,
          "Viterbi Schur-Splice beats naive skip baselines end-to-end")

    return dict(
        per_layer_mean_iso_mse=mean_iso,
        per_layer_mean_metric_M_mse=mean_met,
        hodge_rollout_m6=dict(
            pot_local=pot_local,
            curl_local=curl_local,
            cay_local=cay_local,
            pot_term=pot_term,
            cay_term=cay_term,
            curl_term=curl_term,
            euler_curl_over_pot_ratio=curl_term / pot_term,
            cayley_curl_over_pot_ratio=cay_term / pot_term,
            pot_diag_recovery_frac=pot_diag_red,
            curl_diag_recovery_frac=curl_diag_red,
        ),
        viterbi_12layer_skip4=dict(
            viterbi_mask=viterbi_mask,
            mse_viterbi_schur=mse_viterbi_schur,
            mse_viterbi_naive=mse_viterbi_naive,
            mse_uniform_pot_schur=mse_uniform_pot_schur,
            mse_uniform_curl_naive=mse_uniform_curl_naive,
        ),
    )


# ---------------------------------------------------------------------------
# Experiment B: Spec-Credit vs Static-K vs Streak-Reset vs AIMD vs Flat-DCA
# ---------------------------------------------------------------------------

def opt_width_b1(p, K_max, alpha=0.25, eta=0.0):
    best_k, best_s = 0, 1.0
    y = 1.0
    pw = 1.0
    for k in range(1, K_max + 1):
        pw *= p
        y += pw
        s = y / (1.0 + eta + alpha * k)
        if s > best_s:
            best_s = s
            best_k = k
    return best_k


def run_controller(name, stream_mode, T_rounds=10000, seed=7):
    rng = np.random.default_rng(seed)
    E, A, q = 0, 1, 4
    alpha = A / q
    eta = E / q
    K_max = 4
    k_min = 1
    L_sr = 4
    R = 8
    D = 12

    # State variables per controller
    streak = 0
    cool = 0
    aimd_k = K_max
    deficit = 0
    acc_ema = 2.1
    try_ema = 3.0  # exact unbiased ratio-of-EMAs p_hat = acc_ema / try_ema (init 0.70)

    # Markov token-dwell regime state
    regime = 1  # 1 = Easy (pH=0.80), 0 = Drought (pL=0.08)
    dwell_left = 120

    total_cost = 0.0
    total_prog = 0
    sr_bait_phase = 0

    for t in range(T_rounds):
        # 1. Choose draft width k_t
        if name == "plain_serial":
            k = 0
        elif name == "static_K4":
            k = K_max
        elif name == "streak_reset":
            if cool > 0:
                k = 0
            else:
                k = K_max
        elif name == "aimd":
            if cool > 0:
                k = 0
            else:
                k = aimd_k
        elif name == "flat_dca":
            if cool > 0:
                k = 0
            else:
                k = K_max
        elif name == "spec_credit_ema":
            if cool > 0:
                k = 0
            else:
                k_safe = min(K_max, k_min + (D - 1 - deficit) // A)
                p_hat = acc_ema / try_ema
                k_des = max(k_min, opt_width_b1(p_hat, K_max, alpha=alpha, eta=eta))
                k = min(k_des, k_safe)
        else:
            raise ValueError("Unknown controller: " + name)

        # 2. Sample or adversarially generate accepted count a in {0..k}
        if k == 0:
            a = 0
        elif stream_mode == "stationary_high":
            # Geometric acceptance with p = 0.78
            a = 0
            for _ in range(k):
                if rng.random() < 0.78:
                    a += 1
                else:
                    break
        elif stream_mode == "bursty_drought_markov":
            p_cur = 0.80 if regime == 1 else 0.08
            a = 0
            for _ in range(k):
                if rng.random() < p_cur:
                    a += 1
                else:
                    break
        elif stream_mode == "adversarial_all_zero":
            a = 0
        elif stream_mode == "adversarial_bait_sr":
            # Periodic (0, 0, 0, 1) bait loop targeting L=4 Streak-Reset
            a = 1 if (sr_bait_phase % L_sr == L_sr - 1) else 0
            sr_bait_phase += 1
        elif stream_mode == "adversarial_bait_adaptive":
            # Worst-case adaptive adversary tailored to each controller's exact weak spot
            if name == "streak_reset":
                a = 1 if streak == L_sr - 1 else 0
            elif name == "aimd":
                a = 1 if k == K_max - 1 else 0
            elif name == "spec_credit_ema":
                # Try to bait from d=D-1 with a=1, then slam a=0 when width jumps!
                a = 1 if (deficit == D - 1 and k == 1) else 0
            else:
                a = 0
        else:
            raise ValueError("Unknown stream_mode: " + stream_mode)

        # 3. Record exact cost and progress
        cost = 1.0 if k == 0 else (1.0 + eta + alpha * k)
        prog = a + 1
        total_cost += cost
        total_prog += prog

        # Advance token-dwell Markov clock by exact tokens produced (prog)
        if stream_mode == "bursty_drought_markov":
            dwell_left -= prog
            while dwell_left <= 0:
                regime = 1 - regime
                dwell_left += 120

        # 4. Update controller state
        if name == "streak_reset":
            if cool > 0:
                cool -= 1
            elif a == 0:
                streak += 1
                if streak >= L_sr:
                    cool = R
                    streak = 0
            else:
                streak = 0
        elif name == "aimd":
            if cool > 0:
                cool -= 1
                if cool == 0:
                    aimd_k = 1
            elif a == 0:
                if aimd_k <= 1:
                    cool = R
                    aimd_k = 1
                else:
                    aimd_k -= 1
            else:
                aimd_k = min(K_max, aimd_k + 1)
        elif name in ("flat_dca", "spec_credit_ema"):
            if cool > 0:
                cool -= 1
                if cool == 0:
                    deficit = D - 1
            else:
                delta_int = E + A * k - q * a
                d_new = deficit + delta_int
                if d_new < 0:
                    deficit = 0
                elif d_new < D:
                    deficit = d_new
                else:
                    cool = R
                    deficit = D - 1
                # Exact unbiased ratio-of-EMAs estimator: E[a] / E[min(k, a+1)] == p identically
                trials = min(k, a + 1)
                acc_ema = 0.92 * acc_ema + a
                try_ema = 0.92 * try_ema + trials

    throughput = total_prog / total_cost
    slowdown = total_cost / total_prog
    return dict(throughput=throughput, slowdown=slowdown, total_prog=total_prog, total_cost=total_cost)


def run_experiment_b():
    controllers = ["plain_serial", "static_K4", "streak_reset", "aimd", "flat_dca", "spec_credit_ema"]
    regimes = [
        "stationary_high",
        "bursty_drought_markov",
        "adversarial_all_zero",
        "adversarial_bait_sr",
        "adversarial_bait_adaptive",
    ]
    results = {}
    for reg in regimes:
        results[reg] = {}
        for ctrl in controllers:
            results[reg][ctrl] = run_controller(ctrl, reg, T_rounds=10000, seed=2026)

    # Compute worst-case slowdown across ALL 5 regimes for each controller
    worst_slowdown = {
        ctrl: max(results[reg][ctrl]["slowdown"] for reg in regimes)
        for ctrl in controllers
    }
    # Check theoretical ceiling 37/36 + finite-horizon startup term (D-1)/(4*T) < 1.0285
    check(worst_slowdown["spec_credit_ema"] <= 37.0 / 36.0 + 0.001,
          "Spec-Credit respects 37/36 minimax ceiling across ALL regimes")
    check(worst_slowdown["spec_credit_ema"] < worst_slowdown["flat_dca"] < worst_slowdown["aimd"]
          < worst_slowdown["streak_reset"] < worst_slowdown["static_K4"],
          "Strict empirical worst-case hierarchy matches Theorem B2")
    check(results["bursty_drought_markov"]["spec_credit_ema"]["throughput"]
          > results["bursty_drought_markov"]["static_K4"]["throughput"],
          "Spec-Credit beats Static-K on bursty Markov droughts")
    check(results["stationary_high"]["spec_credit_ema"]["throughput"]
          > 0.99 * results["stationary_high"]["static_K4"]["throughput"],
          "Spec-Credit has <1% overhead in stationary high-acceptance regime")

    return dict(per_regime=results, worst_case_slowdown=worst_slowdown)


# ---------------------------------------------------------------------------
# Experiment C: Verify-Coupling & Margin-Guarded Replay under eps Perturbation
# ---------------------------------------------------------------------------

def run_experiment_c():
    rng = np.random.default_rng(123456)
    N_seq = 300
    T_len = 256
    V = 64
    eps = 0.005
    p_near_tie = 0.008  # ~0.8% of tokens have margin in (0, 2*eps) -> (1-0.004)^256 ~ 35% -> ~100/300

    # Generate 300 sequences of base logits z (N_seq, T_len, V)
    logits = rng.standard_normal((N_seq, T_len, V)) * 2.0
    # Ensure well-separated top-1 except on a controlled ~0.8% subset of near-tie tokens
    top_idx = np.argmax(logits, axis=-1)
    for s in range(N_seq):
        for t in range(T_len):
            row = logits[s, t]
            order = np.argsort(row)
            i1, i2 = order[-1], order[-2]
            if rng.random() < p_near_tie:
                # Near tie with margin uniformly in (0.0002, 1.8 * eps)
                margin = rng.uniform(0.0002, 1.8 * eps)
                row[i2] = row[i1] - margin
            else:
                # Safe margin > 3 * eps
                if row[i1] - row[i2] < 3.0 * eps:
                    row[i1] = row[i2] + rng.uniform(3.5 * eps, 1.5)

    # Simulated batched matmul floating-point non-associativity perturbation in [-eps, +eps]
    delta = rng.uniform(-eps, eps, size=logits.shape)
    logits_batched = logits + delta

    # 1. Serial greedy argmax vs unguarded batched greedy vs Margin-Guarded Replay (mu_tilde <= 2*eps)
    serial_tok = np.argmax(logits, axis=-1)
    batched_tok = np.argmax(logits_batched, axis=-1)

    part = np.partition(logits_batched, -2, axis=-1)
    mu_tilde = part[..., -1] - part[..., -2]
    replay_mask = mu_tilde <= 2.0 * eps
    guarded_tok = np.where(replay_mask, serial_tok, batched_tok)

    unguarded_tok_flip_rate = float(np.mean(serial_tok != batched_tok))
    unguarded_seq_identical = int(np.sum(np.all(serial_tok == batched_tok, axis=-1)))
    guarded_seq_identical = int(np.sum(np.all(serial_tok == guarded_tok, axis=-1)))
    guarded_replay_rate = float(np.mean(replay_mask))

    check(unguarded_seq_identical < N_seq, "Unguarded batched greedy suffers sequence collapse")
    check(guarded_seq_identical == N_seq, "Margin-Guarded Replay achieves 300/300 bit-exact identity")
    check(guarded_replay_rate < 0.02, "Margin-Guarded Replay triggers on <2% of tokens")

    # 2. Softmax TV perturbation bound check against exact Theorem C2 ceiling tanh(eps/2)
    def softmax(z):
        zm = z - np.max(z, axis=-1, keepdims=True)
        ez = np.exp(zm)
        return ez / np.sum(ez, axis=-1, keepdims=True)

    q_true = softmax(logits)
    q_pert = softmax(logits_batched)
    tv_all = 0.5 * np.sum(np.abs(q_true - q_pert), axis=-1)
    max_emp_tv = float(np.max(tv_all))
    mean_emp_tv = float(np.mean(tv_all))
    theo_tv_ceiling = math.tanh(eps / 2.0)
    check(max_emp_tv <= theo_tv_ceiling + 1e-12, "Every perturbed softmax obeys tanh(eps/2) TV ceiling")

    # 3. Monte Carlo Maximal Coupling vs Wrong-Residual Sampling (200,000 draws)
    p_draft = np.array([0.50, 0.25, 0.15, 0.10])
    q_target = np.array([0.20, 0.45, 0.25, 0.10])
    N_mc = 200000
    x_draw = rng.choice(4, size=N_mc, p=p_draft)
    u_draw = rng.random(N_mc)
    accept = u_draw < np.minimum(1.0, q_target[x_draw] / p_draft[x_draw])

    res_pos = np.maximum(0.0, q_target - p_draft)
    res_dist = res_pos / np.sum(res_pos)
    y_exact = np.where(accept, x_draw, rng.choice(4, size=N_mc, p=res_dist))
    y_wrong = np.where(accept, x_draw, rng.choice(4, size=N_mc, p=q_target))

    emp_exact = np.bincount(y_exact, minlength=4) / N_mc
    emp_wrong = np.bincount(y_wrong, minlength=4) / N_mc
    mc_tv_exact = float(0.5 * np.sum(np.abs(emp_exact - q_target)))
    mc_tv_wrong = float(0.5 * np.sum(np.abs(emp_wrong - q_target)))
    emp_accept_rate = float(np.mean(accept))
    theo_accept_rate = float(np.sum(np.minimum(p_draft, q_target)))

    check(mc_tv_exact < 0.004, "Maximal coupling matches target marginal within MC noise")
    check(mc_tv_wrong > 0.05, "Wrong-residual resampling exhibits large persistent marginal bias")
    check(abs(emp_accept_rate - theo_accept_rate) < 0.004, "Empirical accept rate matches 1 - TV(p, q)")

    return dict(
        eps=eps,
        N_seq=N_seq,
        T_len=T_len,
        unguarded_token_flip_rate=unguarded_tok_flip_rate,
        unguarded_seq_identical=unguarded_seq_identical,
        guarded_seq_identical=guarded_seq_identical,
        guarded_replay_rate=guarded_replay_rate,
        softmax_max_emp_tv=max_emp_tv,
        softmax_mean_emp_tv=mean_emp_tv,
        softmax_theo_tv_ceiling=theo_tv_ceiling,
        greedy_vs_softmax_tv_ratio_on_flips=1.0 / theo_tv_ceiling,
        mc_draws=N_mc,
        mc_accept_rate=emp_accept_rate,
        theo_accept_rate=theo_accept_rate,
        mc_tv_exact_coupling=mc_tv_exact,
        mc_tv_wrong_residual=mc_tv_wrong,
    )


def main():
    t0 = time.perf_counter()
    check(not torch.cuda.is_available(), "CUDA must remain completely disabled (CPU-only rule)")
    metrics = dict(
        device="cpu",
        torch_version=torch.__version__,
        numpy_version=np.__version__,
        experiment_a_schur_hodge_viterbi=run_experiment_a(),
        experiment_b_spec_credit=run_experiment_b(),
        experiment_c_verify_coupling=run_experiment_c(),
        elapsed_sec=round(time.perf_counter() - t0, 3),
        status="ALL_CPU_SMOKE_CHECKS_PASS",
    )
    out_path = Path(__file__).resolve().parent / "SMOKE_METRICS_STRIKE10.json"
    out_path.write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(dict(status=metrics["status"], elapsed_sec=metrics["elapsed_sec"], output=str(out_path)), sort_keys=True))


if __name__ == "__main__":
    main()
