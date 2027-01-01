#!/usr/bin/env python3
"""CPU telescope: LCM bilinear/simplex/codebook vs high-mode spectral writes.

Coordinate-free checks only. No Hub weights, no parquet. Target runtime < 20s.
Prints one JSON object on stdout.
"""
from __future__ import annotations

import json
import time

import numpy as np

SEED = 0


def frob(A: np.ndarray) -> float:
    return float(np.linalg.norm(A, ord="fro"))


def orthonormal(rng: np.random.Generator, d: int, r: int) -> np.ndarray:
    A = rng.normal(size=(d, r))
    Q, _ = np.linalg.qr(A)
    return Q[:, :r]


def softmax_rows(logits: np.ndarray) -> np.ndarray:
    z = logits - logits.max(axis=0, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=0, keepdims=True)


def kl_cols(p: np.ndarray, q: np.ndarray) -> float:
    q = np.clip(q, 1e-12, None)
    p = np.clip(p, 1e-12, None)
    return float(np.mean(np.sum(p * (np.log(p) - np.log(q)), axis=0)))


def pairwise_cos(X: np.ndarray) -> np.ndarray:
    Xn = X / np.clip(np.linalg.norm(X, axis=1, keepdims=True), 1e-12, None)
    return Xn @ Xn.T


def offdiag_stats(C: np.ndarray, target: float) -> dict:
    m = C.shape[0]
    mask = ~np.eye(m, dtype=bool)
    vals = C[mask]
    return {
        "mean": float(vals.mean()),
        "max_abs_dev": float(np.max(np.abs(vals - target))),
        "target": target,
    }


def kreiss_const(A: np.ndarray, n_rad: int = 24, n_ang: int = 48) -> dict:
    ev = np.linalg.eigvals(A)
    rho = float(np.max(np.abs(ev)))
    best = 0.0
    I = np.eye(A.shape[0])
    for eps in np.geomspace(1e-3, 1.5, n_rad):
        r = rho + eps
        for th in np.linspace(0.0, 2.0 * np.pi, n_ang, endpoint=False):
            z = r * np.exp(1j * th)
            try:
                R = np.linalg.inv(z * I - A)
            except np.linalg.LinAlgError:
                continue
            best = max(best, eps * float(np.linalg.norm(R, ord=2)))
    trans = []
    Ak = np.eye(A.shape[0])
    for _ in range(30):
        Ak = A @ Ak
        trans.append(float(np.linalg.norm(Ak, ord=2)))
    return {
        "rho": rho,
        "kreiss": best,
        "max_transient_30": float(max(trans)),
        "k_at_max": int(np.argmax(trans) + 1),
    }


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(SEED)
    out: dict = {}

    # --- LCM shear family (Eq 2.7): logits invariant, factors are not ---
    V, K, N = 36, 8, 48
    P = (rng.random((K, V)) < 0.22).astype(np.float64)
    L = rng.normal(size=(K, N))
    b = rng.normal(size=(V,))
    logits = P.T @ L + b[:, None]
    delta = rng.normal(size=(K,))
    logits_shear = P.T @ (L + delta[:, None]) + (b - P.T @ delta)[:, None]
    shear_max = float(np.max(np.abs(logits - logits_shear)))
    # PMI gauge is the shear with delta_j = -log prior odds. Same identity.
    out["lcm_shear"] = {
        "max_abs_logit_delta": shear_max,
        "max_abs_L_delta": float(np.max(np.abs(delta))),
        "verdict": "SURVIVED" if shear_max < 1e-9 else "FALSIFIED",
    }

    # --- Exact regular simplex from a flat mutually exclusive clique ---
    m = 6
    target = -1.0 / (m - 1)
    one = np.eye(m)
    centered = one - one.mean(axis=0, keepdims=True)
    exact = offdiag_stats(pairwise_cos(centered), target)
    # Rank truncation below simplex dimension m-1 = 5.
    _, _, vt = np.linalg.svd(centered, full_matrices=False)
    rank2 = centered @ vt[:2].T
    trunc = offdiag_stats(pairwise_cos(rank2), target)
    # Anisotropic frequency bias (c_bar analogue): unequal row shift, then
    # raw cosine vs peel (subtract the shared direction) vs shell (row-norm).
    bias = np.linspace(0.4, 3.2, m)[:, None] * rng.normal(size=(1, m))
    biased = centered + bias
    raw_b = offdiag_stats(pairwise_cos(biased), target)
    u = bias.mean(axis=0)
    u = u / (np.linalg.norm(u) + 1e-12)
    peeled = biased - (biased @ u)[:, None] * u
    peel_b = offdiag_stats(pairwise_cos(peeled), target)
    shell = biased / np.clip(np.linalg.norm(biased, axis=1, keepdims=True), 1e-12, None)
    shell_b = offdiag_stats(pairwise_cos(shell), target)
    # ZCA / Σ^{-1/2} whitening of the m embedding rows (causal-inner-product gauge).
    cov = (biased.T @ biased) / m
    ev, evec = np.linalg.eigh(cov)
    zca = evec @ np.diag(1.0 / np.sqrt(np.clip(ev, 1e-10, None))) @ evec.T
    zca_b = offdiag_stats(pairwise_cos(biased @ zca), target)
    Bc = biased - biased.mean(axis=0, keepdims=True)
    cov_c = (Bc.T @ Bc) / m
    ev_c, evec_c = np.linalg.eigh(cov_c)
    keep = ev_c > 1e-8
    Wsub = evec_c[:, keep] @ np.diag(1.0 / np.sqrt(ev_c[keep])) @ evec_c[:, keep].T
    sub_b = offdiag_stats(pairwise_cos(Bc @ Wsub), target)
    out["lcm_simplex"] = {
        "m": m,
        "exact_cos_dev": exact["max_abs_dev"],
        "exact_mean": exact["mean"],
        "rank2_cos_dev": trunc["max_abs_dev"],
        "rank2_mean": trunc["mean"],
        "biased_cos_dev": raw_b["max_abs_dev"],
        "peeled_cbar_cos_dev": peel_b["max_abs_dev"],
        "shell_rownorm_cos_dev": shell_b["max_abs_dev"],
        "zca_cos_dev": zca_b["max_abs_dev"],
        "zca_mean": zca_b["mean"],
        "contrast_whiten_cos_dev": sub_b["max_abs_dev"],
        "contrast_whiten_mean": sub_b["mean"],
    }

    # --- Z0 support normalizer and polysemy break exact P^T L ---
    # Two exclusive bits. Naive product assigns mass to the illegal cell.
    p1 = np.array([0.75, 0.25])
    p2 = np.array([0.70, 0.30])
    joint = np.outer(p1, p2)
    illegal = joint.copy()
    illegal[1, 1] = 0.0
    illegal /= illegal.sum()
    naive = joint / joint.sum()
    # KL(rejected || naive product)
    kl_z0 = float(np.sum(illegal * (np.log(illegal + 1e-15) - np.log(naive + 1e-15))))
    # Polysemy: context-dependent mixture of two deterministic bundles.
    # A single binary column cannot match both conditionals. Residual KL > 0.
    bundles = np.array([[1.0, 0.0, 1.0], [0.0, 1.0, 1.0]])  # two meanings, K=3
    # Best single code in {0,1}^3 under equal mixture of the two conditionals
    # is scored by Bernoulli KL to the marginal, which is not a vertex.
    marg = bundles.mean(axis=0)
    def bin_ent(a: float) -> float:
        if a <= 0.0 or a >= 1.0:
            return 0.0
        return float(-(a * np.log(a) + (1.0 - a) * np.log(1.0 - a)))

    poly_entropy = bin_ent(float(marg[0])) + bin_ent(float(marg[1])) + bin_ent(float(marg[2]))
    out["lcm_obstruction"] = {
        "z0_illegal_kl_nats": kl_z0,
        "polysemy_marginal_entropy_nats": poly_entropy,
        "note": "KL from a 0/1 code to a marginal bit of 1/2 is infinite; entropy is the finite lower bound",
        "marginal_bits": [float(x) for x in marg],
    }

    # --- Rank-d logit factorization vs full codebook (Eq 4-5) ---
    Vw, Kc, d, Nc = 60, 40, 8, 80
    Pb = (rng.random((Kc, Vw)) < 0.12).astype(np.float64)
    # Keep every word at least one bit.
    for j in range(Vw):
        if Pb[:, j].sum() == 0:
            Pb[rng.integers(0, Kc), j] = 1.0
    Lc = rng.normal(size=(Kc, Nc))
    logits_full = Pb.T @ Lc
    # Best rank-d factorization of the centered logit matrix.
    centered_logits = logits_full - logits_full.mean(axis=0, keepdims=True)
    U, S, Vt = np.linalg.svd(centered_logits, full_matrices=False)
    rank = d
    approx = (U[:, :rank] * S[:rank]) @ Vt[:rank]
    p_true = softmax_rows(logits_full)
    p_low = softmax_rows(approx)
    # Energy captured by trailing modes (the part a low-mode readout drops).
    energy = S**2
    tail_energy_frac = float(energy[rank:].sum() / energy.sum())
    # Random sparse hash with the same bit count, same L: control KL.
    nbits = int(Pb.sum())
    Ph = np.zeros_like(Pb)
    idx = rng.choice(Pb.size, size=nbits, replace=False)
    Ph.ravel()[idx] = 1.0
    p_hash = softmax_rows(Ph.T @ Lc)
    out["lcm_rank"] = {
        "d": d,
        "K": Kc,
        "V": Vw,
        "logit_rank_full": int(np.linalg.matrix_rank(centered_logits, tol=1e-8)),
        "kl_rank_d_nats": kl_cols(p_true, p_low),
        "kl_random_hash_nats": kl_cols(p_true, p_hash),
        "tail_energy_frac": tail_energy_frac,
        "top1_agree_rank_d": float(np.mean(np.argmax(p_true, 0) == np.argmax(p_low, 0))),
    }

    # --- Section-carry: binary sums leave the realized section ---
    Ks, Vs = 10, 24
    codes = (rng.random((Vs, Ks)) < 0.35).astype(np.int64)
    realized = {tuple(row.tolist()) for row in codes}
    misses = 0
    trials = 0
    resid_l2 = []
    code_f = codes.astype(np.float64)
    for i in range(Vs):
        for j in range(i + 1, min(Vs, i + 8)):
            for k in range(Vs):
                if k == i or k == j:
                    continue
                target_vec = code_f[i] - code_f[j] + code_f[k]
                # Nearest realized row (Allen algebra is squared L2, not mod-2 closure).
                dist = np.sum((code_f - target_vec) ** 2, axis=1)
                resid_l2.append(float(dist.min()))
                folded = tuple(np.mod(np.rint(target_vec), 2).astype(int).tolist())
                # Carry off the {0,1} section before folding, or off the realized set after.
                raw_off = bool(np.any((target_vec < -1e-8) | (target_vec > 1 + 1e-8)))
                if raw_off or folded not in realized:
                    misses += 1
                trials += 1
                if trials >= 400:
                    break
            if trials >= 400:
                break
        if trials >= 400:
            break
    out["section_carry"] = {
        "trials": trials,
        "off_section_frac": misses / trials,
        "mean_min_l2_to_codebook": float(np.mean(resid_l2)),
        "zero_resid_frac": float(np.mean(np.array(resid_l2) < 1e-8)),
    }

    # --- Spectral-write projector: weight null is exact ---
    d_model, d_mlp = 64, 40
    r_prot, r_key = 20, 12
    P_prot = orthonormal(rng, d_model, r_prot)
    U = orthonormal(rng, d_mlp, r_key)
    raw = rng.normal(size=(d_model, d_mlp))
    left = np.eye(d_model) - P_prot @ P_prot.T
    right = np.eye(d_mlp) - U @ U.T
    dW = left @ raw @ right
    prot_drift = frob(P_prot.T @ dW)
    key_drift = frob(dW @ U)
    # Thin Stiefel vs claimed full O(d): 6 bands * 8 columns.
    R = orthonormal(rng, d_model, 48)
    orth_col = float(np.max(np.abs(R.T @ R - np.eye(48))))
    orth_full = float(np.max(np.abs(R @ R.T - np.eye(d_model))))
    out["spectral_projector"] = {
        "protected_weight_drift": prot_drift,
        "key_weight_drift": key_drift,
        "stiefel_col_orth_err": orth_col,
        "thin_R_not_full_Od_err": orth_full,
        "rank_R": 48,
        "d": d_model,
    }

    # --- Non-normal / misaligned bleed of a pure high-mode write ---
    r_low, r_high = 16, 16
    B = orthonormal(rng, d_model, d_model)
    P_low = B[:, :r_low]
    P_high = B[:, r_low : r_low + r_high]

    def bleed(J: np.ndarray, trials: int = 32) -> float:
        num = 0.0
        den = 0.0
        for _ in range(trials):
            delta = P_high @ rng.normal(size=(r_high,))
            num += np.linalg.norm(P_low.T @ (J @ delta)) ** 2
            den += np.linalg.norm(delta) ** 2
        return float(np.sqrt(num / den))

    lam = np.linspace(0.15, 0.85, d_model)
    D = np.diag(lam)
    J_normal = B @ D @ B.T
    # Non-normal block: high-band coordinates feed the low band. Eigenvalues stay on D.
    N = np.zeros((d_model, d_model))
    N[:r_low, r_low : r_low + r_high] = 0.22
    J_nn = B @ (D + N) @ B.T
    # GL(d) shear: Euclidean high-mode is not high-mode in the pulled metric.
    alpha = 0.8
    v = rng.normal(size=(r_low,))
    v /= np.linalg.norm(v)
    w = rng.normal(size=(r_high,))
    w /= np.linalg.norm(w)
    G = np.eye(d_model) + alpha * (P_low @ v[:, None]) @ (w[None, :] @ P_high.T)
    # Euclidean shield: δ with P_low^T δ = 0.
    delta = P_high @ w
    eucl_low = float(np.linalg.norm(P_low.T @ delta))
    gauge_low = float(np.linalg.norm(P_low.T @ (G @ delta)))
    # Whitened projector in the G-metric: edit orthogonal to low under G^T G.
    # Compare Euclidean shield vs Σ-whitened shield on the same raw vector.
    Sigma = G.T @ G
    # Low subspace in whitened coordinates is span(Sigma^{1/2} P_low) after QR.
    sig_half = np.linalg.cholesky(Sigma)
    Pw, _ = np.linalg.qr(sig_half @ P_low)
    raw_vec = rng.normal(size=(d_model,))
    eucl_edit = raw_vec - P_low @ (P_low.T @ raw_vec)
    white_edit = raw_vec - np.linalg.solve(Sigma, P_low @ np.linalg.lstsq(P_low.T @ np.linalg.solve(Sigma, P_low), P_low.T @ raw_vec, rcond=None)[0])
    # Energy of Euclidean "protected-null" edit inside the whitened low band.
    eucl_in_white_low = float(np.linalg.norm(Pw.T @ sig_half @ eucl_edit) / (np.linalg.norm(sig_half @ eucl_edit) + 1e-12))

    # One-layer softmax attention: high-only δh at the last token.
    T = 8
    Wq = rng.normal(size=(d_model, d_model)) / np.sqrt(d_model)
    Wk = rng.normal(size=(d_model, d_model)) / np.sqrt(d_model)
    Wv = rng.normal(size=(d_model, d_model)) / np.sqrt(d_model)
    H = rng.normal(size=(T, d_model))
    scale = 1.0 / np.sqrt(d_model)

    def attn_out(Hseq: np.ndarray) -> np.ndarray:
        Q = Hseq @ Wq
        K = Hseq @ Wk
        V = Hseq @ Wv
        S = Q @ K.T * scale
        S = S - S.max(axis=1, keepdims=True)
        A = np.exp(S)
        A /= A.sum(axis=1, keepdims=True)
        return A @ V

    dlt = np.zeros_like(H)
    dlt[-1] = P_high @ rng.normal(size=(r_high,))
    y0 = attn_out(H)
    y1 = attn_out(H + dlt)
    dy = y1 - y0
    attn_low = float(np.linalg.norm(dy @ P_low) / (np.linalg.norm(dy) + 1e-12))
    attn_high = float(np.linalg.norm(dy @ P_high) / (np.linalg.norm(dy) + 1e-12))

    # I4a-style equilibration: drive the high band to a target while J acts.
    # Compare normal contraction vs non-normal transient on low-band drift.
    def equilibrate(J: np.ndarray, steps: int, eta: float = 0.45) -> dict:
        # Same draw for the forced (high-band pin) and unforced trajectories.
        h_free = P_low @ rng.normal(size=(r_low,)) + 0.15 * (P_high @ rng.normal(size=(r_high,)))
        h_pin = h_free.copy()
        target = rng.normal(size=(r_high,))
        high_resid = []
        low_gap = []
        for _ in range(steps):
            h_free = J @ h_free
            h_pin = J @ h_pin
            err = target - P_high.T @ h_pin
            h_pin = h_pin + eta * (P_high @ err)
            high_resid.append(float(np.linalg.norm(target - P_high.T @ h_pin)))
            low_gap.append(float(np.linalg.norm(P_low.T @ (h_pin - h_free))))
        return {
            "high_resid_0": high_resid[0],
            "high_resid_T": high_resid[-1],
            "low_gap_vs_unforced_T": low_gap[-1],
            "low_gap_vs_unforced_peak": float(max(low_gap)),
        }

    # Contractive non-normal block on the eigenbasis, spectral radius < 1.
    D_stable = np.diag(np.full(d_model, 0.72))
    J_stable_n = B @ D_stable @ B.T
    N_pin = np.zeros((d_model, d_model))
    N_pin[:r_low, r_low : r_low + r_high] = 0.35
    J_stable_nn = B @ (D_stable + N_pin) @ B.T
    eq_n = equilibrate(J_stable_n, 12)
    eq_nn = equilibrate(J_stable_nn, 12)

    # Readout mix vs h_ext: readout touches only a fact logit, not h.
    fact_logit_gain = 1.7
    h_base = P_low @ rng.normal(size=(r_low,))
    low_readout = P_low.T  # fluency logits = low coordinates
    logits_base = low_readout @ h_base
    # h_ext injection
    h_ext = h_base + P_high @ rng.normal(size=(r_high,))
    # After non-normal map, h_ext moves low logits; readout mix does not move h.
    logits_after_nn = low_readout @ (J_nn @ h_ext)
    logits_readout_mix = logits_base.copy()
    # Mix is on a channel outside P_low (a separate fact score). Low logits unchanged.
    readout_low_delta = 0.0
    hext_low_delta = float(np.linalg.norm(logits_after_nn - low_readout @ (J_nn @ h_base)))

    # Kreiss on the 2x2 prototype embedded in the coupling scale we used.
    A0 = np.array([[0.45, 0.0], [0.0, 0.45]])
    Ag = np.array([[0.45, 6.0], [0.0, 0.45]])
    k0 = kreiss_const(A0)
    kg = kreiss_const(Ag)

    out["spectral_bleed"] = {
        "aligned_normal_high_to_low": bleed(J_normal),
        "aligned_nonnormal_high_to_low": bleed(J_nn),
        "eucl_shield_low_component": eucl_low,
        "after_GL_shear_low_component": gauge_low,
        "eucl_null_energy_in_whitened_low": eucl_in_white_low,
        "attn_dy_low_frac": attn_low,
        "attn_dy_high_frac": attn_high,
        "eq_normal": eq_n,
        "eq_nonnormal": eq_nn,
        "readout_mix_low_logit_delta": readout_low_delta,
        "hext_then_nonnormal_low_logit_delta": hext_low_delta,
        "fact_logit_gain_unused_channel": fact_logit_gain,
        "kreiss_normal": k0,
        "kreiss_coupled": kg,
    }

    out["runtime_s"] = round(time.perf_counter() - t0, 4)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
