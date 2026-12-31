"""Unsupervised per-layer PCA and SVD-Woodbury Mahalanobis manifold math in float64."""

from __future__ import annotations

from typing import Any

import numpy as np

from microscope.linalg.ridge import EPS, NORM_EPS


def stable_top_svd(mat: np.ndarray, max_rank: int) -> tuple[np.ndarray, np.ndarray]:
    """Compute convergence-guaranteed top-r SVD via dual symmetric eigendecomposition.

    Avoids LAPACK divide-and-conquer non-convergence on near-low-rank activation matrices.
    Returns `(singular_values [r], right_singular_vectors_T [r, d])`.
    """
    m, d = mat.shape
    r_cap = min(int(max_rank), m, d)
    if r_cap < 1:
        raise ValueError(f"Cannot compute SVD of empty matrix with shape {mat.shape}.")

    if m <= d:
        gram = mat @ mat.T
        evals, evecs = np.linalg.eigh(gram)
        evals = np.maximum(evals[::-1], 0.0)
        evecs = evecs[:, ::-1]
        s_all = np.sqrt(evals)
        valid = int(np.sum(s_all > 1e-10))
        rank = min(r_cap, max(1, valid))
        s_r = s_all[:rank]
        v_r = (mat.T @ evecs[:, :rank]) / (s_r[None, :] + 1e-15)
        q_r, _ = np.linalg.qr(v_r, mode="reduced")
        return np.ascontiguousarray(s_r, dtype=np.float64), np.ascontiguousarray(q_r.T, dtype=np.float64)

    cov = mat.T @ mat
    evals, evecs = np.linalg.eigh(cov)
    evals = np.maximum(evals[::-1], 0.0)
    evecs = evecs[:, ::-1]
    s_r = np.sqrt(evals[:r_cap])
    return np.ascontiguousarray(s_r, dtype=np.float64), np.ascontiguousarray(evecs[:, :r_cap].T, dtype=np.float64)


def normalize_activation_shape(arr: np.ndarray) -> np.ndarray:
    """Coerce 2D [N, d], 3D [N, K, d], or 4D [N, L, K, d] activations into [N, L, K, d]."""
    if arr.ndim == 2:
        return arr[:, None, None, :]
    if arr.ndim == 3:
        return arr[:, None, :, :]
    if arr.ndim == 4:
        return arr
    raise ValueError(f"Expected 2D, 3D, or 4D activations, got shape {arr.shape}.")


def fit_layer_manifold_stats(
    clean_lkd: np.ndarray,
    *,
    n_components: int = 64,
    max_mahalanobis_rank: int = 256,
) -> list[dict[str, Any]]:
    """Fit per-layer uncentered/centered PCA, unit Mahalanobis, and norm profiles on clean states."""
    n_items, n_layers, n_tokens, hidden_dim = clean_lkd.shape
    max_rank = max(int(n_components), int(max_mahalanobis_rank))
    layers_stats: list[dict[str, Any]] = []

    for layer_idx in range(n_layers):
        mat = clean_lkd[:, layer_idx, :, :].reshape(n_items * n_tokens, hidden_dim)
        n_rows = mat.shape[0]
        norms = np.linalg.norm(mat, axis=-1, keepdims=True)
        mat_unit = mat / (norms + EPS)

        # Centered raw PCA + SVD-Woodbury Mahalanobis
        mu = mat.mean(axis=0)
        s_c, vt_c = stable_top_svd(mat - mu[None, :], max_rank=max_rank)
        r_c = min(int(n_components), vt_c.shape[0])
        r_m = min(int(max_mahalanobis_rank), vt_c.shape[0])
        eigs_c = (s_c ** 2) / max(1, n_rows)
        lam_raw = max(float(np.median(eigs_c[: min(64, len(eigs_c))])) * 0.05, 1e-3)

        # Centered unit-norm PCA + unit Mahalanobis (immune to pure scale shifts)
        mu_u = mat_unit.mean(axis=0)
        s_uc, vt_uc = stable_top_svd(mat_unit - mu_u[None, :], max_rank=max_rank)
        r_uc = min(int(n_components), vt_uc.shape[0])
        r_um = min(int(max_mahalanobis_rank), vt_uc.shape[0])
        eigs_uc = (s_uc ** 2) / max(1, n_rows)
        lam_unit = max(float(np.median(eigs_uc[: min(64, len(eigs_uc))])) * 0.05, 1e-5)

        # Uncentered unit-norm SVD capturing the real activation cone
        _, vt_raw = stable_top_svd(mat_unit, max_rank=int(n_components))
        r_raw = min(int(n_components), vt_raw.shape[0])

        mu_unit_dir = mu_u / (float(np.linalg.norm(mu_u)) + NORM_EPS)
        layers_stats.append({
            "mu": mu,
            "vt_c": vt_c[:r_c],
            "vt_m": vt_c[:r_m],
            "eigs_m": eigs_c[:r_m],
            "lam_raw": lam_raw,
            "mu_u": mu_u,
            "mu_unit_dir": mu_unit_dir,
            "vt_uc": vt_uc[:r_uc],
            "vt_um": vt_uc[:r_um],
            "eigs_um": eigs_uc[:r_um],
            "lam_unit": lam_unit,
            "vt_raw": vt_raw[:r_raw],
            "mu_log_norm": float(np.mean(np.log(norms + 1e-6))),
            "mu_norm": float(np.mean(norms)),
        })

    return layers_stats


def score_layer_manifold(
    layers_stats: list[dict[str, Any]],
    x_lkd: np.ndarray,
) -> dict[str, np.ndarray]:
    """Score `[N, L, K, d]` float64 activations; higher values indicate stronger in-manifold fit."""
    n_items, n_layers, n_tokens, _ = x_lkd.shape
    if n_layers != len(layers_stats):
        raise ValueError(f"Expected {len(layers_stats)} layers, got {n_layers}.")

    scores: dict[str, np.ndarray] = {
        "pca_uncentered": np.zeros(n_items, dtype=np.float64),
        "pca_centered": np.zeros(n_items, dtype=np.float64),
        "pca_unit": np.zeros(n_items, dtype=np.float64),
        "clean_mean_cos": np.zeros(n_items, dtype=np.float64),
        "mahal_neg_raw": np.zeros(n_items, dtype=np.float64),
        "mahal_neg_unit": np.zeros(n_items, dtype=np.float64),
        "norm_profile_neg_err": np.zeros(n_items, dtype=np.float64),
        "temporal_smoothness": np.zeros(n_items, dtype=np.float64),
        "intra_seq_cohesion": np.zeros(n_items, dtype=np.float64),
    }

    for layer_idx, lm in enumerate(layers_stats):
        x = x_lkd[:, layer_idx, :, :]
        norms = np.linalg.norm(x, axis=-1, keepdims=True)
        x_unit = x / (norms + EPS)

        # Centered raw PCA energy
        xc = x - lm["mu"][None, None, :]
        xc_sq = np.sum(xc * xc, axis=-1) + NORM_EPS
        proj_c = np.einsum("nkd,rd->nkr", xc, lm["vt_c"])
        scores["pca_centered"] += (np.sum(proj_c * proj_c, axis=-1) / xc_sq).mean(axis=-1) / n_layers

        # Centered unit-norm PCA energy
        xuc = x_unit - lm["mu_u"][None, None, :]
        xuc_sq = np.sum(xuc * xuc, axis=-1) + NORM_EPS
        proj_uc = np.einsum("nkd,rd->nkr", xuc, lm["vt_uc"])
        scores["pca_unit"] += (np.sum(proj_uc * proj_uc, axis=-1) / xuc_sq).mean(axis=-1) / n_layers

        # Uncentered unit-norm SVD energy
        proj_raw = np.einsum("nkd,rd->nkr", x_unit, lm["vt_raw"])
        scores["pca_uncentered"] += np.sum(proj_raw * proj_raw, axis=-1).mean(axis=-1) / n_layers

        # Cosine similarity to clean layer mean direction
        cos_mu = np.einsum("nkd,d->nk", x_unit, lm["mu_unit_dir"])
        scores["clean_mean_cos"] += cos_mu.mean(axis=-1) / n_layers

        # Exact SVD-Woodbury Mahalanobis distances (raw and unit-norm)
        pm = np.einsum("nkd,rd->nkr", xc, lm["vt_m"])
        pm_sq = pm * pm
        orth_sq = np.maximum(0.0, xc_sq - np.sum(pm_sq, axis=-1))
        d2_raw = (
            np.sum(pm_sq / (lm["eigs_m"][None, None, :] + lm["lam_raw"]), axis=-1)
            + orth_sq / lm["lam_raw"]
        )
        scores["mahal_neg_raw"] += (-np.log1p(d2_raw.mean(axis=-1))) / n_layers

        pum = np.einsum("nkd,rd->nkr", xuc, lm["vt_um"])
        pum_sq = pum * pum
        u_orth_sq = np.maximum(0.0, xuc_sq - np.sum(pum_sq, axis=-1))
        d2_unit = (
            np.sum(pum_sq / (lm["eigs_um"][None, None, :] + lm["lam_unit"]), axis=-1)
            + u_orth_sq / lm["lam_unit"]
        )
        scores["mahal_neg_unit"] += (-np.log1p(d2_unit.mean(axis=-1))) / n_layers

        # Log-norm consistency vs clean bank layer norm
        log_err = np.abs(np.log(norms.squeeze(-1) + 1e-6) - lm["mu_log_norm"]).mean(axis=-1)
        scores["norm_profile_neg_err"] += (-log_err) / n_layers

        if n_tokens > 1:
            adj_cos = np.sum(x_unit[:, :-1, :] * x_unit[:, 1:, :], axis=-1).mean(axis=-1)
            scores["temporal_smoothness"] += adj_cos / n_layers
            seq_mean = x_unit.mean(axis=1, keepdims=True)
            seq_mean = seq_mean / (np.linalg.norm(seq_mean, axis=-1, keepdims=True) + EPS)
            scores["intra_seq_cohesion"] += np.sum(x_unit * seq_mean, axis=-1).mean(axis=-1) / n_layers

    if n_tokens == 1 and n_layers > 1:
        x_single = x_lkd[:, :, 0, :]
        xu = x_single / (np.linalg.norm(x_single, axis=-1, keepdims=True) + EPS)
        scores["temporal_smoothness"] = np.sum(xu[:, :-1, :] * xu[:, 1:, :], axis=-1).mean(axis=-1)
        seq_m = xu.mean(axis=1, keepdims=True)
        seq_m = seq_m / (np.linalg.norm(seq_m, axis=-1, keepdims=True) + EPS)
        scores["intra_seq_cohesion"] = np.sum(xu * seq_m, axis=-1).mean(axis=-1)

    return scores


def calibrate_manifold_thresholds(
    clean_lkd: np.ndarray,
    *,
    n_components: int = 64,
    max_mahalanobis_rank: int = 256,
    n_folds: int = 5,
    seed: int = 20261228,
) -> tuple[list[dict[str, Any]], dict[str, dict[str, float]]]:
    """Compute strictly out-of-fold percentile thresholds on clean activations, then fit full stats."""
    n_items = clean_lkd.shape[0]
    if n_items < 2:
        raise ValueError(f"At least 2 clean items are required for calibration, got {n_items}.")
    folds = max(2, min(int(n_folds), n_items))

    rng = np.random.default_rng(int(seed))
    perm = rng.permutation(n_items)
    fold_indices = np.array_split(perm, folds)
    oof_scores: dict[str, np.ndarray] = {}

    for fold_idx in range(folds):
        val_idx = fold_indices[fold_idx]
        train_idx = np.concatenate([fold_indices[i] for i in range(folds) if i != fold_idx])
        fold_stats = fit_layer_manifold_stats(
            clean_lkd[train_idx],
            n_components=n_components,
            max_mahalanobis_rank=max_mahalanobis_rank,
        )
        fold_sc = score_layer_manifold(fold_stats, clean_lkd[val_idx])
        for metric_name, vals in fold_sc.items():
            if metric_name not in oof_scores:
                oof_scores[metric_name] = np.zeros(n_items, dtype=np.float64)
            oof_scores[metric_name][val_idx] = vals

    thresholds: dict[str, dict[str, float]] = {}
    for metric_name, vals in oof_scores.items():
        thresholds[metric_name] = {
            "oof_min": float(np.min(vals)),
            "oof_p01": float(np.percentile(vals, 1.0)),
            "oof_p05": float(np.percentile(vals, 5.0)),
            "oof_median": float(np.median(vals)),
            "oof_mean": float(np.mean(vals)),
            "oof_std": float(np.std(vals)),
        }

    full_stats = fit_layer_manifold_stats(
        clean_lkd,
        n_components=n_components,
        max_mahalanobis_rank=max_mahalanobis_rank,
    )
    return full_stats, thresholds
