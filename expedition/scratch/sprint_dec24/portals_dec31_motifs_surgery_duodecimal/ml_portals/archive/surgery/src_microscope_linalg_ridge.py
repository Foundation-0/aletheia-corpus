"""Closed-form float64 ridge regression, covariance whitening, and subspace SVD."""

from __future__ import annotations

import math
from typing import Any

import numpy as np

EPS = 1e-8
NORM_EPS = 1e-12


def to_numpy_f64(arr: Any) -> np.ndarray:
    """Convert a NumPy array, Python sequence, or PyTorch tensor to contiguous float64."""
    if isinstance(arr, np.ndarray):
        return np.ascontiguousarray(arr, dtype=np.float64)
    if hasattr(arr, "detach") and callable(arr.detach):
        arr = arr.detach()
    if hasattr(arr, "cpu") and callable(arr.cpu):
        arr = arr.cpu()
    if hasattr(arr, "float") and callable(arr.float):
        arr = arr.float()
    if hasattr(arr, "numpy") and callable(arr.numpy):
        return np.ascontiguousarray(arr.numpy(), dtype=np.float64)
    return np.ascontiguousarray(np.asarray(arr, dtype=np.float64))


def l2_normalize_rows(mat: np.ndarray, eps: float = EPS) -> np.ndarray:
    """Unit-normalize vectors along the final axis."""
    norms = np.linalg.norm(mat, axis=-1, keepdims=True)
    return mat / (norms + eps)


def solve_protected_ridge(
    x_cal: Any,
    y_cal: Any,
    x_protected: Any,
    *,
    alpha_protected: float = 4.0,
    ridge_lambda: float = 1.5,
) -> np.ndarray:
    """Solve `(C_cal + alpha_protected * C_protected + ridge_lambda * I)^(-1) (X_cal^T Y_cal / N_cal)`.

    Uses the exact dual-Gram Woodbury identity in float64 so wide stacked activation
    features solve in milliseconds when sample count is much smaller than feature width.
    """
    xc = to_numpy_f64(x_cal)
    xp = to_numpy_f64(x_protected)
    yc = to_numpy_f64(y_cal)

    if xc.ndim != 2 or xp.ndim != 2:
        raise ValueError(f"x_cal and x_protected must be 2D, got {xc.shape} and {xp.shape}.")
    if xc.shape[1] != xp.shape[1]:
        raise ValueError(f"Feature width mismatch: x_cal={xc.shape[1]} vs x_protected={xp.shape[1]}.")
    if yc.ndim == 1:
        yc = yc[:, None]
    if yc.ndim != 2 or yc.shape[0] != xc.shape[0]:
        raise ValueError(f"y_cal shape {yc.shape} does not match x_cal rows {xc.shape[0]}.")
    if alpha_protected < 0.0:
        raise ValueError(f"alpha_protected must be >= 0, got {alpha_protected}.")
    if ridge_lambda <= 0.0:
        raise ValueError(f"ridge_lambda must be > 0, got {ridge_lambda}.")

    n_cal = max(1, xc.shape[0])
    n_prot = max(1, xp.shape[0])

    if alpha_protected > 0.0 and xp.shape[0] > 0:
        a_rows = np.concatenate(
            [xc / math.sqrt(n_cal), xp * math.sqrt(alpha_protected / n_prot)],
            axis=0,
        )
        rhs_dual = np.concatenate(
            [yc / math.sqrt(n_cal), np.zeros((xp.shape[0], yc.shape[1]), dtype=np.float64)],
            axis=0,
        )
    else:
        a_rows = xc / math.sqrt(n_cal)
        rhs_dual = yc / math.sqrt(n_cal)

    gram = a_rows @ a_rows.T
    gram[np.diag_indices_from(gram)] += float(ridge_lambda)
    dual_solution = np.linalg.solve(gram, rhs_dual)
    return a_rows.T @ dual_solution


def solve_whitened_direction(
    pos_acts: Any,
    neg_acts: Any,
    protected_acts: Any,
    *,
    ridge_lambda: float = 50.0,
) -> np.ndarray:
    """Compute unit covariance-whitened direction `(C_protected + lam * I)^(-1) (mu_pos - mu_neg)`."""
    h_pos = to_numpy_f64(pos_acts)
    h_neg = to_numpy_f64(neg_acts)
    xp = to_numpy_f64(protected_acts)

    if h_pos.ndim != 2 or h_neg.ndim != 2 or xp.ndim != 2:
        raise ValueError("pos_acts, neg_acts, and protected_acts must be 2D [N, d].")
    if not (h_pos.shape[1] == h_neg.shape[1] == xp.shape[1]):
        raise ValueError(
            f"Hidden width mismatch: pos={h_pos.shape[1]}, neg={h_neg.shape[1]}, prot={xp.shape[1]}."
        )
    if ridge_lambda <= 0.0:
        raise ValueError(f"ridge_lambda must be > 0, got {ridge_lambda}.")

    mu_diff = h_pos.mean(axis=0) - h_neg.mean(axis=0)
    xp_centered = xp - xp.mean(axis=0, keepdims=True)
    n_prot = max(1, xp_centered.shape[0])
    lam = float(ridge_lambda)

    gram = (xp_centered @ xp_centered.T) / float(n_prot)
    gram[np.diag_indices_from(gram)] += lam
    proj = xp_centered @ mu_diff
    direction = (mu_diff - (xp_centered.T @ np.linalg.solve(gram, proj)) / float(n_prot)) / lam
    return direction / (float(np.linalg.norm(direction)) + NORM_EPS)


def compute_protected_subspaces(
    activations_3d: np.ndarray,
    *,
    top_k_subspace: int,
) -> tuple[list[np.ndarray], list[float]]:
    """Extract per-layer top-k orthonormal principal subspaces and mean base norms."""
    bases: list[np.ndarray] = []
    mean_norms: list[float] = []
    for layer_idx in range(activations_3d.shape[1]):
        h_layer = activations_3d[:, layer_idx, :]
        mean_norms.append(float(np.mean(np.linalg.norm(h_layer, axis=-1))))
        h_centered = h_layer - h_layer.mean(axis=0, keepdims=True)
        _, _, vh = np.linalg.svd(h_centered, full_matrices=False)
        k_sub = min(int(top_k_subspace), int(vh.shape[0]))
        bases.append(np.ascontiguousarray(vh[:k_sub], dtype=np.float64))
    return bases, mean_norms
