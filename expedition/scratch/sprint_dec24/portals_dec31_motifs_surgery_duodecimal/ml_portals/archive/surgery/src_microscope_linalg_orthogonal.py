"""Exact sparse-support norm-matched orthogonal control math."""

from __future__ import annotations

from typing import Any

import numpy as np

from microscope.linalg.ridge import NORM_EPS

SPARSE_ROW_PREFIX = "__srow_dict__"


def is_sparse_row_key(key: str) -> bool:
    """Return True when a weight-delta dictionary key encodes sparse updated rows."""
    return key.startswith(SPARSE_ROW_PREFIX)


def make_sparse_row_delta(
    param_name: str,
    row_ids: list[int] | np.ndarray,
    row_deltas: Any,
) -> dict[str, Any]:
    """Pack sparse row edits (such as selected vocabulary rows) without allocating a dense matrix."""
    import torch

    rows_t = torch.as_tensor(row_ids, dtype=torch.long).reshape(-1).cpu()
    if isinstance(row_deltas, torch.Tensor):
        vals_t = row_deltas.detach().float().cpu().contiguous()
    else:
        vals_t = torch.from_numpy(np.ascontiguousarray(row_deltas, dtype=np.float32))
    if vals_t.ndim != 2 or vals_t.shape[0] != rows_t.numel():
        raise ValueError(
            f"row_deltas shape {tuple(vals_t.shape)} must match {rows_t.numel()} row_ids."
        )
    return {
        f"{SPARSE_ROW_PREFIX}{param_name}": {
            "param_name": str(param_name),
            "row_ids": rows_t,
            "row_vals": vals_t,
        }
    }


def orthogonal_random_vector(
    vec: np.ndarray,
    rng: np.random.Generator,
    *,
    max_abs_cosine: float = 1e-5,
) -> np.ndarray:
    """Sample a random vector with identical norm and `|cos(r, vec)| < max_abs_cosine`."""
    v = np.ascontiguousarray(vec, dtype=np.float64).reshape(-1)
    norm_v = float(np.linalg.norm(v))
    if v.size < 2 or norm_v <= NORM_EPS:
        return np.zeros_like(v)

    u = v / norm_v
    for _ in range(8):
        r = rng.standard_normal(v.shape)
        r = r - float(np.dot(r, u)) * u
        norm_r = float(np.linalg.norm(r))
        if norm_r > NORM_EPS:
            out = (r / norm_r) * norm_v
            cos_val = abs(float(np.dot(out / norm_v, u)))
            if cos_val < max_abs_cosine:
                return out
    raise RuntimeError("Failed to construct an orthogonal control vector within cosine tolerance.")


def orthogonal_control_deltas(
    deltas: dict[str, Any],
    *,
    seed: int = 20261228,
    max_abs_cosine: float = 1e-5,
) -> dict[str, Any]:
    """Generate exact sparse-support, norm-matched orthogonal controls for dense or sparse deltas."""
    import torch

    rng = np.random.default_rng(int(seed))
    controls: dict[str, Any] = {}

    for key, delta in deltas.items():
        if is_sparse_row_key(key):
            vals = delta["row_vals"].detach().float().cpu().numpy()
            ctrl_flat = orthogonal_random_vector(vals, rng, max_abs_cosine=max_abs_cosine)
            ctrl_vals = torch.from_numpy(ctrl_flat.reshape(vals.shape).astype(np.float32))
            controls[key] = {
                "param_name": delta["param_name"],
                "row_ids": delta["row_ids"].clone(),
                "row_vals": ctrl_vals,
            }
            continue

        is_tensor = isinstance(delta, torch.Tensor)
        arr = delta.detach().float().cpu().numpy() if is_tensor else np.asarray(delta, dtype=np.float64)
        support_mask = np.abs(arr) > 0.0
        nz_vals = arr[support_mask]

        out_arr = np.zeros_like(arr, dtype=np.float32 if is_tensor else np.float64)
        if nz_vals.size >= 2 and float(np.linalg.norm(nz_vals)) > NORM_EPS:
            ctrl_nz = orthogonal_random_vector(nz_vals, rng, max_abs_cosine=max_abs_cosine)
            out_arr[support_mask] = ctrl_nz.astype(out_arr.dtype)

        controls[key] = torch.from_numpy(out_arr) if is_tensor else out_arr

    return controls
