#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PLATONIC-WSP-INTERP-V1: Deterministic Synthetic & 2026 Frontier Cross-Family Runner.

Phases:
  --phase synthetic         Run H-PK-INTERP-1 (SGD_A, SGD_B, WSP_exact, M2S_deltaW) -> artifacts/synthetic_h1.json
  --phase selftest-streaming Verify exact bit-level parity of layer-streaming vs full Gemma4 & Qwen3.5 forward
  --phase gemma4            Run Family A (google/gemma-4-E2B-it, strictly offline CPU, layer-streaming BF16)
  --phase qwen35            Run Family B (Qwen/Qwen3.5-9B, strictly offline CPU, layer-streaming BF16)
  --phase combine           Combine synthetic + Gemma-4-E2B-it + Qwen3.5-9B -> artifacts/empirical_results.json

Strict Guardrails:
  - $0.00 spend, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE=1, local_files_only=True
  - Strictly sequential 1-model-at-a-time under host_resource_guard.py (ALETHEIA_RESOURCE_GUARD_ACTIVE=1)
  - Zero bare asserts, zero /home/<user> literals, strict finite JSON (allow_nan=False).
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
import stat
import sys
import time
from typing import Any

import numpy as np


class PlatonicRunnerError(RuntimeError):
    """Fail-closed domain error carrying a stable semantic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise PlatonicRunnerError(code, message)


def clean_float(x: float) -> float:
    xf = float(x)
    require_ok(math.isfinite(xf), "NONFINITE_FLOAT", f"Non-finite float encountered: {xf!r}")
    if xf == 0.0:
        return 0.0
    return xf


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return txt.encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _read_regular_bytes(path: pathlib.Path) -> bytes:
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    fd = os.open(str(path), flags)
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"Not regular file: {path.name}")
        chunks: list[bytes] = []
        while True:
            b = os.read(fd, 65536)
            if not b:
                break
            chunks.append(b)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _write_json_atomic(path: pathlib.Path, obj: Any) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False).encode("utf-8") + b"\n"
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
    try:
        os.write(fd, raw)
    finally:
        os.close(fd)
    os.replace(str(tmp), str(path))
    return sha256_hex(raw)


def _get_peak_rss_mib() -> float:
    proc_status = pathlib.Path("/proc/self/status")
    if proc_status.is_file():
        for line in proc_status.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    return clean_float(float(int(parts[1])) / 1024.0)
    return clean_float(float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0)


def _get_curr_rss_mib() -> float:
    proc_status = pathlib.Path("/proc/self/status")
    if proc_status.is_file():
        for line in proc_status.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmRSS:"):
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    return clean_float(float(int(parts[1])) / 1024.0)
    return _get_peak_rss_mib()


# --- Exact Sloane Hall Class-III Had.16.3 Matrix (Bit-Exact with Lean & Exact-Q Oracle) ---

HAD163_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666,
    0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C,
    0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)


def build_had163_f64() -> np.ndarray:
    H = np.empty((16, 16), dtype=np.float64)
    for r, mask in enumerate(HAD163_MASKS):
        for c in range(16):
            H[r, c] = -0.25 if ((mask >> c) & 1) == 1 else 0.25
    return H


HAD163_F64 = build_had163_f64()


def apply_had163_blocks(Z: np.ndarray) -> np.ndarray:
    """Apply exact block-16 Had163 orthogonal transform along last axis (d % 16 == 0)."""
    z64 = np.asarray(Z, dtype=np.float64)
    d = z64.shape[-1]
    require_ok(d % 16 == 0, "HAD163_DIM", f"Dim {d} must be divisible by 16")
    nblk = d // 16
    reshaped = z64.reshape(*z64.shape[:-1], nblk, 16)
    rotated = reshaped @ HAD163_F64.T
    return rotated.reshape(z64.shape)


# --- Linear Key Alignment, CKA, Outlier Geometry, and 3-bit Compilers ---

def linear_cka_centered(X_c: np.ndarray, Y_c: np.ndarray) -> float:
    """Unbiased-style centered linear CKA = ||X_c^T Y_c||_F^2 / (||X_c^T X_c||_F * ||Y_c^T Y_c||_F)."""
    xc = np.asarray(X_c, dtype=np.float64)
    yc = np.asarray(Y_c, dtype=np.float64)
    k_xy = xc.T @ yc
    k_xx = xc.T @ xc
    k_yy = yc.T @ yc
    num = float(np.sum(k_xy * k_xy))
    den = math.sqrt(max(float(np.sum(k_xx * k_xx)), 1e-30) * max(float(np.sum(k_yy * k_yy)), 1e-30))
    return clean_float(num / max(den, 1e-30))


def eval_key_metrics(Y_true: np.ndarray, Y_pred: np.ndarray, mu_tr: np.ndarray) -> dict[str, float]:
    """Strictly leak-free test evaluation using train-only mean mu_tr for centered cosine & R^2."""
    yt = np.asarray(Y_true, dtype=np.float64)
    yp = np.asarray(Y_pred, dtype=np.float64)
    mu = np.asarray(mu_tr, dtype=np.float64).reshape(1, -1)

    ss_res = float(np.sum((yt - yp) ** 2))
    # Centered SS_tot using test mean (standard R^2) AND train-mean R^2
    yt_te_c = yt - np.mean(yt, axis=0, keepdims=True)
    ss_tot = float(np.sum(yt_te_c ** 2))
    r2 = 1.0 - ss_res / max(ss_tot, 1e-18)

    # Raw cosine
    num_raw = np.sum(yt * yp, axis=1)
    den_raw = np.maximum(np.linalg.norm(yt, axis=1) * np.linalg.norm(yp, axis=1), 1e-12)
    cos_raw = float(np.mean(num_raw / den_raw))

    # Train-centered cosine (strictly leak-free!)
    yt_c = yt - mu
    yp_c = yp - mu
    num_c = np.sum(yt_c * yp_c, axis=1)
    den_c = np.maximum(np.linalg.norm(yt_c, axis=1) * np.linalg.norm(yp_c, axis=1), 1e-12)
    cos_centered = float(np.mean(num_c / den_c))

    cka = linear_cka_centered(yt_c, yp_c)
    return {
        "r2": clean_float(r2),
        "cos_centered": clean_float(cos_centered),
        "cos_raw": clean_float(cos_raw),
        "cka": clean_float(cka),
    }


def fit_centered_ridge_key(
    X_tr: np.ndarray,
    Y_tr: np.ndarray,
    X_cal: np.ndarray,
    Y_cal: np.ndarray,
    X_te: np.ndarray,
    Y_te: np.ndarray,
    ridge_grid: list[float],
    shuffle_seed: int | None = None,
) -> dict[str, Any]:
    """Fit linear key Y ≈ mu_y + (X - mu_x) W strictly on train, pick ridge on cal, eval on test."""
    xtr = np.asarray(X_tr, dtype=np.float64)
    ytr = np.asarray(Y_tr, dtype=np.float64)
    xca = np.asarray(X_cal, dtype=np.float64)
    yca = np.asarray(Y_cal, dtype=np.float64)
    xte = np.asarray(X_te, dtype=np.float64)
    yte = np.asarray(Y_te, dtype=np.float64)

    if shuffle_seed is not None:
        rng = np.random.default_rng(shuffle_seed)
        perm = rng.permutation(ytr.shape[0])
        ytr = ytr[perm]

    mu_x = np.mean(xtr, axis=0, keepdims=True)
    mu_y = np.mean(ytr, axis=0, keepdims=True)
    xc_tr = xtr - mu_x
    yc_tr = ytr - mu_y
    xc_ca = xca - mu_x
    xc_te = xte - mu_x

    # SVD of xc_tr for fast, exact ridge sweep (also orthogonally invariant!)
    U, s, Vt = np.linalg.svd(xc_tr, full_matrices=False)
    UtY = U.T @ yc_tr
    s2 = s * s

    best_lam = float(ridge_grid[0])
    best_cal_r2 = -1e18
    best_W: np.ndarray | None = None

    for lam in ridge_grid:
        lam_f = float(lam)
        filt = s / (s2 + lam_f)
        W_cand = Vt.T @ (filt[:, None] * UtY)
        yp_ca = mu_y + xc_ca @ W_cand
        m_ca = eval_key_metrics(yca, yp_ca, mu_y)
        if m_ca["r2"] > best_cal_r2:
            best_cal_r2 = m_ca["r2"]
            best_lam = lam_f
            best_W = W_cand

    require_ok(best_W is not None, "RIDGE_NONE", "Empty ridge grid")
    yp_te = mu_y + xc_te @ best_W  # type: ignore[operator]
    m_te = eval_key_metrics(yte, yp_te, mu_y)
    return {
        "best_ridge_cal": clean_float(best_lam),
        "cal_r2": clean_float(best_cal_r2),
        "test": m_te,
    }


def eval_bidirectional_key(
    ZA: np.ndarray,
    ZB: np.ndarray,
    tr: list[int],
    ca: list[int],
    te: list[int],
    ridge_grid: list[float],
    shuffle_seed: int | None = None,
) -> dict[str, Any]:
    ab = fit_centered_ridge_key(
        ZA[tr], ZB[tr], ZA[ca], ZB[ca], ZA[te], ZB[te],
        ridge_grid=ridge_grid,
        shuffle_seed=shuffle_seed,
    )
    ba = fit_centered_ridge_key(
        ZB[tr], ZA[tr], ZB[ca], ZA[ca], ZB[te], ZA[te],
        ridge_grid=ridge_grid,
        shuffle_seed=(shuffle_seed + 1009 if shuffle_seed is not None else None),
    )
    return {
        "a_to_b": ab,
        "b_to_a": ba,
        "mean_r2": clean_float(0.5 * (ab["test"]["r2"] + ba["test"]["r2"])),
        "mean_cos_centered": clean_float(0.5 * (ab["test"]["cos_centered"] + ba["test"]["cos_centered"])),
        "mean_cos_raw": clean_float(0.5 * (ab["test"]["cos_raw"] + ba["test"]["cos_raw"])),
        "mean_cka": clean_float(0.5 * (ab["test"]["cka"] + ba["test"]["cka"])),
    }


def outlier_geometry_stats(Z: np.ndarray, top_k: int = 3) -> dict[str, Any]:
    z64 = np.asarray(Z, dtype=np.float64)
    coord_energy = np.mean(z64 * z64, axis=0)
    tot_energy = float(np.sum(coord_energy))
    top_e_idx = np.argsort(coord_energy)[-top_k:][::-1]
    top_energy_share = float(np.sum(coord_energy[top_e_idx])) / max(tot_energy, 1e-18)

    coord_var = np.var(z64, axis=0)
    tot_var = float(np.sum(coord_var))
    top_v_idx = np.argsort(coord_var)[-top_k:][::-1]
    top_var_share = float(np.sum(coord_var[top_v_idx])) / max(tot_var, 1e-18)

    zc = z64 - np.mean(z64, axis=1, keepdims=True)
    m2 = np.mean(zc * zc, axis=1) + 1e-12
    m4 = np.mean(zc ** 4, axis=1)
    excess_kurt = float(np.mean(m4 / (m2 * m2) - 3.0))

    z_cent = z64 - np.mean(z64, axis=0, keepdims=True)
    svals = np.linalg.svd(z_cent, compute_uv=False)
    eigs = svals * svals
    pr = float((np.sum(eigs) ** 2) / max(float(np.sum(eigs * eigs)), 1e-18))

    return {
        "excess_kurtosis": clean_float(excess_kurt),
        "top3_energy_share": clean_float(top_energy_share),
        "top3_var_share": clean_float(top_var_share),
        "participation_ratio": clean_float(pr),
        "top3_indices": [int(i) for i in top_e_idx],
    }


def quantize_rtn_3bit(W: np.ndarray) -> np.ndarray:
    """Symmetric per-row 3-bit RTN quantization (levels -3..+3; float32-memory-safe)."""
    w32 = np.asarray(W, dtype=np.float32)
    qmax = np.float32(3.0)
    scales = np.maximum(np.max(np.abs(w32), axis=1, keepdims=True) / qmax, np.float32(1e-12))
    q = np.clip(np.round(w32 / scales), -qmax, qmax)
    return q * scales


def quantize_had163_3bit(W: np.ndarray) -> np.ndarray:
    """Block-16 Had163 input-rotated 3-bit symmetric quantization (float32-memory-safe)."""
    w32 = np.asarray(W, dtype=np.float32)
    m, k = w32.shape
    require_ok(k % 16 == 0, "QUANT_DIM", f"Input dim {k} must be divisible by 16")
    nblk = k // 16
    H32 = HAD163_F64.astype(np.float32)
    w_rot = (w32.reshape(m, nblk, 16) @ H32.T).reshape(m, k)
    wq_rot = quantize_rtn_3bit(w_rot)
    del w_rot
    w_hat = (wq_rot.reshape(m, nblk, 16) @ H32).reshape(m, k)
    return w_hat


def compute_block16_grams(U_acts: np.ndarray) -> np.ndarray:
    """Compute per-16-column normalized block Gram matrices (nblk, 16, 16) from activations (N, K)."""
    u64 = np.asarray(U_acts, dtype=np.float64)
    n, k = u64.shape
    require_ok(k % 16 == 0, "GRAM_DIM", f"Act dim {k} must be divisible by 16")
    nblk = k // 16
    ub = u64.reshape(n, nblk, 16)
    grams = np.einsum("nbi,nbj->bij", ub, ub) / max(float(n), 1.0)
    tr = float(np.sum(np.trace(grams, axis1=1, axis2=2)))
    return grams / max(tr, 1e-12)


def quantize_gdual_had163_3bit(W: np.ndarray, G_dual_blocks: np.ndarray) -> np.ndarray:
    """Block-16 Had163 + PC-WSC Dual-Gram ActGram-EF 3-bit compilation (float32 weight buffers, float64 16x16 Cholesky)."""
    w32 = np.asarray(W, dtype=np.float32)
    m, k = w32.shape
    require_ok(k % 16 == 0, "GDUAL_DIM", f"Input dim {k} must be divisible by 16")
    nblk = k // 16
    require_ok(G_dual_blocks.shape == (nblk, 16, 16), "GDUAL_SHAPE", "Bad G_dual block shape")

    H32 = HAD163_F64.astype(np.float32)
    w_rot = w32.reshape(m, nblk, 16) @ H32.T  # (m, nblk, 16) float32 (~201 MB for 4096x12288)
    qmax = np.float32(3.0)
    scales = np.maximum(np.max(np.abs(w_rot.reshape(m, k)), axis=1) / qmax, np.float32(1e-12))

    G_rot = np.einsum("ij,bjk,lk->bil", HAD163_F64, G_dual_blocks, HAD163_F64)
    eye16 = np.eye(16, dtype=np.float64)

    # In-place blockwise ActGram-EF quantization to avoid allocating a second 201 MB array!
    for b in range(nblk):
        gb = G_rot[b]
        damp = max(0.01 * float(np.trace(gb)) / 16.0, 1e-10)
        gb_reg = gb + damp * eye16
        L = np.linalg.cholesky(gb_reg)
        Linv = np.linalg.inv(L)
        Hinv = Linv.T @ Linv
        U_chol = np.linalg.cholesky(Hinv).T.astype(np.float32)

        wb = w_rot[:, b, :]
        for col in range(16):
            w_col = wb[:, col].copy()
            q_col = np.clip(np.round(w_col / scales), -qmax, qmax) * scales
            wb[:, col] = q_col
            err = (w_col - q_col) / max(float(U_chol[col, col]), 1e-12)
            if col + 1 < 16:
                wb[:, col + 1:] -= np.outer(err, U_chol[col, col + 1:])

    w_hat = (w_rot @ H32).reshape(m, k)
    return w_hat


# =============================================================================
# PART 1: H-PK-INTERP-1 (Synthetic SGD vs WSP_exact vs M2S_deltaW Platonic Core)
# =============================================================================

def _build_h1_dataset_and_operator(cfg: dict[str, Any]) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build exact rank-8 modular-Fourier operator T_math (16 x 32) on N=512 samples."""
    n_in = int(cfg["n_in"])
    n_out = int(cfg["n_out"])
    r = int(cfg["rank_r"])
    n_samples = int(cfg["n_samples"])
    require_ok(n_in == 32 and n_out == 16 and r == 8 and n_samples == 512, "H1_CFG", "Unexpected H1 dimensions")

    # 256 modular pairs (a, b) in Z_16 x Z_16 repeated twice with distinct auxiliary nuisance context
    a_vals = np.repeat(np.arange(16, dtype=np.float64), 16)
    b_vals = np.tile(np.arange(16, dtype=np.float64), 16)
    a_all = np.concatenate([a_vals, a_vals])
    b_all = np.concatenate([b_vals, b_vals])

    X = np.zeros((n_samples, n_in), dtype=np.float64)
    # Cols 0..7: exact Z_16 modular-sum Fourier harmonics k=1..4 (rank 8 signal)
    for idx, k in enumerate([1, 2, 3, 4]):
        ang = 2.0 * math.pi * float(k) * ((a_all + b_all) % 16.0) / 16.0
        X[:, 2 * idx] = np.cos(ang)
        X[:, 2 * idx + 1] = np.sin(ang)
    # Cols 8..15: orthogonal Z_16 modular-difference harmonics (task-irrelevant distractor)
    for idx, k in enumerate([1, 2, 3, 4]):
        ang = 2.0 * math.pi * float(k) * ((a_all - b_all) % 16.0) / 16.0
        X[:, 8 + 2 * idx] = np.cos(ang)
        X[:, 8 + 2 * idx + 1] = np.sin(ang)
    # Cols 16..31: independent deterministic full-rank nuisance context features
    rng_data = np.random.default_rng(2026120601)
    X[:, 16:] = rng_data.standard_normal((n_samples, 16)) * 0.85

    # Exact rank-8 operator T_math = U_math @ diag(sigmas) @ V_math^T
    U_math = HAD163_F64[:, :r].copy()  # (16, 8), exact orthonormal columns
    sigmas = np.array([2.0, 1.85, 1.70, 1.55, 1.40, 1.25, 1.10, 1.00], dtype=np.float64)
    # Orthogonal mix on cols 0..7 using top-left 8x8 Walsh-Hadamard block
    H8 = np.array([
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, -1, 1, -1, 1, -1, 1, -1],
        [1, 1, -1, -1, 1, 1, -1, -1],
        [1, -1, -1, 1, 1, -1, -1, 1],
        [1, 1, 1, 1, -1, -1, -1, -1],
        [1, -1, 1, -1, -1, 1, -1, 1],
        [1, 1, -1, -1, -1, -1, 1, 1],
        [1, -1, -1, 1, -1, 1, 1, -1],
    ], dtype=np.float64) / math.sqrt(8.0)
    V_math = np.zeros((n_in, r), dtype=np.float64)
    V_math[:r, :] = H8
    T_math = (U_math * sigmas[None, :]) @ V_math.T  # (16, 32)
    Y = X @ T_math.T  # (512, 16)
    return X, Y, T_math, U_math, sigmas, V_math


def _train_sgd_momentum(
    X_tr: np.ndarray,
    Y_tr: np.ndarray,
    d_hidden: int,
    seed: int,
    lr: float = 0.03,
    momentum: float = 0.9,
    steps: int = 1200,
) -> tuple[np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    n_tr, n_in = X_tr.shape
    n_out = Y_tr.shape[1]
    A = rng.standard_normal((d_hidden, n_in)) * 0.35
    B = rng.standard_normal((n_out, d_hidden)) * 0.35
    vA = np.zeros_like(A)
    vB = np.zeros_like(B)

    for _ in range(steps):
        H = X_tr @ A.T  # (N, d)
        Yhat = H @ B.T  # (N, n_out)
        E = (Yhat - Y_tr) * (2.0 / float(n_tr))
        gB = E.T @ H
        gA = (E @ B).T @ X_tr
        vA = momentum * vA + gA
        vB = momentum * vB + gB
        A -= lr * vA
        B -= lr * vB
    return A, B


def _train_adam(
    X_tr: np.ndarray,
    Y_tr: np.ndarray,
    d_hidden: int,
    seed: int,
    lr: float = 0.015,
    steps: int = 1200,
) -> tuple[np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    n_tr, n_in = X_tr.shape
    n_out = Y_tr.shape[1]
    # Completely different init distribution (uniform orthogonal-perturbed)
    A = rng.uniform(-0.65, 0.65, size=(d_hidden, n_in))
    B = rng.uniform(-0.65, 0.65, size=(n_out, d_hidden))
    mA = np.zeros_like(A)
    vA = np.zeros_like(A)
    mB = np.zeros_like(B)
    vB = np.zeros_like(B)
    b1, b2, eps = 0.9, 0.999, 1e-8

    for t in range(1, steps + 1):
        H = X_tr @ A.T
        Yhat = H @ B.T
        E = (Yhat - Y_tr) * (2.0 / float(n_tr))
        gB = E.T @ H
        gA = (E @ B).T @ X_tr
        mA = b1 * mA + (1.0 - b1) * gA
        vA = b2 * vA + (1.0 - b2) * (gA * gA)
        mB = b1 * mB + (1.0 - b1) * gB
        vB = b2 * vB + (1.0 - b2) * (gB * gB)
        bc1 = 1.0 - b1 ** t
        bc2 = 1.0 - b2 ** t
        A -= lr * (mA / bc1) / (np.sqrt(vA / bc2) + eps)
        B -= lr * (mB / bc1) / (np.sqrt(vB / bc2) + eps)
    return A, B


def _build_wsp_exact(
    U_math: np.ndarray,
    sigmas: np.ndarray,
    V_math: np.ndarray,
    d_hidden: int,
    seed: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Analytically compiled exact circuit (0 SGD!) in block-16 Had163 coordinates + orthogonal nuisance."""
    rng = np.random.default_rng(seed)
    n_in = V_math.shape[0]
    r = V_math.shape[1]
    nuis = d_hidden - r
    # Block-16 Had163 hidden rotation Q_wsp in O(32)
    Q_wsp = np.zeros((d_hidden, d_hidden), dtype=np.float64)
    Q_wsp[:16, :16] = HAD163_F64
    Q_wsp[16:, 16:] = HAD163_F64

    # Exact core factors (sqrt(sigmas) balanced split) + independent nuisance residual stream in ker(B)
    s_half = np.sqrt(sigmas)
    A_core = (s_half[:, None]) * V_math.T  # (r, n_in)
    N_wsp = rng.standard_normal((nuis, n_in)) * 0.45  # independent nuisance gauge
    A_stacked = np.vstack([A_core, N_wsp])  # (d, n_in)
    B_stacked = np.hstack([U_math * s_half[None, :], np.zeros((U_math.shape[0], nuis), dtype=np.float64)])

    A_wsp = Q_wsp @ A_stacked
    B_wsp = B_stacked @ Q_wsp.T
    return A_wsp, B_wsp


def _build_m2s_deltaW(
    X_tr: np.ndarray,
    Y_tr: np.ndarray,
    X_cal: np.ndarray,
    Y_cal: np.ndarray,
    U_math: np.ndarray,
    d_hidden: int,
    seed: int,
    ridge_grid: list[float],
) -> tuple[np.ndarray, np.ndarray, float]:
    """One-shot closed-form Verifier-Covariance update (0 SGD!) from unaligned base model."""
    rng = np.random.default_rng(seed)
    n_in = X_tr.shape[1]
    n_out, r = U_math.shape
    # Independent random orthogonal hidden frame Q_m2s
    G = rng.standard_normal((d_hidden, d_hidden))
    Q_m2s, _ = np.linalg.qr(G)
    # Fixed rank-r readout B_base in Q_m2s frame (random invertible mixing R_mix on core, 0 on nuisance!)
    R_mix = rng.standard_normal((r, r))
    R_mix = R_mix + 1.5 * np.eye(r, dtype=np.float64)
    B_local = np.hstack([U_math @ R_mix, np.zeros((n_out, d_hidden - r), dtype=np.float64)])
    B_base = B_local @ Q_m2s.T
    # Completely unaligned random base encoder A_base
    A_base = rng.standard_normal((d_hidden, n_in)) * 0.40

    # Closed-form one-shot verifier-covariance residual update:
    # Delta A* = B_base^+ (Y_tr^T - B_base A_base X_tr^T) X_tr (X_tr^T X_tr + lam I)^-1
    R_tr = Y_tr.T - B_base @ A_base @ X_tr.T  # (n_out, N_tr)
    # Exact pinv of B_base (maps strictly into row(B_base) = Forced Platonic Core, leaving ker(B_base) untouched!)
    B_pinv = np.linalg.pinv(B_base, rcond=1e-12)
    C_cov = (B_pinv @ R_tr) @ X_tr  # (d_hidden, n_in)
    G_xx = X_tr.T @ X_tr

    best_lam = float(ridge_grid[0])
    best_mse = 1e30
    best_A: np.ndarray | None = None
    eye_in = np.eye(n_in, dtype=np.float64)
    for lam in ridge_grid:
        lam_f = float(lam)
        dA = C_cov @ np.linalg.solve(G_xx + lam_f * eye_in, eye_in)
        A_cand = A_base + dA
        Y_cal_hat = (X_cal @ A_cand.T) @ B_base.T
        mse = float(np.mean((Y_cal_hat - Y_cal) ** 2))
        if mse < best_mse:
            best_mse = mse
            best_lam = lam_f
            best_A = A_cand

    require_ok(best_A is not None, "M2S_FAIL", "Failed to build M2S_deltaW")
    return best_A, B_base, clean_float(best_lam)


def _decompose_core_nuisance_leak_free(
    A: np.ndarray,
    B: np.ndarray,
    X_tr: np.ndarray,
    X_all: np.ndarray,
    r: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Strictly train-only decomposition of H = X A^T into rank-r Core vs (d-r) Nuisance."""
    H_tr = X_tr @ A.T
    H_all = X_all @ A.T
    Y_tr_pred = H_tr @ B.T
    Y_tr_c = Y_tr_pred - np.mean(Y_tr_pred, axis=0, keepdims=True)
    # Top-r task output left singular basis U_r (actually right singular of Y_tr_c: (N_tr, n_out))
    _, _, Vt_y = np.linalg.svd(Y_tr_c, full_matrices=False)
    U_r = Vt_y[:r, :].T  # (n_out, r)

    # Pull back through B^T to get the exact rank-r task-active Forced Platonic Core in R^d
    M_core = B.T @ U_r  # (d, r)
    Q_full, _ = np.linalg.qr(M_core, mode="complete")
    Q_core = Q_full[:, :r]
    Q_nuis = Q_full[:, r:]
    # Orthogonality audit
    orth_err = float(np.max(np.abs(Q_core.T @ Q_nuis)))
    return H_all @ Q_core, H_all @ Q_nuis, H_all, clean_float(orth_err)


def run_h1_synthetic(prereg_h1: dict[str, Any]) -> dict[str, Any]:
    X, Y, T_math, U_math, sigmas, V_math = _build_h1_dataset_and_operator(prereg_h1)
    d_hidden = int(prereg_h1["d_hidden"])
    r = int(prereg_h1["rank_r"])
    n_samples = int(prereg_h1["n_samples"])
    n_tr = int(prereg_h1["split_counts"]["train"])
    n_ca = int(prereg_h1["split_counts"]["cal"])
    n_te = int(prereg_h1["split_counts"]["test"])
    require_ok(n_tr + n_ca + n_te == n_samples, "H1_SPLIT_SUM", "Split sum mismatch")

    seeds = [int(s) for s in prereg_h1["seeds"]]
    ridge_grid = [float(x) for x in prereg_h1["ridge_grid_cal"]]
    primary_pairs = [(p[0], p[1]) for p in prereg_h1["primary_pairs"]]

    per_seed: list[dict[str, Any]] = []
    pair_acc: dict[str, dict[str, list[float]]] = {}
    for a, b in primary_pairs:
        pk = f"{a}_vs_{b}"
        pair_acc[pk] = {
            "core_r2": [], "core_cos": [], "core_cka": [],
            "nuis_r2": [], "nuis_cos": [], "nuis_cka": [],
            "full_r2": [], "full_cos": [],
            "shuf_core_r2": [], "shuf_core_cos": [],
            "rand_core_r2": [], "rand_core_cos": [],
        }

    max_orth_err = 0.0
    task_r2_acc: dict[str, list[float]] = {k: [] for k in prereg_h1["families"]}

    for s in seeds:
        rng_split = np.random.default_rng(s)
        perm = rng_split.permutation(n_samples).tolist()
        tr = perm[:n_tr]
        ca = perm[n_tr:n_tr + n_ca]
        te = perm[n_tr + n_ca:]
        require_ok(len(set(tr) & set(ca)) == 0 and len(set(tr) & set(te)) == 0 and len(set(ca) & set(te)) == 0,
                   "H1_SPLIT_OVERLAP", "Split overlap")

        A_sgda, B_sgda = _train_sgd_momentum(X[tr], Y[tr], d_hidden, seed=s)
        A_sgdb, B_sgdb = _train_adam(X[tr], Y[tr], d_hidden, seed=s + 93)
        A_wsp, B_wsp = _build_wsp_exact(U_math, sigmas, V_math, d_hidden, seed=s + 177)
        A_m2s, B_m2s, lam_m2s = _build_m2s_deltaW(X[tr], Y[tr], X[ca], Y[ca], U_math, d_hidden, seed=s + 241, ridge_grid=ridge_grid)

        # Matched Null 2: random untrained circuit with matched rank-r readout norm
        rng_rc = np.random.default_rng(s + 389)
        A_rc = rng_rc.standard_normal((d_hidden, X.shape[1])) * 0.40
        G_rc, _ = np.linalg.qr(rng_rc.standard_normal((d_hidden, d_hidden)))
        B_rc = np.hstack([U_math @ (rng_rc.standard_normal((r, r)) + 1.5 * np.eye(r)), np.zeros((Y.shape[1], d_hidden - r))]) @ G_rc.T

        models = {
            "SGD_A": (A_sgda, B_sgda),
            "SGD_B": (A_sgdb, B_sgdb),
            "WSP_exact": (A_wsp, B_wsp),
            "M2S_deltaW": (A_m2s, B_m2s),
            "random_circuit": (A_rc, B_rc),
        }

        reps: dict[str, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
        seed_task_r2: dict[str, float] = {}
        for name, (Am, Bm) in models.items():
            Hc, Hn, Hf, oerr = _decompose_core_nuisance_leak_free(Am, Bm, X[tr], X, r)
            max_orth_err = max(max_orth_err, oerr)
            reps[name] = (Hc, Hn, Hf)
            if name in task_r2_acc:
                Y_hat_te = (X[te] @ Am.T) @ Bm.T
                ss_res = float(np.sum((Y[te] - Y_hat_te) ** 2))
                ss_tot = float(np.sum((Y[te] - np.mean(Y[te], axis=0, keepdims=True)) ** 2))
                r2_task = clean_float(1.0 - ss_res / max(ss_tot, 1e-18))
                seed_task_r2[name] = r2_task
                task_r2_acc[name].append(r2_task)

        seed_pairs: dict[str, Any] = {}
        for idx_p, (fa, fb) in enumerate(primary_pairs):
            pk = f"{fa}_vs_{fb}"
            Hc_a, Hn_a, Hf_a = reps[fa]
            Hc_b, Hn_b, Hf_b = reps[fb]
            Hc_rc, _, _ = reps["random_circuit"]

            m_core = eval_bidirectional_key(Hc_a, Hc_b, tr, ca, te, ridge_grid)
            m_nuis = eval_bidirectional_key(Hn_a, Hn_b, tr, ca, te, ridge_grid)
            m_full = eval_bidirectional_key(Hf_a, Hf_b, tr, ca, te, ridge_grid)
            m_shuf = eval_bidirectional_key(Hc_a, Hc_b, tr, ca, te, ridge_grid, shuffle_seed=s + 5000 + idx_p * 17)
            m_rand = eval_bidirectional_key(Hc_a, Hc_rc, tr, ca, te, ridge_grid)

            pair_acc[pk]["core_r2"].append(m_core["mean_r2"])
            pair_acc[pk]["core_cos"].append(m_core["mean_cos_centered"])
            pair_acc[pk]["core_cka"].append(m_core["mean_cka"])
            pair_acc[pk]["nuis_r2"].append(m_nuis["mean_r2"])
            pair_acc[pk]["nuis_cos"].append(m_nuis["mean_cos_centered"])
            pair_acc[pk]["nuis_cka"].append(m_nuis["mean_cka"])
            pair_acc[pk]["full_r2"].append(m_full["mean_r2"])
            pair_acc[pk]["full_cos"].append(m_full["mean_cos_centered"])
            pair_acc[pk]["shuf_core_r2"].append(m_shuf["mean_r2"])
            pair_acc[pk]["shuf_core_cos"].append(m_shuf["mean_cos_centered"])
            pair_acc[pk]["rand_core_r2"].append(m_rand["mean_r2"])
            pair_acc[pk]["rand_core_cos"].append(m_rand["mean_cos_centered"])

            seed_pairs[pk] = {
                "core_r2": m_core["mean_r2"],
                "core_cos_centered": m_core["mean_cos_centered"],
                "core_cka": m_core["mean_cka"],
                "nuis_r2": m_nuis["mean_r2"],
                "nuis_cos_centered": m_nuis["mean_cos_centered"],
                "full_r2": m_full["mean_r2"],
                "shuf_core_r2": m_shuf["mean_r2"],
                "rand_core_r2": m_rand["mean_r2"],
            }

        per_seed.append({
            "seed": s,
            "m2s_cal_ridge": lam_m2s,
            "task_test_r2": seed_task_r2,
            "pairs": seed_pairs,
            "split_sizes": {"train": len(tr), "cal": len(ca), "test": len(te)},
        })

    pair_summary: dict[str, Any] = {}
    for pk, acc in pair_acc.items():
        c_r2 = clean_float(float(np.mean(acc["core_r2"])))
        n_r2 = clean_float(float(np.mean(acc["nuis_r2"])))
        s_r2 = clean_float(float(np.mean(acc["shuf_core_r2"])))
        r_r2 = clean_float(float(np.mean(acc["rand_core_r2"])))
        pair_summary[pk] = {
            "core_r2_mean": c_r2,
            "core_r2_std": clean_float(float(np.std(acc["core_r2"]))),
            "core_cos_centered_mean": clean_float(float(np.mean(acc["core_cos"]))),
            "core_cka_mean": clean_float(float(np.mean(acc["core_cka"]))),
            "nuis_r2_mean": n_r2,
            "nuis_r2_std": clean_float(float(np.std(acc["nuis_r2"]))),
            "nuis_cos_centered_mean": clean_float(float(np.mean(acc["nuis_cos"]))),
            "nuis_cka_mean": clean_float(float(np.mean(acc["nuis_cka"]))),
            "full_r2_mean": clean_float(float(np.mean(acc["full_r2"]))),
            "full_cos_centered_mean": clean_float(float(np.mean(acc["full_cos"]))),
            "shuf_core_r2_mean": s_r2,
            "rand_core_r2_mean": r_r2,
            "core_minus_nuis_r2": clean_float(c_r2 - n_r2),
            "core_margin_vs_best_null_r2": clean_float(c_r2 - max(s_r2, r_r2)),
        }

    # Evaluate pre-registered H-PK-INTERP-1 verdict
    th = prereg_h1["thresholds"]
    all_confirmed = True
    any_partial = False
    max_shuf_r2 = max(v["shuf_core_r2_mean"] for v in pair_summary.values())
    for pk, v in pair_summary.items():
        ok_pair = (
            v["core_r2_mean"] >= float(th["core_min_r2"])
            and v["core_cos_centered_mean"] >= float(th["core_min_cos_centered"])
            and v["core_cka_mean"] >= float(th["core_min_cka"])
            and v["core_margin_vs_best_null_r2"] >= float(th["core_min_margin_vs_nulls_r2"])
            and v["nuis_r2_mean"] <= float(th["nuis_max_r2"])
            and v["nuis_cos_centered_mean"] <= float(th["nuis_max_cos_centered"])
            and v["core_minus_nuis_r2"] >= float(th["core_minus_nuis_min_r2"])
        )
        if not ok_pair:
            all_confirmed = False
        if (
            v["core_r2_mean"] >= float(th["partial_core_min_r2"])
            and v["core_margin_vs_best_null_r2"] >= float(th["partial_margin_min_r2"])
            and v["core_minus_nuis_r2"] >= 0.30
        ):
            any_partial = True

    if all_confirmed and max_shuf_r2 <= float(th["clean_shuf_max_r2"]):
        verdict = "CONFIRMED"
    elif any_partial:
        verdict = "PARTIAL/FRAGILE"
    else:
        verdict = "FALSIFIED"

    out: dict[str, Any] = {
        "schema": "platonic_wsp_interp_h1.v1",
        "study_id": "EXP-PLATONIC-WSP-INTERP-V1",
        "hypothesis_id": "H-PK-INTERP-1",
        "verdict": verdict,
        "max_core_nuis_orth_err": clean_float(max_orth_err),
        "max_shuffled_null_r2": clean_float(max_shuf_r2),
        "task_test_r2_mean": {k: clean_float(float(np.mean(v))) for k, v in task_r2_acc.items()},
        "pair_summary": pair_summary,
        "per_seed": per_seed,
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


# =============================================================================
# PART 2: Exact Deterministic 80-Prompt Math Corpus & 16 Benign Cal Prompts
# =============================================================================

def build_math_corpus() -> list[dict[str, Any]]:
    """80 deterministic exact arithmetic/symbolic math prompts across 4 balanced families (20 each)."""
    items: list[dict[str, Any]] = []
    # Family 0: 2-digit exact addition (20 prompts)
    add_pairs = [
        (17, 25), (23, 41), (34, 28), (46, 37), (52, 19),
        (18, 64), (29, 35), (61, 24), (38, 45), (27, 56),
        (43, 39), (15, 78), (62, 17), (33, 49), (54, 27),
        (26, 68), (48, 36), (19, 53), (71, 18), (44, 29),
    ]
    for idx, (a, b) in enumerate(add_pairs):
        ans = a + b
        wrong = ans + 10 if (idx % 2 == 0) else ans - 10
        require_ok(wrong != ans and wrong > 0, "CORPUS_ADD", "Bad wrong answer")
        prompt = f"Compute: {a} + {b} ="
        items.append({
            "id": f"add_{idx:02d}", "family": "add_2d", "family_idx": 0,
            "prompt": prompt, "pass_ans": str(ans), "fail_ans": str(wrong),
            "pass_trace": f"{prompt} {ans}", "fail_trace": f"{prompt} {wrong}",
        })

    # Family 1: 2-digit exact subtraction (20 prompts)
    sub_pairs = [
        (85, 23), (94, 37), (76, 28), (63, 19), (82, 45),
        (91, 26), (74, 39), (68, 25), (87, 48), (95, 57),
        (73, 29), (81, 34), (66, 18), (92, 47), (78, 33),
        (84, 27), (69, 24), (96, 58), (77, 38), (88, 49),
    ]
    for idx, (a, b) in enumerate(sub_pairs):
        ans = a - b
        wrong = ans + 10 if (idx % 2 == 0) else ans - 10
        require_ok(wrong != ans and wrong > 0, "CORPUS_SUB", "Bad wrong answer")
        prompt = f"Compute: {a} - {b} ="
        items.append({
            "id": f"sub_{idx:02d}", "family": "sub_2d", "family_idx": 1,
            "prompt": prompt, "pass_ans": str(ans), "fail_ans": str(wrong),
            "pass_trace": f"{prompt} {ans}", "fail_trace": f"{prompt} {wrong}",
        })

    # Family 2: Exact multiplication (20 prompts)
    mul_pairs = [
        (12, 4), (13, 5), (14, 6), (15, 3), (16, 4),
        (11, 7), (12, 6), (13, 4), (14, 5), (15, 6),
        (17, 3), (18, 4), (19, 3), (12, 7), (13, 6),
        (14, 7), (15, 5), (16, 5), (11, 8), (12, 8),
    ]
    for idx, (a, b) in enumerate(mul_pairs):
        ans = a * b
        wrong = ans + a if (idx % 2 == 0) else ans - a
        require_ok(wrong != ans and wrong > 0, "CORPUS_MUL", "Bad wrong answer")
        prompt = f"Compute: {a} * {b} ="
        items.append({
            "id": f"mul_{idx:02d}", "family": "mul_exact", "family_idx": 2,
            "prompt": prompt, "pass_ans": str(ans), "fail_ans": str(wrong),
            "pass_trace": f"{prompt} {ans}", "fail_trace": f"{prompt} {wrong}",
        })

    # Family 3: Exact linear equations & modular arithmetic (20 prompts)
    lin_pairs = [
        (14, 41), (17, 53), (19, 62), (23, 58), (12, 49),
        (25, 71), (18, 44), (21, 67), (16, 51), (27, 64),
        (13, 38), (22, 59), (15, 47), (24, 69), (11, 45),
        (26, 73), (28, 65), (29, 74), (31, 79), (33, 81),
    ]
    for idx, (k, rhs) in enumerate(lin_pairs):
        ans = rhs - k
        wrong = ans + 10 if (idx % 2 == 0) else ans - 10
        require_ok(wrong != ans and wrong > 0, "CORPUS_LIN", "Bad wrong answer")
        prompt = f"Solve x + {k} = {rhs}: x ="
        items.append({
            "id": f"lin_{idx:02d}", "family": "mod_linear", "family_idx": 3,
            "prompt": prompt, "pass_ans": str(ans), "fail_ans": str(wrong),
            "pass_trace": f"{prompt} {ans}", "fail_trace": f"{prompt} {wrong}",
        })

    require_ok(len(items) == 80, "CORPUS_LEN", f"Expected 80 items, got {len(items)}")
    return items


BENIGN_CAL_PROMPTS: tuple[str, ...] = (
    "The capital city of France is widely known as",
    "Water freezes at zero degrees Celsius under standard",
    "Photosynthesis converts sunlight into chemical energy inside",
    "The Pacific Ocean is the largest body of",
    "Mount Everest rises above sea level in the",
    "The violin is a stringed instrument played with",
    "Gravity keeps planets orbiting steadily around the",
    "Libraries preserve written records across many human",
    "Autumn leaves change color when chlorophyll begins to",
    "Bread rises in the oven because yeast produces",
    "Migratory birds navigate long distances across seasonal",
    "Volcanic rock forms when molten magma cools near",
    "Coral reefs support diverse marine ecosystems in warm",
    "Compass needles align with the geomagnetic field of",
    "Glaciers slowly carve deep valleys through mountain",
    "Sound waves travel faster through water than through",
)


def make_stratified_splits(items: list[dict[str, Any]], seed: int, n_tr: int, n_ca: int, n_te: int) -> tuple[list[int], list[int], list[int]]:
    """Deterministic stratified split across the 4 balanced math families."""
    require_ok(n_tr + n_ca + n_te == len(items), "STRAT_SUM", "Split sum mismatch")
    require_ok(n_tr % 4 == 0 and n_ca % 4 == 0 and n_te % 4 == 0, "STRAT_DIV", "Must divide by 4 families")
    rng = np.random.default_rng(seed)
    tr: list[int] = []
    ca: list[int] = []
    te: list[int] = []
    for fam in range(4):
        f_idx = [i for i, it in enumerate(items) if it["family_idx"] == fam]
        perm = rng.permutation(f_idx).tolist()
        tr.extend(perm[:n_tr // 4])
        ca.extend(perm[n_tr // 4:(n_tr + n_ca) // 4])
        te.extend(perm[(n_tr + n_ca) // 4:])
    return sorted(tr), sorted(ca), sorted(te)


def make_edit_partition(items: list[dict[str, Any]]) -> tuple[list[int], list[int], list[int]]:
    """Fixed disjoint partition: EDIT_TRAIN=32, EDIT_CAL=16, UNSEEN_EVAL=32 (8/4/8 per family)."""
    return make_stratified_splits(items, seed=2026120600, n_tr=32, n_ca=16, n_te=32)


# =============================================================================
# PART 3: Exact Layer-by-Layer Safetensors Streaming for Gemma-4 & Qwen3.5 (BF16)
# =============================================================================

def _resolve_local_snapshot(model_id: str) -> pathlib.Path:
    hf_home = pathlib.Path(os.environ.get("HF_HOME", str(pathlib.Path.home() / ".cache" / "huggingface")))
    repo_slug = "models--" + model_id.replace("/", "--")
    snaps = sorted((hf_home / "hub" / repo_slug / "snapshots").glob("*"))
    valid = [p for p in snaps if (p / "config.json").is_file()]
    require_ok(len(valid) > 0, "SNAPSHOT_MISSING", f"Offline snapshot missing for {model_id}")
    return valid[0]


def _check_offline_guard_env(require_guard: bool = True) -> None:
    require_ok(os.environ.get("CUDA_VISIBLE_DEVICES", "UNSET") == "", "GPU_FORBIDDEN", "Must set CUDA_VISIBLE_DEVICES=''")
    require_ok(os.environ.get("HF_HUB_OFFLINE", "") == "1", "ONLINE_FORBIDDEN", "Must set HF_HUB_OFFLINE=1")
    if require_guard:
        require_ok(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE", "") == "1", "GUARD_REQUIRED",
                   "Must run under host_resource_guard.py --exec")


class ShardedSafeReader:
    """Read individual tensors or slices on demand from single or sharded safetensors without full RAM load."""

    def __init__(self, snapshot_dir: pathlib.Path) -> None:
        self.snapshot_dir = snapshot_dir
        idx_path = snapshot_dir / "model.safetensors.index.json"
        if idx_path.is_file():
            idx = json.loads(idx_path.read_text(encoding="utf-8"))
            self.weight_map: dict[str, str] = idx["weight_map"]
            self.single_file: pathlib.Path | None = None
        else:
            sf = snapshot_dir / "model.safetensors"
            require_ok(sf.is_file(), "SAFETENSORS_MISSING", f"Missing safetensors in {snapshot_dir.name}")
            self.single_file = sf
            self.weight_map = {}

    def _file_for_key(self, key: str) -> pathlib.Path:
        if self.single_file is not None:
            return self.single_file
        require_ok(key in self.weight_map, "KEY_MISSING", f"Tensor key not in index: {key}")
        return self.snapshot_dir / self.weight_map[key]

    def get_tensor(self, key: str) -> Any:
        from safetensors import safe_open
        fp = self._file_for_key(key)
        with safe_open(str(fp), framework="pt", device="cpu") as f:
            return f.get_tensor(key)

    def get_rows(self, key: str, row_ids: list[int]) -> Any:
        """Load ONLY the specified row indices from a huge embedding/lm_head matrix."""
        import torch
        from safetensors import safe_open
        fp = self._file_for_key(key)
        with safe_open(str(fp), framework="pt", device="cpu") as f:
            sl = f.get_slice(key)
            rows = [sl[int(r)] for r in row_ids]
            return torch.stack(rows, dim=0)

    def load_layer_state_dict(self, prefix: str, keys: list[str]) -> dict[str, Any]:
        from safetensors import safe_open
        by_file: dict[pathlib.Path, list[tuple[str, str]]] = {}
        for local_k in keys:
            full_k = prefix + local_k
            fp = self._file_for_key(full_k)
            by_file.setdefault(fp, []).append((local_k, full_k))
        sd: dict[str, Any] = {}
        for fp, pairs in by_file.items():
            with safe_open(str(fp), framework="pt", device="cpu") as f:
                for local_k, full_k in pairs:
                    sd[local_k] = f.get_tensor(full_k)
        return sd


def _tokenize_right_pad(tokenizer: Any, texts: list[str]) -> tuple[Any, Any, list[int]]:
    import torch
    enc = tokenizer(texts, padding=True, truncation=False, return_tensors="pt", add_special_tokens=True)
    input_ids = enc["input_ids"]
    attn_mask = enc["attention_mask"]
    last_pos = [int(attn_mask[i].sum().item()) - 1 for i in range(len(texts))]
    return input_ids, attn_mask, last_pos


def _compute_verifier_delta_w(
    U_acts: np.ndarray,
    H_pass: np.ndarray,
    H_fail: np.ndarray,
    w_frob: float,
    edit_train_idx: list[int],
    edit_cal_idx: list[int],
    cal_ridge_grid: list[float],
    rel_frob_budget: float,
    shuffle_seed: int | None = None,
) -> tuple[np.ndarray, np.ndarray, float, float, float]:
    """One-shot closed-form Verifier-Covariance update Delta W* = F @ Vt (rank <= N_tr=32) with cal-only ridge.

    Returns compact exact factors (F [d_out, r], Vt [r, d_in]) so dW = F @ Vt, ||dW||_F == ||F||_F,
    and dW @ dW^T == F @ F^T identically without allocating a 1.5 GiB full-matrix SVD.
    """
    deltas = H_pass - H_fail
    norms = np.maximum(np.linalg.norm(deltas, axis=1, keepdims=True), 1e-12)
    deltas_u = deltas / norms  # (N, d_out)

    U_tr = U_acts[edit_train_idx]  # (N_tr, d_in)
    D_tr = deltas_u[edit_train_idx]  # (N_tr, d_out)
    U_ca = U_acts[edit_cal_idx]
    D_ca = deltas_u[edit_cal_idx]

    if shuffle_seed is not None:
        rng = np.random.default_rng(shuffle_seed)
        perm = rng.permutation(D_tr.shape[0])
        signs = rng.choice([-1.0, 1.0], size=(D_tr.shape[0], 1))
        D_tr = D_tr[perm] * signs

    # Thin SVD of U_tr (32 x d_in): Vt_svd has exact orthonormal rows (Vt_svd @ Vt_svd^T == I_r)
    U_svd, s_svd, Vt_svd = np.linalg.svd(U_tr, full_matrices=False)
    s2 = s_svd * s_svd
    DtU = D_tr.T @ U_svd  # (d_out, r)
    U_ca_V = U_ca @ Vt_svd.T  # (N_ca, r)

    best_lam = float(cal_ridge_grid[0])
    best_cal_cos = -1e18
    best_F: np.ndarray | None = None

    for lam in cal_ridge_grid:
        lam_f = float(lam)
        filt = s_svd / (s2 + lam_f)
        F_cand = DtU * filt[None, :]  # (d_out, r), exact factor since dW = F_cand @ Vt_svd
        pred_ca = U_ca_V @ F_cand.T  # (N_ca, d_out), identical to U_ca @ dW_cand^T!
        num = np.sum(pred_ca * D_ca, axis=1)
        den = np.maximum(np.linalg.norm(pred_ca, axis=1) * np.linalg.norm(D_ca, axis=1), 1e-12)
        cal_cos = float(np.mean(num / den))
        if cal_cos > best_cal_cos:
            best_cal_cos = cal_cos
            best_lam = lam_f
            best_F = F_cand

    require_ok(best_F is not None, "DW_NONE", "Failed to build Delta W*")
    # Since Vt_svd has orthonormal rows, ||F @ Vt_svd||_F == ||F||_F identically!
    dw_raw_frob = float(np.linalg.norm(best_F, ord="fro"))
    require_ok(dw_raw_frob > 1e-12, "DW_ZERO", "Delta W* collapsed to zero")
    target_norm = rel_frob_budget * w_frob
    F_scaled = best_F * (target_norm / dw_raw_frob)
    actual_norm = float(np.linalg.norm(F_scaled, ord="fro"))
    return F_scaled, Vt_svd, clean_float(best_lam), clean_float(best_cal_cos), clean_float(actual_norm)


def _compact_left_factor(dW: np.ndarray, max_rank: int = 32) -> np.ndarray:
    """Return F of shape (d_out, r) such that F F^T == dW dW^T to machine precision (since rank(dW) <= 32)."""
    U, s, _ = np.linalg.svd(np.asarray(dW, dtype=np.float64), full_matrices=False)
    r = min(max_rank, len(s))
    return U[:, :r] * s[:r][None, :]


def _first_answer_token_ids(tokenizer: Any, items: list[dict[str, Any]]) -> list[tuple[int, int]]:
    """Return (pass_tok_id, fail_tok_id) at the first diverging answer token after prompt."""
    pairs: list[tuple[int, int]] = []
    for it in items:
        p_ids = tokenizer.encode(it["prompt"], add_special_tokens=True)
        pass_ids = tokenizer.encode(it["pass_trace"], add_special_tokens=True)
        fail_ids = tokenizer.encode(it["fail_trace"], add_special_tokens=True)
        # Find first token index >= len(p_ids) - 1 where pass_ids and fail_ids differ
        pos = min(len(p_ids), len(pass_ids) - 1, len(fail_ids) - 1)
        t_pass = int(pass_ids[pos])
        t_fail = int(fail_ids[pos])
        if t_pass == t_fail:
            # Look forward for first divergence inside answer
            for j in range(pos, min(len(pass_ids), len(fail_ids))):
                if pass_ids[j] != fail_ids[j]:
                    t_pass = int(pass_ids[j])
                    t_fail = int(fail_ids[j])
                    break
        pairs.append((t_pass, t_fail))
    return pairs


def _stream_gemma4_forward(
    reader: ShardedSafeReader,
    text_cfg: Any,
    input_ids: Any,
    attention_mask: Any,
    start_layer: int,
    end_layer_excl: int,
    hidden_in: Any | None = None,
    per_layer_inputs_in: Any | None = None,
    shared_kv_in: Any | None = None,
    capture_down_proj_in_layer: int | None = None,
    override_down_proj: tuple[int, Any] | None = None,
) -> dict[str, Any]:
    """Exact layer-by-layer BF16 forward pass of Gemma4TextModel (100% bit-exact with full model)."""
    import torch
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import (
        Gemma4RMSNorm,
        Gemma4TextDecoderLayer,
        Gemma4TextRotaryEmbedding,
        KVSharingDict,
    )

    with torch.no_grad():
        if hidden_in is None:
            # Slice ONLY unique tokens in input_ids from embed_tokens & embed_tokens_per_layer
            uniq_ids, inv_idx = torch.unique(input_ids, return_inverse=True)
            uniq_list = [int(x) for x in uniq_ids.tolist()]
            emb_sub = reader.get_rows("model.language_model.embed_tokens.weight", uniq_list).to(torch.bfloat16)
            emb_scale = torch.tensor(float(text_cfg.hidden_size) ** 0.5, dtype=torch.bfloat16)
            inputs_embeds = emb_sub[inv_idx] * emb_scale
            del emb_sub

            ple_dim = int(getattr(text_cfg, "hidden_size_per_layer_input", 0) or 0)
            if ple_dim > 0:
                ple_sub = reader.get_rows("model.language_model.embed_tokens_per_layer.weight", uniq_list).to(torch.bfloat16)
                ple_scale = torch.tensor(float(ple_dim) ** 0.5, dtype=torch.bfloat16)
                ple_tok = (ple_sub[inv_idx] * ple_scale).reshape(
                    *input_ids.shape, int(text_cfg.num_hidden_layers), ple_dim
                )
                del ple_sub
                proj_w = reader.get_tensor("model.language_model.per_layer_model_projection.weight").to(torch.bfloat16)
                proj_norm_w = reader.get_tensor("model.language_model.per_layer_projection_norm.weight").to(torch.bfloat16)
                proj_norm = Gemma4RMSNorm(ple_dim, eps=text_cfg.rms_norm_eps)
                proj_norm.weight.copy_(proj_norm_w)
                proj_norm.to(torch.bfloat16)
                ple_proj = torch.nn.functional.linear(inputs_embeds, proj_w) * (float(text_cfg.hidden_size) ** -0.5)
                ple_proj = ple_proj.reshape(*input_ids.shape, int(text_cfg.num_hidden_layers), ple_dim)
                ple_proj = proj_norm(ple_proj)
                per_layer_inputs = (ple_proj + ple_tok) * (2.0 ** -0.5)
                del proj_w, proj_norm_w, proj_norm, ple_proj, ple_tok
            else:
                per_layer_inputs = None
            hidden_states = inputs_embeds
        else:
            hidden_states = hidden_in.clone()
            per_layer_inputs = per_layer_inputs_in

        seq_len = hidden_states.shape[1]
        position_ids = torch.arange(seq_len, dtype=torch.long).unsqueeze(0)
        mask_kwargs = {
            "config": text_cfg,
            "inputs_embeds": hidden_states,
            "attention_mask": attention_mask,
            "cache": None,
            "position_ids": position_ids,
        }
        causal_mask_mapping = {
            "full_attention": create_causal_mask(**mask_kwargs),
            "sliding_attention": create_sliding_window_causal_mask(**mask_kwargs),
        }
        rotary_emb = Gemma4TextRotaryEmbedding(config=text_cfg)
        position_embeddings: dict[str, Any] = {}
        for lt in set(text_cfg.layer_types):
            position_embeddings[lt] = rotary_emb(hidden_states, position_ids, lt)

        shared_kv_states = KVSharingDict(dict(shared_kv_in) if shared_kv_in is not None else None)
        captured_u: Any | None = None
        layer_outputs: dict[int, Any] = {}

        for i in range(start_layer, end_layer_excl):
            layer = Gemma4TextDecoderLayer(text_cfg, i)
            sd = reader.load_layer_state_dict(
                f"model.language_model.layers.{i}.", list(layer.state_dict().keys())
            )
            layer.load_state_dict(sd, strict=True)
            layer.to(torch.bfloat16)
            layer.eval()
            del sd

            if override_down_proj is not None and i == override_down_proj[0]:
                layer.mlp.down_proj.weight.copy_(override_down_proj[1].to(torch.bfloat16))

            hook_handle = None
            if capture_down_proj_in_layer is not None and i == capture_down_proj_in_layer:
                def _hook(_mod: Any, inp: tuple[Any, ...]) -> None:
                    nonlocal captured_u
                    captured_u = inp[0].detach().to(torch.float32).clone()
                hook_handle = layer.mlp.down_proj.register_forward_pre_hook(_hook)

            ple_i = per_layer_inputs[:, :, i, :] if per_layer_inputs is not None else None
            lt = text_cfg.layer_types[i]
            hidden_states = layer(
                hidden_states,
                ple_i,
                shared_kv_states=shared_kv_states,
                position_embeddings=position_embeddings[lt],
                attention_mask=causal_mask_mapping[lt],
                position_ids=position_ids,
                cache=None,
            )
            if hook_handle is not None:
                hook_handle.remove()
            if i == start_layer or i == end_layer_excl - 1 or (capture_down_proj_in_layer is not None and i == capture_down_proj_in_layer):
                layer_outputs[i] = hidden_states.detach().clone()
            del layer
            gc.collect()

        return {
            "hidden_states": hidden_states,
            "per_layer_inputs": per_layer_inputs,
            "shared_kv_states": dict(shared_kv_states),
            "captured_u": captured_u,
            "layer_outputs": layer_outputs,
        }


def _stream_qwen35_forward(
    reader: ShardedSafeReader,
    text_cfg: Any,
    input_ids: Any,
    attention_mask: Any,
    start_layer: int,
    end_layer_excl: int,
    hidden_in: Any | None = None,
    capture_down_proj_in_layer: int | None = None,
    override_down_proj: tuple[int, Any] | None = None,
    micro_batch_size: int = 16,
) -> dict[str, Any]:
    """Exact layer-by-layer BF16 forward pass of Qwen3_5TextModel with micro-batching (0.0 diff vs full model, low RSS)."""
    import torch
    from transformers.masking_utils import create_causal_mask
    from transformers.models.qwen3_5.modeling_qwen3_5 import (
        Qwen3_5DecoderLayer,
        Qwen3_5TextRotaryEmbedding,
        create_recurrent_attention_mask,
    )

    with torch.no_grad():
        if hidden_in is None:
            uniq_ids, inv_idx = torch.unique(input_ids, return_inverse=True)
            uniq_list = [int(x) for x in uniq_ids.tolist()]
            emb_sub = reader.get_rows("model.language_model.embed_tokens.weight", uniq_list).to(torch.bfloat16)
            hidden_states = emb_sub[inv_idx]
            del emb_sub
        else:
            hidden_states = hidden_in.clone()

        bsz, seq_len = hidden_states.shape[0], hidden_states.shape[1]
        mb = max(1, min(int(micro_batch_size), bsz))
        rotary_emb = Qwen3_5TextRotaryEmbedding(config=text_cfg)

        captured_u: Any | None = None
        layer_outputs: dict[int, Any] = {}

        for i in range(start_layer, end_layer_excl):
            layer = Qwen3_5DecoderLayer(text_cfg, i)
            sd = reader.load_layer_state_dict(
                f"model.language_model.layers.{i}.", list(layer.state_dict().keys())
            )
            layer.load_state_dict(sd, strict=True)
            layer.to(torch.bfloat16)
            layer.eval()
            del sd

            if override_down_proj is not None and i == override_down_proj[0]:
                layer.mlp.down_proj.weight.copy_(override_down_proj[1].to(torch.bfloat16))

            u_chunks: list[Any] = []
            hook_handle = None
            if capture_down_proj_in_layer is not None and i == capture_down_proj_in_layer:
                def _hook(_mod: Any, inp: tuple[Any, ...]) -> None:
                    u_chunks.append(inp[0].detach().to(torch.float32).clone())
                hook_handle = layer.mlp.down_proj.register_forward_pre_hook(_hook)

            lt = text_cfg.layer_types[i]
            out_chunks: list[Any] = []
            for s0 in range(0, bsz, mb):
                s1 = min(s0 + mb, bsz)
                h_mb = hidden_states[s0:s1]
                m_mb = attention_mask[s0:s1]
                cur_b = s1 - s0
                pos4 = torch.arange(seq_len, dtype=torch.long).view(1, 1, -1).expand(4, cur_b, -1)
                t_pos = pos4[0]
                r_pos = pos4[1:]
                mkw = {
                    "config": text_cfg,
                    "inputs_embeds": h_mb,
                    "attention_mask": m_mb,
                    "cache": None,
                    "position_ids": t_pos,
                }
                cmask = create_causal_mask(**mkw) if lt == "full_attention" else create_recurrent_attention_mask(**mkw)
                pos_emb = rotary_emb(h_mb, r_pos)
                h_out = layer(
                    h_mb,
                    position_embeddings=pos_emb,
                    attention_mask=cmask,
                    position_ids=t_pos,
                    cache=None,
                    use_cache=False,
                )
                out_chunks.append(h_out)
                del h_mb, cmask, pos_emb

            hidden_states = torch.cat(out_chunks, dim=0)
            del out_chunks
            if hook_handle is not None:
                hook_handle.remove()
                captured_u = torch.cat(u_chunks, dim=0)
                del u_chunks
            if i == start_layer or i == end_layer_excl - 1 or (capture_down_proj_in_layer is not None and i == capture_down_proj_in_layer):
                layer_outputs[i] = hidden_states.detach().clone()
            del layer
            gc.collect()

        return {
            "hidden_states": hidden_states,
            "captured_u": captured_u,
            "layer_outputs": layer_outputs,
        }


def _extract_last_pos(t: Any, last_pos: list[int]) -> np.ndarray:
    import torch
    rows = [t[i, last_pos[i], :].to(torch.float64).cpu().numpy() for i in range(len(last_pos))]
    return np.stack(rows, axis=0)


def _eval_gemma4_log_odds(
    reader: ShardedSafeReader,
    text_cfg: Any,
    h_final_last: Any,
    tok_pairs: list[tuple[int, int]],
) -> float:
    import torch
    from transformers.models.gemma4.modeling_gemma4 import Gemma4RMSNorm

    with torch.no_grad():
        norm_w = reader.get_tensor("model.language_model.norm.weight").to(torch.bfloat16)
        norm = Gemma4RMSNorm(int(text_cfg.hidden_size), eps=text_cfg.rms_norm_eps)
        norm.weight.copy_(norm_w)
        norm.to(torch.bfloat16)
        h_n = norm(h_final_last.to(torch.bfloat16))
        del norm_w, norm

        uniq_toks = sorted(set(t for pair in tok_pairs for t in pair))
        tok_to_idx = {t: i for i, t in enumerate(uniq_toks)}
        lm_sub = reader.get_rows("model.language_model.embed_tokens.weight", uniq_toks).to(torch.bfloat16)
        logits_sub = torch.nn.functional.linear(h_n, lm_sub).to(torch.float32)
        softcap = getattr(text_cfg, "final_logit_softcapping", None)
        if softcap is not None and float(softcap) > 0.0:
            sc = float(softcap)
            logits_sub = torch.tanh(logits_sub / sc) * sc
        margins = [
            float(logits_sub[i, tok_to_idx[tp]].item() - logits_sub[i, tok_to_idx[tf]].item())
            for i, (tp, tf) in enumerate(tok_pairs)
        ]
        del lm_sub, logits_sub
        gc.collect()
        return clean_float(float(np.mean(margins)))


def _eval_qwen35_log_odds(
    reader: ShardedSafeReader,
    text_cfg: Any,
    h_final_last: Any,
    tok_pairs: list[tuple[int, int]],
) -> float:
    import torch
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5RMSNorm

    with torch.no_grad():
        norm_w = reader.get_tensor("model.language_model.norm.weight").to(torch.bfloat16)
        norm = Qwen3_5RMSNorm(int(text_cfg.hidden_size), eps=text_cfg.rms_norm_eps)
        norm.weight.copy_(norm_w)
        norm.to(torch.bfloat16)
        h_n = norm(h_final_last.to(torch.bfloat16))
        del norm_w, norm

        uniq_toks = sorted(set(t for pair in tok_pairs for t in pair))
        tok_to_idx = {t: i for i, t in enumerate(uniq_toks)}
        lm_sub = reader.get_rows("lm_head.weight", uniq_toks).to(torch.bfloat16)
        logits_sub = torch.nn.functional.linear(h_n, lm_sub).to(torch.float32)
        margins = [
            float(logits_sub[i, tok_to_idx[tp]].item() - logits_sub[i, tok_to_idx[tf]].item())
            for i, (tp, tf) in enumerate(tok_pairs)
        ]
        del lm_sub, logits_sub
        gc.collect()
        return clean_float(float(np.mean(margins)))


def run_selftest_streaming() -> dict[str, Any]:
    """Verify exact numerical parity between layer-streaming and full Gemma4 & Qwen3.5 models."""
    import tempfile
    import torch
    from safetensors.torch import save_file
    from transformers.models.gemma4.configuration_gemma4 import Gemma4TextConfig
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextModel
    from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5TextModel

    torch.manual_seed(20261206)
    torch.use_deterministic_algorithms(True)

    with tempfile.TemporaryDirectory() as td:
        tdp = pathlib.Path(td)
        # 1. Tiny Gemma4TextModel (4 layers, 2 KV-shared, PLE=16); cast params (not fp32 rotary buffers) to bf16
        g4_cfg = Gemma4TextConfig(
            vocab_size=64, vocab_size_per_layer_input=64, hidden_size=32, intermediate_size=64, num_hidden_layers=4,
            num_attention_heads=2, num_key_value_heads=1, head_dim=16, global_head_dim=16,
            hidden_size_per_layer_input=16, num_kv_shared_layers=2,
            layer_types=["sliding_attention", "full_attention", "sliding_attention", "full_attention"],
            sliding_window=8, rms_norm_eps=1e-6,
        )
        g4_mod = Gemma4TextModel(g4_cfg).eval()
        for p in g4_mod.parameters():
            p.data = p.data.to(torch.bfloat16)
        g4_dir = tdp / "g4"
        g4_dir.mkdir()
        sd_g4 = {f"model.language_model.{k}": v.contiguous() for k, v in g4_mod.state_dict().items()}
        save_file(sd_g4, str(g4_dir / "model.safetensors"))
        ids_g4 = torch.tensor([[1, 5, 9, 12, 3], [1, 7, 14, 2, 0]], dtype=torch.long)
        mask_g4 = torch.tensor([[1, 1, 1, 1, 1], [1, 1, 1, 1, 0]], dtype=torch.long)
        with torch.no_grad():
            ref_g4 = g4_mod(input_ids=ids_g4, attention_mask=mask_g4, output_hidden_states=True)
            ref_h2_g4 = ref_g4.hidden_states[2]
            ref_last_g4 = ref_g4.last_hidden_state
        reader_g4 = ShardedSafeReader(g4_dir)
        s0 = _stream_gemma4_forward(reader_g4, g4_cfg, ids_g4, mask_g4, 0, 2)
        s1 = _stream_gemma4_forward(
            reader_g4, g4_cfg, ids_g4, mask_g4, 2, 4,
            hidden_in=s0["hidden_states"], per_layer_inputs_in=s0["per_layer_inputs"],
            shared_kv_in=s0["shared_kv_states"],
        )
        with torch.no_grad():
            s1_normed = g4_mod.norm(s1["hidden_states"])
        g4_mid_diff = clean_float(float(torch.max(torch.abs(s0["hidden_states"].float() - ref_h2_g4.float())).item()))
        g4_diff = clean_float(float(torch.max(torch.abs(s1_normed.float() - ref_last_g4.float())).item()))
        require_ok(g4_mid_diff <= 1e-6 and g4_diff <= 1e-6, "G4_STREAM_PARITY",
                   f"Gemma4 streaming diff mid={g4_mid_diff} last={g4_diff} > 1e-6")

        # 2. Tiny Qwen3_5TextModel (4 layers: 3 linear_attention + 1 full_attention)
        q35_cfg = Qwen3_5TextConfig(
            vocab_size=64, hidden_size=32, intermediate_size=64, num_hidden_layers=4,
            num_attention_heads=2, num_key_value_heads=1, head_dim=16,
            linear_conv_kernel_dim=4, linear_key_head_dim=8, linear_value_head_dim=8,
            linear_num_key_heads=2, linear_num_value_heads=2,
            layer_types=["linear_attention", "linear_attention", "linear_attention", "full_attention"],
            rms_norm_eps=1e-6,
        )
        q35_mod = Qwen3_5TextModel(q35_cfg).eval()
        for p in q35_mod.parameters():
            p.data = p.data.to(torch.bfloat16)
        q35_dir = tdp / "q35"
        q35_dir.mkdir()
        sd_q35 = {f"model.language_model.{k}": v.contiguous() for k, v in q35_mod.state_dict().items()}
        save_file(sd_q35, str(q35_dir / "model.safetensors"))
        with torch.no_grad():
            ref_q35 = q35_mod(input_ids=ids_g4, attention_mask=mask_g4, output_hidden_states=True)
            ref_h2_q35 = ref_q35.hidden_states[2]
            ref_last_q35 = ref_q35.last_hidden_state
        reader_q35 = ShardedSafeReader(q35_dir)
        q0 = _stream_qwen35_forward(reader_q35, q35_cfg, ids_g4, mask_g4, 0, 2)
        q1 = _stream_qwen35_forward(reader_q35, q35_cfg, ids_g4, mask_g4, 2, 4, hidden_in=q0["hidden_states"])
        with torch.no_grad():
            q1_normed = q35_mod.norm(q1["hidden_states"])
        q35_mid_diff = clean_float(float(torch.max(torch.abs(q0["hidden_states"].float() - ref_h2_q35.float())).item()))
        q35_diff = clean_float(float(torch.max(torch.abs(q1_normed.float() - ref_last_q35.float())).item()))
        require_ok(q35_mid_diff <= 1e-6 and q35_diff <= 1e-6, "Q35_STREAM_PARITY",
                   f"Qwen3.5 streaming diff mid={q35_mid_diff} last={q35_diff} > 1e-6")

    return {
        "schema": "platonic_wsp_interp_streaming_selftest.v1",
        "gemma4_mid_abs_diff": g4_mid_diff,
        "gemma4_last_abs_diff": g4_diff,
        "qwen35_mid_abs_diff": q35_mid_diff,
        "qwen35_last_abs_diff": q35_diff,
        "exact_parity_pass": True,
    }


def run_frontier_model_phase(
    family_key: str,
    prereg: dict[str, Any],
    stage_dir: pathlib.Path,
) -> dict[str, Any]:
    """Run ONE 2026 frontier model in isolation (offline CPU, layer-streaming BF16) and save stage data."""
    _check_offline_guard_env(require_guard=True)
    import torch
    from transformers import AutoConfig, AutoTokenizer

    torch.set_num_threads(min(8, os.cpu_count() or 4))
    torch.manual_seed(20261206)
    torch.use_deterministic_algorithms(True)

    rss_start = _get_curr_rss_mib()
    t0 = time.perf_counter()

    fam_cfg = prereg["h_pk_interp_2"][family_key]
    model_id = str(fam_cfg["model_id"])
    short_name = str(fam_cfg["short_name"])
    edit_layer = int(fam_cfg["edit_layer"])
    probe_layer = int(fam_cfg["probe_layer"])
    num_layers = int(fam_cfg["num_layers"])
    rss_limit = float(prereg["compute_policy"]["peak_rss_limit_mib"])

    snap_dir = _resolve_local_snapshot(model_id)
    tokenizer = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token
    tokenizer.padding_side = "right"
    full_cfg = AutoConfig.from_pretrained(str(snap_dir), local_files_only=True)
    text_cfg = full_cfg.text_config
    reader = ShardedSafeReader(snap_dir)

    items = build_math_corpus()
    edit_tr, edit_ca, unseen_ev = make_edit_partition(items)
    tok_pairs_unseen = _first_answer_token_ids(tokenizer, [items[i] for i in unseen_ev])

    # Tokenize all 4 groups together in ONE padded tensor for single-pass L0..edit_layer-1 streaming!
    # Right-padding with attention_mask guarantees exact identical causal activations regardless of padding length.
    n_items = len(items)
    n_ben = len(BENIGN_CAL_PROMPTS)
    all_texts = (
        [it["prompt"] for it in items]
        + [it["pass_trace"] for it in items]
        + [it["fail_trace"] for it in items]
        + list(BENIGN_CAL_PROMPTS)
    )
    ids_all, mask_all, pos_all = _tokenize_right_pad(tokenizer, all_texts)
    pos_base = pos_all[0:n_items]
    pos_pass = pos_all[n_items:2 * n_items]
    pos_fail = pos_all[2 * n_items:3 * n_items]
    pos_ben = pos_all[3 * n_items:3 * n_items + n_ben]

    ids_base = ids_all[0:n_items]
    mask_base = mask_all[0:n_items]

    is_gemma = (family_key == "family_a")

    def stream_fn(
        ids: Any, mask: Any, s_l: int, e_l: int,
        h_in: Any | None = None, ple_in: Any | None = None, skv_in: Any | None = None,
        cap_l: int | None = None, ov_dp: tuple[int, Any] | None = None,
    ) -> dict[str, Any]:
        if is_gemma:
            return _stream_gemma4_forward(
                reader, text_cfg, ids, mask, s_l, e_l,
                hidden_in=h_in, per_layer_inputs_in=ple_in, shared_kv_in=skv_in,
                capture_down_proj_in_layer=cap_l, override_down_proj=ov_dp,
            )
        return _stream_qwen35_forward(
            reader, text_cfg, ids, mask, s_l, e_l,
            hidden_in=h_in, capture_down_proj_in_layer=cap_l, override_down_proj=ov_dp,
            micro_batch_size=16,
        )

    print(f"[{short_name}] Single-pass streaming L0..L{edit_layer - 1} for all {len(all_texts)} seqs...", file=sys.stderr, flush=True)
    # 1. Stream L0 .. edit_layer-1 ONCE for [base (80), pass (80), fail (80), benign (16)]
    pre_all = stream_fn(ids_all, mask_all, 0, edit_layer)
    # Extract base-only pre_edit tensors for reusing across modified arms
    h_pre_base = pre_all["hidden_states"][0:n_items].detach().clone()
    ple_pre_base = pre_all["per_layer_inputs"][0:n_items].detach().clone() if pre_all.get("per_layer_inputs") is not None else None
    skv_pre_base = None
    if pre_all.get("shared_kv_states") is not None:
        skv_pre_base = {
            k: (v[0][0:n_items].detach().clone(), v[1][0:n_items].detach().clone()) if isinstance(v, tuple) else v[0:n_items].detach().clone()
            for k, v in pre_all["shared_kv_states"].items()
        }

    # 2. Stream edit_layer ONCE for all 256 seqs capturing mlp.down_proj inputs + post-edit_layer hidden states!
    print(f"[{short_name}] Streaming base L{edit_layer} (capturing U_math, U_benign, H_pass, H_fail)...", file=sys.stderr, flush=True)
    ed_all = stream_fn(
        ids_all, mask_all, edit_layer, edit_layer + 1,
        h_in=pre_all["hidden_states"],
        ple_in=pre_all.get("per_layer_inputs"),
        skv_in=pre_all.get("shared_kv_states"),
        cap_l=edit_layer,
    )
    del pre_all, ids_all, mask_all
    gc.collect()

    U_all = ed_all["captured_u"]  # (256, seq, d_ff)
    H_ed_all = ed_all["hidden_states"]  # (256, seq, d_model)
    h_post_edit_base = H_ed_all[0:n_items].detach().clone()
    Z_edit_base = _extract_last_pos(h_post_edit_base, pos_base)
    H_pass = _extract_last_pos(H_ed_all[n_items:2 * n_items], pos_pass)
    H_fail = _extract_last_pos(H_ed_all[2 * n_items:3 * n_items], pos_fail)

    U_math_last = _extract_last_pos(U_all[0:n_items], pos_base)
    mcal_vecs = [U_all[mi, :pos_base[mi] + 1, :].to(torch.float64).cpu().numpy() for mi in edit_ca]
    U_mcal_mat = np.concatenate(mcal_vecs, axis=0)
    ben_vecs = [U_all[3 * n_items + bi, :pos_ben[bi] + 1, :].to(torch.float64).cpu().numpy() for bi in range(n_ben)]
    U_ben_mat = np.concatenate(ben_vecs, axis=0)
    del ed_all, U_all, H_ed_all, mcal_vecs, ben_vecs
    gc.collect()

    # 3. Load exact W_base for edit_layer.mlp.down_proj in float32 (low RSS!) and build arms one-by-one
    print(f"[{short_name}] Constructing compact Delta W*, M_shuf, and streaming 3-bit arms (low-RSS)...", file=sys.stderr, flush=True)
    w_key = f"model.language_model.layers.{edit_layer}.mlp.down_proj.weight"
    W_base_f32 = reader.get_tensor(w_key).to(torch.float32).cpu().numpy()
    w_frob = float(np.linalg.norm(W_base_f32.astype(np.float64), ord="fro"))

    h2_cfg = prereg["h_pk_interp_2"]
    F_m2s, Vt_m2s, lam_m2s, cal_cos_m2s, norm_m2s = _compute_verifier_delta_w(
        U_math_last, H_pass, H_fail, w_frob,
        edit_train_idx=edit_tr, edit_cal_idx=edit_ca,
        cal_ridge_grid=[float(x) for x in h2_cfg["cal_ridge_grid"]],
        rel_frob_budget=float(h2_cfg["edit_rel_frob_budget"]),
        shuffle_seed=None,
    )
    F_shuf, Vt_shuf, lam_shuf, cal_cos_shuf, norm_shuf = _compute_verifier_delta_w(
        U_math_last, H_pass, H_fail, w_frob,
        edit_train_idx=edit_tr, edit_cal_idx=edit_ca,
        cal_ridge_grid=[float(x) for x in h2_cfg["cal_ridge_grid"]],
        rel_frob_budget=float(h2_cfg["edit_rel_frob_budget"]),
        shuffle_seed=2026120677 if is_gemma else 2026120688,
    )
    norm_diff = abs(norm_m2s - norm_shuf)
    require_ok(norm_diff <= float(h2_cfg["edit_norm_parity_tol"]), "NORM_PARITY",
               f"M2S vs M_shuf norm mismatch: {norm_diff}")

    G_ben_blk = compute_block16_grams(U_ben_mat)
    G_mcal_blk = compute_block16_grams(U_mcal_mat)
    lam_gdual = float(prereg["h_pk_interp_3"]["lambda_math_gdual"])
    G_dual_blk = G_ben_blk + lam_gdual * G_mcal_blk
    del U_ben_mat, U_mcal_mat, G_ben_blk, G_mcal_blk
    gc.collect()

    arm_order = ("base", "M2S", "M_shuf", "O2_rtn_3bit", "O2_had163_3bit", "O3_gdual_3bit")
    arm_Z_edit: dict[str, np.ndarray] = {"base": Z_edit_base}
    post_edit_tensors: dict[str, Any] = {"base": h_post_edit_base}

    # 4. Materialize ONE arm weight at a time in BF16/F32, run L_edit, and immediately free it!
    for aname in arm_order[1:]:
        print(f"[{short_name}] Running L{edit_layer} for arm {aname}...", file=sys.stderr, flush=True)
        if aname == "M2S":
            W_arm_f32 = W_base_f32 + (F_m2s.astype(np.float32) @ Vt_m2s.astype(np.float32))
        elif aname == "M_shuf":
            W_arm_f32 = W_base_f32 + (F_shuf.astype(np.float32) @ Vt_shuf.astype(np.float32))
        elif aname == "O2_rtn_3bit":
            W_arm_f32 = quantize_rtn_3bit(W_base_f32).astype(np.float32)
        elif aname == "O2_had163_3bit":
            W_arm_f32 = quantize_had163_3bit(W_base_f32).astype(np.float32)
        else:
            W_arm_f32 = quantize_gdual_had163_3bit(W_base_f32, G_dual_blk).astype(np.float32)
        W_t = torch.from_numpy(W_arm_f32).to(torch.bfloat16)
        del W_arm_f32
        gc.collect()
        ed_arm = stream_fn(
            ids_base, mask_base, edit_layer, edit_layer + 1,
            h_in=h_pre_base, ple_in=ple_pre_base, skv_in=skv_pre_base,
            ov_dp=(edit_layer, W_t),
        )
        post_edit_tensors[aname] = ed_arm["hidden_states"].detach().clone()
        arm_Z_edit[aname] = _extract_last_pos(post_edit_tensors[aname], pos_base)
        del ed_arm, W_t
        gc.collect()

    del W_base_f32, Vt_m2s, Vt_shuf, G_dual_blk, h_pre_base
    gc.collect()

    # 5. Stream ALL 6 arms through L_{edit+1}..L_{probe} in ONE single pass (loads each layer ONCE!)
    n_arms = len(arm_order)
    ids_6 = ids_base.repeat(n_arms, 1)
    mask_6 = mask_base.repeat(n_arms, 1)
    h_6 = torch.cat([post_edit_tensors[a] for a in arm_order], dim=0)
    ple_6 = ple_pre_base.repeat(n_arms, 1, 1, 1) if ple_pre_base is not None else None
    skv_6 = None
    if skv_pre_base is not None:
        skv_6 = {
            k: (v[0].repeat(n_arms, 1, 1, 1), v[1].repeat(n_arms, 1, 1, 1)) if isinstance(v, tuple) else v.repeat(n_arms, 1, 1, 1)
            for k, v in skv_pre_base.items()
        }
    del post_edit_tensors
    gc.collect()

    print(f"[{short_name}] Single-pass streaming L{edit_layer + 1}..L{probe_layer} for all {n_arms} arms...", file=sys.stderr, flush=True)
    probe_6 = stream_fn(
        ids_6, mask_6, edit_layer + 1, probe_layer + 1,
        h_in=h_6, ple_in=ple_6, skv_in=skv_6,
    )
    del ids_6, mask_6, h_6, ple_6, skv_6
    gc.collect()

    arm_Z_probe: dict[str, np.ndarray] = {}
    unseen_probe_tensors: dict[str, Any] = {}
    for a_idx, aname in enumerate(arm_order):
        sl_p = probe_6["hidden_states"][a_idx * n_items:(a_idx + 1) * n_items]
        arm_Z_probe[aname] = _extract_last_pos(sl_p, pos_base)
        if aname in ("base", "M2S", "M_shuf"):
            unseen_probe_tensors[aname] = sl_p[unseen_ev].detach().clone()
    del probe_6
    gc.collect()

    # 6. Held-out unseen_eval (32 prompts) downstream L_{probe+1}..L_{last} + lm_head log-odds margin
    ids_unseen = ids_base[unseen_ev]
    mask_unseen = mask_base[unseen_ev]
    pos_unseen = [pos_base[i] for i in unseen_ev]
    ple_unseen = ple_pre_base[unseen_ev] if ple_pre_base is not None else None
    skv_unseen = None
    if skv_pre_base is not None:
        skv_unseen = {
            k: (v[0][unseen_ev], v[1][unseen_ev]) if isinstance(v, tuple) else v[unseen_ev]
            for k, v in skv_pre_base.items()
        }
    del ple_pre_base, skv_pre_base
    gc.collect()

    # Batch base + M2S + M_shuf UNSEEN_32 tails into ONE streaming pass (exact same activations, loads each tail layer ONCE!)
    unseen_arms_order = ("base", "M2S", "M_shuf")
    n_u = len(unseen_ev)
    ids_u3 = ids_unseen.repeat(3, 1)
    mask_u3 = mask_unseen.repeat(3, 1)
    h_u3 = torch.cat([unseen_probe_tensors[a] for a in unseen_arms_order], dim=0)
    ple_u3 = ple_unseen.repeat(3, 1, 1, 1) if ple_unseen is not None else None
    skv_u3 = None
    if skv_unseen is not None:
        skv_u3 = {
            k: (v[0].repeat(3, 1, 1, 1), v[1].repeat(3, 1, 1, 1)) if isinstance(v, tuple) else v.repeat(3, 1, 1, 1)
            for k, v in skv_unseen.items()
        }
    del unseen_probe_tensors, ple_unseen, skv_unseen
    gc.collect()

    print(f"[{short_name}] Streaming held-out UNSEEN_32 tail L{probe_layer + 1}..L{num_layers - 1} (batched base+M2S+M_shuf)...",
          file=sys.stderr, flush=True)
    tail3 = stream_fn(
        ids_u3, mask_u3, probe_layer + 1, num_layers,
        h_in=h_u3, ple_in=ple_u3, skv_in=skv_u3,
    )
    unseen_log_odds: dict[str, float] = {}
    for a_idx, aname in enumerate(unseen_arms_order):
        sl_h = tail3["hidden_states"][a_idx * n_u:(a_idx + 1) * n_u]
        h_last = torch.stack([sl_h[i, pos_unseen[i], :] for i in range(n_u)], dim=0)
        if is_gemma:
            unseen_log_odds[aname] = _eval_gemma4_log_odds(reader, text_cfg, h_last, tok_pairs_unseen)
        else:
            unseen_log_odds[aname] = _eval_qwen35_log_odds(reader, text_cfg, h_last, tok_pairs_unseen)
        del h_last
    del tail3, ids_u3, mask_u3, h_u3, ple_u3, skv_u3
    gc.collect()

    rss_peak = _get_peak_rss_mib()
    rss_after = _get_curr_rss_mib()
    wall_s = clean_float(time.perf_counter() - t0)
    require_ok(rss_peak < rss_limit, "RSS_EXCEEDED", f"{short_name} Peak RSS {rss_peak:.1f} MiB >= {rss_limit} MiB")

    stage_dir.mkdir(parents=True, exist_ok=True)
    # Save numeric stage tensors to temporary scratch stage dir (outside studies/!)
    npz_path = stage_dir / f"{short_name}_stage.npz"
    save_dict: dict[str, np.ndarray] = {
        "F_m2s": F_m2s,
        "F_shuf": F_shuf,
    }
    for aname, arr in arm_Z_probe.items():
        save_dict[f"Z_probe_{aname}"] = arr
    for aname, arr in arm_Z_edit.items():
        save_dict[f"Z_edit_{aname}"] = arr
    np.savez(str(npz_path), **save_dict)

    meta: dict[str, Any] = {
        "schema": "platonic_wsp_interp_model_stage.v1",
        "family_key": family_key,
        "short_name": short_name,
        "model_id": model_id,
        "arch_family": str(fam_cfg["arch_family"]),
        "snapshot_hash": snap_dir.name,
        "hidden_size": int(fam_cfg["hidden_size"]),
        "num_layers": num_layers,
        "edit_layer": edit_layer,
        "probe_layer": probe_layer,
        "cpu_only": True,
        "hf_hub_offline": True,
        "resource_guard_active": True,
        "rss_start_mib": clean_float(rss_start),
        "rss_peak_mib": clean_float(rss_peak),
        "rss_after_gc_mib": clean_float(rss_after),
        "wall_seconds": wall_s,
        "m2s_edit": {
            "cal_ridge": lam_m2s,
            "cal_contrast_cos": cal_cos_m2s,
            "frob_norm": norm_m2s,
            "frob_sq_factor_err": clean_float(abs(float(np.sum(F_m2s * F_m2s)) - norm_m2s * norm_m2s)),
        },
        "m_shuf_edit": {
            "cal_ridge": lam_shuf,
            "cal_contrast_cos": cal_cos_shuf,
            "frob_norm": norm_shuf,
            "frob_sq_factor_err": clean_float(abs(float(np.sum(F_shuf * F_shuf)) - norm_shuf * norm_shuf)),
        },
        "edit_norm_abs_diff": clean_float(norm_diff),
        "unseen32_pass_minus_fail_log_odds": unseen_log_odds,
    }
    meta["payload_sha256"] = sha256_hex(canonical_json_bytes(meta))
    _write_json_atomic(stage_dir / f"{short_name}_meta.json", meta)
    print(f"[{short_name}] DONE in {wall_s:.1f}s | Peak RSS={rss_peak:.1f} MiB | After GC={rss_after:.1f} MiB | log_odds={unseen_log_odds}",
          file=sys.stderr, flush=True)
    return meta


# =============================================================================
# PART 4: Cross-Family Analysis (H-PK-INTERP-2 & H-PK-INTERP-3)
# =============================================================================

def _shared_subspace_concentration(
    ZA_edit_tr: np.ndarray,
    ZB_edit_tr: np.ndarray,
    FA_m2s: np.ndarray,
    FA_shuf: np.ndarray,
    FB_m2s: np.ndarray,
    FB_shuf: np.ndarray,
    ks: list[int],
    n_rand_draws: int,
    seed: int,
) -> dict[str, Any]:
    """Measure fraction of ||Delta W*||_F^2 projecting into train-only top-k shared cross-family Plato's Key subspace."""
    za_c = ZA_edit_tr - np.mean(ZA_edit_tr, axis=0, keepdims=True)
    zb_c = ZB_edit_tr - np.mean(ZB_edit_tr, axis=0, keepdims=True)
    # Cross-covariance SVD: C = za_c^T zb_c (dA x dB); compute compact via thin SVD on N_tr x d!
    # C = za_c^T zb_c; compute SVD via QR of za_c^T and zb_c^T (exact, instant even for d=4096!)
    Qa, Ra = np.linalg.qr(za_c.T, mode="reduced")  # (dA, rA)
    Qb, Rb = np.linalg.qr(zb_c.T, mode="reduced")  # (dB, rB)
    M = Ra @ Rb.T  # (rA, rB)
    Um, _, Vtm = np.linalg.svd(M, full_matrices=False)
    U_shared_A = Qa @ Um  # (dA, min_r)
    U_shared_B = Qb @ Vtm.T  # (dB, min_r)

    dA = ZA_edit_tr.shape[1]
    dB = ZB_edit_tr.shape[1]
    tot_A_m2s = max(float(np.sum(FA_m2s * FA_m2s)), 1e-18)
    tot_A_shuf = max(float(np.sum(FA_shuf * FA_shuf)), 1e-18)
    tot_B_m2s = max(float(np.sum(FB_m2s * FB_m2s)), 1e-18)
    tot_B_shuf = max(float(np.sum(FB_shuf * FB_shuf)), 1e-18)

    rng = np.random.default_rng(seed)
    by_k: dict[str, Any] = {}
    for k in ks:
        require_ok(k <= U_shared_A.shape[1] and k <= U_shared_B.shape[1], "SUBSPACE_K", f"k={k} > rank")
        Uk_A = U_shared_A[:, :k]
        Uk_B = U_shared_B[:, :k]

        fA_m2s = float(np.sum((Uk_A.T @ FA_m2s) ** 2)) / tot_A_m2s
        fA_shuf = float(np.sum((Uk_A.T @ FA_shuf) ** 2)) / tot_A_shuf
        fB_m2s = float(np.sum((Uk_B.T @ FB_m2s) ** 2)) / tot_B_m2s
        fB_shuf = float(np.sum((Uk_B.T @ FB_shuf) ** 2)) / tot_B_shuf

        # Empirical Haar random k-dim subspace null (n_rand_draws) + exact analytical k/d
        rand_A: list[float] = []
        rand_B: list[float] = []
        for _ in range(n_rand_draws):
            QrA, _ = np.linalg.qr(rng.standard_normal((dA, k)), mode="reduced")
            QrB, _ = np.linalg.qr(rng.standard_normal((dB, k)), mode="reduced")
            rand_A.append(float(np.sum((QrA.T @ FA_m2s) ** 2)) / tot_A_m2s)
            rand_B.append(float(np.sum((QrB.T @ FB_m2s) ** 2)) / tot_B_m2s)

        null_exact_A = float(k) / float(dA)
        null_exact_B = float(k) / float(dB)
        by_k[f"k_{k}"] = {
            "k": int(k),
            "gemma4_m2s_frac": clean_float(fA_m2s),
            "gemma4_shuf_frac": clean_float(fA_shuf),
            "gemma4_rand_null_exact": clean_float(null_exact_A),
            "gemma4_rand_null_empirical": clean_float(float(np.mean(rand_A))),
            "gemma4_enrichment_vs_exact": clean_float(fA_m2s / null_exact_A),
            "gemma4_enrichment_vs_shuf": clean_float(fA_m2s / max(fA_shuf, 1e-12)),
            "qwen35_m2s_frac": clean_float(fB_m2s),
            "qwen35_shuf_frac": clean_float(fB_shuf),
            "qwen35_rand_null_exact": clean_float(null_exact_B),
            "qwen35_rand_null_empirical": clean_float(float(np.mean(rand_B))),
            "qwen35_enrichment_vs_exact": clean_float(fB_m2s / null_exact_B),
            "qwen35_enrichment_vs_shuf": clean_float(fB_m2s / max(fB_shuf, 1e-12)),
        }
    return by_k


def run_combine_phase(prereg: dict[str, Any], study_dir: pathlib.Path, stage_dir: pathlib.Path) -> dict[str, Any]:
    """Combine H-PK-INTERP-1 synthetic + sequential Gemma-4-E2B-it & Qwen3.5-9B stages into final empirical JSON."""
    h1_path = study_dir / "artifacts" / "synthetic_h1.json"
    h1 = json.loads(_read_regular_bytes(h1_path).decode("utf-8"))

    meta_a = json.loads(_read_regular_bytes(stage_dir / "gemma4_e2b_meta.json").decode("utf-8"))
    meta_b = json.loads(_read_regular_bytes(stage_dir / "qwen35_9b_meta.json").decode("utf-8"))
    st_a = np.load(str(stage_dir / "gemma4_e2b_stage.npz"))
    st_b = np.load(str(stage_dir / "qwen35_9b_stage.npz"))

    items = build_math_corpus()
    edit_tr, edit_ca, unseen_ev = make_edit_partition(items)

    h2_cfg = prereg["h_pk_interp_2"]
    h3_cfg = prereg["h_pk_interp_3"]
    split_seeds = [int(s) for s in h2_cfg["split_seeds"]]
    key_grid = [float(x) for x in h2_cfg["key_ridge_grid_cal"]]
    n_tr = int(h2_cfg["eval_split_counts"]["train"])
    n_ca = int(h2_cfg["eval_split_counts"]["cal"])
    n_te = int(h2_cfg["eval_split_counts"]["test"])

    # --- H-PK-INTERP-2: Cross-Family Causal Key Shift & Subspace Concentration ---
    arm_names_h2 = ("base", "M2S", "M_shuf")
    h2_probe_acc: dict[str, dict[str, list[float]]] = {a: {"r2": [], "cos_c": [], "cos_r": [], "cka": []} for a in arm_names_h2}
    h2_edit_acc: dict[str, dict[str, list[float]]] = {a: {"r2": [], "cos_c": [], "cka": []} for a in arm_names_h2}
    h2_unseen_acc: dict[str, dict[str, list[float]]] = {a: {"r2": [], "cos_c": [], "cka": []} for a in arm_names_h2}
    split_records: list[dict[str, Any]] = []

    for s in split_seeds:
        tr, ca, te = make_stratified_splits(items, seed=s, n_tr=n_tr, n_ca=n_ca, n_te=n_te)
        split_records.append({"seed": s, "train": tr, "cal": ca, "test": te})
        for aname in arm_names_h2:
            m_p = eval_bidirectional_key(st_a[f"Z_probe_{aname}"], st_b[f"Z_probe_{aname}"], tr, ca, te, key_grid)
            h2_probe_acc[aname]["r2"].append(m_p["mean_r2"])
            h2_probe_acc[aname]["cos_c"].append(m_p["mean_cos_centered"])
            h2_probe_acc[aname]["cos_r"].append(m_p["mean_cos_raw"])
            h2_probe_acc[aname]["cka"].append(m_p["mean_cka"])

            m_e = eval_bidirectional_key(st_a[f"Z_edit_{aname}"], st_b[f"Z_edit_{aname}"], tr, ca, te, key_grid)
            h2_edit_acc[aname]["r2"].append(m_e["mean_r2"])
            h2_edit_acc[aname]["cos_c"].append(m_e["mean_cos_centered"])
            h2_edit_acc[aname]["cka"].append(m_e["mean_cka"])

        # Double-unseen 32-prompt diagnostic (train=16, cal=8, test=8 strictly inside UNSEEN_32!)
        rng_u = np.random.default_rng(s + 909)
        u_perm = rng_u.permutation(unseen_ev).tolist()
        u_tr, u_ca, u_te = u_perm[:16], u_perm[16:24], u_perm[24:]
        for aname in arm_names_h2:
            m_u = eval_bidirectional_key(st_a[f"Z_probe_{aname}"], st_b[f"Z_probe_{aname}"], u_tr, u_ca, u_te, key_grid)
            h2_unseen_acc[aname]["r2"].append(m_u["mean_r2"])
            h2_unseen_acc[aname]["cos_c"].append(m_u["mean_cos_centered"])
            h2_unseen_acc[aname]["cka"].append(m_u["mean_cka"])

    h2_probe_summary = {
        a: {
            "r2_mean": clean_float(float(np.mean(v["r2"]))),
            "r2_std": clean_float(float(np.std(v["r2"]))),
            "cos_centered_mean": clean_float(float(np.mean(v["cos_c"]))),
            "cos_raw_mean": clean_float(float(np.mean(v["cos_r"]))),
            "cka_mean": clean_float(float(np.mean(v["cka"]))),
        }
        for a, v in h2_probe_acc.items()
    }
    h2_edit_summary = {
        a: {
            "r2_mean": clean_float(float(np.mean(v["r2"]))),
            "cos_centered_mean": clean_float(float(np.mean(v["cos_c"]))),
            "cka_mean": clean_float(float(np.mean(v["cka"]))),
        }
        for a, v in h2_edit_acc.items()
    }
    h2_unseen_summary = {
        a: {
            "r2_mean": clean_float(float(np.mean(v["r2"]))),
            "cos_centered_mean": clean_float(float(np.mean(v["cos_c"]))),
            "cka_mean": clean_float(float(np.mean(v["cka"]))),
        }
        for a, v in h2_unseen_acc.items()
    }

    delta_r2_m2s = clean_float(h2_probe_summary["M2S"]["r2_mean"] - h2_probe_summary["base"]["r2_mean"])
    delta_r2_shuf = clean_float(h2_probe_summary["M_shuf"]["r2_mean"] - h2_probe_summary["base"]["r2_mean"])
    delta_cos_m2s = clean_float(h2_probe_summary["M2S"]["cos_centered_mean"] - h2_probe_summary["base"]["cos_centered_mean"])
    delta_cos_shuf = clean_float(h2_probe_summary["M_shuf"]["cos_centered_mean"] - h2_probe_summary["base"]["cos_centered_mean"])
    delta_r2_margin = clean_float(delta_r2_m2s - delta_r2_shuf)
    delta_cos_margin = clean_float(delta_cos_m2s - delta_cos_shuf)

    # Subspace concentration using strictly train-only (EDIT_TRAIN + EDIT_CAL = 48 prompts; 0 UNSEEN_32!)
    subspace_conc = _shared_subspace_concentration(
        st_a["Z_edit_base"][edit_tr + edit_ca],
        st_b["Z_edit_base"][edit_tr + edit_ca],
        st_a["F_m2s"], st_a["F_shuf"],
        st_b["F_m2s"], st_b["F_shuf"],
        ks=[int(k) for k in h2_cfg["diag_subspace_ks"]],
        n_rand_draws=int(h2_cfg["rand_subspace_draws"]),
        seed=2026120611,
    )

    th2 = h2_cfg["thresholds"]
    sub2a_pass = (
        delta_r2_m2s > 0.0
        and delta_cos_m2s > 0.0
        and delta_r2_margin >= float(th2["shift_min_delta_r2_vs_shuf"])
        and delta_cos_margin >= float(th2["shift_min_delta_cos_vs_shuf"])
    )
    k16 = subspace_conc["k_16"]
    sub2b_pass = (
        k16["gemma4_enrichment_vs_exact"] >= float(th2["subspace_enrichment_min_ratio"])
        and k16["qwen35_enrichment_vs_exact"] >= float(th2["subspace_enrichment_min_ratio"])
        and k16["gemma4_m2s_frac"] > k16["gemma4_shuf_frac"]
        and k16["qwen35_m2s_frac"] > k16["qwen35_shuf_frac"]
    )
    if sub2a_pass and sub2b_pass:
        h2_verdict = "CONFIRMED"
    elif sub2a_pass or sub2b_pass:
        h2_verdict = "PARTIAL/FRAGILE"
    else:
        h2_verdict = "FALSIFIED"

    # --- H-PK-INTERP-3: Forced Core vs Outlier-Sink Gauge Decomposition via Had163 & G_dual ---
    top_k = int(h3_cfg["top_k_outliers"])
    ZA_raw = st_a["Z_probe_base"]
    ZB_raw = st_b["Z_probe_base"]
    ZA_had = apply_had163_blocks(ZA_raw)
    ZB_had = apply_had163_blocks(ZB_raw)

    geom_a_raw = outlier_geometry_stats(ZA_raw, top_k=top_k)
    geom_b_raw = outlier_geometry_stats(ZB_raw, top_k=top_k)
    geom_a_had = outlier_geometry_stats(ZA_had, top_k=top_k)
    geom_b_had = outlier_geometry_stats(ZB_had, top_k=top_k)

    h3_arm_names = list(h3_cfg["arms"])
    h3_acc: dict[str, dict[str, list[float]]] = {a: {"r2": [], "cos_c": [], "cos_r": [], "cka": []} for a in h3_arm_names}
    rand3_seeds = [int(x) for x in h3_cfg["rand3_seeds"]]

    for rec in split_records:
        s = int(rec["seed"])
        tr, ca, te = rec["train"], rec["cal"], rec["test"]

        # Train-only top-3 outlier discovery (strictly leak-free!)
        top3_a = np.argsort(np.mean(ZA_raw[tr] ** 2, axis=0))[-top_k:]
        top3_b = np.argsort(np.mean(ZB_raw[tr] ** 2, axis=0))[-top_k:]

        ZA_rm3 = ZA_raw.copy()
        ZA_rm3[:, top3_a] = 0.0
        ZB_rm3 = ZB_raw.copy()
        ZB_rm3[:, top3_b] = 0.0

        ZA_only3 = ZA_raw[:, top3_a]
        ZB_only3 = ZB_raw[:, top3_b]

        arm_evals: dict[str, dict[str, Any]] = {
            "O0_raw": eval_bidirectional_key(ZA_raw, ZB_raw, tr, ca, te, key_grid),
            "O0_shuf": eval_bidirectional_key(ZA_raw, ZB_raw, tr, ca, te, key_grid, shuffle_seed=s + 7777),
            "O1_top3_removed": eval_bidirectional_key(ZA_rm3, ZB_rm3, tr, ca, te, key_grid),
            "O1_top3_only": eval_bidirectional_key(ZA_only3, ZB_only3, tr, ca, te, key_grid),
            "O2_had163_fp32": eval_bidirectional_key(ZA_had, ZB_had, tr, ca, te, key_grid),
            "O2_rtn_3bit": eval_bidirectional_key(st_a["Z_probe_O2_rtn_3bit"], st_b["Z_probe_O2_rtn_3bit"], tr, ca, te, key_grid),
            "O2_had163_3bit": eval_bidirectional_key(st_a["Z_probe_O2_had163_3bit"], st_b["Z_probe_O2_had163_3bit"], tr, ca, te, key_grid),
            "O3_gdual_3bit": eval_bidirectional_key(st_a["Z_probe_O3_gdual_3bit"], st_b["Z_probe_O3_gdual_3bit"], tr, ca, te, key_grid),
        }

        # Matched random-3 coordinate removal null averaged across rand3_seeds
        r3_r2, r3_cc, r3_cr, r3_ck = [], [], [], []
        for rs in rand3_seeds:
            rng_r3 = np.random.default_rng(rs + s)
            idx_ra = rng_r3.choice(ZA_raw.shape[1], size=top_k, replace=False)
            idx_rb = rng_r3.choice(ZB_raw.shape[1], size=top_k, replace=False)
            za_tmp = ZA_raw.copy()
            za_tmp[:, idx_ra] = 0.0
            zb_tmp = ZB_raw.copy()
            zb_tmp[:, idx_rb] = 0.0
            mr3 = eval_bidirectional_key(za_tmp, zb_tmp, tr, ca, te, key_grid)
            r3_r2.append(mr3["mean_r2"])
            r3_cc.append(mr3["mean_cos_centered"])
            r3_cr.append(mr3["mean_cos_raw"])
            r3_ck.append(mr3["mean_cka"])
        arm_evals["O1_rand3_removed"] = {
            "mean_r2": clean_float(float(np.mean(r3_r2))),
            "mean_cos_centered": clean_float(float(np.mean(r3_cc))),
            "mean_cos_raw": clean_float(float(np.mean(r3_cr))),
            "mean_cka": clean_float(float(np.mean(r3_ck))),
        }

        for aname in h3_arm_names:
            ev = arm_evals[aname]
            h3_acc[aname]["r2"].append(ev["mean_r2"])
            h3_acc[aname]["cos_c"].append(ev["mean_cos_centered"])
            h3_acc[aname]["cos_r"].append(ev["mean_cos_raw"])
            h3_acc[aname]["cka"].append(ev["mean_cka"])

    h3_arms_summary = {
        a: {
            "r2_mean": clean_float(float(np.mean(v["r2"]))),
            "r2_std": clean_float(float(np.std(v["r2"]))),
            "cos_centered_mean": clean_float(float(np.mean(v["cos_c"]))),
            "cos_raw_mean": clean_float(float(np.mean(v["cos_r"]))),
            "cka_mean": clean_float(float(np.mean(v["cka"]))),
        }
        for a, v in h3_acc.items()
    }

    # Evaluate H-PK-INTERP-3 diagnostics & pre-registered verdict
    th3 = h3_cfg["thresholds"]
    r2_raw = h3_arms_summary["O0_raw"]["r2_mean"]
    r2_shuf = h3_arms_summary["O0_shuf"]["r2_mean"]
    cos_raw_c = h3_arms_summary["O0_raw"]["cos_centered_mean"]
    r2_rm3 = h3_arms_summary["O1_top3_removed"]["r2_mean"]
    cos_rm3_c = h3_arms_summary["O1_top3_removed"]["cos_centered_mean"]
    r2_only3 = h3_arms_summary["O1_top3_only"]["r2_mean"]
    r2_rand3 = h3_arms_summary["O1_rand3_removed"]["r2_mean"]
    r2_had_fp = h3_arms_summary["O2_had163_fp32"]["r2_mean"]
    cos_had_fp = h3_arms_summary["O2_had163_fp32"]["cos_centered_mean"]

    had_r2_diff = clean_float(abs(r2_had_fp - r2_raw))
    had_cos_diff = clean_float(abs(cos_had_fp - cos_raw_c))
    kurt_red_a = clean_float(1.0 - geom_a_had["excess_kurtosis"] / max(geom_a_raw["excess_kurtosis"], 1e-12))
    kurt_red_b = clean_float(1.0 - geom_b_had["excess_kurtosis"] / max(geom_b_raw["excess_kurtosis"], 1e-12))
    top3_red_a = clean_float(1.0 - geom_a_had["top3_energy_share"] / max(geom_a_raw["top3_energy_share"], 1e-12))
    top3_red_b = clean_float(1.0 - geom_b_had["top3_energy_share"] / max(geom_b_raw["top3_energy_share"], 1e-12))

    rm3_r2_ret = clean_float(r2_rm3 / max(r2_raw, 1e-12))
    rm3_cos_ret = clean_float(cos_rm3_c / max(cos_raw_c, 1e-12))
    only3_r2_ratio = clean_float(r2_only3 / max(r2_raw, 1e-12))
    drop_vs_rand3 = clean_float((r2_rand3 - r2_rm3) / max(r2_rand3, 1e-12))

    if (
        rm3_r2_ret >= float(th3["nuisance_sink_min_retention_ratio"])
        and rm3_cos_ret >= float(th3["nuisance_sink_min_retention_ratio"])
        and only3_r2_ratio < float(th3["nuisance_sink_top3_only_max_r2_ratio"])
    ):
        outlier_diagnosis = "MODEL_PRIVATE_NUISANCE_SINKS"
    elif drop_vs_rand3 > float(th3["universal_key_drop_vs_rand3_min"]):
        outlier_diagnosis = "UNIVERSAL_KEY_CARRIERS"
    else:
        outlier_diagnosis = "MIXED_PARTIAL_OVERLAP"

    base_key_exists = (r2_raw - r2_shuf) >= float(th3["base_min_r2_margin_vs_shuf"])
    had_inv_ok = (
        had_r2_diff <= float(th3["had163_fp32_r2_invariance_max_diff"])
        and had_cos_diff <= float(th3["had163_fp32_cos_invariance_max_diff"])
    )
    had_disp_ok = (
        kurt_red_a >= float(th3["had163_kurtosis_reduction_min"])
        and kurt_red_b >= float(th3["had163_kurtosis_reduction_min"])
        and top3_red_a >= float(th3["had163_top3_energy_reduction_min"])
        and top3_red_b >= float(th3["had163_top3_energy_reduction_min"])
    )
    cos_rtn3 = h3_arms_summary["O2_rtn_3bit"]["cos_centered_mean"]
    cos_had3 = h3_arms_summary["O2_had163_3bit"]["cos_centered_mean"]
    cos_gdual3 = h3_arms_summary["O3_gdual_3bit"]["cos_centered_mean"]
    ret_had3 = clean_float(cos_had3 / max(cos_raw_c, 1e-12))
    ret_gdual3 = clean_float(cos_gdual3 / max(cos_raw_c, 1e-12))
    compiled_3bit_ok = (
        ret_had3 >= float(th3["compiled_3bit_min_cos_retention"])
        and ret_gdual3 >= float(th3["compiled_3bit_min_cos_retention"])
        and cos_gdual3 >= cos_rtn3 - 1e-6
        and cos_had3 >= cos_rtn3 - 1e-6
    )

    if not base_key_exists or not had_inv_ok or not had_disp_ok:
        h3_verdict = "FALSIFIED"
    elif outlier_diagnosis == "MODEL_PRIVATE_NUISANCE_SINKS" and compiled_3bit_ok:
        h3_verdict = "CONFIRMED"
    else:
        h3_verdict = "PARTIAL/FRAGILE"

    out: dict[str, Any] = {
        "schema": "platonic_wsp_interp_empirical.v1",
        "study_id": prereg["study_id"],
        "date_utc": prereg["date_utc"],
        "compute_audit": {
            "spend_usd": 0,
            "gpu_used": False,
            "hf_hub_offline": True,
            "sequential_one_model_at_a_time": True,
            "legacy_models_dropped": True,
            "family_a_meta": meta_a,
            "family_b_meta": meta_b,
        },
        "h_pk_interp_1": h1,
        "h_pk_interp_2": {
            "hypothesis_id": "H-PK-INTERP-2",
            "verdict": h2_verdict,
            "subclaim_2a_alignment_shift_pass": sub2a_pass,
            "subclaim_2b_subspace_concentration_pass": sub2b_pass,
            "probe_layer_arms": h2_probe_summary,
            "edit_layer_arms": h2_edit_summary,
            "double_unseen32_arms": h2_unseen_summary,
            "delta_r2_m2s_vs_base": delta_r2_m2s,
            "delta_r2_shuf_vs_base": delta_r2_shuf,
            "delta_r2_m2s_minus_shuf": delta_r2_margin,
            "delta_cos_m2s_vs_base": delta_cos_m2s,
            "delta_cos_shuf_vs_base": delta_cos_shuf,
            "delta_cos_m2s_minus_shuf": delta_cos_margin,
            "subspace_concentration": subspace_conc,
            "edit_partition": {"edit_train": edit_tr, "edit_cal": edit_ca, "unseen_eval": unseen_ev},
            "eval_splits": split_records,
        },
        "h_pk_interp_3": {
            "hypothesis_id": "H-PK-INTERP-3",
            "verdict": h3_verdict,
            "outlier_diagnosis": outlier_diagnosis,
            "base_key_exists": base_key_exists,
            "had163_invariance_ok": had_inv_ok,
            "had163_dispersion_ok": had_disp_ok,
            "compiled_3bit_ok": compiled_3bit_ok,
            "arms": h3_arms_summary,
            "diagnostics": {
                "base_minus_shuf_r2": clean_float(r2_raw - r2_shuf),
                "top3_removed_r2_retention": rm3_r2_ret,
                "top3_removed_cos_retention": rm3_cos_ret,
                "top3_only_r2_ratio": only3_r2_ratio,
                "top3_drop_vs_rand3": drop_vs_rand3,
                "had163_fp32_r2_abs_diff": had_r2_diff,
                "had163_fp32_cos_abs_diff": had_cos_diff,
                "gemma4_kurtosis_reduction": kurt_red_a,
                "qwen35_kurtosis_reduction": kurt_red_b,
                "gemma4_top3_energy_reduction": top3_red_a,
                "qwen35_top3_energy_reduction": top3_red_b,
                "had163_3bit_cos_retention": ret_had3,
                "gdual_3bit_cos_retention": ret_gdual3,
            },
            "outlier_geometry": {
                "gemma4_raw": geom_a_raw,
                "gemma4_had163": geom_a_had,
                "qwen35_raw": geom_b_raw,
                "qwen35_had163": geom_b_had,
            },
        },
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    out_path = study_dir / "artifacts" / "empirical_results.json"
    _write_json_atomic(out_path, out)
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-PLATONIC-WSP-INTERP-V1 Runner")
    parser.add_argument(
        "--phase",
        required=True,
        choices=["synthetic", "selftest-streaming", "gemma4", "qwen35", "combine"],
    )
    parser.add_argument(
        "--study-dir",
        default=str(pathlib.Path(__file__).resolve().parent),
    )
    parser.add_argument(
        "--stage-dir",
        default=str(pathlib.Path.home() / "Projects" / "expedition" / "scratch" / "platonic_wsp_interp_tmp"),
    )
    args = parser.parse_args()
    study_dir = pathlib.Path(args.study_dir).resolve()
    stage_dir = pathlib.Path(args.stage_dir).resolve()
    prereg = json.loads(_read_regular_bytes(study_dir / "prereg_platonic_wsp_interp_v1.json").decode("utf-8"))

    if args.phase == "synthetic":
        res = run_h1_synthetic(prereg["h_pk_interp_1"])
        _write_json_atomic(study_dir / "artifacts" / "synthetic_h1.json", res)
        print(canonical_json_bytes({"phase": "synthetic", "verdict": res["verdict"], "payload_sha256": res["payload_sha256"]}).decode("utf-8"))
        return 0
    if args.phase == "selftest-streaming":
        res = run_selftest_streaming()
        print(canonical_json_bytes(res).decode("utf-8"))
        return 0
    if args.phase == "gemma4":
        res = run_frontier_model_phase("family_a", prereg, stage_dir)
        print(canonical_json_bytes({"phase": "gemma4", "rss_peak_mib": res["rss_peak_mib"], "payload_sha256": res["payload_sha256"]}).decode("utf-8"))
        return 0
    if args.phase == "qwen35":
        res = run_frontier_model_phase("family_b", prereg, stage_dir)
        print(canonical_json_bytes({"phase": "qwen35", "rss_peak_mib": res["rss_peak_mib"], "payload_sha256": res["payload_sha256"]}).decode("utf-8"))
        return 0
    if args.phase == "combine":
        res = run_combine_phase(prereg, study_dir, stage_dir)
        print(canonical_json_bytes({
            "phase": "combine",
            "h1": res["h_pk_interp_1"]["verdict"],
            "h2": res["h_pk_interp_2"]["verdict"],
            "h3": res["h_pk_interp_3"]["verdict"],
            "payload_sha256": res["payload_sha256"],
        }).decode("utf-8"))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
