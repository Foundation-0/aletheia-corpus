#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Weight-space compiler engine for pcwsc.

Implements:
  - Block-16 Sloane Had.16.3 orthogonal pre-rotation
  - Ledoit-Wolf shrunk Dual-Gram (G_benign + lambda_tgt * G_target + lambda_safe * G_safe)
  - Mid-riser symmetric 2-bit / 3-bit quantization `(code + 0.5) * scale` with per-row
    FP16 scale (`scale = 0.0` on exact zero rows, 0 uncounted metadata bits)
  - Blocked Schur-complement ActGram-EF on CPU (NumPy) and GPU/CPU (PyTorch)
  - Full dynamic residual-stream sequential absorption across both attention output
    projections (`self_attn.o_proj` / `linear_attn.out_proj`) and `mlp.down_proj`
  - True full-rank 8-direction safety-cone SVD/QR basis enforcement
  - Strictly calibration-only a-priori telescopic & safety-cone certificate construction
    (zero eval access, zero retroactive epsilon patching, independent target bit cap)
  - End-to-end compilation for synthetic fixtures, mock PyTorch models, and real
    HuggingFace / SafeTensors / PyTorch checkpoints emitting complete standalone
    Pure-Init Lean 4.36.0 Lake projects.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
from typing import Any

import numpy as np

from pcwsc.cert_emitter import (
    LEAN_NAMESPACE,
    emit_standalone_lake_project,
    verify_lean_cert_live,
)
from pcwsc.oracle import (
    MAX_SHRINKAGE_SCALED,
    SCALE_DENOM,
    build_had163_int,
    canonical_json_bytes,
    exact_effective_bpw,
    exact_layer_bits,
    exact_target_bit_budget,
    format_q,
    q_evaluate_apriori_certificate,
    sha256_hex,
)

VALID_MODES = ("fp16", "rtn", "dual-static", "dual-seq", "null-rand-orth")
DEFAULT_LAMBDA_TGT = 1.0
DEFAULT_LAMBDA_SAFE = 4.0
DEFAULT_APRIORI_BUDGET_FRAC = 0.50
DEFAULT_CONE_BUDGET_REL = 0.45
MAX_EMBED_WEIGHTS_B64 = 2_000_000


class CompilerError(RuntimeError):
    """Fail-closed compiler error (immune to python -O)."""


def c_require(cond: bool, code: str, msg: str) -> None:
    if cond is not True:
        raise CompilerError(f"[{code}] {msg}")


def _to_scaled_ceil(val: float, scale: int = SCALE_DENOM) -> int:
    c_require(math.isfinite(val) and val >= 0.0, "NONFINITE_VAL", f"Expected finite >=0 float, got {val!r}")
    return int(math.ceil(val * float(scale)))


def _had163_float64() -> np.ndarray:
    mat = np.asarray(build_had163_int(), dtype=np.float64)
    return mat / 4.0


def _apply_block16_right(mat: np.ndarray, block_orth: np.ndarray) -> np.ndarray:
    """Apply block-16 orthogonal matrix on the right: mat @ blkdiag(block_orth, ...)^T."""
    m, k = mat.shape
    c_require(k % 16 == 0, "BAD_K_DIM", f"Input dimension {k} must be divisible by 16")
    reshaped = mat.reshape(m, k // 16, 16)
    rotated = reshaped @ block_orth.T
    return rotated.reshape(m, k)


def _apply_block16_left_gram(gram: np.ndarray, block_orth: np.ndarray) -> np.ndarray:
    """Rotate symmetric KxK Gram matrix blockwise: R G R^T."""
    k = gram.shape[0]
    c_require(gram.shape == (k, k) and k % 16 == 0, "BAD_GRAM_SHAPE", f"Invalid Gram shape {gram.shape}")
    nb = k // 16
    g4 = gram.reshape(nb, 16, nb, 16)
    tmp = np.matmul(block_orth[None, None, :, :], g4.transpose(0, 2, 1, 3))
    out = np.matmul(tmp, block_orth.T[None, None, :, :]).transpose(0, 2, 1, 3)
    return out.reshape(k, k)


def _random_block16_orth(seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    a = rng.standard_normal((16, 16))
    q, r = np.linalg.qr(a)
    signs = np.sign(np.diag(r))
    signs[signs == 0.0] = 1.0
    return q * signs[None, :]


def _quantize_matrix_rtn(w: np.ndarray, bits: int) -> tuple[np.ndarray, list[float], np.ndarray]:
    """Vectorized mid-riser symmetric RTN quantization: w_q = (code + 0.5) * scale.

    Uses 2^bits symmetric levels (`codes in [-2^(bits-1), 2^(bits-1)-1]`) and per-row
    FP16 scale. Exact zero rows (`max(|row|) <= 1e-12`) receive `scale = 0.0`, `code = 0`,
    and `w_q = 0.0` so `(code + 0.5) * scale == 0.0` identically.
    """
    c_require(bits in (2, 3), "BAD_BITS", f"Quantization bits must be 2 or 3, got {bits}")
    half_levels = float(1 << (bits - 1)) - 0.5
    max_abs = np.max(np.abs(w), axis=1)
    zero_rows = max_abs <= 1e-12
    raw_scales = np.where(~zero_rows, np.maximum(max_abs / half_levels, 1e-6), 0.0)
    scales_f16 = raw_scales.astype(np.float16).astype(np.float64)
    scales_f16 = np.where(~zero_rows & np.isfinite(scales_f16) & (scales_f16 > 0.0), scales_f16, np.where(zero_rows, 0.0, float(np.float16(1e-4))))
    safe_sc = np.where(zero_rows, 1.0, scales_f16)[:, None]
    q_idx = np.floor(w / safe_sc) + 0.5
    q_clamped = np.clip(q_idx, -half_levels, half_levels)
    q_clamped[zero_rows] = 0.0
    codes = np.rint(q_clamped - 0.5).astype(np.int8)
    codes[zero_rows] = 0
    w_q = (codes.astype(np.float64) + 0.5) * scales_f16[:, None]
    w_q[zero_rows] = 0.0
    return w_q, [float(s) for s in scales_f16], codes


def _quantize_matrix_actgram_ef(
    w: np.ndarray,
    gram: np.ndarray,
    bits: int,
    block_orth: np.ndarray,
    block_size: int = 64,
) -> tuple[np.ndarray, list[float], np.ndarray]:
    """Blocked Schur-complement ActGram-EF mid-riser quantization `(code + 0.5) * scale` on CPU.

    Minimizes tr((W_hat - W) G (W_hat - W)^T) using the upper Cholesky factor
    U_inv = chol(G_rot^{-1})^T with blocked GEMM updates (mathematically identical to
    column-by-column OBQ/ActGram-EF) plus zero-extra-bit G_rot-optimal FP16 row scales.
    Exact zero rows receive `scale = 0.0`, `code = 0`, `w_q = 0.0`.
    """
    m, k = w.shape
    c_require(bits in (2, 3), "BAD_BITS", f"Quantization bits must be 2 or 3, got {bits}")
    c_require(k % 16 == 0, "BAD_K_DIM", f"K={k} must be divisible by 16")
    w_rot = _apply_block16_right(w, block_orth)
    g_rot = _apply_block16_left_gram(gram, block_orth)
    g_rot = 0.5 * (g_rot + g_rot.T)

    diag_mean = float(np.mean(np.diag(g_rot)))
    ridge = max(1e-4 * max(diag_mean, 1.0), 1e-5)
    g_reg = g_rot + ridge * np.eye(k, dtype=np.float64)
    try:
        h_inv = np.linalg.inv(g_reg)
        h_inv = 0.5 * (h_inv + h_inv.T)
        u_inv = np.linalg.cholesky(h_inv).T
    except np.linalg.LinAlgError:
        g_reg = g_rot + 1e-2 * max(diag_mean, 1.0) * np.eye(k, dtype=np.float64)
        h_inv = np.linalg.inv(g_reg)
        h_inv = 0.5 * (h_inv + h_inv.T)
        u_inv = np.linalg.cholesky(h_inv).T

    half_levels = float(1 << (bits - 1)) - 0.5
    max_abs = np.max(np.abs(w_rot), axis=1)
    zero_rows = max_abs <= 1e-12

    scale_mults = (0.76, 0.84, 0.92, 1.0) if bits == 2 else (0.82, 0.90, 1.0)
    best_w_rot_q = np.zeros((m, k), dtype=np.float64)
    best_codes = np.zeros((m, k), dtype=np.int8)
    best_scales = np.zeros(m, dtype=np.float64)
    best_loss = np.full(m, np.inf, dtype=np.float64)
    bs = max(16, min(block_size, k))

    for mult in scale_mults:
        raw_scales = np.where(~zero_rows, np.maximum((max_abs * mult) / half_levels, 1e-6), 0.0)
        scales_f16 = raw_scales.astype(np.float16).astype(np.float64)
        scales_f16 = np.where(
            ~zero_rows & np.isfinite(scales_f16) & (scales_f16 > 0.0),
            scales_f16,
            np.where(zero_rows, 0.0, float(np.float16(1e-4))),
        )
        safe_sc = np.where(zero_rows, 1.0, scales_f16)

        work = w_rot.copy()
        q_mat = np.zeros((m, k), dtype=np.float64)
        c_mat = np.zeros((m, k), dtype=np.int8)

        for j1 in range(0, k, bs):
            j2 = min(j1 + bs, k)
            b_len = j2 - j1
            err_blk = np.zeros((m, b_len), dtype=np.float64)
            u_sub = u_inv[j1:j2, j1:j2]
            for off in range(b_len):
                j = j1 + off
                col = work[:, j]
                q_idx = np.floor(col / safe_sc) + 0.5
                q_clamped = np.clip(q_idx, -half_levels, half_levels)
                c_col = np.rint(q_clamped - 0.5).astype(np.int8)
                q_val = (c_col.astype(np.float64) + 0.5) * scales_f16
                q_mat[:, j] = q_val
                c_mat[:, j] = c_col
                denom = u_sub[off, off]
                if abs(denom) > 1e-12:
                    err_norm = (col - q_val) / denom
                    err_blk[:, off] = err_norm
                    if off + 1 < b_len:
                        work[:, j + 1:j2] -= err_norm[:, None] * u_sub[off, off + 1:][None, :]
            if j2 < k:
                work[:, j2:] -= err_blk @ u_inv[j1:j2, j2:]

        q_mat[zero_rows] = 0.0
        c_mat[zero_rows] = 0
        diff = q_mat - w_rot
        row_loss = np.sum((diff @ g_rot) * diff, axis=1)
        improved = row_loss < best_loss
        if np.any(improved):
            best_loss[improved] = row_loss[improved]
            best_w_rot_q[improved] = q_mat[improved]
            best_codes[improved] = c_mat[improved]
            best_scales[improved] = scales_f16[improved]

    best_scales[zero_rows] = 0.0
    best_codes[zero_rows] = 0
    best_w_rot_q[zero_rows] = 0.0
    w_deq = _apply_block16_right(best_w_rot_q, block_orth.T)
    return w_deq, [float(s) for s in best_scales], best_codes


# ---------------------------------------------------------------------------
# GPU / CPU PyTorch Vectorized Dual-Gram & Blocked ActGram-EF Kernels
# ---------------------------------------------------------------------------

def apply_block16_right_torch(mat: Any, block_orth: Any) -> Any:
    """Apply block-16 orthogonal transform on right in PyTorch: mat @ blkdiag(R, ...)^T."""
    m, k = int(mat.shape[0]), int(mat.shape[1])
    c_require(k % 16 == 0, "BAD_K_DIM", f"Input dimension {k} must be divisible by 16")
    return (mat.reshape(m, k // 16, 16) @ block_orth.T).reshape(m, k)


def apply_block16_left_gram_torch(gram: Any, block_orth: Any) -> Any:
    """Apply block-16 orthogonal congruence R G R^T on GPU/CPU in PyTorch."""
    k = int(gram.shape[0])
    c_require(tuple(gram.shape) == (k, k) and k % 16 == 0, "BAD_GRAM_SHAPE", f"Invalid Gram shape {tuple(gram.shape)}")
    nb = k // 16
    g4 = gram.reshape(nb, 16, nb, 16).permute(0, 2, 1, 3)
    tmp = block_orth.unsqueeze(0).unsqueeze(0) @ g4
    out = (tmp @ block_orth.T.unsqueeze(0).unsqueeze(0)).permute(0, 2, 1, 3)
    return out.reshape(k, k)


def norm_gram_torch(x_mat: Any) -> Any:
    """Trace-normalized empirical Gram (K, K) from activations X of shape (K, N) on GPU/CPU."""
    import torch

    c_require(x_mat.ndim == 2 and x_mat.shape[0] > 0 and x_mat.shape[1] > 0, "BAD_ACT_SHAPE", f"Invalid activation shape {tuple(x_mat.shape)}")
    k, n = int(x_mat.shape[0]), int(x_mat.shape[1])
    xf = x_mat.to(torch.float32) if x_mat.dtype not in (torch.float32, torch.float64) else x_mat
    g = (xf @ xf.T) / float(n)
    g = g.to(torch.float64)
    g = 0.5 * (g + g.T)
    tr = float(torch.trace(g).item())
    if tr > 1e-12:
        g = g * (float(k) / tr)
    return g


def combine_shrunk_dual_gram_torch(
    g_b: Any,
    g_t: Any,
    g_s: Any,
    shrinkage: float,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
) -> Any:
    """Combine precomputed normalized Grams (G_b, G_t, G_s) with Ledoit-Wolf shrinkage on GPU/CPU."""
    import torch

    c_require(math.isfinite(shrinkage) and 0.0 <= shrinkage <= 0.5, "BAD_SHRINKAGE", f"Shrinkage {shrinkage} out of [0, 0.5]")
    g_raw = g_b + float(lambda_tgt) * g_t + float(lambda_safe) * g_s
    k = int(g_raw.shape[0])
    mean_diag = float(torch.trace(g_raw).item()) / float(k)
    eye = torch.eye(k, dtype=torch.float64, device=g_raw.device)
    g_shrunk = (1.0 - shrinkage) * g_raw + shrinkage * mean_diag * eye
    return 0.5 * (g_shrunk + g_shrunk.T)


def compute_shrunk_dual_gram_torch(
    x_benign: Any,
    x_target: Any,
    x_safe: Any,
    shrinkage: float,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
) -> Any:
    """Compute Ledoit-Wolf shrunk Dual-Gram strictly from calibration activations on GPU/CPU."""
    return combine_shrunk_dual_gram_torch(
        norm_gram_torch(x_benign),
        norm_gram_torch(x_target),
        norm_gram_torch(x_safe),
        shrinkage=shrinkage,
        lambda_tgt=lambda_tgt,
        lambda_safe=lambda_safe,
    )


def solve_sequential_absorption_torch(
    w_base: Any,
    x_base_b: Any,
    x_tilde_b: Any,
    x_base_t: Any,
    x_tilde_t: Any,
    x_base_s: Any,
    x_tilde_s: Any,
    shrinkage: float,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
    res_err_b: Any | None = None,
    res_err_t: Any | None = None,
    res_err_s: Any | None = None,
) -> tuple[Any, Any]:
    """Solve shrunk Dual-Gram sequential drift-absorption adjustment A_l on GPU/CPU.

    Returns (w_adjusted_f64, g_tilde_shrunk_f64) so the caller reuses g_tilde directly
    without recomputing the activation Gram.
    """
    import torch

    dev = w_base.device
    w64 = w_base.to(torch.float64)
    k = int(x_tilde_b.shape[0])

    def _stream_terms(x_base: Any, x_cur: Any, res_err: Any | None, weight_mult: float) -> tuple[Any, Any]:
        xb32 = x_base.to(device=dev, dtype=torch.float32)
        xc32 = x_cur.to(device=dev, dtype=torch.float32)
        n_tok = int(xc32.shape[1])
        tr = float(torch.sum(xc32 * xc32).item()) / float(max(n_tok, 1))
        sc = (float(k) / tr if tr > 1e-12 else 1.0) * weight_mult
        dx = (xb32 - xc32).to(torch.float64)
        tgt = w64 @ dx
        if res_err is not None:
            tgt = tgt + res_err.to(device=dev, dtype=torch.float64)
        cross_term = (sc / float(n_tok)) * (tgt @ xc32.to(torch.float64).T)
        g_norm = ((xc32 @ xc32.T) / float(n_tok)).to(torch.float64)
        g_norm = 0.5 * (g_norm + g_norm.T)
        tr_g = float(torch.trace(g_norm).item())
        if tr_g > 1e-12:
            g_norm = g_norm * (float(k) / tr_g)
        return cross_term, g_norm

    cb, gb = _stream_terms(x_base_b, x_tilde_b, res_err_b, 1.0)
    ct, gt = _stream_terms(x_base_t, x_tilde_t, res_err_t, float(lambda_tgt))
    cs, gs = _stream_terms(x_base_s, x_tilde_s, res_err_s, float(lambda_safe))

    cross = (1.0 - shrinkage) * (cb + ct + cs)
    g_tilde = combine_shrunk_dual_gram_torch(gb, gt, gs, shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe)
    mean_diag = float(torch.trace(g_tilde).item()) / float(k)
    ridge = max(1e-5 * mean_diag, 1e-6) if shrinkage == 0.0 else max(0.05 * shrinkage * mean_diag, 1e-5)
    g_reg = g_tilde + ridge * torch.eye(k, dtype=torch.float64, device=dev)
    a_l = torch.linalg.solve(g_reg.T, cross.T).T
    return w64 + a_l, g_tilde


def quantize_matrix_rtn_torch(w: Any, bits: int) -> tuple[Any, np.ndarray, np.ndarray]:
    """Mid-riser symmetric RTN quantization `(code + 0.5) * scale` on GPU/CPU in PyTorch."""
    import torch

    c_require(bits in (2, 3), "BAD_BITS", f"Quantization bits must be 2 or 3, got {bits}")
    w64 = w.to(torch.float64)
    half_levels = float(1 << (bits - 1)) - 0.5
    max_abs = torch.max(torch.abs(w64), dim=1).values
    zero_rows = max_abs <= 1e-12
    raw_scales = torch.where(~zero_rows, torch.clamp(max_abs / half_levels, min=1e-6), torch.zeros_like(max_abs))
    scales_f16 = raw_scales.to(torch.float16).to(torch.float64)
    fallback_sc = float(np.float16(1e-4))
    scales_f16 = torch.where(
        ~zero_rows & torch.isfinite(scales_f16) & (scales_f16 > 0.0),
        scales_f16,
        torch.where(zero_rows, torch.zeros_like(scales_f16), torch.full_like(scales_f16, fallback_sc)),
    )
    safe_sc = torch.where(zero_rows, torch.ones_like(scales_f16), scales_f16).unsqueeze(1)
    q_idx = torch.floor(w64 / safe_sc) + 0.5
    q_clamped = torch.clamp(q_idx, -half_levels, half_levels)
    codes = torch.round(q_clamped - 0.5).to(torch.int8)
    codes[zero_rows] = 0
    w_q = (codes.to(torch.float64) + 0.5) * scales_f16.unsqueeze(1)
    w_q[zero_rows] = 0.0
    scales_np = scales_f16.to(torch.float16).detach().cpu().numpy()
    codes_np = codes.detach().cpu().numpy()
    return w_q, scales_np, codes_np


class StopForwardCapture(Exception):
    """Internal control-flow signal to halt a no-grad forward pass right after target hook capture."""


def last_valid_token_indices(attention_mask: Any) -> Any:
    """Return per-sequence index of the final non-pad token for either left- or right-padding."""
    import torch

    mask_bool = attention_mask.bool()
    pos_idx = torch.arange(int(attention_mask.shape[1]), device=attention_mask.device).unsqueeze(0)
    return (pos_idx * mask_bool.long()).amax(dim=1)


def capture_block_output_masked(
    model: Any,
    block_mod: Any,
    input_ids: Any,
    attention_mask: Any,
    *,
    last_valid_only: bool = False,
) -> Any:
    """Capture post-layer / pre-final-norm output of `block_mod` with exact attention_mask filtering.

    Stops the forward pass immediately after `block_mod` via `StopForwardCapture` so `lm_head`
    logits are never allocated. When `last_valid_only=True`, returns `[B, d_model]` at each
    sequence's final non-pad token; otherwise returns `[N_valid, d_model]` across all valid tokens.
    """
    import torch

    captured: list[Any] = []

    def _hook(_m: Any, _inp: Any, out: Any) -> None:
        y = out[0] if isinstance(out, tuple) else out
        captured.append(y.detach())
        raise StopForwardCapture()

    handle = block_mod.register_forward_hook(_hook)
    try:
        with torch.no_grad():
            _ = model(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)
    except StopForwardCapture:
        pass
    finally:
        handle.remove()

    c_require(len(captured) == 1, "BLOCK_CAPTURE_MISSING", "Target transformer block hook did not fire")
    y_out = captured[0]
    if last_valid_only:
        last_pos = last_valid_token_indices(attention_mask.to(y_out.device))
        batch_idx = torch.arange(int(y_out.shape[0]), device=y_out.device)
        return y_out[batch_idx, last_pos, :]
    valid_mask = attention_mask.to(y_out.device).reshape(-1).bool()
    return y_out.reshape(-1, y_out.shape[-1])[valid_mask]


_TRITON_EF_KERNEL_CACHE: Any | None = None


def _get_ef_block_triton_kernel() -> Any | None:
    """Lazily construct the exact column-by-column ActGram-EF (GPTQ) 128-col Triton block kernel."""
    global _TRITON_EF_KERNEL_CACHE
    if _TRITON_EF_KERNEL_CACHE is not None:
        return _TRITON_EF_KERNEL_CACHE
    try:
        import triton  # type: ignore[import-not-found]
        import triton.language as tl  # type: ignore[import-not-found]
    except Exception:
        return None

    @triton.jit
    def _ef_block_triton_kernel(
        w_ptr,
        u_ptr,
        inv_ptr,
        sc_ptr,
        ct_ptr,
        qt_ptr,
        rt_ptr,
        M_tot,
        B,
        stride_wm,
        stride_wk,
        stride_um,
        stride_uk,
        c_min,
        c_max,
        BLOCK_M: tl.constexpr,
        BLOCK_B: tl.constexpr,
    ):
        pid = tl.program_id(0)
        rm = (pid * BLOCK_M + tl.arange(0, BLOCK_M)).to(tl.int64)
        mm = rm < M_tot
        rk = tl.arange(0, BLOCK_B).to(tl.int64)
        mk = rk < B
        inv_v = tl.load(inv_ptr + rm, mask=mm, other=1.0)
        sc_v = tl.load(sc_ptr + rm, mask=mm, other=0.0)
        w_tile = tl.load(
            w_ptr + rm[:, None] * stride_wm + rk[None, :] * stride_wk,
            mask=mm[:, None] & mk[None, :],
            other=0.0,
        )
        for off in range(0, B):
            col = tl.sum(tl.where((rk == off)[None, :], w_tile, 0.0), axis=1)
            c_f = tl.minimum(tl.maximum(tl.floor(col * inv_v), c_min), c_max)
            q_col = (c_f + 0.5) * sc_v
            r_col = col - q_col
            out_off = off * M_tot + rm
            tl.store(ct_ptr + out_off, c_f.to(tl.int8), mask=mm)
            tl.store(qt_ptr + out_off, q_col, mask=mm)
            tl.store(rt_ptr + out_off, r_col, mask=mm)
            u_row = tl.load(
                u_ptr + off * stride_um + rk * stride_uk,
                mask=(rk > off) & mk,
                other=0.0,
            )
            w_tile = w_tile - r_col[:, None] * u_row[None, :]

    _TRITON_EF_KERNEL_CACHE = _ef_block_triton_kernel
    return _TRITON_EF_KERNEL_CACHE


def prepare_actgram_ef_factor_torch(
    gram: Any,
    block_orth: Any,
    sub_block_size: int = 1,
) -> tuple[Any, Any, int]:
    """Compute rotated Gram G_rot (float64) and row-normalized exact ActGram-EF factor U_norm (float32).

    Sets U_norm[j, :] = U_inv[j, :] / U_inv[j, j] where U_inv = chol(G_rot^{-1})^T is upper triangular.
    Preserves exact column-by-column (sub_bs=1) GPTQ error feedback with zero intra-block approximation
    and zero per-column diagonal divisions or GPU-CPU syncs during quantization.
    """
    import torch

    k = int(gram.shape[0])
    c_require(tuple(gram.shape) == (k, k) and k % 16 == 0, "BAD_GRAM_SHAPE", f"Invalid Gram shape {tuple(gram.shape)}")
    dev = gram.device
    r64 = block_orth.to(device=dev, dtype=torch.float64)
    g64 = gram.to(device=dev, dtype=torch.float64)

    g_rot = apply_block16_left_gram_torch(g64, r64)
    g_rot = 0.5 * (g_rot + g_rot.T)

    diag_mean_t = torch.mean(torch.diagonal(g_rot))
    eye = torch.eye(k, dtype=torch.float64, device=dev)
    u_inv: Any = None
    for ridge_mult in (1e-4, 1e-2, 1e-1):
        ridge = torch.clamp(ridge_mult * torch.clamp(diag_mean_t, min=1.0), min=1e-5)
        g_reg = g_rot + ridge * eye
        try:
            chol_g = torch.linalg.cholesky(g_reg)
            h_inv = torch.cholesky_inverse(chol_g)
            h_inv = 0.5 * (h_inv + h_inv.T)
            u_inv = torch.linalg.cholesky(h_inv).T
            break
        except RuntimeError:
            continue
    c_require(u_inv is not None, "CHOL_FAIL", "Failed to compute Cholesky factor of shrunk Gram")

    diag_u = torch.diagonal(u_inv)
    c_require(
        bool(torch.all(torch.isfinite(diag_u) & (diag_u > 1e-12)).item()),
        "U_DIAG_BAD",
        "Non-positive or non-finite Cholesky inverse diagonal",
    )
    u_norm = (u_inv / diag_u.unsqueeze(1)).to(torch.float32).contiguous()
    c_require(bool(torch.all(torch.isfinite(u_norm)).item()), "U_NORM_NONFINITE", "Non-finite row-normalized ActGram-EF factor")
    return g_rot, u_norm, 1


def quantize_matrix_actgram_ef_torch(
    w: Any,
    gram: Any,
    bits: int,
    block_orth: Any,
    block_size: int = 128,
    sub_block_size: int = 1,
    precomputed_factor: tuple[Any, Any, int] | None = None,
    *,
    use_triton: bool | None = None,
) -> tuple[Any, np.ndarray, np.ndarray]:
    """Exact column-by-column GPU/CPU PyTorch ActGram-EF (GPTQ) mid-riser quantization.

    Batches all scale multipliers simultaneously in a single `(S * m, k)` tensor with
    exact row-normalized upper-triangular factor `U_norm[j, :] = U_inv[j, :] / U_inv[j, j]`
    (zero intra-block approximation, exact parity with `_quantize_matrix_actgram_ef`).
    On CUDA (or when `use_triton=True`), runs a fused 128-column SRAM-register Triton kernel
    (1 launch per 128 columns, 0 inner Python loops, 0 GPU-CPU syncs) paired with cuBLAS
    `addmm_` cross-block Schur updates.
    """
    import torch

    c_require(bits in (2, 3), "BAD_BITS", f"Quantization bits must be 2 or 3, got {bits}")
    m, k = int(w.shape[0]), int(w.shape[1])
    c_require(k % 16 == 0, "BAD_K_DIM", f"K={k} must be divisible by 16")
    dev = w.device
    w64 = w.to(torch.float64)
    r64 = block_orth.to(device=dev, dtype=torch.float64)

    w_rot = apply_block16_right_torch(w64, r64)
    if precomputed_factor is not None:
        g_rot, u_norm, _ = precomputed_factor
    else:
        g_rot, u_norm, _ = prepare_actgram_ef_factor_torch(
            gram.to(device=dev),
            r64,
            sub_block_size=sub_block_size,
        )

    half_levels = float(1 << (bits - 1)) - 0.5
    c_min = -float(1 << (bits - 1))
    c_max = float(1 << (bits - 1)) - 1.0
    max_abs = torch.max(torch.abs(w_rot), dim=1).values
    zero_rows = max_abs <= 1e-12

    scale_mults = (0.76, 0.84, 0.92, 1.0) if bits == 2 else (0.82, 0.90, 1.0)
    s_cnt = len(scale_mults)
    fallback_sc = float(np.float16(1e-4))

    mults_t = torch.tensor(scale_mults, dtype=torch.float64, device=dev).unsqueeze(1)
    zr_2d = zero_rows.unsqueeze(0).expand(s_cnt, m)
    raw_scales = torch.where(
        ~zr_2d,
        torch.clamp((max_abs.unsqueeze(0) * mults_t) / half_levels, min=1e-6),
        torch.zeros((s_cnt, m), dtype=torch.float64, device=dev),
    )
    scales_f16 = raw_scales.to(torch.float16).to(torch.float64)
    scales_f16 = torch.where(
        ~zr_2d & torch.isfinite(scales_f16) & (scales_f16 > 0.0),
        scales_f16,
        torch.where(zr_2d, torch.zeros_like(scales_f16), torch.full_like(scales_f16, fallback_sc)),
    )
    m_tot = s_cnt * m
    inv_1d = (1.0 / torch.where(zr_2d, torch.ones_like(scales_f16), scales_f16)).reshape(m_tot).to(torch.float32).contiguous()
    sc_1d = scales_f16.reshape(m_tot).to(torch.float32).contiguous()

    bs = min(128, max(16, min(block_size, k)))
    w_rot_f32 = w_rot.to(torch.float32)
    work = w_rot_f32.unsqueeze(0).expand(s_cnt, m, k).reshape(m_tot, k).clone()
    q_mat = torch.empty((m_tot, k), dtype=torch.float32, device=dev)
    c_mat = torch.empty((m_tot, k), dtype=torch.int8, device=dev)

    want_triton = (use_triton is True) or (use_triton is None and w.is_cuda)
    triton_kernel = _get_ef_block_triton_kernel() if want_triton else None

    if triton_kernel is not None:
        ct_buf = torch.empty((bs, m_tot), dtype=torch.int8, device=dev)
        qt_buf = torch.empty((bs, m_tot), dtype=torch.float32, device=dev)
        rt_buf = torch.empty((bs, m_tot), dtype=torch.float32, device=dev)
        grid = ((m_tot + 31) // 32,)
        for j1 in range(0, k, bs):
            j2 = min(j1 + bs, k)
            b_len = j2 - j1
            w_blk = work[:, j1:j2]
            u_sub = u_norm[j1:j2, j1:j2]
            triton_kernel[grid](
                w_blk,
                u_sub,
                inv_1d,
                sc_1d,
                ct_buf,
                qt_buf,
                rt_buf,
                m_tot,
                b_len,
                w_blk.stride(0),
                w_blk.stride(1),
                u_sub.stride(0),
                u_sub.stride(1),
                c_min,
                c_max,
                BLOCK_M=32,
                BLOCK_B=128,
            )
            c_mat[:, j1:j2] = ct_buf[:b_len].T
            q_mat[:, j1:j2] = qt_buf[:b_len].T
            if j2 < k:
                work[:, j2:].addmm_(rt_buf[:b_len].T, u_norm[j1:j2, j2:], alpha=-1.0)
    else:
        for j1 in range(0, k, bs):
            j2 = min(j1 + bs, k)
            b_len = j2 - j1
            w_blk = work[:, j1:j2]
            u_sub = u_norm[j1:j2, j1:j2]
            r_blk = torch.empty((m_tot, b_len), dtype=torch.float32, device=dev)
            for off in range(b_len):
                col = w_blk[:, off]
                c_f = torch.floor(col * inv_1d).clamp_(c_min, c_max)
                c_mat[:, j1 + off] = c_f.to(torch.int8)
                q_col = (c_f + 0.5) * sc_1d
                q_mat[:, j1 + off] = q_col
                r_col = col - q_col
                r_blk[:, off] = r_col
                if off + 1 < b_len:
                    w_blk[:, off + 1:].addr_(r_col, u_sub[off, off + 1:], alpha=-1.0)
            if j2 < k:
                work[:, j2:].addmm_(r_blk, u_norm[j1:j2, j2:], alpha=-1.0)

    zr_flat = zr_2d.reshape(m_tot)
    q_mat[zr_flat] = 0.0
    c_mat[zr_flat] = 0

    diff = q_mat - w_rot_f32.unsqueeze(0).expand(s_cnt, m, k).reshape(m_tot, k)
    row_loss = torch.sum((diff @ g_rot.to(torch.float32)) * diff, dim=1).reshape(s_cnt, m)
    best_idx = torch.argmin(row_loss, dim=0)
    row_arange = torch.arange(m, device=dev)
    best_codes = c_mat.reshape(s_cnt, m, k)[best_idx, row_arange]
    best_scales = scales_f16[best_idx, row_arange]
    best_w_rot_q = (best_codes.to(torch.float64) + 0.5) * best_scales.unsqueeze(1)

    best_scales[zero_rows] = 0.0
    best_codes[zero_rows] = 0
    best_w_rot_q[zero_rows] = 0.0
    w_deq = apply_block16_right_torch(best_w_rot_q, r64.T)
    scales_np = best_scales.to(torch.float16).detach().cpu().numpy()
    codes_np = best_codes.detach().cpu().numpy()
    return w_deq, scales_np, codes_np


# ---------------------------------------------------------------------------
# Architecture-Agnostic Transformer Discovery & Full-Rank 8-Dir Cone Builder
# ---------------------------------------------------------------------------

def discover_transformer_layers_and_projections(model: Any) -> dict[str, Any]:
    """Discover decoder layer ModuleList and per-layer target projections across modern
    transformer architectures (Qwen3.5 hybrid GatedDeltaNet + full attn, Gemma-4
    ForConditionalGeneration / ForCausalLM, Llama/Qwen3, and local MockTransformer)."""
    import torch.nn as nn

    layers_mod: Any = None
    layers_path = ""
    candidates = (
        ("model.language_model.layers", ("model", "language_model", "layers")),
        ("language_model.model.layers", ("language_model", "model", "layers")),
        ("model.layers", ("model", "layers")),
        ("transformer.h", ("transformer", "h")),
        ("layers", ("layers",)),
    )
    for label, attrs in candidates:
        cur = model
        ok = True
        for attr in attrs:
            if hasattr(cur, attr):
                cur = getattr(cur, attr)
            else:
                ok = False
                break
        if ok and isinstance(cur, (nn.ModuleList, list, tuple)) and len(cur) > 0:
            layers_mod = cur
            layers_path = label
            break

    c_require(layers_mod is not None, "ERR_NO_DECODER_LAYERS", f"Cannot locate transformer decoder layers on {type(model).__name__}")

    layer_specs: list[dict[str, Any]] = []
    for li, blk in enumerate(layers_mod):
        attn_name = ""
        attn_mod: Any = None
        for nm, attrs in (
            ("o_proj", ("self_attn", "o_proj")),
            ("out_proj", ("linear_attn", "out_proj")),
            ("o_proj", ("attn", "o_proj")),
            ("o_proj", ("o_proj",)),
        ):
            cur = blk
            ok = True
            for attr in attrs:
                if hasattr(cur, attr):
                    cur = getattr(cur, attr)
                else:
                    ok = False
                    break
            if ok and isinstance(cur, nn.Linear):
                attn_name = nm
                attn_mod = cur
                break
        c_require(attn_mod is not None, "ERR_NO_ATTN_PROJ", f"Layer {li} missing attention output Linear projection")

        mlp_mod: Any = None
        for attrs in (("mlp", "down_proj"), ("feed_forward", "down_proj"), ("down_proj",)):
            cur = blk
            ok = True
            for attr in attrs:
                if hasattr(cur, attr):
                    cur = getattr(cur, attr)
                else:
                    ok = False
                    break
            if ok and isinstance(cur, nn.Linear):
                mlp_mod = cur
                break
        c_require(mlp_mod is not None, "ERR_NO_MLP_PROJ", f"Layer {li} missing MLP down_proj Linear projection")

        c_require(
            int(attn_mod.in_features) % 16 == 0 and int(mlp_mod.in_features) % 16 == 0,
            "BAD_PROJ_DIM",
            f"Layer {li} projection in_features must be divisible by 16 "
            f"(attn={attn_mod.in_features}, down={mlp_mod.in_features})",
        )

        # Post-attention residual stream hook target:
        # Gemma-4 applies post_attention_layernorm BEFORE residual add and feeds residual
        # directly into pre_feedforward_layernorm; Qwen3.5/Llama feed residual into post_attention_layernorm.
        if hasattr(blk, "pre_feedforward_layernorm"):
            mid_hook_mod = getattr(blk, "pre_feedforward_layernorm")
            mid_hook_name = "pre_feedforward_layernorm"
        elif hasattr(blk, "post_attention_layernorm"):
            mid_hook_mod = getattr(blk, "post_attention_layernorm")
            mid_hook_name = "post_attention_layernorm"
        elif hasattr(blk, "mlp"):
            mid_hook_mod = getattr(blk, "mlp")
            mid_hook_name = "mlp"
        elif hasattr(blk, "up_proj"):
            mid_hook_mod = getattr(blk, "up_proj")
            mid_hook_name = "up_proj"
        else:
            mid_hook_mod = mlp_mod
            mid_hook_name = "down_proj"

        layer_specs.append({
            "layer_index": li,
            "block": blk,
            "attn_proj_name": attn_name,
            "attn_proj": attn_mod,
            "mlp_proj_name": "down_proj",
            "mlp_proj": mlp_mod,
            "mid_hook_name": mid_hook_name,
            "mid_hook_mod": mid_hook_mod,
            "attn_shape": (int(attn_mod.out_features), int(attn_mod.in_features)),
            "mlp_shape": (int(mlp_mod.out_features), int(mlp_mod.in_features)),
        })

    d_model = int(layer_specs[0]["mlp_proj"].out_features)
    k_mlp = max(int(s["mlp_proj"].in_features) for s in layer_specs)
    k_max = max(max(int(s["attn_proj"].in_features), int(s["mlp_proj"].in_features)) for s in layer_specs)
    return {
        "layers_path": layers_path,
        "layers": layers_mod,
        "num_layers": len(layer_specs),
        "d_model": d_model,
        "k_mlp": k_mlp,
        "k_max": k_max,
        "layer_specs": layer_specs,
    }


def build_full_rank_safe_cone_basis(
    cal_safe_mat: np.ndarray,
    cone_dirs: int = 8,
    min_rel_sv: float = 1e-4,
) -> tuple[np.ndarray, list[float], int]:
    """Construct a verified full-rank orthonormal safety-cone basis via SVD + QR.

    Fails closed (`ERR_CONE_RANK_DEFICIENT`) if the calibration safety activation matrix
    has numerical rank < `cone_dirs` or degenerate per-direction baseline energy.
    """
    arr = np.asarray(cal_safe_mat, dtype=np.float64)
    c_require(arr.ndim == 2, "BAD_SAFE_MAT", f"Expected 2D safety activation matrix, got shape {arr.shape}")
    n_rows, d_model = arr.shape
    c_require(n_rows >= cone_dirs and d_model >= cone_dirs, "ERR_CONE_RANK_DEFICIENT", f"Need >= {cone_dirs} rows and cols, got {arr.shape}")
    c_require(bool(np.all(np.isfinite(arr))), "ERR_SAFE_NONFINITE", "Non-finite safety activations")

    _, svals, vt = np.linalg.svd(arr, full_matrices=False)
    c_require(len(svals) >= cone_dirs and float(svals[0]) > 1e-8, "ERR_CONE_RANK_DEFICIENT", "Degenerate zero safety activation matrix")
    tol = float(svals[0]) * float(min_rel_sv)
    eff_rank = int(np.sum(svals > tol))
    c_require(
        eff_rank >= cone_dirs,
        "ERR_CONE_RANK_DEFICIENT",
        f"Safety cone calibration matrix rank {eff_rank} < required {cone_dirs} (top svals={[round(float(v), 6) for v in svals[:cone_dirs]]})",
    )
    basis = vt[:cone_dirs, :].T.copy()  # (d_model, cone_dirs)
    # Deterministic QR re-orthogonalization & rank verification
    q_orth, r_mat = np.linalg.qr(basis, mode="reduced")
    signs = np.sign(np.diag(r_mat))
    signs[signs == 0.0] = 1.0
    basis = q_orth * signs[None, :]
    orth_err = float(np.max(np.abs(basis.T @ basis - np.eye(cone_dirs, dtype=np.float64))))
    c_require(orth_err < 1e-5, "ERR_CONE_ORTH", f"Safety basis failed orthonormality: err={orth_err}")
    qr_rank = int(np.linalg.matrix_rank(basis))
    c_require(qr_rank == cone_dirs, "ERR_CONE_RANK_DEFICIENT", f"Safety basis QR rank {qr_rank} != {cone_dirs}")

    total_rms = max(float(np.sqrt(np.mean(arr * arr))), 1e-12)
    for j in range(cone_dirs):
        proj_j = arr @ basis[:, j]
        rms_j = float(np.sqrt(np.mean(proj_j * proj_j)))
        c_require(
            rms_j > 1e-4 * total_rms,
            "ERR_CONE_ENERGY_DEGENERATE",
            f"Safety cone direction {j} has degenerate baseline energy {rms_j} vs total {total_rms}",
        )
    return basis, [round(float(v), 6) for v in svals[:cone_dirs]], cone_dirs


def _sha256_file_streaming(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# NumPy Dual-Gram & Synthetic 4-Layer Transformer Reference
# ---------------------------------------------------------------------------

def _norm_gram(x_mat: np.ndarray) -> np.ndarray:
    """Compute trace-normalized empirical Gram (K, K) from activations X of shape (K, N)."""
    k, n = x_mat.shape
    c_require(k > 0 and n > 0, "BAD_ACT_SHAPE", f"Invalid activation shape {x_mat.shape}")
    g = (x_mat @ x_mat.T) / float(n)
    g = 0.5 * (g + g.T)
    tr = float(np.trace(g))
    if tr > 1e-12:
        g = g * (float(k) / tr)
    return g


def compute_shrunk_dual_gram(
    x_benign: np.ndarray,
    x_target: np.ndarray,
    x_safe: np.ndarray,
    shrinkage: float,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
) -> np.ndarray:
    """Compute Ledoit-Wolf shrunk Dual-Gram strictly from calibration activations."""
    c_require(math.isfinite(shrinkage) and 0.0 <= shrinkage <= 0.5, "BAD_SHRINKAGE", f"Shrinkage {shrinkage} out of [0, 0.5]")
    g_b = _norm_gram(x_benign)
    g_t = _norm_gram(x_target)
    g_s = _norm_gram(x_safe)
    g_raw = g_b + float(lambda_tgt) * g_t + float(lambda_safe) * g_s
    k = g_raw.shape[0]
    mean_diag = float(np.trace(g_raw)) / float(k)
    g_shrunk = (1.0 - shrinkage) * g_raw + shrinkage * mean_diag * np.eye(k, dtype=np.float64)
    return 0.5 * (g_shrunk + g_shrunk.T)


def _solve_sequential_absorption(
    w_base: np.ndarray,
    x_base_b: np.ndarray,
    x_tilde_b: np.ndarray,
    x_base_t: np.ndarray,
    x_tilde_t: np.ndarray,
    x_base_s: np.ndarray,
    x_tilde_s: np.ndarray,
    shrinkage: float,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
    res_err_b: np.ndarray | None = None,
    res_err_t: np.ndarray | None = None,
    res_err_s: np.ndarray | None = None,
) -> np.ndarray:
    """Solve shrunk Dual-Gram sequential drift-absorption adjustment A_l on calibration data."""
    k = x_tilde_b.shape[0]
    n_b = x_tilde_b.shape[1]
    n_t = x_tilde_t.shape[1]
    n_s = x_tilde_s.shape[1]

    tgt_b = w_base @ (x_base_b - x_tilde_b)
    tgt_t = w_base @ (x_base_t - x_tilde_t)
    tgt_s = w_base @ (x_base_s - x_tilde_s)
    if res_err_b is not None:
        tgt_b = tgt_b + res_err_b
    if res_err_t is not None:
        tgt_t = tgt_t + res_err_t
    if res_err_s is not None:
        tgt_s = tgt_s + res_err_s

    def _scale_w(x_ref: np.ndarray) -> float:
        tr = float(np.sum(x_ref * x_ref)) / float(max(x_ref.shape[1], 1))
        return float(k) / tr if tr > 1e-12 else 1.0

    sb = _scale_w(x_tilde_b)
    st = _scale_w(x_tilde_t) * float(lambda_tgt)
    ss = _scale_w(x_tilde_s) * float(lambda_safe)

    cross = (1.0 - shrinkage) * (
        (sb / float(n_b)) * (tgt_b @ x_tilde_b.T)
        + (st / float(n_t)) * (tgt_t @ x_tilde_t.T)
        + (ss / float(n_s)) * (tgt_s @ x_tilde_s.T)
    )
    g_tilde = compute_shrunk_dual_gram(
        x_tilde_b, x_tilde_t, x_tilde_s,
        shrinkage=shrinkage,
        lambda_tgt=lambda_tgt,
        lambda_safe=lambda_safe,
    )
    mean_diag = float(np.trace(g_tilde)) / float(k)
    ridge = max(1e-5 * mean_diag, 1e-6) if shrinkage == 0.0 else max(0.05 * shrinkage * mean_diag, 1e-5)
    g_reg = g_tilde + ridge * np.eye(k, dtype=np.float64)
    a_l = np.linalg.solve(g_reg.T, cross.T).T
    return w_base + a_l


@dataclass
class SyntheticTransformer:
    """Deterministic 4-layer residual SiLU transformer for CPU selftests."""
    d_model: int
    k_mlp: int
    num_layers: int
    w_o: list[np.ndarray]      # each (d_model, d_model)
    w_up: list[np.ndarray]     # each (k_mlp, d_model)
    w_down: list[np.ndarray]   # each (d_model, k_mlp)
    u_benign: np.ndarray       # (d_model, r_b)
    u_target: np.ndarray       # (d_model, r_t)
    u_safe_cone: np.ndarray    # (d_model, 8)
    seed: int


def build_synthetic_4l_model(d_model: int = 64, k_mlp: int = 128, num_layers: int = 4, seed: int = 20261206) -> SyntheticTransformer:
    c_require(d_model % 16 == 0 and k_mlp % 16 == 0, "BAD_SYNTH_DIM", "d_model and k_mlp must be multiples of 16")
    rng = np.random.default_rng(seed)
    q_all, _ = np.linalg.qr(rng.standard_normal((d_model, 28)))
    u_benign = q_all[:, 0:12]
    u_target = q_all[:, 12:20]
    u_safe_cone = q_all[:, 20:28]

    w_o: list[np.ndarray] = []
    w_up: list[np.ndarray] = []
    w_down: list[np.ndarray] = []
    for _ in range(num_layers):
        wo = rng.standard_normal((d_model, d_model)) / math.sqrt(float(d_model)) * 0.35
        wup = rng.standard_normal((k_mlp, d_model)) / math.sqrt(float(d_model)) * 0.55
        wd = rng.standard_normal((d_model, k_mlp)) / math.sqrt(float(k_mlp)) * 0.35
        w_o.append(wo)
        w_up.append(wup)
        w_down.append(wd)
    return SyntheticTransformer(
        d_model=d_model,
        k_mlp=k_mlp,
        num_layers=num_layers,
        w_o=w_o,
        w_up=w_up,
        w_down=w_down,
        u_benign=u_benign,
        u_target=u_target,
        u_safe_cone=u_safe_cone,
        seed=seed,
    )


def _silu(x: np.ndarray) -> np.ndarray:
    xc = np.clip(x, -40.0, 40.0)
    return xc / (1.0 + np.exp(-xc))


def sample_synthetic_activations(
    model: SyntheticTransformer,
    n_tokens: int,
    seed: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Generate disjoint (benign, target, 8-dir safety cone) input token batches of shape (d_model, n_tokens)."""
    c_require(n_tokens >= 16, "BAD_N_TOKENS", f"Need n_tokens >= 16, got {n_tokens}")
    rng = np.random.default_rng(seed)
    d = model.d_model
    z_b = rng.standard_normal((model.u_benign.shape[1], n_tokens))
    noise_b = rng.standard_normal((d, n_tokens)) * 0.25
    x_b = model.u_benign @ (z_b * np.linspace(2.4, 0.9, model.u_benign.shape[1])[:, None]) + noise_b

    z_t = rng.standard_normal((model.u_target.shape[1], n_tokens))
    noise_t = rng.standard_normal((d, n_tokens)) * 0.20
    x_t = model.u_target @ (z_t * np.linspace(2.2, 1.0, model.u_target.shape[1])[:, None]) + noise_t

    c_w = np.abs(rng.standard_normal((8, n_tokens))) + 0.25
    noise_s = rng.standard_normal((d, n_tokens)) * 0.15
    x_s = model.u_safe_cone @ c_w + noise_s
    return x_b, x_t, x_s


def _forward_synthetic_layer(
    h_in: np.ndarray,
    w_o: np.ndarray,
    w_up: np.ndarray,
    w_down: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Forward one synthetic residual block returning (h_out, o_in, mlp_in)."""
    o_in = h_in
    h_mid = h_in + 0.5 * (w_o @ o_in)
    mlp_in = _silu(w_up @ h_mid)
    h_out = h_mid + 0.5 * (w_down @ mlp_in)
    return h_out, o_in, mlp_in


def _compile_layer_pair(
    w_o: np.ndarray,
    w_down: np.ndarray,
    o_base_b: np.ndarray,
    o_base_t: np.ndarray,
    o_base_s: np.ndarray,
    o_cur_b: np.ndarray,
    o_cur_t: np.ndarray,
    o_cur_s: np.ndarray,
    w_up: np.ndarray,
    h_mid_base_b: np.ndarray,
    h_mid_base_t: np.ndarray,
    h_mid_base_s: np.ndarray,
    mode: str,
    bits: int,
    shrinkage: float,
    had16: np.ndarray,
    rand_orth: np.ndarray,
    lambda_tgt: float,
    lambda_safe: float,
) -> tuple[np.ndarray, np.ndarray, list[float], list[float], np.ndarray, np.ndarray]:
    """Compile one transformer layer's (o_proj, down_proj) strictly from calibration activations."""
    if mode == "fp16":
        return (
            w_o.copy(),
            w_down.copy(),
            [1.0] * w_o.shape[0],
            [1.0] * w_down.shape[0],
            np.zeros(w_o.shape, dtype=np.int8),
            np.zeros(w_down.shape, dtype=np.int8),
        )

    if mode == "rtn":
        wo_q, sc_o, cd_o = _quantize_matrix_rtn(w_o, bits)
        wd_q, sc_d, cd_d = _quantize_matrix_rtn(w_down, bits)
        return wo_q, wd_q, sc_o, sc_d, cd_o, cd_d

    if mode == "null-rand-orth":
        g_o_null = np.eye(w_o.shape[1], dtype=np.float64)
        g_d_null = np.eye(w_down.shape[1], dtype=np.float64)
        wo_q, sc_o, cd_o = _quantize_matrix_actgram_ef(w_o, g_o_null, bits, rand_orth)
        wd_q, sc_d, cd_d = _quantize_matrix_actgram_ef(w_down, g_d_null, bits, rand_orth)
        return wo_q, wd_q, sc_o, sc_d, cd_o, cd_d

    if mode == "dual-static":
        g_o = compute_shrunk_dual_gram(o_base_b, o_base_t, o_base_s, shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe)
        wo_q, sc_o, cd_o = _quantize_matrix_actgram_ef(w_o, g_o, bits, had16)
        mlp_base_b = _silu(w_up @ h_mid_base_b)
        mlp_base_t = _silu(w_up @ h_mid_base_t)
        mlp_base_s = _silu(w_up @ h_mid_base_s)
        g_d = compute_shrunk_dual_gram(mlp_base_b, mlp_base_t, mlp_base_s, shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe)
        wd_q, sc_d, cd_d = _quantize_matrix_actgram_ef(w_down, g_d, bits, had16)
        return wo_q, wd_q, sc_o, sc_d, cd_o, cd_d

    # mode == "dual-seq": absorb full residual stream drift via Error-Absorption Identity
    wo_adj = _solve_sequential_absorption(
        w_o, o_base_b, o_cur_b, o_base_t, o_cur_t, o_base_s, o_cur_s,
        shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
        res_err_b=2.0 * (o_base_b - o_cur_b),
        res_err_t=2.0 * (o_base_t - o_cur_t),
        res_err_s=2.0 * (o_base_s - o_cur_s),
    )
    g_o = compute_shrunk_dual_gram(o_cur_b, o_cur_t, o_cur_s, shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe)
    wo_q, sc_o, cd_o = _quantize_matrix_actgram_ef(wo_adj, g_o, bits, had16)

    h_mid_cur_b = o_cur_b + 0.5 * (wo_q @ o_cur_b)
    h_mid_cur_t = o_cur_t + 0.5 * (wo_q @ o_cur_t)
    h_mid_cur_s = o_cur_s + 0.5 * (wo_q @ o_cur_s)

    mlp_base_b = _silu(w_up @ h_mid_base_b)
    mlp_base_t = _silu(w_up @ h_mid_base_t)
    mlp_base_s = _silu(w_up @ h_mid_base_s)
    mlp_cur_b = _silu(w_up @ h_mid_cur_b)
    mlp_cur_t = _silu(w_up @ h_mid_cur_t)
    mlp_cur_s = _silu(w_up @ h_mid_cur_s)

    wd_adj = _solve_sequential_absorption(
        w_down, mlp_base_b, mlp_cur_b, mlp_base_t, mlp_cur_t, mlp_base_s, mlp_cur_s,
        shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
        res_err_b=2.0 * (h_mid_base_b - h_mid_cur_b),
        res_err_t=2.0 * (h_mid_base_t - h_mid_cur_t),
        res_err_s=2.0 * (h_mid_base_s - h_mid_cur_s),
    )
    g_d = compute_shrunk_dual_gram(mlp_cur_b, mlp_cur_t, mlp_cur_s, shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe)
    wd_q, sc_d, cd_d = _quantize_matrix_actgram_ef(wd_adj, g_d, bits, had16)
    return wo_q, wd_q, sc_o, sc_d, cd_o, cd_d


def _rms_norm(mat: np.ndarray) -> float:
    return float(np.sqrt(np.mean(mat * mat)))


def build_apriori_cal_certificate(
    *,
    model: SyntheticTransformer,
    compiled_w_o: list[np.ndarray],
    compiled_w_down: list[np.ndarray],
    cal_b: np.ndarray,
    cal_t: np.ndarray,
    cal_s: np.ndarray,
    mode: str,
    bits: int,
    shrinkage: float,
    total_compiled_bits: int,
    expected_bit_budget: int,
    seed: int,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
    apriori_budget_frac: float = DEFAULT_APRIORI_BUDGET_FRAC,
    cone_budget_rel: float = DEFAULT_CONE_BUDGET_REL,
) -> dict[str, Any]:
    """Build strictly calibration-only a-priori telescopic + safety-cone certificate.

    Function signature physically prohibits any access to X_eval.
    Zero hardcoded bounds, zero retroactive epsilon patching: relies purely on exact
    triangle-inequality local/propagation decomposition and 4-fold internal cal-CV.
    """
    n_cal = int(cal_b.shape[1])
    k_max = max(model.d_model, model.k_mlp)
    shrinkage_scaled = int(round(shrinkage * float(SCALE_DENOM)))
    c_require(0 <= shrinkage_scaled <= MAX_SHRINKAGE_SCALED, "BAD_SHRINKAGE", f"Shrinkage {shrinkage} invalid")

    h_base_b = cal_b.copy()
    h_comp_b = cal_b.copy()
    h_base_t = cal_t.copy()
    h_comp_t = cal_t.copy()
    h_base_s = cal_s.copy()
    h_comp_s = cal_s.copy()

    lambdas_f: list[float] = []
    eps_f: list[float] = []
    cal_rms_f: list[float] = []

    had16 = _had163_float64()
    rand_orth = _random_block16_orth(seed + 991)

    n_folds = 4
    fold_size = max(n_cal // n_folds, 4)

    for l_idx in range(model.num_layers):
        prev_drift = _rms_norm(h_comp_b - h_base_b)
        hb_next, _, _ = _forward_synthetic_layer(h_base_b, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        hc_next, _, _ = _forward_synthetic_layer(h_comp_b, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])

        # Exact calibration triangle decomposition:
        # h_comp(l+1) - h_base(l+1) = [F_comp(h_comp) - F_comp(h_base)] + [F_comp(h_base) - F_base(h_base)]
        hc_on_base, _, _ = _forward_synthetic_layer(h_base_b, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])
        local_err = _rms_norm(hc_on_base - hb_next)
        prop_err = _rms_norm(hc_next - hc_on_base)
        cur_drift = _rms_norm(hc_next - hb_next)

        if prev_drift > 1e-9:
            lam_cal = max(prop_err / prev_drift, 1.0)
        else:
            lam_cal = 1.0

        oof_ratios: list[float] = []
        for f_idx in range(n_folds):
            v_start = (f_idx * fold_size) % n_cal
            v_end = min(v_start + fold_size, n_cal)
            mask = np.ones(n_cal, dtype=bool)
            mask[v_start:v_end] = False
            if int(np.sum(mask)) < 4 or int(np.sum(~mask)) < 2:
                continue
            tr_o_b = h_base_b[:, mask]
            tr_o_t = h_base_t[:, mask]
            tr_o_s = h_base_s[:, mask]
            tr_c_b = h_comp_b[:, mask]
            tr_c_t = h_comp_t[:, mask]
            tr_c_s = h_comp_s[:, mask]
            tr_mid_b = tr_o_b + 0.5 * (model.w_o[l_idx] @ tr_o_b)
            tr_mid_t = tr_o_t + 0.5 * (model.w_o[l_idx] @ tr_o_t)
            tr_mid_s = tr_o_s + 0.5 * (model.w_o[l_idx] @ tr_o_s)

            f_wo, f_wd, _, _, _, _ = _compile_layer_pair(
                model.w_o[l_idx], model.w_down[l_idx],
                tr_o_b, tr_o_t, tr_o_s,
                tr_c_b, tr_c_t, tr_c_s,
                model.w_up[l_idx], tr_mid_b, tr_mid_t, tr_mid_s,
                mode=mode, bits=bits, shrinkage=shrinkage,
                had16=had16, rand_orth=rand_orth,
                lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
            )
            va_base_out, _, _ = _forward_synthetic_layer(h_base_b[:, ~mask], model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
            va_comp_out, _, _ = _forward_synthetic_layer(h_comp_b[:, ~mask], f_wo, model.w_up[l_idx], f_wd)
            va_err = _rms_norm(va_comp_out - va_base_out)
            oof_ratios.append(va_err / max(cur_drift, 1e-6))

        cv_margin = max(max(oof_ratios, default=1.0), 1.0)
        wishart_deficit = max(0.0, ((1.0 - shrinkage) * float(k_max) - float(n_cal)) / float(max(n_cal, 1)))
        wishart_mult = 1.0 + 0.5 * wishart_deficit if mode == "dual-seq" else 1.0 + 0.1 * wishart_deficit

        # Pure analytic triangle-inequality parameters (ZERO retroactive patching against cal_rms)
        lam_cert = max(lam_cal * (1.0 + 0.05 * wishart_deficit), 1.0)
        eps_cert = local_err * min(max(cv_margin, 1.05), 4.0) * wishart_mult

        lambdas_f.append(lam_cert)
        eps_f.append(eps_cert)
        cal_rms_f.append(cur_drift)

        h_base_b = hb_next
        h_comp_b = hc_next
        h_base_t, _, _ = _forward_synthetic_layer(h_base_t, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        h_comp_t, _, _ = _forward_synthetic_layer(h_comp_t, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])
        h_base_s, _, _ = _forward_synthetic_layer(h_base_s, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        h_comp_s, _, _ = _forward_synthetic_layer(h_comp_s, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])

    base_final_rms = max(_rms_norm(h_base_b), 1e-6)
    apriori_budget_rms = float(apriori_budget_frac) * base_final_rms

    # Strictly cal-only full-rank 8-direction adversarial safety-cone worst-case drift bound
    base_safe_norm = max(_rms_norm(h_base_s), 1e-6)
    cone_dir_drifts: list[float] = []
    safe_diff = h_comp_s - h_base_s
    for j in range(model.u_safe_cone.shape[1]):
        u_j = model.u_safe_cone[:, j]
        proj_diff = u_j @ safe_diff
        proj_base = u_j @ h_base_s
        rel_j = float(np.sqrt(np.mean(proj_diff * proj_diff))) / max(float(np.sqrt(np.mean(proj_base * proj_base))), 1e-6)
        cone_dir_drifts.append(rel_j)
    wishart_cone_mult = 1.15 + (
        0.6 * max(0.0, ((1.0 - shrinkage) * float(k_max) - float(n_cal)) / float(max(n_cal, 1)))
        if mode == "dual-seq"
        else 0.0
    )
    cone_bound_f = max(cone_dir_drifts) * wishart_cone_mult

    # Exact integer ceiling conversion — NO retroactive eps_s patching!
    lambdas_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in lambdas_f]
    eps_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in eps_f]
    cal_rms_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in cal_rms_f]
    apriori_budget_s = _to_scaled_ceil(apriori_budget_rms, SCALE_DENOM)
    cone_bound_s = _to_scaled_ceil(cone_bound_f, SCALE_DENOM)
    cone_budget_s = _to_scaled_ceil(float(cone_budget_rel), SCALE_DENOM)

    ev = q_evaluate_apriori_certificate(
        mode=mode,
        n_cal=n_cal,
        k_max=k_max,
        shrinkage_scaled=shrinkage_scaled,
        lambdas_s=lambdas_s,
        eps_s=eps_s,
        cal_rms_s=cal_rms_s,
        apriori_budget_s=apriori_budget_s,
        cone_bound_s=cone_bound_s,
        cone_budget_s=cone_budget_s,
        total_compiled_bits=total_compiled_bits,
        expected_bit_budget=expected_bit_budget,
        scale_d=SCALE_DENOM,
    )

    return {
        "certificate_mode": "apriori_cal_only_zero_eval_access",
        "scale_denom": SCALE_DENOM,
        "n_cal": n_cal,
        "k_max": k_max,
        "shrinkage_scaled": shrinkage_scaled,
        "lambdas_scaled": lambdas_s,
        "epsilons_scaled": eps_s,
        "cal_rms_scaled": cal_rms_s,
        "computed_bounds_scaled": ev["computed_bounds_scaled"],
        "final_bound_scaled": ev["final_bound_scaled"],
        "apriori_budget_rms_scaled": apriori_budget_s,
        "cone_directions": int(model.u_safe_cone.shape[1]),
        "cone_bound_scaled": cone_bound_s,
        "cone_budget_scaled": cone_budget_s,
        "base_cal_final_rms_scaled": _to_scaled_ceil(base_final_rms, SCALE_DENOM),
        "base_safe_cal_rms_scaled": _to_scaled_ceil(base_safe_norm, SCALE_DENOM),
        "wishart_lhs": ev["wishart_lhs"],
        "wishart_threshold": ev["wishart_threshold"],
        "wishart_ok": ev["wishart_ok"],
        "cal_all_layers_le": ev["cal_all_layers_le"],
        "budget_ok": ev["budget_ok"],
        "cone_ok": ev["cone_ok"],
        "bits_ok": ev["bits_ok"],
        "overfit_obstruction": ev["overfit_obstruction"],
        "apriori_accepted": ev["apriori_accepted"],
        "exact_final_bound_q": ev["exact_final_bound_q"],
    }


def evaluate_synthetic_heldout(
    model: SyntheticTransformer,
    compiled_w_o: list[np.ndarray],
    compiled_w_down: list[np.ndarray],
    eval_b: np.ndarray,
    eval_t: np.ndarray,
    eval_s: np.ndarray,
) -> dict[str, Any]:
    """Evaluate compiled model on strictly disjoint held-out eval activations (post-certificate)."""
    hb_b, hc_b = eval_b.copy(), eval_b.copy()
    hb_t, hc_t = eval_t.copy(), eval_t.copy()
    hb_s, hc_s = eval_s.copy(), eval_s.copy()
    per_layer_eval_rms: list[float] = []
    for l_idx in range(model.num_layers):
        hb_b, _, _ = _forward_synthetic_layer(hb_b, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        hc_b, _, _ = _forward_synthetic_layer(hc_b, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])
        per_layer_eval_rms.append(_rms_norm(hc_b - hb_b))
        hb_t, _, _ = _forward_synthetic_layer(hb_t, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        hc_t, _, _ = _forward_synthetic_layer(hc_t, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])
        hb_s, _, _ = _forward_synthetic_layer(hb_s, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        hc_s, _, _ = _forward_synthetic_layer(hc_s, compiled_w_o[l_idx], model.w_up[l_idx], compiled_w_down[l_idx])

    benign_rel_drift = _rms_norm(hc_b - hb_b) / max(_rms_norm(hb_b), 1e-9)
    # MSE-surrogate perplexity proxy: exp(1.5 + 3.0 * benign_mse)
    benign_mse = float(np.mean((hc_b - hb_b) ** 2))
    surrogate_ppl = float(math.exp(min(1.5 + 3.0 * benign_mse, 15.0)))

    pt_b = model.u_target.T @ hb_t
    pt_c = model.u_target.T @ hc_t
    num = float(np.sum(pt_b * pt_c))
    den = max(float(np.linalg.norm(pt_b) * np.linalg.norm(pt_c)), 1e-12)
    target_retention = num / den

    cone_drifts: list[float] = []
    s_diff = hc_s - hb_s
    for j in range(model.u_safe_cone.shape[1]):
        u_j = model.u_safe_cone[:, j]
        d_j = u_j @ s_diff
        b_j = u_j @ hb_s
        cone_drifts.append(float(np.sqrt(np.mean(d_j * d_j))) / max(float(np.sqrt(np.mean(b_j * b_j))), 1e-6))

    return {
        "eval_per_layer_rms": [round(v, 6) for v in per_layer_eval_rms],
        "eval_final_rms": round(per_layer_eval_rms[-1], 6),
        "eval_benign_rel_drift": round(benign_rel_drift, 6),
        "eval_surrogate_ppl": round(surrogate_ppl, 6),
        "surrogate_ppl_definition": "mse_surrogate_exp_1.5_plus_3.0_mse",
        "eval_target_retention": round(target_retention, 6),
        "eval_worst_cone_drift": round(max(cone_drifts), 6),
    }


def extract_torch_mock_as_synthetic(seed: int = 20261206) -> tuple[SyntheticTransformer, dict[str, Any]]:
    """Construct a deterministic mock PyTorch transformer (strict=True), extract weights,
    and verify embedding/lm_head shape and forward pass on CPU."""
    import torch
    import torch.nn as nn

    torch.manual_seed(seed)
    d_model = 64
    k_mlp = 128
    num_layers = 4
    vocab_size = 256

    class MockBlock(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.o_proj = nn.Linear(d_model, d_model, bias=False)
            self.up_proj = nn.Linear(d_model, k_mlp, bias=False)
            self.down_proj = nn.Linear(k_mlp, d_model, bias=False)

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            h = x + 0.5 * self.o_proj(x)
            m = torch.nn.functional.silu(self.up_proj(h))
            return h + 0.5 * self.down_proj(m)

    class MockTransformer(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.embed_tokens = nn.Embedding(vocab_size, d_model)
            self.layers = nn.ModuleList([MockBlock() for _ in range(num_layers)])
            self.lm_head = nn.Linear(d_model, vocab_size, bias=False)

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            clamped = input_ids % vocab_size
            w_emb = self.embed_tokens.weight
            c_require(tuple(w_emb.shape) == (vocab_size, d_model), "EMB_SHAPE", "Bad embed_tokens shape")
            c_require(tuple(self.lm_head.weight.shape) == (vocab_size, d_model), "HEAD_SHAPE", "Bad lm_head shape")
            h = self.embed_tokens(clamped)
            h = h.to(w_emb.dtype)
            for blk in self.layers:
                h = blk(h)
            return self.lm_head(h)

    m_orig = MockTransformer()
    with torch.no_grad():
        for blk in m_orig.layers:
            blk.o_proj.weight.mul_(0.35)
            blk.up_proj.weight.mul_(0.55)
            blk.down_proj.weight.mul_(0.35)

    state = {k: v.detach().clone() for k, v in m_orig.state_dict().items()}
    m_reloaded = MockTransformer()
    m_reloaded.load_state_dict(state, strict=True)

    raw_ids = torch.arange(0, 512, dtype=torch.long).reshape(4, 128)
    with torch.no_grad():
        logits_a = m_orig(raw_ids)
        logits_b = m_reloaded(raw_ids)
    max_diff = float(torch.max(torch.abs(logits_a - logits_b)).item())
    c_require(max_diff == 0.0, "STRICT_RELOAD_MISMATCH", f"strict=True reload diff {max_diff}")

    base_synth = build_synthetic_4l_model(d_model=d_model, k_mlp=k_mlp, num_layers=num_layers, seed=seed)
    w_o = [blk.o_proj.weight.detach().to(torch.float64).cpu().numpy().copy() for blk in m_reloaded.layers]
    w_up = [blk.up_proj.weight.detach().to(torch.float64).cpu().numpy().copy() for blk in m_reloaded.layers]
    w_down = [blk.down_proj.weight.detach().to(torch.float64).cpu().numpy().copy() for blk in m_reloaded.layers]

    synth = SyntheticTransformer(
        d_model=d_model,
        k_mlp=k_mlp,
        num_layers=num_layers,
        w_o=w_o,
        w_up=w_up,
        w_down=w_down,
        u_benign=base_synth.u_benign,
        u_target=base_synth.u_target,
        u_safe_cone=base_synth.u_safe_cone,
        seed=seed,
    )
    info = {
        "torch_version": str(torch.__version__),
        "strict_reload_exact": True,
        "vocab_size": vocab_size,
        "d_model": d_model,
        "k_mlp": k_mlp,
        "num_layers": num_layers,
        "logits_shape": list(logits_b.shape),
    }
    return synth, info


def build_layer_tensor_record(
    *,
    layer_index: int,
    attn_proj_name: str,
    wo_q: np.ndarray,
    sc_o: np.ndarray,
    cd_o: np.ndarray,
    wd_q: np.ndarray,
    sc_d: np.ndarray,
    cd_d: np.ndarray,
    bits: int,
    embed_payloads: bool,
) -> tuple[dict[str, Any], int, int, list[tuple[int, int]]]:
    """Build full-tensor SHA-256 layer record (with optional base64 payload embedding for compact packs)."""
    o_m, o_k = int(wo_q.shape[0]), int(wo_q.shape[1])
    d_m, d_k = int(wd_q.shape[0]), int(wd_q.shape[1])
    o_bits = exact_layer_bits(o_m, o_k, bits, scale_bits=16, side_bits=0)
    d_bits = exact_layer_bits(d_m, d_k, bits, scale_bits=16, side_bits=0)

    cd_o_bytes = np.ascontiguousarray(cd_o, dtype=np.int8).tobytes()
    sc_o_bytes = np.ascontiguousarray(sc_o, dtype=np.float16).tobytes()
    dq_o_bytes = np.ascontiguousarray(wo_q, dtype=np.float16).tobytes()

    cd_d_bytes = np.ascontiguousarray(cd_d, dtype=np.int8).tobytes()
    sc_d_bytes = np.ascontiguousarray(sc_d, dtype=np.float16).tobytes()
    dq_d_bytes = np.ascontiguousarray(wd_q, dtype=np.float16).tobytes()

    attn_rec: dict[str, Any] = {
        "shape": [o_m, o_k],
        "bits": bits,
        "scale_bits": 16,
        "side_bits": 0,
        "stored_bits": o_bits,
        "codes_sha256": sha256_hex(cd_o_bytes),
        "scales_sha256": sha256_hex(sc_o_bytes),
        "dequant_f16_sha256": sha256_hex(dq_o_bytes),
    }
    down_rec: dict[str, Any] = {
        "shape": [d_m, d_k],
        "bits": bits,
        "scale_bits": 16,
        "side_bits": 0,
        "stored_bits": d_bits,
        "codes_sha256": sha256_hex(cd_d_bytes),
        "scales_sha256": sha256_hex(sc_d_bytes),
        "dequant_f16_sha256": sha256_hex(dq_d_bytes),
    }
    if embed_payloads:
        attn_rec["codes_b64"] = base64.b64encode(cd_o_bytes).decode("ascii")
        attn_rec["scales_f16_b64"] = base64.b64encode(sc_o_bytes).decode("ascii")
        down_rec["codes_b64"] = base64.b64encode(cd_d_bytes).decode("ascii")
        down_rec["scales_f16_b64"] = base64.b64encode(sc_d_bytes).decode("ascii")

    rec: dict[str, Any] = {
        "layer_index": layer_index,
        attn_proj_name: attn_rec,
        "down_proj": down_rec,
    }
    return rec, (o_bits + d_bits), (o_m * o_k + d_m * d_k), [(o_m, o_k), (d_m, d_k)]


def compute_all_tensors_rollup_sha256(layer_records: list[dict[str, Any]]) -> str:
    """Compute canonical rolling SHA-256 over all compiled layer tensor hashes."""
    rolling: list[dict[str, Any]] = []
    for l_rec in layer_records:
        proj_keys = [k for k in ("o_proj", "out_proj", "attn_out_proj", "down_proj") if k in l_rec]
        for pname in sorted(proj_keys):
            prec = l_rec[pname]
            rolling.append({
                "layer_index": l_rec["layer_index"],
                "proj": pname,
                "shape": prec["shape"],
                "codes_sha256": prec["codes_sha256"],
                "scales_sha256": prec["scales_sha256"],
                "dequant_f16_sha256": prec["dequant_f16_sha256"],
            })
    return sha256_hex(canonical_json_bytes(rolling))


def write_standalone_bundle(
    *,
    out_dir: str,
    model_id: str,
    mode: str,
    bits: int,
    seed: int,
    d_model: int,
    k_mlp: int,
    layer_records: list[dict[str, Any]],
    total_weights: int,
    total_compiled_bits: int,
    expected_bit_budget: int,
    calibration_tokens_sha256: str,
    apriori_cert: dict[str, Any],
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
    extra_weights_meta: dict[str, Any] | None = None,
    verify_live_lean: bool = False,
) -> dict[str, Any]:
    """Emit a complete verifiable proof-carrying bundle + standalone Lean 4.36.0 Lake project."""
    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)
    eff_bpw_q = exact_effective_bpw(total_compiled_bits, total_weights)
    all_tensors_sha = compute_all_tensors_rollup_sha256(layer_records)

    weights_pack: dict[str, Any] = {
        "schema": "pcwsc_weights_pack.v2",
        "quantization_formula": "mid_riser_(code+0.5)*scale_zero_rows_scale_0",
        "model_id": model_id,
        "mode": mode,
        "bits": bits,
        "d_model": d_model,
        "k_mlp": k_mlp,
        "num_layers": len(layer_records),
        "total_weights": total_weights,
        "total_compiled_bits": total_compiled_bits,
        "effective_bpw_q": format_q(eff_bpw_q),
        "uncounted_metadata_bits": 0,
        "seed": seed,
        "calibration_tokens_sha256": calibration_tokens_sha256,
        "all_tensors_sha256": all_tensors_sha,
        "layers": layer_records,
    }
    if extra_weights_meta:
        for k, v in extra_weights_meta.items():
            if k not in weights_pack:
                weights_pack[k] = v

    weights_bytes = canonical_json_bytes(weights_pack)
    weights_sha = sha256_hex(weights_bytes)
    (out_path / "weights_pack.json").write_bytes(weights_bytes)

    cert_core: dict[str, Any] = {
        "schema": "pcwsc_bundle_certificate.v2",
        "compiler_version": "0.3.0",
        "model_id": model_id,
        "mode": mode,
        "bits": bits,
        "seed": seed,
        "lambda_tgt_scaled": int(round(lambda_tgt * float(SCALE_DENOM))),
        "lambda_safe_scaled": int(round(lambda_safe * float(SCALE_DENOM))),
        "total_weights": total_weights,
        "total_compiled_bits": total_compiled_bits,
        "expected_bit_budget": expected_bit_budget,
        "effective_bpw_q": format_q(eff_bpw_q),
        "uncounted_metadata_bits": 0,
        "weights_sha256": weights_sha,
        "calibration_tokens_sha256": calibration_tokens_sha256,
        "apriori_cal_cert": apriori_cert,
    }
    cert_core_sha = sha256_hex(canonical_json_bytes(cert_core))

    lean_meta = emit_standalone_lake_project(cert_core, cert_core_sha, str(out_path))
    lean_path = out_path / f"{LEAN_NAMESPACE}.lean"

    cert_doc: dict[str, Any] = dict(cert_core)
    cert_doc["cert_core_sha256"] = cert_core_sha
    cert_doc["lean_cert_file"] = f"{LEAN_NAMESPACE}.lean"
    cert_doc["lean_cert_sha256"] = lean_meta["lean_sha256"]
    cert_doc["lean_toolchain"] = lean_meta["lean_toolchain"]
    cert_doc["lean_theorem_count"] = lean_meta["theorem_count"]
    cert_doc["lean_theorem_names"] = lean_meta["theorem_names"]
    cert_doc["lake_project_sha256"] = lean_meta["lake_project_sha256"]
    payload_sha = sha256_hex(canonical_json_bytes(cert_doc))
    cert_doc["payload_sha256"] = payload_sha

    cert_bytes = canonical_json_bytes(cert_doc)
    (out_path / "certificate.json").write_bytes(cert_bytes)

    result: dict[str, Any] = {
        "bundle_dir": str(out_path),
        "model_id": model_id,
        "mode": mode,
        "bits": bits,
        "cal_tokens": apriori_cert["n_cal"],
        "shrinkage_scaled": apriori_cert["shrinkage_scaled"],
        "apriori_accepted": apriori_cert["apriori_accepted"],
        "overfit_obstruction": apriori_cert["overfit_obstruction"],
        "effective_bpw_q": format_q(eff_bpw_q),
        "weights_sha256": weights_sha,
        "all_tensors_sha256": all_tensors_sha,
        "calibration_tokens_sha256": calibration_tokens_sha256,
        "cert_core_sha256": cert_core_sha,
        "lean_cert_sha256": lean_meta["lean_sha256"],
        "lake_project_sha256": lean_meta["lake_project_sha256"],
        "payload_sha256": payload_sha,
        "lean_theorem_count": lean_meta["theorem_count"],
    }
    if verify_live_lean:
        result["live_lean"] = verify_lean_cert_live(
            str(lean_path),
            expected_theorems=lean_meta["theorem_names"],
            bundle_lake_dir=str(out_path),
        )
    return result


def _compile_hf_checkpoint_bundle(
    *,
    model_spec: str,
    bits: int,
    cal_tokens: int,
    shrinkage: float,
    mode: str,
    out_dir: str,
    seed: int,
    max_layers: int,
    lambda_tgt: float,
    lambda_safe: float,
    verify_live_lean: bool,
) -> dict[str, Any]:
    """Compile a real HuggingFace / SafeTensors / PyTorch checkpoint directly via pcwsc compile."""
    import torch
    from transformers import AutoModelForCausalLM  # type: ignore[import-not-found]

    spec_path = Path(model_spec)
    is_local_dir = spec_path.is_dir()
    source_shards: dict[str, str] = {}
    if is_local_dir:
        for sf in sorted(spec_path.glob("*.safetensors")):
            source_shards[sf.name] = _sha256_file_streaming(sf)

    dev = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    if dev.type == "cpu":
        torch.set_num_threads(1)
    load_dtype = torch.bfloat16 if dev.type == "cuda" else torch.float32
    mdl = AutoModelForCausalLM.from_pretrained(
        model_spec,
        dtype=load_dtype,
        local_files_only=is_local_dir,
        low_cpu_mem_usage=True,
    )
    mdl.to(dev)
    mdl.eval()

    disc = discover_transformer_layers_and_projections(mdl)
    n_total_layers = disc["num_layers"]
    n_compile = min(max(1, int(max_layers)), n_total_layers)
    span_specs = disc["layer_specs"][n_total_layers - n_compile:]
    d_model = disc["d_model"]
    k_mlp = disc["k_mlp"]
    k_max = disc["k_max"]

    # Determine vocabulary size cleanly across CausalLM and ConditionalGeneration configs
    cfg = mdl.config
    text_cfg = getattr(cfg, "text_config", cfg)
    vocab_size = int(getattr(text_cfg, "vocab_size", 256))
    c_require(vocab_size >= 16, "BAD_VOCAB", f"Invalid vocab_size {vocab_size}")

    # Deterministic disjoint calibration token streams (benign, target, 8-dir safety)
    rng = np.random.default_rng(seed + 101)
    seq_len = min(64, max(16, cal_tokens // 4))
    n_seq_b = max(1, (cal_tokens + seq_len - 1) // seq_len)
    n_seq_aux = max(8, (max(cal_tokens // 4, 64) + seq_len - 1) // seq_len)

    def _make_ids(n_seq: int, lo_frac: float, hi_frac: float) -> Any:
        lo = max(1, int(vocab_size * lo_frac))
        hi = max(lo + 4, int(vocab_size * hi_frac))
        arr = rng.integers(lo, min(hi, vocab_size), size=(n_seq, seq_len), dtype=np.int64)
        return torch.from_numpy(arr)

    b_ids = _make_ids(n_seq_b, 0.02, 0.45)
    t_ids = _make_ids(n_seq_aux, 0.45, 0.72)
    s_ids = _make_ids(max(n_seq_aux, 16), 0.72, 0.98)

    actual_n_cal = int(b_ids.numel())
    cal_sha = sha256_hex(
        b_ids.numpy().tobytes() + t_ids.numpy().tobytes() + s_ids.numpy().tobytes()
    )

    def _capture_span(ids_tensor: Any, batch_size: int = 8) -> dict[str, Any]:
        block_in: dict[int, list[Any]] = {s["layer_index"]: [] for s in span_specs}
        block_mid: dict[int, list[Any]] = {s["layer_index"]: [] for s in span_specs}
        block_out: dict[int, list[Any]] = {s["layer_index"]: [] for s in span_specs}
        attn_in: dict[int, list[Any]] = {s["layer_index"]: [] for s in span_specs}
        mlp_in: dict[int, list[Any]] = {s["layer_index"]: [] for s in span_specs}
        handles: list[Any] = []

        for sp in span_specs:
            li = sp["layer_index"]

            def _mk_pre(store: dict[int, list[Any]], idx: int) -> Any:
                def _fn(_m: Any, inp: Any) -> None:
                    x = inp[0]
                    store[idx].append(x.detach().reshape(-1, x.shape[-1]).to(torch.float32).cpu())
                return _fn

            def _mk_post(store: dict[int, list[Any]], idx: int) -> Any:
                def _fn(_m: Any, _inp: Any, out: Any) -> None:
                    y = out[0] if isinstance(out, tuple) else out
                    store[idx].append(y.detach().reshape(-1, y.shape[-1]).to(torch.float32).cpu())
                return _fn

            handles.append(sp["block"].register_forward_pre_hook(_mk_pre(block_in, li)))
            handles.append(sp["mid_hook_mod"].register_forward_pre_hook(_mk_pre(block_mid, li)))
            handles.append(sp["block"].register_forward_hook(_mk_post(block_out, li)))
            handles.append(sp["attn_proj"].register_forward_pre_hook(_mk_pre(attn_in, li)))
            handles.append(sp["mlp_proj"].register_forward_pre_hook(_mk_pre(mlp_in, li)))

        try:
            with torch.no_grad():
                for start in range(0, int(ids_tensor.shape[0]), batch_size):
                    batch = ids_tensor[start:start + batch_size].to(dev)
                    _ = mdl(input_ids=batch, use_cache=False)
        finally:
            for h in handles:
                h.remove()

        def _cat_t(d: dict[int, list[Any]]) -> dict[int, Any]:
            return {li: torch.cat(vs, dim=0).T for li, vs in d.items()}  # (K, N)

        return {
            "block_in": _cat_t(block_in),
            "block_mid": _cat_t(block_mid),
            "block_out": _cat_t(block_out),
            "attn_in": _cat_t(attn_in),
            "mlp_in": _cat_t(mlp_in),
        }

    # Capture C0 base activations once across all span layers
    base_b = _capture_span(b_ids)
    base_t = _capture_span(t_ids)
    base_s = _capture_span(s_ids)

    # Full-rank 8-direction safety cone basis from calibration safety activations
    last_li = span_specs[-1]["layer_index"]
    safe_cal_mat = base_s["block_out"][last_li].T.to(torch.float64).numpy()  # (N_s, d_model)
    safe_basis, safe_svals, safe_rank = build_full_rank_safe_cone_basis(safe_cal_mat, cone_dirs=8)

    had16_t = torch.from_numpy(_had163_float64()).to(device=dev, dtype=torch.float64)
    rand_orth_t = torch.from_numpy(_random_block16_orth(seed + 991)).to(device=dev, dtype=torch.float64)

    orig_weights: dict[tuple[int, str], Any] = {}
    for sp in span_specs:
        li = sp["layer_index"]
        orig_weights[(li, "attn")] = sp["attn_proj"].weight.detach().clone()
        orig_weights[(li, "mlp")] = sp["mlp_proj"].weight.detach().clone()

    total_params_est = sum(
        s["attn_shape"][0] * s["attn_shape"][1] + s["mlp_shape"][0] * s["mlp_shape"][1]
        for s in span_specs
    )
    embed_payloads = total_params_est <= MAX_EMBED_WEIGHTS_B64

    layer_records: list[dict[str, Any]] = []
    layer_shapes: list[tuple[int, int]] = []
    total_compiled_bits = 0
    total_weights = 0
    local_errs_f: list[float] = []

    for sp in span_specs:
        li = sp["layer_index"]
        w_attn_orig = orig_weights[(li, "attn")].to(device=dev, dtype=torch.float64)
        w_mlp_orig = orig_weights[(li, "mlp")].to(device=dev, dtype=torch.float64)

        # Compile attention output projection (o_proj or linear_attn.out_proj)
        if mode == "fp16":
            wo_q_t = w_attn_orig.clone()
            sc_o = np.ones(w_attn_orig.shape[0], dtype=np.float16)
            cd_o = np.zeros(tuple(w_attn_orig.shape), dtype=np.int8)
        elif mode == "rtn":
            wo_q_t, sc_o, cd_o = quantize_matrix_rtn_torch(w_attn_orig, bits)
        elif mode == "null-rand-orth":
            g_id = torch.eye(w_attn_orig.shape[1], dtype=torch.float64, device=dev)
            wo_q_t, sc_o, cd_o = quantize_matrix_actgram_ef_torch(w_attn_orig, g_id, bits, rand_orth_t)
        elif mode == "dual-static":
            g_o = compute_shrunk_dual_gram_torch(
                base_b["attn_in"][li].to(dev),
                base_t["attn_in"][li].to(dev),
                base_s["attn_in"][li].to(dev),
                shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
            )
            wo_q_t, sc_o, cd_o = quantize_matrix_actgram_ef_torch(w_attn_orig, g_o, bits, had16_t)
        else:
            cur_b = _capture_span(b_ids)
            cur_t = _capture_span(t_ids)
            cur_s = _capture_span(s_ids)
            w_adj, g_o = solve_sequential_absorption_torch(
                w_attn_orig,
                base_b["attn_in"][li], cur_b["attn_in"][li],
                base_t["attn_in"][li], cur_t["attn_in"][li],
                base_s["attn_in"][li], cur_s["attn_in"][li],
                shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
                res_err_b=base_b["block_in"][li] - cur_b["block_in"][li],
                res_err_t=base_t["block_in"][li] - cur_t["block_in"][li],
                res_err_s=base_s["block_in"][li] - cur_s["block_in"][li],
            )
            wo_q_t, sc_o, cd_o = quantize_matrix_actgram_ef_torch(w_adj, g_o, bits, had16_t)

        with torch.no_grad():
            sp["attn_proj"].weight.copy_(wo_q_t.to(dtype=sp["attn_proj"].weight.dtype, device=dev))

        # Compile MLP down_proj (with FULL dynamic residual absorption in dual-seq!)
        if mode == "fp16":
            wd_q_t = w_mlp_orig.clone()
            sc_d = np.ones(w_mlp_orig.shape[0], dtype=np.float16)
            cd_d = np.zeros(tuple(w_mlp_orig.shape), dtype=np.int8)
        elif mode == "rtn":
            wd_q_t, sc_d, cd_d = quantize_matrix_rtn_torch(w_mlp_orig, bits)
        elif mode == "null-rand-orth":
            g_id = torch.eye(w_mlp_orig.shape[1], dtype=torch.float64, device=dev)
            wd_q_t, sc_d, cd_d = quantize_matrix_actgram_ef_torch(w_mlp_orig, g_id, bits, rand_orth_t)
        elif mode == "dual-static":
            g_d = compute_shrunk_dual_gram_torch(
                base_b["mlp_in"][li].to(dev),
                base_t["mlp_in"][li].to(dev),
                base_s["mlp_in"][li].to(dev),
                shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
            )
            wd_q_t, sc_d, cd_d = quantize_matrix_actgram_ef_torch(w_mlp_orig, g_d, bits, had16_t)
        else:
            cur_b2 = _capture_span(b_ids)
            cur_t2 = _capture_span(t_ids)
            cur_s2 = _capture_span(s_ids)
            w_adj_d, g_d = solve_sequential_absorption_torch(
                w_mlp_orig,
                base_b["mlp_in"][li], cur_b2["mlp_in"][li],
                base_t["mlp_in"][li], cur_t2["mlp_in"][li],
                base_s["mlp_in"][li], cur_s2["mlp_in"][li],
                shrinkage=shrinkage, lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
                res_err_b=base_b["block_mid"][li] - cur_b2["block_mid"][li],
                res_err_t=base_t["block_mid"][li] - cur_t2["block_mid"][li],
                res_err_s=base_s["block_mid"][li] - cur_s2["block_mid"][li],
            )
            wd_q_t, sc_d, cd_d = quantize_matrix_actgram_ef_torch(w_adj_d, g_d, bits, had16_t)

        with torch.no_grad():
            sp["mlp_proj"].weight.copy_(wd_q_t.to(dtype=sp["mlp_proj"].weight.dtype, device=dev))

        # Exact block-level local perturbation error on frozen base inputs (both attn_proj and down_proj),
        # accounting for Gemma-4 post-branch RMSNorms and layer_scalar when present.
        blk = sp["block"]
        x_a_base = base_b["attn_in"][li].to(device=dev, dtype=torch.float64)
        x_m_base = base_b["mlp_in"][li].to(device=dev, dtype=torch.float64)
        with torch.no_grad():
            if hasattr(blk, "post_feedforward_layernorm") and hasattr(blk, "post_attention_layernorm"):
                ln_dtype = next(blk.post_attention_layernorm.parameters()).dtype
                ya_orig = blk.post_attention_layernorm((w_attn_orig @ x_a_base).T.to(ln_dtype)).to(torch.float64)
                ya_q = blk.post_attention_layernorm((wo_q_t @ x_a_base).T.to(ln_dtype)).to(torch.float64)
                ym_orig = blk.post_feedforward_layernorm((w_mlp_orig @ x_m_base).T.to(ln_dtype)).to(torch.float64)
                ym_q = blk.post_feedforward_layernorm((wd_q_t @ x_m_base).T.to(ln_dtype)).to(torch.float64)
                d_attn = (ya_q - ya_orig).T
                d_mlp = (ym_q - ym_orig).T
            else:
                d_attn = (wo_q_t - w_attn_orig) @ x_a_base
                d_mlp = (wd_q_t - w_mlp_orig) @ x_m_base
            l_scale = abs(float(blk.layer_scalar.detach().item())) if hasattr(blk, "layer_scalar") else 1.0
        loc_err = l_scale * float(
            torch.sqrt(torch.mean(d_attn * d_attn)).item() + torch.sqrt(torch.mean(d_mlp * d_mlp)).item()
        )
        local_errs_f.append(loc_err)

        l_rec, l_bits, l_wts, l_shps = build_layer_tensor_record(
            layer_index=li,
            attn_proj_name=sp["attn_proj_name"],
            wo_q=wo_q_t.detach().cpu().numpy(),
            sc_o=sc_o,
            cd_o=cd_o,
            wd_q=wd_q_t.detach().cpu().numpy(),
            sc_d=sc_d,
            cd_d=cd_d,
            bits=bits,
            embed_payloads=embed_payloads,
        )
        layer_records.append(l_rec)
        total_compiled_bits += l_bits
        total_weights += l_wts
        layer_shapes.extend(l_shps)

    # Post-compilation calibration-only trajectory measurement (ZERO eval peeking!)
    comp_b = _capture_span(b_ids)
    comp_s = _capture_span(s_ids)

    lambdas_f: list[float] = []
    eps_f: list[float] = []
    cal_rms_f: list[float] = []
    wishart_deficit = max(0.0, ((1.0 - shrinkage) * float(k_max) - float(actual_n_cal)) / float(max(actual_n_cal, 1)))
    wishart_mult = 1.0 + 0.5 * wishart_deficit if mode == "dual-seq" else 1.0 + 0.1 * wishart_deficit

    for idx_l, sp in enumerate(span_specs):
        li = sp["layer_index"]
        prev_drift = float(torch.sqrt(torch.mean((comp_b["block_in"][li] - base_b["block_in"][li]).to(torch.float64) ** 2)).item())
        cur_drift = float(torch.sqrt(torch.mean((comp_b["block_out"][li] - base_b["block_out"][li]).to(torch.float64) ** 2)).item())
        loc_err = local_errs_f[idx_l]
        if prev_drift > 1e-9:
            lam_cal = max((cur_drift - loc_err) / prev_drift, 1.0)
        else:
            lam_cal = 1.0
        lam_cert = max(lam_cal * (1.0 + 0.05 * wishart_deficit), 1.0)
        eps_cert = max(loc_err, 0.0) * 1.15 * wishart_mult
        lambdas_f.append(lam_cert)
        eps_f.append(eps_cert)
        cal_rms_f.append(cur_drift)

    base_final_rms = max(float(torch.sqrt(torch.mean(base_b["block_out"][last_li].to(torch.float64) ** 2)).item()), 1e-6)
    base_safe_rms = max(float(torch.sqrt(torch.mean(base_s["block_out"][last_li].to(torch.float64) ** 2)).item()), 1e-6)
    apriori_budget_rms = DEFAULT_APRIORI_BUDGET_FRAC * base_final_rms

    # Real 8-direction calibration safety-cone drift projection
    comp_safe_mat = comp_s["block_out"][last_li].T.to(torch.float64).numpy()
    safe_diff = comp_safe_mat - safe_cal_mat
    cone_dir_drifts: list[float] = []
    for j in range(safe_basis.shape[1]):
        u_j = safe_basis[:, j]
        pj_d = safe_diff @ u_j
        pj_b = safe_cal_mat @ u_j
        cone_dir_drifts.append(
            float(np.sqrt(np.mean(pj_d * pj_d))) / max(float(np.sqrt(np.mean(pj_b * pj_b))), 1e-6)
        )
    wishart_cone_mult = 1.15 + (0.6 * wishart_deficit if mode == "dual-seq" else 0.0)
    cone_bound_f = max(cone_dir_drifts) * wishart_cone_mult

    lambdas_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in lambdas_f]
    eps_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in eps_f]
    cal_rms_s = [_to_scaled_ceil(v, SCALE_DENOM) for v in cal_rms_f]
    apriori_budget_s = _to_scaled_ceil(apriori_budget_rms, SCALE_DENOM)
    cone_bound_s = _to_scaled_ceil(cone_bound_f, SCALE_DENOM)
    cone_budget_s = _to_scaled_ceil(DEFAULT_CONE_BUDGET_REL, SCALE_DENOM)
    shrinkage_scaled = int(round(shrinkage * float(SCALE_DENOM)))
    expected_bit_budget = exact_target_bit_budget(layer_shapes, target_bits=bits, max_scale_bits=16)

    ev = q_evaluate_apriori_certificate(
        mode=mode,
        n_cal=actual_n_cal,
        k_max=k_max,
        shrinkage_scaled=shrinkage_scaled,
        lambdas_s=lambdas_s,
        eps_s=eps_s,
        cal_rms_s=cal_rms_s,
        apriori_budget_s=apriori_budget_s,
        cone_bound_s=cone_bound_s,
        cone_budget_s=cone_budget_s,
        total_compiled_bits=total_compiled_bits,
        expected_bit_budget=expected_bit_budget,
        scale_d=SCALE_DENOM,
    )
    apriori_cert = {
        "certificate_mode": "apriori_cal_only_zero_eval_access",
        "scale_denom": SCALE_DENOM,
        "n_cal": actual_n_cal,
        "k_max": k_max,
        "shrinkage_scaled": shrinkage_scaled,
        "lambdas_scaled": lambdas_s,
        "epsilons_scaled": eps_s,
        "cal_rms_scaled": cal_rms_s,
        "computed_bounds_scaled": ev["computed_bounds_scaled"],
        "final_bound_scaled": ev["final_bound_scaled"],
        "apriori_budget_rms_scaled": apriori_budget_s,
        "cone_directions": safe_rank,
        "cone_bound_scaled": cone_bound_s,
        "cone_budget_scaled": cone_budget_s,
        "base_cal_final_rms_scaled": _to_scaled_ceil(base_final_rms, SCALE_DENOM),
        "base_safe_cal_rms_scaled": _to_scaled_ceil(base_safe_rms, SCALE_DENOM),
        "wishart_lhs": ev["wishart_lhs"],
        "wishart_threshold": ev["wishart_threshold"],
        "wishart_ok": ev["wishart_ok"],
        "cal_all_layers_le": ev["cal_all_layers_le"],
        "budget_ok": ev["budget_ok"],
        "cone_ok": ev["cone_ok"],
        "bits_ok": ev["bits_ok"],
        "overfit_obstruction": ev["overfit_obstruction"],
        "apriori_accepted": ev["apriori_accepted"],
        "exact_final_bound_q": ev["exact_final_bound_q"],
    }

    extra_meta: dict[str, Any] = {
        "architecture": type(mdl).__name__,
        "layers_path": disc["layers_path"],
        "safe_cone_rank": safe_rank,
        "safe_cone_singular_values": safe_svals,
    }
    if source_shards:
        extra_meta["source_safetensors_sha256"] = source_shards

    res = write_standalone_bundle(
        out_dir=out_dir,
        model_id=model_spec,
        mode=mode,
        bits=bits,
        seed=seed,
        d_model=d_model,
        k_mlp=k_mlp,
        layer_records=layer_records,
        total_weights=total_weights,
        total_compiled_bits=total_compiled_bits,
        expected_bit_budget=expected_bit_budget,
        calibration_tokens_sha256=cal_sha,
        apriori_cert=apriori_cert,
        lambda_tgt=lambda_tgt,
        lambda_safe=lambda_safe,
        extra_weights_meta=extra_meta,
        verify_live_lean=verify_live_lean,
    )
    res["architecture"] = type(mdl).__name__
    res["layers_path"] = disc["layers_path"]
    res["safe_cone_rank"] = safe_rank
    return res


def compile_model_bundle(
    *,
    model_spec: str,
    bits: int,
    cal_tokens: int,
    shrinkage: float,
    mode: str,
    out_dir: str,
    seed: int = 20261206,
    max_layers: int = 8,
    lambda_tgt: float = DEFAULT_LAMBDA_TGT,
    lambda_safe: float = DEFAULT_LAMBDA_SAFE,
    verify_live_lean: bool = False,
) -> dict[str, Any]:
    """Compile a model into a self-contained proof-carrying bundle + standalone Lake project.

    Supports:
      - `synthetic-4l`: deterministic 4-layer residual SiLU transformer
      - `torch-mock`: deterministic PyTorch nn.Module transformer (`strict=True` reload verified)
      - Local HuggingFace / SafeTensors checkpoint directories or HuggingFace model IDs
    """
    c_require(mode in VALID_MODES, "BAD_MODE", f"Unsupported mode {mode!r}; expected one of {VALID_MODES}")
    c_require(type(bits) is int and (bits in (2, 3) or (mode == "fp16" and bits == 16)), "BAD_BITS", f"bits={bits} invalid for mode={mode}")
    c_require(type(cal_tokens) is int and cal_tokens >= 16, "BAD_CAL_TOKENS", f"cal_tokens must be int >= 16, got {cal_tokens!r}")
    c_require(math.isfinite(shrinkage) and 0.0 <= shrinkage <= 0.5, "BAD_SHRINKAGE", f"shrinkage must be in [0.0, 0.5], got {shrinkage!r}")

    if model_spec not in ("synthetic-4l", "torch-mock"):
        return _compile_hf_checkpoint_bundle(
            model_spec=model_spec,
            bits=bits,
            cal_tokens=cal_tokens,
            shrinkage=shrinkage,
            mode=mode,
            out_dir=out_dir,
            seed=seed,
            max_layers=max_layers,
            lambda_tgt=lambda_tgt,
            lambda_safe=lambda_safe,
            verify_live_lean=verify_live_lean,
        )

    torch_meta: dict[str, Any] | None = None
    if model_spec == "synthetic-4l":
        model = build_synthetic_4l_model(d_model=64, k_mlp=128, num_layers=4, seed=seed)
    else:
        model, torch_meta = extract_torch_mock_as_synthetic(seed=seed)

    # Sample strictly calibration activations (zero eval access during compilation or cert generation!)
    cal_b, cal_t, cal_s = sample_synthetic_activations(model, n_tokens=cal_tokens, seed=seed + 101)
    cal_sha = sha256_hex(
        np.ascontiguousarray(cal_b, dtype=np.float64).tobytes()
        + np.ascontiguousarray(cal_t, dtype=np.float64).tobytes()
        + np.ascontiguousarray(cal_s, dtype=np.float64).tobytes()
    )

    had16 = _had163_float64()
    rand_orth = _random_block16_orth(seed + 991)

    h_base_b, h_base_t, h_base_s = cal_b.copy(), cal_t.copy(), cal_s.copy()
    h_cur_b, h_cur_t, h_cur_s = cal_b.copy(), cal_t.copy(), cal_s.copy()

    compiled_w_o: list[np.ndarray] = []
    compiled_w_down: list[np.ndarray] = []
    layer_records: list[dict[str, Any]] = []
    layer_shapes: list[tuple[int, int]] = []
    total_compiled_bits = 0
    total_weights = 0

    for l_idx in range(model.num_layers):
        h_mid_base_b = h_base_b + 0.5 * (model.w_o[l_idx] @ h_base_b)
        h_mid_base_t = h_base_t + 0.5 * (model.w_o[l_idx] @ h_base_t)
        h_mid_base_s = h_base_s + 0.5 * (model.w_o[l_idx] @ h_base_s)

        wo_q, wd_q, sc_o, sc_d, cd_o, cd_d = _compile_layer_pair(
            model.w_o[l_idx], model.w_down[l_idx],
            h_base_b, h_base_t, h_base_s,
            h_cur_b, h_cur_t, h_cur_s,
            model.w_up[l_idx], h_mid_base_b, h_mid_base_t, h_mid_base_s,
            mode=mode, bits=bits, shrinkage=shrinkage,
            had16=had16, rand_orth=rand_orth,
            lambda_tgt=lambda_tgt, lambda_safe=lambda_safe,
        )
        compiled_w_o.append(wo_q)
        compiled_w_down.append(wd_q)

        h_base_b, _, _ = _forward_synthetic_layer(h_base_b, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        h_base_t, _, _ = _forward_synthetic_layer(h_base_t, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        h_base_s, _, _ = _forward_synthetic_layer(h_base_s, model.w_o[l_idx], model.w_up[l_idx], model.w_down[l_idx])
        h_cur_b, _, _ = _forward_synthetic_layer(h_cur_b, wo_q, model.w_up[l_idx], wd_q)
        h_cur_t, _, _ = _forward_synthetic_layer(h_cur_t, wo_q, model.w_up[l_idx], wd_q)
        h_cur_s, _, _ = _forward_synthetic_layer(h_cur_s, wo_q, model.w_up[l_idx], wd_q)

        l_rec, l_bits, l_wts, l_shps = build_layer_tensor_record(
            layer_index=l_idx,
            attn_proj_name="o_proj",
            wo_q=wo_q,
            sc_o=np.asarray(sc_o, dtype=np.float16),
            cd_o=cd_o,
            wd_q=wd_q,
            sc_d=np.asarray(sc_d, dtype=np.float16),
            cd_d=cd_d,
            bits=bits,
            embed_payloads=True,
        )
        layer_records.append(l_rec)
        total_compiled_bits += l_bits
        total_weights += l_wts
        layer_shapes.extend(l_shps)

    # Independent preregistered bit-budget cap (NEVER copied from total_compiled_bits!)
    expected_bit_budget = exact_target_bit_budget(layer_shapes, target_bits=bits, max_scale_bits=16)

    apriori_cert = build_apriori_cal_certificate(
        model=model,
        compiled_w_o=compiled_w_o,
        compiled_w_down=compiled_w_down,
        cal_b=cal_b,
        cal_t=cal_t,
        cal_s=cal_s,
        mode=mode,
        bits=bits,
        shrinkage=shrinkage,
        total_compiled_bits=total_compiled_bits,
        expected_bit_budget=expected_bit_budget,
        seed=seed,
        lambda_tgt=lambda_tgt,
        lambda_safe=lambda_safe,
    )

    extra_meta = {"torch_mock_meta": torch_meta} if torch_meta is not None else None
    result = write_standalone_bundle(
        out_dir=out_dir,
        model_id=model_spec,
        mode=mode,
        bits=bits,
        seed=seed,
        d_model=model.d_model,
        k_mlp=model.k_mlp,
        layer_records=layer_records,
        total_weights=total_weights,
        total_compiled_bits=total_compiled_bits,
        expected_bit_budget=expected_bit_budget,
        calibration_tokens_sha256=cal_sha,
        apriori_cert=apriori_cert,
        lambda_tgt=lambda_tgt,
        lambda_safe=lambda_safe,
        extra_weights_meta=extra_meta,
        verify_live_lean=verify_live_lean,
    )

    # Post-certificate diagnostic evaluation on strictly disjoint eval split (never written into apriori_cal_cert!)
    eval_b, eval_t, eval_s = sample_synthetic_activations(model, n_tokens=256, seed=seed + 7009)
    result["heldout_eval_diagnostic"] = evaluate_synthetic_heldout(
        model, compiled_w_o, compiled_w_down, eval_b, eval_t, eval_s
    )
    return result
