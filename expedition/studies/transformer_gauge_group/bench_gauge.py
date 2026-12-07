"""Calibrated CPU Transformer-Block Quantization Benchmark for EXP-TRANSFORMER-GAUGE-GROUP.

Explicitly `synthetic_proxy` (CPU-only, pure Python + NumPy, 0 GPU, 0 multi-GB weights),
calibrated to `wc-opti` R05 heavy-tailed outlier spectra across 5 preregistered seeds
(202601..202605), 3 QK-Norm regimes, 3 quantizers (`NVFP4_g16`, `INT4_g64`, `BW16_int_g64`),
2 quantization scopes (`W4_only`, `W4_KV4`), 4 strictly zero-runtime-op arms (`Id`,
`QuaRot_R2_O`, `Diag_only`, `Full_Free_GL`), 1 segregated online reference (`Online_U64_Ref`),
and 5 deliberate empirical obstruction probes.

Zero shared code with `oracle.py`.
"""

from __future__ import annotations

import json
import math
import sys
from typing import Any, Callable, Sequence

import numpy as np


PREREG_SEEDS: tuple[int, ...] = (202601, 202602, 202603, 202604, 202605)
D_MODEL = 128
N_Q_HEADS = 4
N_KV_HEADS = 2
D_HEAD = 64
D_FF = 256
SEQ_LEN = 16
BATCH_CAL = 16
BATCH_EVAL = 16
RMS_EPS = 1e-6

FP4_E2M1_GRID = np.array(
    [-6.0, -4.0, -3.0, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0],
    dtype=np.float64,
)


class BenchError(RuntimeError):
    """Fail-closed benchmark invariant error."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if type(cond) is not bool or not cond:
        raise BenchError(code, message)


def validate_strict_int(value: Any, name: str) -> int:
    require_ok(type(value) is int, "BENCH_STRICT_INT", f"{name} must be exact int")
    return value


def build_rm14_codewords() -> tuple[np.ndarray, set[int]]:
    """Construct the 32 binary codewords of Reed-Muller RM(1, 4) in {0, 1}^16."""
    basis = [
        [1] * 16,
        [(i >> 0) & 1 for i in range(16)],
        [(i >> 1) & 1 for i in range(16)],
        [(i >> 2) & 1 for i in range(16)],
        [(i >> 3) & 1 for i in range(16)],
    ]
    rows: list[list[int]] = []
    masks: set[int] = set()
    for bits in range(32):
        vec = [0] * 16
        for b_idx in range(5):
            if (bits >> b_idx) & 1:
                for pos in range(16):
                    vec[pos] ^= basis[b_idx][pos]
        mask = 0
        for pos, val in enumerate(vec):
            if val:
                mask |= 1 << pos
        rows.append(vec)
        masks.add(mask)
    require_ok(len(masks) == 32, "BW16_RM14_SIZE", "RM(1,4) must have 32 distinct codewords")
    return np.array(rows, dtype=np.float64), masks


RM14_ARRAY, RM14_MASKS = build_rm14_codewords()


def build_sylvester_hadamard(n: int) -> np.ndarray:
    """Normalized orthogonal Sylvester Hadamard matrix of power-of-two order n."""
    validate_strict_int(n, "n")
    require_ok(n > 0 and (n & (n - 1)) == 0, "HAD_POW2", "order must be a power of 2")
    h = np.array([[1.0]], dtype=np.float64)
    while h.shape[0] < n:
        h = np.block([[h, h], [h, -h]])
    u = h / math.sqrt(float(n))
    err = float(np.max(np.abs(u.T @ u - np.eye(n, dtype=np.float64))))
    require_ok(err <= 1e-13, "HAD_NOT_ORTH", f"U_{n} orthogonality error {err}")
    return u


U64 = build_sylvester_hadamard(64)
U256_BLOCK64 = np.kron(np.eye(D_FF // 64, dtype=np.float64), U64)


def _cvp_d16(u: np.ndarray) -> np.ndarray:
    """Exact closest point in D_16 = {z in Z^16 : sum(z) even} for shape (..., 16)."""
    z = np.rint(u)
    parity = (np.sum(z.astype(np.int64), axis=-1) & 1) != 0
    if bool(np.any(parity)):
        diff = u - z
        # Flip the coordinate with largest |u_i - z_i| toward u_i (tie-break deterministically)
        idx = np.argmax(np.abs(diff), axis=-1)
        flat_z = z.reshape(-1, 16)
        flat_diff = diff.reshape(-1, 16)
        flat_idx = idx.reshape(-1)
        flat_par = parity.reshape(-1)
        rows = np.nonzero(flat_par)[0]
        cols = flat_idx[rows]
        step = np.where(flat_diff[rows, cols] >= 0.0, 1.0, -1.0)
        flat_z[rows, cols] += step
        z = flat_z.reshape(u.shape)
    return z


def _cvp_bw16_int(x: np.ndarray, chunk: int = 256) -> np.ndarray:
    """Exact closest lattice point in BW_16^int = 2 D_16 + RM(1, 4) for shape (N, 16)."""
    n_blk = x.shape[0]
    out = np.empty_like(x)
    for start in range(0, n_blk, chunk):
        end = min(start + chunk, n_blk)
        xb = x[start:end]
        u = (xb[:, None, :] - RM14_ARRAY[None, :, :]) * 0.5
        z = _cvp_d16(u)
        cand = 2.0 * z + RM14_ARRAY[None, :, :]
        dist = np.sum((xb[:, None, :] - cand) ** 2, axis=-1)
        best_cid = np.argmin(dist, axis=-1)
        out[start:end] = cand[np.arange(end - start), best_cid, :]
    return out


def _verify_bw16_membership_batch(vecs: np.ndarray) -> None:
    """Verify every decoded 16D vector belongs strictly to BW_16^int."""
    r = np.rint(vecs)
    require_ok(
        bool(np.all(np.abs(vecs - r) <= 1e-9)),
        "BW16_NON_INTEGER",
        "decoded BW_16^int point is non-integer",
    )
    ri = r.astype(np.int64)
    sums = np.sum(ri, axis=-1)
    require_ok(
        bool(np.all((sums & 3) == 0)),
        "BW16_SUM_MOD4",
        "decoded BW_16^int point violates sum == 0 mod 4",
    )
    bits = (ri & 1).astype(np.int64)
    powers = (1 << np.arange(16, dtype=np.int64))
    masks = bits @ powers
    for m in masks.tolist():
        require_ok(m in RM14_MASKS, "BW16_RM14_FAIL", f"mask {m} not in RM(1,4)")


def quantize_nvfp4_g16(w: np.ndarray) -> np.ndarray:
    """Per-16 group E2M1 FP4 quantization along last axis."""
    orig_shape = w.shape
    dim = orig_shape[-1]
    require_ok(dim % 16 == 0, "QUANT_SHAPE_G16", f"dim {dim} not divisible by 16")
    y = w.reshape(-1, dim // 16, 16)
    m = np.max(np.abs(y), axis=-1, keepdims=True)
    scale = np.where(m == 0.0, 1.0, m) / 6.0
    z = y / scale
    idx = np.argmin(np.abs(z[..., None] - FP4_E2M1_GRID), axis=-1)
    return (FP4_E2M1_GRID[idx] * scale).reshape(orig_shape)


def quantize_int4_g64(w: np.ndarray) -> np.ndarray:
    """Per-64 group symmetric INT4 [-7, 7] quantization along last axis."""
    orig_shape = w.shape
    dim = orig_shape[-1]
    require_ok(dim % 64 == 0, "QUANT_SHAPE_G64", f"dim {dim} not divisible by 64")
    y = w.reshape(-1, dim // 64, 64)
    m = np.max(np.abs(y), axis=-1, keepdims=True)
    scale = np.where(m == 0.0, 1.0, m) / 7.0
    q = np.clip(np.rint(y / scale), -7.0, 7.0)
    return (q * scale).reshape(orig_shape)


BW16_COVOL_INV = 2.0 ** (-0.75)  # vol(BW_16^int)^{-1/16} = (2^12)^{-1/16} = 2^{-3/4}


def quantize_bw16_int_g64(w: np.ndarray) -> np.ndarray:
    """Covolume-matched 4-bit Barnes-Wall BW_16^int lattice quantization (group-64 scale)."""
    orig_shape = w.shape
    dim = orig_shape[-1]
    require_ok(dim % 64 == 0, "QUANT_SHAPE_BW16", f"dim {dim} not divisible by 64")
    y64 = w.reshape(-1, dim // 64, 64)
    m = np.max(np.abs(y64), axis=-1, keepdims=True)
    # Effective step delta matches INT4_g64 covolume per coordinate: delta = (max_abs/7) * 2^{-3/4}
    step = (np.where(m == 0.0, 1.0, m) / 7.0) * BW16_COVOL_INV
    # Reshape each 64-group into four 16D blocks sharing step
    y16 = y64.reshape(-1, 4, 16)
    s16 = np.broadcast_to(step.reshape(-1, 1, 1), y16.shape)
    u = (y16 / s16).reshape(-1, 16)
    lat = _cvp_bw16_int(u)
    _verify_bw16_membership_batch(lat)
    out = (lat.reshape(y16.shape) * s16).reshape(orig_shape)
    return out


QUANTIZERS: dict[str, Callable[[np.ndarray], np.ndarray]] = {
    "NVFP4_g16": quantize_nvfp4_g16,
    "INT4_g64": quantize_int4_g64,
    "BW16_int_g64": quantize_bw16_int_g64,
}


def build_rope_cos_sin(seq_len: int, d_head: int, base: float = 10000.0) -> tuple[np.ndarray, np.ndarray]:
    half = d_head // 2
    inv_freq = 1.0 / (base ** (np.arange(0, half, dtype=np.float64) * 2.0 / float(d_head)))
    pos = np.arange(seq_len, dtype=np.float64)
    angles = np.outer(pos, inv_freq)  # (seq_len, half)
    return np.cos(angles), np.sin(angles)


ROPE_COS, ROPE_SIN = build_rope_cos_sin(SEQ_LEN, D_HEAD)


def apply_rope(x: np.ndarray) -> np.ndarray:
    """Apply standard interleaved 2D RoPE along last dim d_head=64 for shape (B, H, T, d_head)."""
    x0 = x[..., 0::2]
    x1 = x[..., 1::2]
    c = ROPE_COS[None, None, :, :]
    s = ROPE_SIN[None, None, :, :]
    y0 = c * x0 - s * x1
    y1 = s * x0 + c * x1
    out = np.empty_like(x)
    out[..., 0::2] = y0
    out[..., 1::2] = y1
    return out


def rmsnorm(x: np.ndarray, gamma: np.ndarray, eps: float = RMS_EPS) -> np.ndarray:
    ms = np.mean(x * x, axis=-1, keepdims=True)
    return (x / np.sqrt(ms + eps)) * gamma


def silu(x: np.ndarray) -> np.ndarray:
    # Numerically stable sigmoid without overflow
    pos = x >= 0.0
    sig = np.empty_like(x)
    sig[pos] = 1.0 / (1.0 + np.exp(-x[pos]))
    ex = np.exp(x[~pos])
    sig[~pos] = ex / (1.0 + ex)
    return x * sig


def _heavy_tail_matrix(rng: np.random.Generator, shape: tuple[int, ...], scale: float) -> np.ndarray:
    raw = rng.standard_t(3.0, size=shape)
    clipped = np.clip(raw, -12.0, 12.0)
    return (clipped / math.sqrt(3.0)) * scale


def make_synthetic_proxy_block(seed: int, regime: str) -> dict[str, Any]:
    """Generate calibrated `synthetic_proxy` GQA+RoPE+SwiGLU block matched to wc-opti R05 outlier spectra."""
    validate_strict_int(seed, "seed")
    require_ok(
        regime in ("no_qk_norm", "qk_norm_pair_uniform", "qk_norm_nonuniform"),
        "BENCH_UNKNOWN_REGIME",
        f"unknown regime: {regime}",
    )
    rng = np.random.default_rng(seed)

    def _unit_rms(vec: np.ndarray) -> np.ndarray:
        return vec / math.sqrt(float(np.mean(vec * vec)))

    # Multi-scale channel profile spanning 100x variance (10x amplitude) matching wc-opti R05,
    # RMS-normalized to realistic O(1) residual-stream & attention-logit magnitudes:
    g1_base = _unit_rms(np.tile(np.array([8.0, 4.0, 2.5, 1.8] + [1.0] * 12, dtype=np.float64), D_MODEL // 16))
    g2_base = _unit_rms(np.tile(np.array([7.0, 3.5, 2.0, 1.5] + [1.0] * 12, dtype=np.float64), D_MODEL // 16))
    gamma1 = g1_base * rng.uniform(0.9, 1.1, size=D_MODEL)
    gamma2 = g2_base * rng.uniform(0.9, 1.1, size=D_MODEL)

    # Head-channel outlier spectrum for V -> O (heterogeneous V row scales & opposing W_O col scales!)
    # Matches wc-opti R05 intra-heavy spectrum: 100x variance ratio across the 64 head channels
    v_row_profile = _unit_rms(
        np.tile(np.array([10.0, 5.0, 3.0, 2.0] + [1.0] * 12, dtype=np.float64), D_HEAD // 16)
    )
    o_col_profile = _unit_rms(
        np.tile(np.array([0.25, 0.4, 0.6, 0.8] + [1.2] * 12, dtype=np.float64), D_HEAD // 16)
    )

    # RoPE plane-wise asymmetric Q vs K energy profiles + within-pair (2i vs 2i+1) outlier spikes
    q_plane_scale = np.geomspace(4.0, 0.25, D_HEAD // 2)
    k_plane_scale = np.geomspace(0.25, 4.0, D_HEAD // 2)
    q_row_scale = np.empty(D_HEAD, dtype=np.float64)
    k_row_scale = np.empty(D_HEAD, dtype=np.float64)
    # Within each RoPE pair (2i, 2i+1), coordinate 2i is a 5x outlier vs 2i+1
    q_row_scale[0::2] = q_plane_scale * 2.5
    q_row_scale[1::2] = q_plane_scale * 0.5
    k_row_scale[0::2] = k_plane_scale * 2.5
    k_row_scale[1::2] = k_plane_scale * 0.5
    q_row_scale = _unit_rms(q_row_scale)
    k_row_scale = _unit_rms(k_row_scale)

    w_q = np.empty((N_Q_HEADS, D_HEAD, D_MODEL), dtype=np.float64)
    for r in range(N_Q_HEADS):
        w_q[r] = _heavy_tail_matrix(rng, (D_HEAD, D_MODEL), 1.0 / math.sqrt(D_MODEL)) * q_row_scale[:, None]

    w_k = np.empty((N_KV_HEADS, D_HEAD, D_MODEL), dtype=np.float64)
    for h in range(N_KV_HEADS):
        w_k[h] = _heavy_tail_matrix(rng, (D_HEAD, D_MODEL), 1.0 / math.sqrt(D_MODEL)) * k_row_scale[:, None]

    w_v = np.empty((N_KV_HEADS, D_HEAD, D_MODEL), dtype=np.float64)
    for h in range(N_KV_HEADS):
        w_v[h] = _heavy_tail_matrix(rng, (D_HEAD, D_MODEL), 1.0 / math.sqrt(D_MODEL)) * v_row_profile[:, None]

    w_o = np.empty((N_Q_HEADS, D_MODEL, D_HEAD), dtype=np.float64)
    for r in range(N_Q_HEADS):
        w_o[r] = _heavy_tail_matrix(rng, (D_MODEL, D_HEAD), 1.0 / math.sqrt(N_Q_HEADS * D_HEAD)) * o_col_profile[None, :]

    # SwiGLU weights with heterogeneous up->down channel scales spanning 100x variance
    up_row_profile = _unit_rms(
        np.tile(np.array([10.0, 5.0, 3.0, 2.0] + [1.0] * 12, dtype=np.float64), D_FF // 16)
    )
    down_col_profile = _unit_rms(
        np.tile(np.array([0.25, 0.4, 0.6, 0.8] + [1.2] * 12, dtype=np.float64), D_FF // 16)
    )
    w_gate = _heavy_tail_matrix(rng, (D_FF, D_MODEL), 1.0 / math.sqrt(D_MODEL))
    w_up = _heavy_tail_matrix(rng, (D_FF, D_MODEL), 1.0 / math.sqrt(D_MODEL)) * up_row_profile[:, None]
    w_down = _heavy_tail_matrix(rng, (D_MODEL, D_FF), 1.0 / math.sqrt(D_FF)) * down_col_profile[None, :]

    # QK-Norm gains
    if regime == "no_qk_norm":
        qk_gamma_q = None
        qk_gamma_k = None
    elif regime == "qk_norm_pair_uniform":
        pair_q = rng.uniform(0.7, 1.6, size=(N_Q_HEADS, D_HEAD // 2))
        pair_k = rng.uniform(0.7, 1.6, size=(N_KV_HEADS, D_HEAD // 2))
        qk_gamma_q = np.repeat(pair_q, 2, axis=-1)
        qk_gamma_k = np.repeat(pair_k, 2, axis=-1)
    else:
        qk_gamma_q = rng.uniform(0.5, 2.2, size=(N_Q_HEADS, D_HEAD))
        qk_gamma_k = rng.uniform(0.5, 2.2, size=(N_KV_HEADS, D_HEAD))
        # Guarantee strictly non-uniform pairs gamma_{2i} != gamma_{2i+1}
        qk_gamma_q[:, 0::2] *= 1.5
        qk_gamma_k[:, 0::2] *= 1.5

    return {
        "regime": regime,
        "kv_of": tuple(r // (N_Q_HEADS // N_KV_HEADS) for r in range(N_Q_HEADS)),
        "gamma1": gamma1,
        "W_Q": w_q,
        "W_K": w_k,
        "W_V": w_v,
        "W_O": w_o,
        "qk_gamma_q": qk_gamma_q,
        "qk_gamma_k": qk_gamma_k,
        "gamma2": gamma2,
        "W_gate": w_gate,
        "W_up": w_up,
        "W_down": w_down,
        "online_u64_mlp": False,
        "extra_runtime_ops": 0,
    }


def make_token_batch(seed: int, stream_tag: int, batch_size: int) -> np.ndarray:
    """Disjoint calibration (tag=1) vs evaluation (tag=2) residual-stream batches."""
    validate_strict_int(seed, "seed")
    validate_strict_int(stream_tag, "stream_tag")
    validate_strict_int(batch_size, "batch_size")
    rng = np.random.default_rng(seed * 100 + stream_tag)
    ch_scale = np.tile(np.array([4.0, 2.5, 1.8, 1.3] + [1.0] * 12, dtype=np.float64), D_MODEL // 16)
    x = rng.standard_normal(size=(batch_size, SEQ_LEN, D_MODEL)) * ch_scale[None, None, :]
    return x


def clone_block(blk: dict[str, Any]) -> dict[str, Any]:
    out = dict(blk)
    for key in ("gamma1", "W_Q", "W_K", "W_V", "W_O", "gamma2", "W_gate", "W_up", "W_down"):
        out[key] = blk[key].copy()
    if blk["qk_gamma_q"] is not None:
        out["qk_gamma_q"] = blk["qk_gamma_q"].copy()
    if blk["qk_gamma_k"] is not None:
        out["qk_gamma_k"] = blk["qk_gamma_k"].copy()
    return out


def forward_block(
    blk: dict[str, Any],
    x: np.ndarray,
    kv_quant_fn: Callable[[np.ndarray], np.ndarray] | None = None,
    return_stats: bool = False,
) -> tuple[np.ndarray, np.ndarray, dict[str, Any]]:
    """Run exact FP64 forward pass of the GQA + RoPE (+ optional QK-Norm) + SwiGLU block."""
    bsz, t_len, _ = x.shape
    kv_of: tuple[int, ...] = blk["kv_of"]

    # Pre-Attention RMSNorm
    x_norm1 = rmsnorm(x, blk["gamma1"])  # (B, T, d_model)

    # Projections: Q (B, n_q, T, d_h), K (B, n_kv, T, d_h), V (B, n_kv, T, d_h)
    q = np.einsum("btd,hjd->bhtj", x_norm1, blk["W_Q"])
    k = np.einsum("btd,hjd->bhtj", x_norm1, blk["W_K"])
    v = np.einsum("btd,hjd->bhtj", x_norm1, blk["W_V"])

    # Optional QK-Norm BEFORE RoPE
    if blk["qk_gamma_q"] is not None:
        q = rmsnorm(q, blk["qk_gamma_q"][None, :, None, :])
        k = rmsnorm(k, blk["qk_gamma_k"][None, :, None, :])

    # Optional Q/K activation / KV-cache quantization (per-head / per-group across d_head)
    if kv_quant_fn is not None:
        q_use = kv_quant_fn(q)
        k_use = kv_quant_fn(k)
    else:
        q_use = q
        k_use = k

    # RoPE
    q_rot = apply_rope(q_use)
    k_rot = apply_rope(k_use)

    # GQA causal attention
    k_exp = k_rot[:, list(kv_of), :, :]  # (B, n_q, T, d_h)
    v_exp = v[:, list(kv_of), :, :]      # (B, n_q, T, d_h)
    scale_attn = 1.0 / math.sqrt(float(D_HEAD))
    logits = np.einsum("bhti,bhsi->bhts", q_rot, k_exp) * scale_attn
    causal_mask = np.triu(np.ones((t_len, t_len), dtype=bool), k=1)
    logits_masked = np.where(causal_mask[None, None, :, :], -1e30, logits)
    logits_shift = logits_masked - np.max(logits_masked, axis=-1, keepdims=True)
    exp_l = np.exp(logits_shift)
    alpha = exp_l / np.sum(exp_l, axis=-1, keepdims=True)

    # Context a: (B, n_q, T, d_h), Output projection O
    ctx = np.einsum("bhts,bhsj->bhtj", alpha, v_exp)
    attn_out = np.einsum("bhtj,hdj->btd", ctx, blk["W_O"])
    h1 = x + attn_out

    # Pre-MLP RMSNorm + SwiGLU
    h1_norm = rmsnorm(h1, blk["gamma2"])
    g_pre = h1_norm @ blk["W_gate"].T
    u_pre = h1_norm @ blk["W_up"].T
    hid = silu(g_pre) * u_pre
    if blk["online_u64_mlp"]:
        # Segregated NON_ZERO_OP_ONLINE_REF: online block-64 Hadamard before W_down
        hid_rot = hid @ U256_BLOCK64.T
        mlp_out = hid_rot @ blk["W_down"].T
        runtime_extra_ops = 1
    else:
        mlp_out = hid @ blk["W_down"].T
        runtime_extra_ops = 0
    y = h1 + mlp_out

    stats: dict[str, Any] = {"runtime_extra_ops": runtime_extra_ops}
    if return_stats:
        stats["x_norm1_var"] = np.mean(x_norm1 * x_norm1, axis=(0, 1))
        stats["ctx_var"] = np.mean(ctx * ctx, axis=(0, 2))      # (n_q, d_h)
        stats["v_var"] = np.mean(v * v, axis=(0, 2))            # (n_kv, d_h)
        stats["alpha_sq"] = float(np.mean(np.sum(alpha * alpha, axis=-1)))
        stats["q_var"] = np.mean(q * q, axis=(0, 2))            # (n_q, d_h)
        stats["k_var"] = np.mean(k * k, axis=(0, 2))            # (n_kv, d_h)
        stats["h1_norm_var"] = np.mean(h1_norm * h1_norm, axis=(0, 1))
        stats["hid_var"] = np.mean(hid * hid, axis=(0, 1))      # (d_ff,)
    return y, logits, stats


def _safe_dstar(sigma: np.ndarray, w_sq: np.ndarray) -> np.ndarray:
    """Closed-form D^* = sigma^{1/4} * w_sq^{-1/4}, normalized to unit geometric mean."""
    s_safe = np.maximum(sigma, 1e-12)
    w_safe = np.maximum(w_sq, 1e-12)
    d = (s_safe ** 0.25) * (w_safe ** (-0.25))
    log_gmean = float(np.mean(np.log(d)))
    return d / math.exp(log_gmean)


def _apply_preln_diag(
    gamma: np.ndarray,
    weights: Sequence[np.ndarray],
    act_var: np.ndarray,
) -> tuple[np.ndarray, list[np.ndarray]]:
    w_sq_sum = np.zeros_like(act_var)
    for w in weights:
        w_sq_sum += np.sum(w * w, axis=tuple(range(w.ndim - 1)))
    s = _safe_dstar(act_var, w_sq_sum)
    new_gamma = gamma / s
    new_weights = [w * s for w in weights]
    return new_gamma, new_weights


def _apply_rot_pi4_planes(w: np.ndarray) -> np.ndarray:
    """Apply exact 2D SO(2) rotation R(pi/4) = (1/sqrt(2))[[1,-1],[1,1]] on each (2i, 2i+1) row pair."""
    inv_s2 = 1.0 / math.sqrt(2.0)
    out = np.empty_like(w)
    r0 = w[..., 0::2, :]
    r1 = w[..., 1::2, :]
    out[..., 0::2, :] = inv_s2 * (r0 - r1)
    out[..., 1::2, :] = inv_s2 * (r0 + r1)
    return out


def build_arm_block(base_blk: dict[str, Any], cal_x: np.ndarray, arm: str) -> dict[str, Any]:
    """Construct transformed block for each arm using disjoint calibration data only."""
    blk = clone_block(base_blk)
    regime = blk["regime"]
    kv_of: tuple[int, ...] = blk["kv_of"]

    if arm == "Id":
        blk["extra_runtime_ops"] = 0
        return blk

    if arm == "QuaRot_R2_O":
        # Orthogonal R_2 = U_64 in O(64) on GQA V -> O only (0 extra runtime ops)
        for h in range(N_KV_HEADS):
            blk["W_V"][h] = U64 @ blk["W_V"][h]
        for r in range(N_Q_HEADS):
            blk["W_O"][r] = blk["W_O"][r] @ U64.T
        blk["extra_runtime_ops"] = 0
        return blk

    require_ok(
        arm in ("Diag_only", "Full_Free_GL", "Online_U64_Ref"),
        "BENCH_UNKNOWN_ARM",
        f"unknown arm: {arm}",
    )

    # Step 1: Collect calibration statistics on base block (disjoint cal_x)
    _, _, st0 = forward_block(blk, cal_x, return_stats=True)

    # Step 1a: Shared Pre-Attn RMSNorm diagonal D_ln1^* (folded into gamma1 & W_Q, W_K, W_V)
    new_g1, (new_wq, new_wk, new_wv) = _apply_preln_diag(
        blk["gamma1"], [blk["W_Q"], blk["W_K"], blk["W_V"]], st0["x_norm1_var"]
    )
    blk["gamma1"] = new_g1
    blk["W_Q"] = new_wq
    blk["W_K"] = new_wk
    blk["W_V"] = new_wv

    # Step 1b: Shared Pre-MLP RMSNorm diagonal D_ln2^* (folded into gamma2 & W_gate, W_up)
    new_g2, (new_wg, new_wu) = _apply_preln_diag(
        blk["gamma2"], [blk["W_gate"], blk["W_up"]], st0["h1_norm_var"]
    )
    blk["gamma2"] = new_g2
    blk["W_gate"] = new_wg
    blk["W_up"] = new_wu

    # Step 2: GQA V -> O gauge (M_h = D_vo^{-1} for Diag_only; M_h = U_64 D_vo^{-1} for GL arms)
    # Recompute post-PreLN stats (mathematically invariant, cleanly decoupled)
    _, _, st1 = forward_block(blk, cal_x, return_stats=True)
    kappa_alpha = st1["alpha_sq"]
    for h in range(N_KV_HEADS):
        q_heads = [r for r in range(N_Q_HEADS) if kv_of[r] == h]
        sigma_ctx_h = np.mean(st1["ctx_var"][q_heads], axis=0)
        # Theoretical V->O objective distinction (P2-1):
        # - For `Diag_only` (no U_64), W_V scales by D^{-1} and W_O by D, so W_V quantization
        #   noise propagates through D * D^{-1} = I (independent of d_j); only post-attention
        #   context energy `sigma_ctx_h` enters the d_j^{-2} term.
        # - For `GL(64)` arms (`M_h = U_64 D^{-1}`, `M_h^{-1} = D U_64^T`), U_64 mixes quantized
        #   W_V coordinates before D^{-1} is inverted, coupling `kappa_alpha * v_var` to d_j^{-2}.
        sigma_eff_h = sigma_ctx_h + (kappa_alpha * st1["v_var"][h] if arm != "Diag_only" else 0.0)
        wo_sq_h = np.sum(blk["W_O"][q_heads] ** 2, axis=(0, 1))
        d_vo = _safe_dstar(sigma_eff_h, wo_sq_h)
        if arm == "Diag_only":
            blk["W_V"][h] = (1.0 / d_vo)[:, None] * blk["W_V"][h]
            for r in q_heads:
                blk["W_O"][r] = blk["W_O"][r] * d_vo[None, :]
        else:
            # Joint GL(64): M_h = U_64 @ diag(1/d_vo), M_h^{-1} = diag(d_vo) @ U_64^T
            m_h = U64 * (1.0 / d_vo)[None, :]
            minv_h = d_vo[:, None] * U64.T
            blk["W_V"][h] = m_h @ blk["W_V"][h]
            for r in q_heads:
                blk["W_O"][r] = blk["W_O"][r] @ minv_h

    # Step 3: SwiGLU up -> down exact diagonal gauge D_ff^*
    w_down_sq = np.sum(blk["W_down"] ** 2, axis=0)
    d_ff = _safe_dstar(st1["hid_var"], w_down_sq)
    blk["W_up"] = (1.0 / d_ff)[:, None] * blk["W_up"]
    blk["W_down"] = blk["W_down"] * d_ff[None, :]

    # Step 4: Q <-> K RoPE gauge (regime-aware, strictly respecting Lean obstructions!)
    if regime == "no_qk_norm":
        for h in range(N_KV_HEADS):
            q_heads = [r for r in range(N_Q_HEADS) if kv_of[r] == h]
            # Plane energies E_{Q,p} = E[q_{2p}^2 + q_{2p+1}^2], E_{K,p} = E[k_{2p}^2 + k_{2p+1}^2]
            q_v = np.mean(st1["q_var"][q_heads], axis=0)
            k_v = st1["k_var"][h]
            eq_p = q_v[0::2] + q_v[1::2]
            ek_p = k_v[0::2] + k_v[1::2]
            r_p = _safe_dstar(ek_p, eq_p)  # r_p^* = (E_K / E_Q)^{1/4}
            r_full = np.repeat(r_p, 2)
            for r in q_heads:
                blk["W_Q"][r] = r_full[:, None] * blk["W_Q"][r]
                if arm != "Diag_only":
                    blk["W_Q"][r] = _apply_rot_pi4_planes(blk["W_Q"][r])
            blk["W_K"][h] = (1.0 / r_full)[:, None] * blk["W_K"][h]
            if arm != "Diag_only":
                blk["W_K"][h] = _apply_rot_pi4_planes(blk["W_K"][h])
    elif regime == "qk_norm_pair_uniform":
        # Residual SO(2)^{d_h/2} symmetry commutes with pair-uniform QK-Norm for ALL eps >= 0!
        if arm != "Diag_only":
            blk["W_Q"] = _apply_rot_pi4_planes(blk["W_Q"])
            blk["W_K"] = _apply_rot_pi4_planes(blk["W_K"])
    else:
        # qk_norm_nonuniform: continuous Q<->K gauge is obstructed by Lean Theorem Family 2b!
        pass

    # Step 5: Optional segregated online U_64 reference on SwiGLU intermediate
    if arm == "Online_U64_Ref":
        blk["W_down"] = blk["W_down"] @ U256_BLOCK64.T
        blk["online_u64_mlp"] = True
        blk["extra_runtime_ops"] = 1
    else:
        blk["online_u64_mlp"] = False
        blk["extra_runtime_ops"] = 0

    return blk


def quantize_block_weights(
    blk: dict[str, Any],
    qfn: Callable[[np.ndarray], np.ndarray],
) -> dict[str, Any]:
    qblk = clone_block(blk)
    for key in ("W_Q", "W_K", "W_V", "W_O", "W_gate", "W_up", "W_down"):
        qblk[key] = qfn(blk[key])
    return qblk


def compute_sqnr_db(ref: np.ndarray, approx: np.ndarray) -> float:
    sig = float(np.sum(ref * ref))
    err = float(np.sum((ref - approx) ** 2))
    require_ok(sig > 0.0 and math.isfinite(sig) and math.isfinite(err), "SQNR_NONFINITE", "non-finite signal/err")
    if err <= 1e-30:
        return 300.0
    return 10.0 * math.log10(sig / err)


def run_obstruction_probes(seed: int = PREREG_SEEDS[0]) -> dict[str, Any]:
    """Empirical confirmation of all 5 Lean obstruction theorems (pre-quantization error > 1e-2)."""
    x_eval = make_token_batch(seed, 2, 4)

    # Probe 1: GQA broadcast mismatch (query head 0 vs 1 sharing KV head 0 use different inverses)
    blk_gqa = make_synthetic_proxy_block(seed, "no_qk_norm")
    y_ref_gqa, _, _ = forward_block(blk_gqa, x_eval)
    blk_bad_gqa = clone_block(blk_gqa)
    blk_bad_gqa["W_V"][0] = U64 @ blk_bad_gqa["W_V"][0]
    blk_bad_gqa["W_O"][0] = blk_bad_gqa["W_O"][0] @ U64.T
    # Deliberately omit U64^T on query head 1 (which shares KV head 0)
    y_bad_gqa, _, _ = forward_block(blk_bad_gqa, x_eval)
    p1_err = float(np.max(np.abs(y_ref_gqa - y_bad_gqa)))

    # Probe 2: RoPE non-C^* anisotropic diagonal diag(2, 1) on Q<->K
    blk_bad_rope = clone_block(blk_gqa)
    d_aniso = np.tile(np.array([2.0, 1.0], dtype=np.float64), D_HEAD // 2)
    blk_bad_rope["W_Q"] = d_aniso[None, :, None] * blk_bad_rope["W_Q"]
    blk_bad_rope["W_K"] = (1.0 / d_aniso)[None, :, None] * blk_bad_rope["W_K"]
    y_bad_rope, l_bad_rope, _ = forward_block(blk_bad_rope, x_eval)
    _, l_ref_gqa, _ = forward_block(blk_gqa, x_eval)
    p2_err = float(np.max(np.abs(l_ref_gqa - l_bad_rope)))

    # Probe 3: QK-Norm non-orthogonal C^* scale imbalance under pair-uniform QK-Norm
    blk_pu = make_synthetic_proxy_block(seed, "qk_norm_pair_uniform")
    _, l_ref_pu, _ = forward_block(blk_pu, x_eval)
    blk_bad_pu = clone_block(blk_pu)
    r_imbal = np.repeat(np.geomspace(4.0, 0.25, D_HEAD // 2), 2)
    blk_bad_pu["W_Q"] = r_imbal[None, :, None] * blk_bad_pu["W_Q"]
    blk_bad_pu["W_K"] = (1.0 / r_imbal)[None, :, None] * blk_bad_pu["W_K"]
    _, l_bad_pu, _ = forward_block(blk_bad_pu, x_eval)
    p3_err = float(np.max(np.abs(l_ref_pu - l_bad_pu)))

    # Probe 4: QK-Norm non-uniform gamma breaks SO(2) R(pi/4)
    blk_nu = make_synthetic_proxy_block(seed, "qk_norm_nonuniform")
    _, l_ref_nu, _ = forward_block(blk_nu, x_eval)
    blk_bad_nu = clone_block(blk_nu)
    blk_bad_nu["W_Q"] = _apply_rot_pi4_planes(blk_bad_nu["W_Q"])
    blk_bad_nu["W_K"] = _apply_rot_pi4_planes(blk_bad_nu["W_K"])
    _, l_bad_nu, _ = forward_block(blk_bad_nu, x_eval)
    p4_err = float(np.max(np.abs(l_ref_nu - l_bad_nu)))

    # Probe 5: SwiGLU non-diagonal invertible shear on up -> down
    blk_bad_mlp = clone_block(blk_gqa)
    shear = np.eye(D_FF, dtype=np.float64)
    shear[0, 1] = 1.0
    shear_inv = np.eye(D_FF, dtype=np.float64)
    shear_inv[0, 1] = -1.0
    blk_bad_mlp["W_up"] = shear @ blk_bad_mlp["W_up"]
    blk_bad_mlp["W_down"] = blk_bad_mlp["W_down"] @ shear_inv
    y_bad_mlp, _, _ = forward_block(blk_bad_mlp, x_eval)
    p5_err = float(np.max(np.abs(y_ref_gqa - y_bad_mlp)))

    probes = {
        "gqa_broadcast_mismatch": round(p1_err, 6),
        "rope_non_cstar_diag": round(p2_err, 6),
        "qknorm_non_orth_cstar": round(p3_err, 6),
        "qknorm_nonuniform_so2": round(p4_err, 6),
        "swiglu_nondiag_shear": round(p5_err, 6),
    }
    for name, val in probes.items():
        require_ok(val > 1e-2, "OBSTRUCTION_PROBE_TOO_SMALL", f"probe {name} err={val} <= 1e-2")
    return {"probes_max_abs_diff": probes, "all_obstructed_gt_1e2": True}


def run_benchmark(seeds: Sequence[int] = PREREG_SEEDS) -> dict[str, Any]:
    """Run full calibrated synthetic_proxy CPU benchmark across all regimes, quantizers, and seeds."""
    for s in seeds:
        validate_strict_int(s, "seed")
    require_ok(len(seeds) > 0, "BENCH_NO_SEEDS", "seeds must be non-empty")

    regimes = ("no_qk_norm", "qk_norm_pair_uniform", "qk_norm_nonuniform")
    zero_op_arms = ("Id", "QuaRot_R2_O", "Diag_only", "Full_Free_GL")
    all_arms = zero_op_arms + ("Online_U64_Ref",)
    quant_names = ("NVFP4_g16", "INT4_g64", "BW16_int_g64")
    scopes = ("W4_only", "W4_KV4")

    max_prequant_diff_all = 0.0
    regime_results: dict[str, Any] = {}

    for regime in regimes:
        per_scope: dict[str, Any] = {}
        for scope in scopes:
            per_scope[scope] = {
                qname: {
                    "block_sqnr_db": {arm: [] for arm in all_arms},
                    "logit_sqnr_db": {arm: [] for arm in all_arms},
                }
                for qname in quant_names
            }
        prequant_max_by_arm: dict[str, float] = {arm: 0.0 for arm in all_arms}
        extra_ops_by_arm: dict[str, int] = {}

        for seed in seeds:
            base_blk = make_synthetic_proxy_block(seed, regime)
            cal_x = make_token_batch(seed, 1, BATCH_CAL)
            eval_x = make_token_batch(seed, 2, BATCH_EVAL)
            y_ref, l_ref, _ = forward_block(base_blk, eval_x)

            arm_blocks: dict[str, dict[str, Any]] = {}
            for arm in all_arms:
                ablk = build_arm_block(base_blk, cal_x, arm)
                y_arm, l_arm, st_arm = forward_block(ablk, eval_x)
                rt_ops = validate_strict_int(st_arm["runtime_extra_ops"], f"runtime_extra_ops[{arm}]")
                require_ok(
                    rt_ops == ablk["extra_runtime_ops"],
                    "RUNTIME_OPS_MISMATCH",
                    f"arm {arm} declared extra_runtime_ops={ablk['extra_runtime_ops']} != executed {rt_ops}",
                )
                extra_ops_by_arm[arm] = rt_ops
                if arm in zero_op_arms:
                    require_ok(
                        rt_ops == 0,
                        "ZERO_OP_VIOLATION",
                        f"arm {arm} executed runtime_extra_ops={rt_ops}",
                    )
                else:
                    require_ok(
                        rt_ops >= 1,
                        "ONLINE_REF_OPS_ZERO",
                        f"segregated online arm {arm} must execute >= 1 runtime op, got {rt_ops}",
                    )
                diff_y = float(np.max(np.abs(y_ref - y_arm)))
                diff_l = float(np.max(np.abs(l_ref - l_arm)))
                diff_both = max(diff_y, diff_l)
                require_ok(
                    diff_both <= 1e-12,
                    "PREQUANT_EQUIV_FAIL",
                    f"regime={regime} seed={seed} arm={arm} max_abs_diff={diff_both:.3e} > 1e-12",
                )
                if diff_both > prequant_max_by_arm[arm]:
                    prequant_max_by_arm[arm] = diff_both
                if diff_both > max_prequant_diff_all:
                    max_prequant_diff_all = diff_both
                arm_blocks[arm] = ablk

            for qname in quant_names:
                qfn = QUANTIZERS[qname]
                for arm in all_arms:
                    qblk = quantize_block_weights(arm_blocks[arm], qfn)
                    # Scope 1: W4_only
                    y_w4, l_w4, _ = forward_block(qblk, eval_x, kv_quant_fn=None)
                    per_scope["W4_only"][qname]["block_sqnr_db"][arm].append(round(compute_sqnr_db(y_ref, y_w4), 4))
                    per_scope["W4_only"][qname]["logit_sqnr_db"][arm].append(round(compute_sqnr_db(l_ref, l_w4), 4))
                    # Scope 2: W4_KV4
                    y_kv, l_kv, _ = forward_block(qblk, eval_x, kv_quant_fn=qfn)
                    per_scope["W4_KV4"][qname]["block_sqnr_db"][arm].append(round(compute_sqnr_db(y_ref, y_kv), 4))
                    per_scope["W4_KV4"][qname]["logit_sqnr_db"][arm].append(round(compute_sqnr_db(l_ref, l_kv), 4))

        # Summarize means and per-seed win counts across strictly zero-op arms
        summary_scopes: dict[str, Any] = {}
        n_seeds = len(seeds)
        for scope in scopes:
            summary_scopes[scope] = {}
            for qname in quant_names:
                blk_raw = per_scope[scope][qname]["block_sqnr_db"]
                lgt_raw = per_scope[scope][qname]["logit_sqnr_db"]
                mean_blk = {arm: round(sum(vals) / n_seeds, 4) for arm, vals in blk_raw.items()}
                mean_lgt = {arm: round(sum(vals) / n_seeds, 4) for arm, vals in lgt_raw.items()}
                wins_vs_id = sum(1 for i in range(n_seeds) if blk_raw["Full_Free_GL"][i] > blk_raw["Id"][i])
                wins_vs_r2 = sum(1 for i in range(n_seeds) if blk_raw["Full_Free_GL"][i] > blk_raw["QuaRot_R2_O"][i])
                wins_vs_diag = sum(1 for i in range(n_seeds) if blk_raw["Full_Free_GL"][i] > blk_raw["Diag_only"][i])
                summary_scopes[scope][qname] = {
                    "mean_block_sqnr_db": mean_blk,
                    "mean_logit_sqnr_db": mean_lgt,
                    "per_seed_block_sqnr_db": blk_raw,
                    "per_seed_logit_sqnr_db": lgt_raw,
                    "full_free_gl_gain_db_vs_id": round(mean_blk["Full_Free_GL"] - mean_blk["Id"], 4),
                    "full_free_gl_gain_db_vs_r2": round(mean_blk["Full_Free_GL"] - mean_blk["QuaRot_R2_O"], 4),
                    "full_free_gl_gain_db_vs_diag": round(mean_blk["Full_Free_GL"] - mean_blk["Diag_only"], 4),
                    "full_free_gl_seed_wins": {
                        "vs_Id": wins_vs_id,
                        "vs_QuaRot_R2_O": wins_vs_r2,
                        "vs_Diag_only": wins_vs_diag,
                    },
                }

        regime_results[regime] = {
            "prequant_max_abs_diff": {arm: float(f"{v:.3e}") for arm, v in prequant_max_by_arm.items()},
            "extra_runtime_ops": extra_ops_by_arm,
            "scopes": summary_scopes,
        }

    # Evaluate QK-Norm residual SO(2)^{d_h/2} logit gains on W4_KV4 with full transparency:
    #   1) Within-regime pure SO(2) isolation: pu_Full - pu_Diag (identical pair-uniform blocks)
    #   2) Preregistered direct cross-regime comparison: pu_Full - nu_Full (distinct base gamma dists)
    #   3) Baseline-adjusted cross-regime DiD: (pu_Full - pu_Id) - (nu_Full - nu_Id)
    qknorm_residual_so2_logit_gains: dict[str, Any] = {}
    n_seeds = len(seeds)
    for qname in quant_names:
        pu_lgt = regime_results["qk_norm_pair_uniform"]["scopes"]["W4_KV4"][qname]["per_seed_logit_sqnr_db"]["Full_Free_GL"]
        pu_diag = regime_results["qk_norm_pair_uniform"]["scopes"]["W4_KV4"][qname]["per_seed_logit_sqnr_db"]["Diag_only"]
        pu_id = regime_results["qk_norm_pair_uniform"]["scopes"]["W4_KV4"][qname]["per_seed_logit_sqnr_db"]["Id"]
        nu_lgt = regime_results["qk_norm_nonuniform"]["scopes"]["W4_KV4"][qname]["per_seed_logit_sqnr_db"]["Full_Free_GL"]
        nu_id = regime_results["qk_norm_nonuniform"]["scopes"]["W4_KV4"][qname]["per_seed_logit_sqnr_db"]["Id"]

        wr_deltas = [round(a - b, 4) for a, b in zip(pu_lgt, pu_diag)]
        wr_wins = sum(1 for a, b in zip(pu_lgt, pu_diag) if a > b)
        wr_mean = round(sum(wr_deltas) / n_seeds, 4)

        direct_deltas = [round(a - b, 4) for a, b in zip(pu_lgt, nu_lgt)]
        direct_wins = sum(1 for a, b in zip(pu_lgt, nu_lgt) if a > b)
        direct_mean = round(sum(direct_deltas) / n_seeds, 4)
        if direct_wins == n_seeds and direct_mean > 0.0:
            direct_status = "PASS"
        elif direct_wins > 0 and direct_mean > 0.0:
            direct_status = "PARTIAL"
        else:
            direct_status = "FAIL"

        pu_deltas = [round(a - b, 4) for a, b in zip(pu_lgt, pu_id)]
        nu_deltas = [round(a - b, 4) for a, b in zip(nu_lgt, nu_id)]
        did_deltas = [round(a - b, 4) for a, b in zip(pu_deltas, nu_deltas)]
        did_wins = sum(1 for a, b in zip(pu_deltas, nu_deltas) if a > b)
        did_mean = round((sum(pu_deltas) - sum(nu_deltas)) / n_seeds, 4)

        qknorm_residual_so2_logit_gains[qname] = {
            "within_regime_vs_diag_mean_db": wr_mean,
            "within_regime_vs_diag_per_seed_db": wr_deltas,
            "within_regime_vs_diag_seed_wins": wr_wins,
            "direct_vs_nonuniform_mean_db": direct_mean,
            "direct_vs_nonuniform_per_seed_db": direct_deltas,
            "direct_vs_nonuniform_seed_wins": direct_wins,
            "direct_vs_nonuniform_status": direct_status,
            "pair_uniform_mean_logit_gain_vs_id_db": round(sum(pu_deltas) / n_seeds, 4),
            "nonuniform_mean_logit_gain_vs_id_db": round(sum(nu_deltas) / n_seeds, 4),
            "did_vs_id_mean_db": did_mean,
            "did_vs_id_per_seed_db": did_deltas,
            "did_vs_id_seed_wins": did_wins,
        }

    probes = run_obstruction_probes(seeds[0])

    return {
        "schema": "transformer_gauge_bench.v1",
        "data_provenance": "synthetic_proxy",
        "spectrum_calibration": "wc_opti_r05_heavy_tailed_outlier_proxy",
        "device": "cpu_fp64_numpy",
        "gpu_used": False,
        "geometry": {
            "d_model": D_MODEL,
            "n_q_heads": N_Q_HEADS,
            "n_kv_heads": N_KV_HEADS,
            "d_head": D_HEAD,
            "d_ff": D_FF,
            "seq_len": SEQ_LEN,
            "batch_cal": BATCH_CAL,
            "batch_eval": BATCH_EVAL,
            "rms_eps": RMS_EPS,
        },
        "seeds": list(seeds),
        "zero_op_arms": list(zero_op_arms),
        "segregated_online_reference": "Online_U64_Ref",
        "max_prequant_diff_all": float(f"{max_prequant_diff_all:.3e}"),
        "all_prequant_equiv_le_1e12": bool(max_prequant_diff_all <= 1e-12),
        "obstruction_probes": probes,
        "qknorm_residual_so2_logit_gains": qknorm_residual_so2_logit_gains,
        "regimes": regime_results,
    }


def main(argv: Sequence[str] | None = None) -> int:
    _ = argv
    res = run_benchmark(PREREG_SEEDS)
    sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
