#!/usr/bin/env python3
"""Dory 2.0 4B Unified Cross-Silicon Quantization Core (Tier 1 ANE+sm_86 & Tier 2 IH-4).

Implements:
  - Tier 1 (Unified M1 Max ANE + RTX 3080 sm_86): H_64 + SphereMap-S63 LUT4-g64
    (zero-repack low-nibble-first uint8 matching CoreML constexpr_lut_to_dense and
    sm_86 warp-shuffle register-LUT) + exact-16 2-spike peel ANE Q15.16 shield.
  - Tier 2 (Max-Quality CUDA/Metal int8): H_64 + TFP6 IH-4 (4.0 bpw zero-LUT
    pure-ALU int8 trellis in [-125, +125] + 0.25 bpw FP16 group scale).
  - Exact-Q (fractions.Fraction) M1 Max ANE Q15.16 RNA MAC simulator & unconditional
    partial-sum no-overflow certifier (zero float approximation in safety bounds).

Zero bare asserts (R4-safe under python -I -O -B). CPU & CUDA compatible.
"""
from __future__ import annotations

from collections.abc import Callable, Iterator
from fractions import Fraction
from functools import partial
import importlib.util
import math
from pathlib import Path
import struct
import sys
from typing import Any

import torch

# Canonical SphereMap-S63 16-entry FP16 codebook (Moissanite-Labs/quant#219)
SPHEREMAP_S63_4B: tuple[float, ...] = (
    -2.62109375, -1.9951171875, -1.5615234375, -1.2109375,
    -0.90673828125, -0.63037109375, -0.37109375, -0.1224365234375,
    0.1224365234375, 0.37109375, 0.63037109375, 0.90673828125,
    1.2109375, 1.5615234375, 1.9951171875, 2.62109375,
)

# Verbatim TFP6 IH-4 zero-LUT ALU constants (FORMAT_TFP6.md section 4.3, rate=4.0 bpw)
TFQ6_SEED: int = 0x9E375A5A & 0x3FFFF
TFQ6_M0: tuple[int, int, int, int] = (0x6A09E667, 0xBB67AE85, 0x3C6EF373, 0xA54FF53B)
TFQ6_M1: tuple[int, int, int, int] = (0x510E527F, 0x9B05688D, 0x1F83D9AB, 0x5BE0CD19)
TFQ6_4B_UNIT: float = 0.0520
TFQ6_4B_FINE_LEVELS: tuple[int, int, int, int] = (-15, -5, 5, 15)

# Exact M1 Max ANE signed Q15.16 RNA constants
Q15_SCALE: int = 1 << 16
Q15_LIMIT: Fraction = Fraction(32768, 1)
Q15_HALF_ULP: Fraction = Fraction(1, 1 << 17)
ANE_PEEL_TRIGGER_S_L1: float = 30000.0
ANE_SPIKE_AMAX_DEFAULT: Fraction = Fraction(160, 1)
ANE_BULK_AMAX_DEFAULT: Fraction = Fraction(24, 1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"DORY_V2_QUANT_FAIL: {msg}")


# =============================================================================
# 1. Exact-Q IEEE binary16 & ANE Q15.16 RNA Simulator / Certifier
# =============================================================================


def fl16_exact(x: Fraction) -> Fraction:
    """Exact single-rounding IEEE-754 binary16 (round-to-nearest-even) over Q."""
    if x == 0:
        return Fraction(0)
    sign = -1 if x < 0 else 1
    ax = -x if x < 0 else x
    require(ax < Fraction(65520, 1), "binary16 overflow")
    if ax < Fraction(1, 1 << 14):
        scaled = ax * (1 << 24)
        q, rem = divmod(scaled.numerator, scaled.denominator)
        if 2 * rem > scaled.denominator or (2 * rem == scaled.denominator and (q & 1)):
            q += 1
        return Fraction(sign * q, 1 << 24)
    num, den = ax.numerator, ax.denominator
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    shift = e - 10
    scaled = Fraction(num, den << shift) if shift >= 0 else Fraction(num << (-shift), den)
    q, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem > scaled.denominator or (2 * rem == scaled.denominator and (q & 1)):
        q += 1
    if q == (1 << 11):
        q >>= 1
        e += 1
        shift = e - 10
    require(e <= 15, "binary16 overflow after rounding")
    return Fraction(sign * (q << shift), 1) if shift >= 0 else Fraction(sign * q, 1 << (-shift))


def float_to_exact_f16_fraction(val: float) -> Fraction:
    require(math.isfinite(val), f"non-finite float in f16 conversion: {val}")
    f16_val = struct.unpack("<e", struct.pack("<e", val))[0]
    require(math.isfinite(f16_val), f"f16 overflow: {val}")
    return Fraction(f16_val)


def q15_16_rna_quantize(x: Fraction) -> tuple[str, Fraction]:
    """Exact M1 Max ANE signed Q15.16 Round-Half-Away-From-Zero (RNA)."""
    if x == 0:
        return ("FINITE", Fraction(0))
    sign = -1 if x < 0 else 1
    ax = -x if x < 0 else x
    scaled = ax * Q15_SCALE
    q, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem >= scaled.denominator:
        q += 1
    if q >= (1 << 31):
        return ("POS_INF" if sign > 0 else "NEG_INF", Fraction(0))
    return ("FINITE", Fraction(sign * q, Q15_SCALE))


def simulate_ane_q15_16_dot(ws: list[Fraction], xs: list[Fraction]) -> tuple[str, Fraction, Fraction]:
    """Exact sequential ANE Q15.16 RNA MAC simulator tracking +Inf+(-Inf) watchdog hangs."""
    require(len(ws) == len(xs), "dot length mismatch")
    state = "FINITE"
    acc = Fraction(0)
    max_abs = Fraction(0)
    for w, x in zip(ws, xs):
        p_state, prod = q15_16_rna_quantize(w * x)
        if p_state != "FINITE":
            if state == "FINITE":
                state = p_state
            elif state != p_state:
                return ("WATCHDOG_HANG", Fraction(0), Q15_LIMIT)
            continue
        if state == "FINITE":
            s_state, acc = q15_16_rna_quantize(acc + prod)
            if s_state != "FINITE":
                state = s_state
                max_abs = Q15_LIMIT
            else:
                aa = -acc if acc < 0 else acc
                if aa > max_abs:
                    max_abs = aa
    return (state, acc, max_abs)


def certify_row_q15_16_exact(
    w_q: list[Fraction],
    *,
    a_max: Fraction | None = None,
    gamma_q: list[Fraction] | None = None,
) -> dict[str, Any]:
    """Exact-Q unconditional partial-sum no-overflow certificate for ANE Q15.16 RNA."""
    k = len(w_q)
    require(k > 0, "empty weight row")
    rna_drift = Fraction(k, 1 << 17)
    budget = Q15_LIMIT - rna_drift
    require(budget > 0, "K too large for Q15.16 RNA drift")

    w_abs = [(-v if v < 0 else v) for v in w_q]
    w_l1 = sum(w_abs, Fraction(0))
    w_inf = max(w_abs)
    out: dict[str, Any] = {"K": k, "w_l1": w_l1, "w_inf": w_inf, "rna_drift": rna_drift, "budget": budget}

    if a_max is not None:
        require(a_max >= 0, "negative a_max")
        s_l1 = a_max * w_l1 + rna_drift
        single_max = a_max * w_inf + Q15_HALF_ULP
        safe_l1 = (s_l1 < Q15_LIMIT) and (single_max < Q15_LIMIT)
        a_ceil = (budget / w_l1) if w_l1 > 0 else Q15_LIMIT
        alpha_l1 = Fraction(1) if safe_l1 else ((budget - Fraction(1, Q15_SCALE)) / (a_max * w_l1))
        out.update({
            "s_l1": s_l1,
            "single_max": single_max,
            "safe_l1": safe_l1,
            "a_max_ceil_l1": a_ceil,
            "alpha_prescale_l1": alpha_l1,
        })

    if gamma_q is not None:
        require(len(gamma_q) == k, "gamma length mismatch")
        gw_sq = sum((g * w) * (g * w) for g, w in zip(gamma_q, w_q))
        lhs_sq = Fraction(k, 1) * gw_sq
        rhs_sq = budget * budget
        out.update({
            "lhs_sq_l2": lhs_sq,
            "rhs_sq_l2": rhs_sq,
            "safe_l2_rmsnorm": lhs_sq < rhs_sq,
            "s_l2_display": math.sqrt(float(lhs_sq)) + float(rna_drift),
        })
    return out


def certify_matrix_ane_q15_16_with_peel(
    w_f16: torch.Tensor,
    *,
    a_spike: Fraction = ANE_SPIKE_AMAX_DEFAULT,
    a_bulk: Fraction = ANE_BULK_AMAX_DEFAULT,
    k_peel: int = 2,
    trigger_s_l1: float = ANE_PEEL_TRIGGER_S_L1,
    norm_gamma: torch.Tensor | None = None,
) -> dict[str, Any]:
    """Certify a 2D weight matrix (R, K) for ANE Q15.16 safety using exact-Q on the worst row.

    - For down_proj / unbounded activations (norm_gamma is None): identifies the maximum-L1 row
      in FP64, converts that EXACT row's binary16 values to fractions.Fraction, evaluates exact-Q
      S_l1 before peel and after exact-16 k_peel (peeling top-k_peel |x| channels to FP32 side
      accumulator so remaining bulk satisfies |x_bulk| <= a_bulk), and computes fallback alpha_r if
      needed so overflow is strictly impossible.
    - For post-RMSNorm projections (norm_gamma provided): evaluates the exact-Q RMSNorm L2 bound
      K * sum_j (gamma_j * w_j)^2 < (32768 - K*2^-17)^2 on the worst weighted-L2 row.
    """
    require(w_f16.ndim == 2, f"expected 2D matrix, got {tuple(w_f16.shape)}")
    r_dim, k_dim = int(w_f16.shape[0]), int(w_f16.shape[1])
    require(0 <= k_peel < k_dim, f"invalid k_peel={k_peel} for K={k_dim}")
    w_h = w_f16.detach().to(device="cpu", dtype=torch.float16)
    w_d = w_h.to(torch.float64)

    if norm_gamma is not None:
        g_h = norm_gamma.detach().to(device="cpu", dtype=torch.float16)
        require(g_h.ndim == 1 and int(g_h.shape[0]) == k_dim, "norm_gamma shape mismatch")
        gw_l2_sq = (w_d * g_h.to(torch.float64).unsqueeze(0)).pow(2).sum(dim=1)
        worst_r = int(gw_l2_sq.argmax().item())
        row_q = [Fraction(float(v)) for v in w_h[worst_r].tolist()]
        gam_q = [Fraction(float(v)) for v in g_h.tolist()]
        cert = certify_row_q15_16_exact(row_q, gamma_q=gam_q)
        safe = bool(cert["safe_l2_rmsnorm"])
        alpha_f = 1.0
        if not safe:
            # Exact conservative pre-scale factor if ever needed
            lhs_f = math.sqrt(float(cert["lhs_sq_l2"]))
            alpha_f = float(cert["budget"] - Fraction(1, Q15_SCALE)) / max(lhs_f, 1e-30)
        return {
            "mode": "rmsnorm_l2_exact_q",
            "shape": [r_dim, k_dim],
            "worst_row": worst_r,
            "max_gamma_abs": round(float(g_h.abs().max().item()), 4),
            "s_l2_exact_display": round(float(cert["s_l2_display"]), 3),
            "safe_q15_16": safe,
            "needs_alpha_prescale": not safe,
            "alpha_prescale": round(alpha_f, 6),
        }

    row_l1 = w_d.abs().sum(dim=1)
    worst_r = int(row_l1.argmax().item())
    row_q = [Fraction(float(v)) for v in w_h[worst_r].tolist()]
    cert_raw = certify_row_q15_16_exact(row_q, a_max=a_spike)
    s_l1_raw = float(cert_raw["s_l1"])
    needs_peel = s_l1_raw > trigger_s_l1

    # Conservative worst-case peel bound: removing ANY k_peel channels removes at least the
    # k_peel smallest |w_j| weights from ||w||_1 (strictly sound for ALL possible spike positions!).
    w_abs_sorted = sorted(((-v if v < 0 else v) for v in row_q))
    bulk_w_l1_upper = sum(w_abs_sorted[k_peel:], Fraction(0))
    bulk_rna_drift = Fraction(k_dim - k_peel, 1 << 17)
    s_l1_peel = a_bulk * bulk_w_l1_upper + bulk_rna_drift
    single_peel = a_bulk * cert_raw["w_inf"] + Q15_HALF_ULP
    safe_after_peel = (s_l1_peel < Q15_LIMIT) and (single_peel < Q15_LIMIT)
    alpha_fallback = Fraction(1)
    if not safe_after_peel:
        target = Q15_LIMIT - bulk_rna_drift - Fraction(1, Q15_SCALE)
        alpha_fallback = target / (a_bulk * bulk_w_l1_upper)

    return {
        "mode": "down_proj_peel2_exact_q",
        "shape": [r_dim, k_dim],
        "worst_row": worst_r,
        "max_row_l1": round(float(cert_raw["w_l1"]), 4),
        "a_spike": float(a_spike),
        "a_bulk": float(a_bulk),
        "k_peel": k_peel,
        "s_l1_no_peel": round(s_l1_raw, 2),
        "exceeds_30k_trigger": needs_peel,
        "safe_no_peel": bool(cert_raw["safe_l1"]),
        "s_l1_after_peel": round(float(s_l1_peel), 2),
        "safe_after_peel": safe_after_peel,
        "headroom_gain": round(s_l1_raw / max(float(s_l1_peel), 1e-12), 2),
        "margin_to_32768": round(32768.0 - float(s_l1_peel), 2),
        "alpha_fallback": round(float(alpha_fallback), 6),
    }


# =============================================================================
# 2. Exact Orthonormal H_64 Transform & SQNR Utility
# =============================================================================


def build_h64_matrix(device: torch.device | str = "cpu", dtype: torch.dtype = torch.float32) -> torch.Tensor:
    """Build exact orthonormal 64x64 Walsh-Hadamard matrix (H_64 @ H_64 == I_64)."""
    h = torch.tensor([[1.0]], dtype=torch.float64)
    for _ in range(6):
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    return (h / 8.0).to(device=device, dtype=dtype).contiguous()


def fwht_64_apply(x: torch.Tensor, h64: torch.Tensor | None = None) -> torch.Tensor:
    """Apply block-diagonal H_64 along the last dimension (must be divisible by 64)."""
    require(x.shape[-1] % 64 == 0, f"last dim {x.shape[-1]} not divisible by 64")
    if h64 is None:
        h64 = build_h64_matrix(device=x.device, dtype=x.dtype)
    orig_shape = x.shape
    xg = x.reshape(-1, 64)
    yg = xg @ h64
    return yg.reshape(orig_shape)


SQNR_CHUNK_ELEMS = 1_048_576
QUANT_CHUNK_ELEMS = 1_048_576
QUANT_CHUNK_ROWS = 4096


def _sqnr_chunks(
    ref: torch.Tensor, approx: torch.Tensor, chunk_elems: int,
) -> Iterator[tuple[torch.Tensor, torch.Tensor]]:
    if ref.numel() <= chunk_elems:
        yield ref, approx
    elif ref.is_contiguous() and approx.is_contiguous():
        ref, approx = ref.view(-1), approx.view(-1)
        for start in range(0, ref.numel(), chunk_elems):
            yield ref[start:start + chunk_elems], approx[start:start + chunk_elems]
    else:
        # Slice strided inputs before casting. Reshaping them first can copy the whole tensor.
        row_elems = ref[0].numel()
        if row_elems > chunk_elems:
            for i in range(len(ref)):
                yield from _sqnr_chunks(ref[i], approx[i], chunk_elems)
        else:
            rows = chunk_elems // row_elems
            for start in range(0, len(ref), rows):
                yield ref[start:start + rows], approx[start:start + rows]


def _sqnr_sums(
    ref: torch.Tensor, approx: torch.Tensor, chunk_elems: int = SQNR_CHUNK_ELEMS,
) -> tuple[float, float]:
    ref, approx = ref.detach(), approx.detach()
    same_shape = ref.shape == approx.shape
    sig_sq = err_sq = 0.0
    for r, a in _sqnr_chunks(*torch.broadcast_tensors(ref, approx), chunk_elems):
        r64 = r.to(torch.float64)
        if same_shape:
            sig_sq += r64.square().sum().item()
        err_sq += (r64 - a.to(torch.float64)).square_().sum().item()
        del r64
    if not same_shape:
        # The original signal energy counts each reference element once under broadcasting.
        sig_sq = sum(r.to(torch.float64).square().sum().item() for r, _ in _sqnr_chunks(ref, ref, chunk_elems))
    return sig_sq, err_sq


def _sqnr_db(sig_sq: float, err_sq: float) -> float:
    # Preserve the zero-error floor and log10's zero-signal and non-finite behavior.
    return 10.0 * math.log10(sig_sq / max(err_sq, 1e-30))


def compute_sqnr_db(ref: torch.Tensor, approx: torch.Tensor, chunk_elems: int = SQNR_CHUNK_ELEMS) -> float:
    """Reduce all signal and error in FP64 with at most 8 MiB per FP64 temporary."""
    require(chunk_elems > 0, "SQNR chunk_elems must be positive")
    return _sqnr_db(*_sqnr_sums(ref, approx, min(chunk_elems, SQNR_CHUNK_ELEMS)))


_QuantizedBlock = tuple[tuple[torch.Tensor, ...], tuple[float, float], dict[str, Any]]


def _quantize_blocks(
    w: torch.Tensor,
    group_size: int,
    output_divisors: tuple[int, ...],
    quantize: Callable[[torch.Tensor], _QuantizedBlock],
    compute_device: torch.device | str | None,
) -> tuple[tuple[torch.Tensor, ...], float, dict[str, Any]]:
    """Quantize group-aligned blocks and store each result on the source device."""
    w = w.detach()
    compute_device = w.device if compute_device is None else torch.device(compute_device)
    n_rows, n_cols = w.shape
    if w.numel() == 0 or (n_rows <= QUANT_CHUNK_ROWS and w.numel() <= QUANT_CHUNK_ELEMS):
        packed, energies, stats = quantize(w.to(device=compute_device, dtype=torch.float32))
        return tuple(t.to(w.device) for t in packed), _sqnr_db(*energies), stats

    # Keep complete rows together, splitting columns on group boundaries for unusually wide rows.
    cols = min(n_cols, max(1, QUANT_CHUNK_ELEMS // group_size) * group_size)
    rows = min(QUANT_CHUNK_ROWS, max(1, QUANT_CHUNK_ELEMS // max(1, cols)))
    outputs: tuple[torch.Tensor, ...] = ()
    sig_sqs, err_sqs = [], []
    for r0 in range(0, n_rows, rows):
        r1 = min(n_rows, r0 + rows)
        for c0 in range(0, n_cols, cols):
            c1 = min(n_cols, c0 + cols)
            block = w[r0:r1, c0:c1].to(device=compute_device, dtype=torch.float32)
            packed, (sig_sq, err_sq), stats = quantize(block)
            if not outputs:
                outputs = tuple(
                    torch.empty((n_rows, n_cols // d), dtype=t.dtype, device=w.device)
                    for t, d in zip(packed, output_divisors)
                )
            for dst, part, d in zip(outputs, packed, output_divisors):
                dst[r0:r1, c0 // d:c1 // d].copy_(part)
            del block, packed, part
            sig_sqs.append(sig_sq)
            err_sqs.append(err_sq)
    return outputs, _sqnr_db(sum(sig_sqs), sum(err_sqs)), stats


# =============================================================================
# 3. Tier 1: Unified ANE + sm_86 H_64 + SphereMap-S63 LUT4-g64 + 2-Spike Peel
# =============================================================================


def pack_lut4_low_nibble(indices: torch.Tensor) -> torch.Tensor:
    """Pack 4-bit indices (..., K) into zero-repack CoreML/sm_86 low-nibble-first uint8 (..., K//2)."""
    require(indices.shape[-1] % 2 == 0, "even K required for 4-bit packing")
    idx_u8 = indices.to(torch.uint8)
    require(int(idx_u8.max().item()) <= 15, "4-bit index out of range [0..15]")
    lo = idx_u8[..., 0::2]
    hi = idx_u8[..., 1::2]
    return (lo | (hi << 4)).contiguous()


def unpack_lut4_low_nibble(packed: torch.Tensor) -> torch.Tensor:
    """Unpack low-nibble-first uint8 (..., K//2) -> uint8 indices (..., K) in [0..15]."""
    require(packed.dtype == torch.uint8, f"expected uint8 packed tensor, got {packed.dtype}")
    lo = packed & 0x0F
    hi = (packed >> 4) & 0x0F
    out = torch.empty((*packed.shape[:-1], packed.shape[-1] * 2), dtype=torch.uint8, device=packed.device)
    out[..., 0::2] = lo
    out[..., 1::2] = hi
    return out


def quantize_tier1_s63_g64(
    w: torch.Tensor,
    *,
    rotate_h64: bool = True,
    group_size: int = 64,
    codebook: tuple[float, ...] = SPHEREMAP_S63_4B,
    compute_device: torch.device | str | None = None,
) -> tuple[torch.Tensor, torch.Tensor, dict[str, Any]]:
    """Quantize 2D matrix W (R, K) to Tier 1 SphereMap-S63 LUT4-g64 (4.25 bpw, zero-repack).

    Returns (packed_u8 [R, K//2], scales_f16 [R, K//64], stats) on w.device.
    """
    require(w.ndim == 2 and group_size == 64 and len(codebook) == 16, "Tier 1 requires 2D matrix, g=64, 16-entry LUT")
    r_dim, k_dim = int(w.shape[0]), int(w.shape[1])
    require(k_dim % group_size == 0, f"K={k_dim} not divisible by 64")
    quantize = partial(_quantize_tier1_block, rotate_h64=rotate_h64, group_size=group_size, codebook=codebook)
    (packed_u8, scales_f16), sqnr, _ = _quantize_blocks(w, group_size, (2, group_size), quantize, compute_device)
    return packed_u8, scales_f16, {
        "format": "tier1_spheremap_s63_lut4_g64",
        "rotate_h64": rotate_h64,
        "shape": [r_dim, k_dim],
        "group_size": group_size,
        "bpw": 4.25,
        "payload_bytes": packed_u8.numel() + scales_f16.numel() * 2,
        "sqnr_db": round(sqnr, 4),
    }


def _quantize_tier1_block(
    wf: torch.Tensor, *, rotate_h64: bool, group_size: int, codebook: tuple[float, ...],
) -> _QuantizedBlock:
    r_dim, k_dim = wf.shape
    dev = wf.device
    h64 = build_h64_matrix(device=dev, dtype=torch.float32) if rotate_h64 else None
    wt = fwht_64_apply(wf, h64) if rotate_h64 else wf

    wg = wt.reshape(r_dim, k_dim // group_size, group_size)
    rms = wg.pow(2).mean(dim=-1, keepdim=True).sqrt()
    scales_f16 = rms.to(torch.float16)
    scales_f32 = scales_f16.to(torch.float32)
    sc_safe = torch.where(scales_f32 > 0.0, scales_f32, torch.ones_like(scales_f32))
    zn = wg / sc_safe

    lut = torch.tensor(codebook, dtype=torch.float32, device=dev)
    thresholds = 0.5 * (lut[:-1] + lut[1:])
    idx = torch.bucketize(zn, thresholds).to(torch.uint8)
    idx = torch.where(scales_f32 > 0.0, idx, torch.full_like(idx, 8))

    packed_u8 = pack_lut4_low_nibble(idx.reshape(r_dim, k_dim))
    dq_rot = (lut[idx.long()] * scales_f32).to(torch.float16).to(torch.float32)
    dq_rot = torch.where(scales_f32 > 0.0, dq_rot, torch.zeros_like(dq_rot)).reshape(r_dim, k_dim)
    dq_native = fwht_64_apply(dq_rot, h64) if rotate_h64 else dq_rot
    return (packed_u8, scales_f16.squeeze(-1).contiguous()), _sqnr_sums(wf, dq_native), {}


def dequantize_tier1_s63_g64(
    packed_u8: torch.Tensor,
    scales_f16: torch.Tensor,
    *,
    rotate_h64: bool = True,
    group_size: int = 64,
    codebook: tuple[float, ...] = SPHEREMAP_S63_4B,
    out_dtype: torch.dtype = torch.float32,
) -> torch.Tensor:
    """Dequantize Tier 1 SphereMap-S63 LUT4-g64 back to native coordinates."""
    idx = unpack_lut4_low_nibble(packed_u8)
    r_dim, k_dim = int(idx.shape[0]), int(idx.shape[1])
    require(k_dim % group_size == 0 and scales_f16.shape == (r_dim, k_dim // group_size), "Tier 1 shape mismatch")
    dev = packed_u8.device
    lut = torch.tensor(codebook, dtype=torch.float32, device=dev)
    sc = scales_f16.to(torch.float32).unsqueeze(-1)
    dq = (lut[idx.reshape(r_dim, k_dim // group_size, group_size).long()] * sc).to(torch.float16).to(torch.float32)
    dq = torch.where(sc > 0.0, dq, torch.zeros_like(dq)).reshape(r_dim, k_dim)
    if rotate_h64:
        dq = fwht_64_apply(dq, build_h64_matrix(device=dev, dtype=torch.float32))
    return dq.to(out_dtype)


def linear_exact16_peel2(
    x: torch.Tensor,
    w_native: torch.Tensor,
    *,
    k_peel: int = 2,
) -> tuple[torch.Tensor, dict[str, float]]:
    """Exact-16 k_peel spike-peeled linear operator for ANE Q15.16 down_proj safety.

    Splits x = x_bulk + x_peel where x_peel holds the top-k_peel |x_j| channels per token
    routed to an exact FP32 side accumulator (W[:, j] * x_j), while the bulk dot product
    executes safely under |x_bulk| <= A_bulk with zero bulk weight shrinkage.
    """
    require(x.ndim >= 2 and w_native.ndim == 2 and x.shape[-1] == w_native.shape[1], "linear_exact16_peel2 shape mismatch")
    xf = x.to(torch.float32)
    wf = w_native.to(torch.float32)
    orig_shape = xf.shape[:-1]
    x2 = xf.reshape(-1, xf.shape[-1])
    n_tok, k_dim = x2.shape
    require(0 <= k_peel < k_dim, "invalid k_peel")

    raw_amax = float(x2.abs().max().item()) if n_tok > 0 else 0.0
    if k_peel == 0:
        y = x2 @ wf.t()
        return y.reshape(*orig_shape, wf.shape[0]).to(x.dtype), {"raw_amax": raw_amax, "bulk_amax": raw_amax}

    top_idx = x2.abs().topk(k_peel, dim=-1).indices  # (N, k_peel)
    top_vals = x2.gather(dim=-1, index=top_idx)       # (N, k_peel)
    x_bulk = x2.clone()
    x_bulk.scatter_(dim=-1, index=top_idx, value=0.0)
    bulk_amax = float(x_bulk.abs().max().item()) if n_tok > 0 else 0.0

    # Bulk matmul (runs on ANE Q15.16 safely under bulk_amax) + exact FP32 side peel
    y_bulk = x_bulk @ wf.t()
    y_peel = torch.zeros_like(y_bulk)
    for slot in range(k_peel):
        cols = wf[:, top_idx[:, slot]].t()  # (N, R)
        y_peel = y_peel + cols * top_vals[:, slot : slot + 1]
    y = y_bulk + y_peel
    return y.reshape(*orig_shape, wf.shape[0]).to(x.dtype), {"raw_amax": raw_amax, "bulk_amax": bulk_amax}


# =============================================================================
# 4. Tier 2: Max-Quality CUDA/Metal H_64 + TFP6 IH-4 (4.0b Zero-LUT int8)
# =============================================================================


def tfq6_ih4_step_scalar(st: int, step_t: int) -> tuple[int, int, int, int]:
    """Verbatim scalar reference for FORMAT_TFP6.md section 4.3 IH-4 ALU step."""
    ph = step_t & 3
    a_val = (st * TFQ6_M0[ph]) & 0xFFFFFFFF
    ror = ((st >> 7) | (st << 11)) & 0x3FFFF
    b_val = (ror * TFQ6_M1[ph]) & 0xFFFFFFFF
    s4 = (
        (a_val & 0x0F0F0F0F)
        + ((a_val >> 4) & 0x0F0F0F0F)
        + (b_val & 0x0F0F0F0F)
        + ((b_val >> 4) & 0x0F0F0F0F)
    )
    return (
        (s4 & 0xFF) - 30,
        ((s4 >> 8) & 0xFF) - 30,
        ((s4 >> 16) & 0xFF) - 30,
        ((s4 >> 24) & 0xFF) - 30,
    )


def tfq6_ih4_step_torch(st_i64: torch.Tensor, step_t: int) -> torch.Tensor:
    """Vectorized PyTorch IH-4 ALU step -> returns int16 tensor (..., 4) in [-30, +30]."""
    ph = step_t & 3
    m0 = TFQ6_M0[ph]
    m1 = TFQ6_M1[ph]
    mask32 = 0xFFFFFFFF
    mask0f = 0x0F0F0F0F
    a_val = (st_i64 * m0) & mask32
    ror = ((st_i64 >> 7) | (st_i64 << 11)) & 0x3FFFF
    b_val = (ror * m1) & mask32
    s4 = (
        (a_val & mask0f)
        + ((a_val >> 4) & mask0f)
        + (b_val & mask0f)
        + ((b_val >> 4) & mask0f)
    )
    s0 = (s4 & 0xFF) - 30
    s1 = ((s4 >> 8) & 0xFF) - 30
    s2 = ((s4 >> 16) & 0xFF) - 30
    s3 = ((s4 >> 24) & 0xFF) - 30
    return torch.stack((s0, s1, s2, s3), dim=-1).to(torch.int16)


def _try_load_sibling_attr(filename: str, attr_name: str) -> Any:
    """Single-source sibling module loader (never hardcode sys.modules keys!)."""
    cand = Path(__file__).resolve().parent / filename
    if not cand.is_file():
        return None
    mod_name = f"_dory_v2_ext_{cand.stem}"
    mod = sys.modules.get(mod_name)
    if mod is None:
        spec = importlib.util.spec_from_file_location(mod_name, cand)
        if spec is None or spec.loader is None:
            return None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
    return getattr(mod, attr_name, None)


def quantize_tier2_tfp6_ih4(
    w: torch.Tensor,
    *,
    beam_w: int = 8,
    rotate_h64: bool = True,
    group_size: int = 64,
    batch_groups: int = 1024,
    beam_backend: str = "pytorch",
    compute_device: torch.device | str | None = None,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, dict[str, Any]]:
    """Quantize 2D matrix W (R, K) to Tier 2 H_64 + TFP6 IH-4 (4.0b zero-LUT int8 + 0.25b FP16 scale).

    beam_backend:
      - "pytorch": deterministic stable-sorted PyTorch beam search (CPU & CUDA).
      - "triton":  strictly fail-closed fused Triton sm_86 beam kernel (CUDA only, 0 silent fallback!).
      - "auto":    uses Triton on CUDA when beam_w in {4, 8} else PyTorch.

    Returns on w.device:
      - coarse_u8: uint8 (R, K//4)  — 1 byte per 4-weight trellis step (2.0 bpw)
      - fine_u8:   uint8 (R, K//4)  — 4 packed 2-bit fine codes per 4 weights (2.0 bpw)
      - scales_f16: float16 (R, K//64) — per-group RMS scale (0.25 bpw)
      - stats dict (bpw=4.25, sqnr_db, payload_bytes, beam_backend_used)
    """
    require(w.ndim == 2 and group_size == 64 and beam_w >= 1, "Tier 2 requires 2D matrix, g=64, beam_w>=1")
    require(beam_backend in ("pytorch", "triton", "auto"), f"Unsupported beam_backend: {beam_backend}")
    r_dim, k_dim = int(w.shape[0]), int(w.shape[1])
    require(k_dim % group_size == 0, f"K={k_dim} not divisible by 64")
    quantize = partial(
        _quantize_tier2_block, beam_w=beam_w, rotate_h64=rotate_h64, group_size=group_size,
        batch_groups=batch_groups, beam_backend=beam_backend,
    )
    (coarse_u8, fine_u8, scales_f16), sqnr, stats = _quantize_blocks(
        w, group_size, (4, 4, group_size), quantize, compute_device,
    )
    return coarse_u8, fine_u8, scales_f16, {
        "format": "tier2_tfp6_ih4_4b_g64",
        "rotate_h64": rotate_h64,
        "beam_w": beam_w,
        **stats,
        "shape": [r_dim, k_dim],
        "group_size": group_size,
        "bpw": 4.25,
        "payload_bytes": coarse_u8.numel() + fine_u8.numel() + scales_f16.numel() * 2,
        "sqnr_db": round(sqnr, 4),
    }


def _quantize_tier2_block(
    wf: torch.Tensor, *, beam_w: int, rotate_h64: bool, group_size: int, batch_groups: int, beam_backend: str,
) -> _QuantizedBlock:
    r_dim, k_dim = wf.shape
    dev = wf.device
    h64 = build_h64_matrix(device=dev, dtype=torch.float32) if rotate_h64 else None
    wt = fwht_64_apply(wf, h64) if rotate_h64 else wf

    n_grp_row = k_dim // group_size
    n_tot_grp = r_dim * n_grp_row
    wg = wt.reshape(n_tot_grp, group_size)
    rms = wg.pow(2).mean(dim=-1, keepdim=True).sqrt()
    scales_f16 = rms.to(torch.float16)
    scales_f32 = scales_f16.to(torch.float32)
    sc_safe = torch.where(scales_f32 > 0.0, scales_f32, torch.ones_like(scales_f32))
    zn_flat = wg / (sc_safe * TFQ6_4B_UNIT)  # (G, 64)

    use_triton = (beam_backend == "triton") or (beam_backend == "auto" and dev.type == "cuda" and beam_w in (4, 8))
    if use_triton:
        enc_fn = _try_load_sibling_attr("fused_tfp6_ih4_beam.py", "fused_tfp6_ih4_encode")
        get_be = _try_load_sibling_attr("fused_tfp6_ih4_beam.py", "get_last_tfp6_beam_backend")
        require(callable(enc_fn) and callable(get_be), "Missing sibling fused_tfp6_ih4_beam.py")
        req_be = "triton" if beam_backend == "triton" else "auto"
        coarse_out, fine_out = enc_fn(zn_flat, beam_w=beam_w, backend=req_be)
        actual_be = str(get_be())
        if beam_backend == "triton":
            require(
                actual_be == "triton_tfp6_ih4_beam",
                f"beam_backend='triton' requested, but fused_tfp6_ih4_beam executed '{actual_be}' (no silent fallback)",
            )
        backend_used = actual_be
    else:
        zn_u = zn_flat.reshape(n_tot_grp, 16, 4)
        coarse_out = torch.zeros((n_tot_grp, 16), dtype=torch.uint8, device=dev)
        fine_out = torch.zeros((n_tot_grp, 16), dtype=torch.uint8, device=dev)
        syms = torch.arange(256, dtype=torch.int64, device=dev)  # (256,)
        fine_tbl = torch.tensor(TFQ6_4B_FINE_LEVELS, dtype=torch.float32, device=dev)  # (-15, -5, +5, +15)

        for g0 in range(0, n_tot_grp, batch_groups):
            g1 = min(n_tot_grp, g0 + batch_groups)
            bsz = g1 - g0
            tgt = zn_u[g0:g1]  # (B, 16, 4)

            beam_st = torch.full((bsz, 1), TFQ6_SEED, dtype=torch.int64, device=dev)
            beam_cost = torch.zeros((bsz, 1), dtype=torch.float32, device=dev)
            hist_coarse = torch.zeros((bsz, 1, 16), dtype=torch.uint8, device=dev)
            hist_fine = torch.zeros((bsz, 1, 16), dtype=torch.uint8, device=dev)

            for t_step in range(16):
                w_cur = int(beam_st.shape[1])
                cand_st = ((beam_st.unsqueeze(-1) << 8) | syms.view(1, 1, 256)) & 0x3FFFF
                s_vec = tfq6_ih4_step_torch(cand_st, t_step).to(torch.float32)  # (B, W_cur, 256, 4)
                rem = tgt[:, t_step, :].view(bsz, 1, 1, 4) - 2.0 * s_vec
                f_idx = (rem >= -10.0).to(torch.int64) + (rem >= 0.0).to(torch.int64) + (rem >= 10.0).to(torch.int64)
                f_val = fine_tbl[f_idx]
                step_err = (rem - f_val).pow(2).sum(dim=-1)  # (B, W_cur, 256)
                tot_cost = beam_cost.unsqueeze(-1) + step_err

                # Stable sort enforces exact lowest-index tie-breaking matching Triton tl.argmin bit-for-bit!
                flat_cost = tot_cost.reshape(bsz, w_cur * 256)
                k_keep = min(beam_w, w_cur * 256)
                sorted_costs, sorted_idx = torch.sort(flat_cost, dim=-1, stable=True)
                top_costs = sorted_costs[:, :k_keep]
                top_flat = sorted_idx[:, :k_keep]

                parent_idx = top_flat // 256  # (B, k_keep)
                chosen_sym = (top_flat % 256).to(torch.uint8)  # (B, k_keep)
                flat_st = cand_st.reshape(bsz, w_cur * 256)
                beam_st = flat_st.gather(1, top_flat)
                beam_cost = top_costs

                f_packed = (
                    f_idx[..., 0]
                    | (f_idx[..., 1] << 2)
                    | (f_idx[..., 2] << 4)
                    | (f_idx[..., 3] << 6)
                ).to(torch.uint8).reshape(bsz, w_cur * 256)
                chosen_fine = f_packed.gather(1, top_flat)

                p_exp = parent_idx.unsqueeze(-1).expand(bsz, k_keep, 16)
                hist_coarse = hist_coarse.gather(1, p_exp).clone()
                hist_fine = hist_fine.gather(1, p_exp).clone()
                hist_coarse[:, :, t_step] = chosen_sym
                hist_fine[:, :, t_step] = chosen_fine

            coarse_out[g0:g1] = hist_coarse[:, 0, :]
            fine_out[g0:g1] = hist_fine[:, 0, :]
        backend_used = "pytorch_tfp6_ih4_beam"

    # Zero out scales==0 groups cleanly
    zero_m = (scales_f32.squeeze(-1) <= 0.0).unsqueeze(-1)
    coarse_out = torch.where(zero_m, torch.zeros_like(coarse_out), coarse_out)
    fine_out = torch.where(zero_m, torch.zeros_like(fine_out), fine_out)

    coarse_2d = coarse_out.reshape(r_dim, k_dim // 4).contiguous()
    fine_2d = fine_out.reshape(r_dim, k_dim // 4).contiguous()
    scales_2d = scales_f16.reshape(r_dim, n_grp_row).contiguous()
    dq_native = dequantize_tier2_tfp6_ih4(coarse_2d, fine_2d, scales_2d, rotate_h64=rotate_h64)
    return (coarse_2d, fine_2d, scales_2d), _sqnr_sums(wf, dq_native), {"beam_backend_used": backend_used}


def dequantize_tier2_tfp6_ih4(
    coarse_u8: torch.Tensor,
    fine_u8: torch.Tensor,
    scales_f16: torch.Tensor,
    *,
    rotate_h64: bool = True,
    group_size: int = 64,
    out_dtype: torch.dtype = torch.float32,
    return_int8: bool = False,
) -> torch.Tensor:
    """Decode Tier 2 TFP6 IH-4 via pure-ALU arithmetic directly to int8 [-125,+125] or native float."""
    require(coarse_u8.dtype == torch.uint8 and fine_u8.dtype == torch.uint8, "expected uint8 coarse/fine streams")
    require(coarse_u8.shape == fine_u8.shape and coarse_u8.ndim == 2, "coarse/fine shape mismatch")
    r_dim = int(coarse_u8.shape[0])
    k_dim = int(coarse_u8.shape[1]) * 4
    n_grp_row = k_dim // group_size
    require(k_dim % group_size == 0 and scales_f16.shape == (r_dim, n_grp_row), "Tier 2 scale shape mismatch")
    dev = coarse_u8.device
    n_tot_grp = r_dim * n_grp_row

    c_grp = coarse_u8.reshape(n_tot_grp, 16).to(torch.int64)
    f_grp = fine_u8.reshape(n_tot_grp, 16).to(torch.int64)
    fine_tbl = torch.tensor(TFQ6_4B_FINE_LEVELS, dtype=torch.int16, device=dev)

    st = torch.full((n_tot_grp,), TFQ6_SEED, dtype=torch.int64, device=dev)
    q_int16 = torch.empty((n_tot_grp, 16, 4), dtype=torch.int16, device=dev)
    for t_step in range(16):
        st = ((st << 8) | c_grp[:, t_step]) & 0x3FFFF
        s_vec = tfq6_ih4_step_torch(st, t_step)  # (G, 4) in [-30, +30]
        fb = f_grp[:, t_step]
        f_idx = torch.stack((fb & 3, (fb >> 2) & 3, (fb >> 4) & 3, (fb >> 6) & 3), dim=-1)
        q_int16[:, t_step, :] = 2 * s_vec + fine_tbl[f_idx]

    q_flat = q_int16.reshape(r_dim, k_dim)
    require(int(q_flat.min().item()) >= -125 and int(q_flat.max().item()) <= 125, "IH-4 int8 range violated")
    if return_int8:
        return q_flat.to(torch.int8)

    sc = scales_f16.to(torch.float32).unsqueeze(-1)
    dq_rot = q_flat.reshape(r_dim, n_grp_row, group_size).to(torch.float32) * (sc * TFQ6_4B_UNIT)
    dq_rot = torch.where(sc > 0.0, dq_rot, torch.zeros_like(dq_rot)).reshape(r_dim, k_dim)
    if rotate_h64:
        dq_native = fwht_64_apply(dq_rot, build_h64_matrix(device=dev, dtype=torch.float32))
    else:
        dq_native = dq_rot
    return dq_native.to(out_dtype)


# =============================================================================
# 5. Symmetric W8 & Uniform INT4-g64 Baselines (embed/lm_head + Law-4 Controls)
# =============================================================================


def quantize_symmetric_int_g64(
    w: torch.Tensor,
    *,
    bits: int = 8,
    group_size: int = 64,
    compute_device: torch.device | str | None = None,
) -> tuple[torch.Tensor, torch.Tensor, dict[str, Any]]:
    """Quantize W8 embed/lm_head or the INT4 baseline and return tensors on w.device."""
    require(bits in (4, 8) and w.ndim == 2 and group_size > 0 and w.shape[1] % group_size == 0,
            "expected 2D tensor with K divisible by group_size")
    qmax = (1 << (bits - 1)) - 1
    quantize = partial(_quantize_symmetric_block, qmax=qmax, group_size=group_size)
    (q_i8, scales_f16), sqnr, _ = _quantize_blocks(w, group_size, (1, group_size), quantize, compute_device)
    return q_i8, scales_f16, {
        "format": f"uniform_sym_int{bits}_g{group_size}",
        "bits": bits,
        "shape": list(w.shape),
        "bpw": float(bits) + 16.0 / float(group_size),
        "sqnr_db": sqnr,
    }


def _quantize_symmetric_block(wf: torch.Tensor, *, qmax: int, group_size: int) -> _QuantizedBlock:
    r_dim, k_dim = wf.shape
    wg = wf.reshape(r_dim, k_dim // group_size, group_size)
    amax = wg.abs().amax(dim=-1, keepdim=True)
    scales_f16 = (amax / float(qmax)).to(torch.float16)
    sc = scales_f16.to(torch.float32)
    sc_safe = torch.where(sc > 0.0, sc, torch.ones_like(sc))
    q_i8 = (wg / sc_safe).round().clamp(-qmax, qmax).to(torch.int8)
    q_i8 = torch.where(sc > 0.0, q_i8, torch.zeros_like(q_i8))
    dq = (q_i8.to(torch.float32) * sc).to(torch.float16).to(torch.float32).reshape(r_dim, k_dim)
    return (q_i8.reshape(r_dim, k_dim).contiguous(), scales_f16.squeeze(-1).contiguous()), _sqnr_sums(wf, dq), {}
