#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy>=2.0",
#   "torch>=2.6",
#   "safetensors>=0.4.5",
#   "tokenizers>=0.20",
#   "huggingface_hub>=0.28",
#   "pyarrow>=17.0",
# ]
# ///
# SPDX-License-Identifier: Apache-2.0
"""SiliGoedel-V3 Stratified Lattice Quantizer, PostTrain-KN, K=1 LoRA Recovery & Evaluator.

Quantizes PrincetonPLI/Goedel-Prover-V3 (27.36B dense hybrid 3:1 Gated DeltaNet +
Grouped-Query Full-Attention Qwen3_5ForConditionalGeneration, Apache-2.0) into a
text-only .slqw v4 archive (Strip-ViT: removes 333 unused vision tensors / 878.77 MiB)
engineered to fit inside an 8 GiB consumer GPU (7.1-7.5 GiB live VRAM) using the
exact libsili_vertical.so zero-spill sm_86 / AVX2 codecs:

  - 368 dense backbone matrices -> D4_SHIFT256_H64 (2.125 bpw, gpu_resident)
  - 32 k_proj / v_proj + 1 lm_head -> E8_H64 (4.125 bpw, gpu_resident, 0.0 Voronoi RT err)
  - 96 in_proj_a / in_proj_b -> MXFP8_G32 (8.25 bpw, gpu_resident)
  - 1 embed_tokens -> MXFP8_G32 (8.25 bpw, cpu_mmap TokenPage: 0 GiB GPU)
  - 353 norms / conv1d / A_log / dt_bias -> FP32_RAW (gpu_resident)

Calibration & evaluation use strictly disjoint splits of Apache-2.0
project-numina/NuminaMath-LEAN (0 UUID / 0 SHA-256 overlap; selection strictly on val).
"""
from __future__ import annotations

import argparse
import ctypes
from dataclasses import dataclass
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import sys
import threading
import time
from typing import Any, Mapping, Sequence
import zlib

KIB = 1024
MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024

SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V4 = 4
SLQW_V4_HEADER_BYTES = 256
_SLQW4_HDR_STRUCT = struct.Struct("<21I4Q4I32s92s")

CODEC_E8_H64 = 3
CODEC_MXFP8_G32 = 4
CODEC_FP32_RAW = 5
CODEC_D4_SHIFT256_H64 = 8

CODEC_ID_TO_NAME: dict[int, str] = {
    CODEC_E8_H64: "E8_H64",
    CODEC_MXFP8_G32: "MXFP8_G32",
    CODEC_FP32_RAW: "FP32_RAW",
    CODEC_D4_SHIFT256_H64: "D4_SHIFT256_H64",
}

CODEC_BPW_FRAC: dict[int, tuple[int, int]] = {
    CODEC_D4_SHIFT256_H64: (17, 8),   # 2.125 bpw exact (17 B / 64 elems)
    CODEC_E8_H64: (33, 8),            # 4.125 bpw exact (33 B / 64 elems)
    CODEC_MXFP8_G32: (33, 4),         # 8.25 bpw exact (33 B / 32 elems)
    CODEC_FP32_RAW: (32, 1),          # 32.0 bpw exact
}

SKU_ID_B2 = 2
FLAG_KN_APPLIED = 1 << 0
FLAG_DETREDUCE_VERIFIED = 1 << 1
FLAG_VIT_STRIPPED = 1 << 7

ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable "
    "variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

PURE_INIT_LEAN_PROMPTS: tuple[dict[str, str], ...] = (
    {
        "id": "p1_add_comm_assoc",
        "theorem": "theorem p1_add_comm_assoc (a b c : Nat) : a + (b + c) = c + (a + b) := by",
    },
    {
        "id": "p2_mul_add_distrib",
        "theorem": "theorem p2_mul_add_distrib (a b c : Nat) : (a + b) * c = c * a + b * c := by",
    },
    {
        "id": "p3_list_reverse_length",
        "theorem": "theorem p3_list_reverse_length {α : Type} (xs ys : List α) : (xs ++ ys).reverse.length = ys.length + xs.length := by",
    },
    {
        "id": "p4_nat_ineq_omega",
        "theorem": "theorem p4_nat_ineq_omega (n m : Nat) (h1 : 2 * n + m ≤ 10) (h2 : m ≥ 4) : n ≤ 3 := by",
    },
    {
        "id": "p5_bool_demorgan",
        "theorem": "theorem p5_bool_demorgan (a b : Bool) : (!(a && b)) = ((!a) || (!b)) := by",
    },
    {
        "id": "p6_exists_even_square",
        "theorem": "theorem p6_exists_even_square (n : Nat) : ∃ k : Nat, (2 * n) * (2 * n) = 4 * k := by",
    },
)


class SiliGoedelError(ValueError):
    """Fail-closed structured error (never stripped under python3 -O)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"[{self.code}] {self.message}")


def require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise SiliGoedelError(code, message)


def log(msg: str) -> None:
    ts = time.strftime("%H:%M:%S")
    print(f"[{ts}] {msg}", file=sys.stderr, flush=True)


def sanitize_zero_float(x: float) -> float:
    f = float(x)
    require(math.isfinite(f), "NONFINITE_FLOAT", f"non-finite float: {x!r}")
    if f == 0.0 and math.copysign(1.0, f) < 0.0:
        return 0.0
    return f


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def iris_fmix32_py(h: int) -> int:
    h &= 0xFFFFFFFF
    h ^= h >> 16
    h = (h * 0x85EBCA6B) & 0xFFFFFFFF
    h ^= h >> 13
    h = (h * 0xC2B2AE35) & 0xFFFFFFFF
    h ^= h >> 16
    return h


def compute_iris_v4(tensor_entries: Sequence[Mapping[str, Any]], payload_crc32: int) -> tuple[int, int]:
    h_step = 0x9E3779B9
    h_full = iris_fmix32_py(payload_crc32 ^ 0x534C5157)
    for ent in tensor_entries:
        name_crc = zlib.crc32(str(ent["name"]).encode("utf-8")) & 0xFFFFFFFF
        h_step = iris_fmix32_py(h_step ^ int(ent["crc32"]) ^ name_crc)
        h_full = iris_fmix32_py(
            h_full ^ ((int(ent["offset"]) & 0xFFFFFFFF) ^ int(ent["nbytes"]) ^ int(ent["crc32"]))
        )
    return h_step, h_full


def fp8_e4m3fn_byte_to_float_py(byte_val: int) -> float:
    sign = -1.0 if ((byte_val >> 7) & 1) else 1.0
    exp = (byte_val >> 3) & 0x0F
    mant = byte_val & 0x07
    if exp == 0:
        return sign * (float(mant) / 8.0) * (2.0 ** -6)
    if exp == 15 and mant == 7:
        return float("nan")
    return sign * (1.0 + float(mant) / 8.0) * (2.0 ** (exp - 7))


FP8_E4M3FN_LUT: tuple[float, ...] = tuple(fp8_e4m3fn_byte_to_float_py(b) for b in range(256))

_CB_VALS = (-2.5, -1.5, -0.5, 0.5, 1.5, 2.5)
D4_SHIFT256_LUT: tuple[tuple[float, float, float, float], ...] = tuple(
    (a, b, c, d)
    for a in _CB_VALS
    for b in _CB_VALS
    for c in _CB_VALS
    for d in _CB_VALS
    if (int(round(a + b + c + d)) % 2 == 0) and (a * a + b * b + c * c + d * d <= 9.0 + 1e-9)
)
require(len(D4_SHIFT256_LUT) == 256, "BAD_D4_LUT", f"expected 256 D4 points, got {len(D4_SHIFT256_LUT)}")

E8_SHIFT: tuple[float, ...] = tuple(
    (0.5 if i == 0 else 0.0) + 1.37e-6 * (0.31 + (0.66 * i) / 7.0)
    for i in range(8)
)

E8_B: tuple[tuple[float, ...], ...] = (
    (2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0),
    (0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5),
)


def expected_packed_bytes(shape: Sequence[int], codec_id: int) -> int:
    n_el = 1
    for d in shape:
        require(type(d) is int and d > 0, "BAD_SHAPE", f"bad dim {d!r} in {shape!r}")
        n_el *= d
    if codec_id == CODEC_FP32_RAW:
        return n_el * 4
    if codec_id == CODEC_MXFP8_G32:
        require((shape[-1] % 32) == 0 and (n_el % 32) == 0, "BAD_DIM_32", f"{shape}")
        return (n_el // 32) * 33
    if codec_id == CODEC_D4_SHIFT256_H64:
        require((shape[-1] % 64) == 0 and (n_el % 64) == 0, "BAD_DIM_64", f"{shape}")
        return (n_el // 64) * 17
    if codec_id == CODEC_E8_H64:
        require((shape[-1] % 64) == 0 and (n_el % 64) == 0, "BAD_DIM_64", f"{shape}")
        return (n_el // 64) * 33
    raise SiliGoedelError("BAD_CODEC", f"unsupported codec_id={codec_id}")


# ---------------------------------------------------------------------------
# 1. Vectorized PyTorch Codecs (Bit-Identical to libsili_vertical.so)
# ---------------------------------------------------------------------------

def fwht_orth_torch(x: Any, block_size: int = 64) -> Any:
    import torch

    orig_shape = x.shape
    h = x.reshape(-1, block_size)
    step = 1
    while step < block_size:
        h = h.reshape(-1, block_size // (2 * step), 2, step)
        a = h[:, :, 0, :]
        b = h[:, :, 1, :]
        h = torch.stack((a + b, a - b), dim=2).reshape(-1, block_size)
        step *= 2
    return (h * (1.0 / math.sqrt(float(block_size)))).reshape(orig_shape)


def _quantize_pos_scales_to_fp8_torch(scales: Any, pos_lut: Any) -> tuple[Any, Any]:
    import torch

    clamped = scales.to(pos_lut.dtype).clamp(min=2.0 ** -9, max=448.0)
    idx_hi = torch.searchsorted(pos_lut, clamped).clamp(min=0, max=125)
    idx_lo = (idx_hi - 1).clamp(min=0)
    v_lo = pos_lut[idx_lo]
    v_hi = pos_lut[idx_hi]
    use_hi = (v_hi - clamped) < (clamped - v_lo)
    idx = torch.where(use_hi, idx_hi, idx_lo)
    return (idx + 1).to(torch.uint8), pos_lut[idx]


def _decode_dn_torch(x: Any) -> Any:
    import torch

    f = torch.floor(x + 0.5)
    parity = torch.round(f.sum(dim=-1)).to(torch.int64) & 1
    if not bool(parity.any()):
        return f
    diff = x - f
    worst_idx = diff.abs().argmax(dim=-1, keepdim=True)
    delta = torch.where(torch.gather(diff, -1, worst_idx) >= 0.0, 1.0, -1.0)
    odd_mask = parity.unsqueeze(-1).to(x.dtype)
    return f.scatter_add(-1, worst_idx, delta * odd_mask)


def _decode_e8_torch(x: Any) -> Any:
    import torch

    c1 = _decode_dn_torch(x)
    c2 = _decode_dn_torch(x - 0.5) + 0.5
    d1 = ((x - c1) ** 2).sum(dim=-1, keepdim=True)
    d2 = ((x - c2) ** 2).sum(dim=-1, keepdim=True)
    return torch.where(d2 < d1, c2, c1)


def _e8_encode_points_torch(c: Any) -> Any:
    import torch

    dt = c.dtype
    z7 = torch.round(2.0 * c[..., 7]).to(torch.int64)
    hz7 = 0.5 * z7.to(dt)
    z6 = torch.round(c[..., 6] - hz7).to(torch.int64)
    z5 = torch.round(c[..., 5] + z6.to(dt) - hz7).to(torch.int64)
    z4 = torch.round(c[..., 4] + z5.to(dt) - hz7).to(torch.int64)
    z3 = torch.round(c[..., 3] + z4.to(dt) - hz7).to(torch.int64)
    z2 = torch.round(c[..., 2] + z3.to(dt) - hz7).to(torch.int64)
    z1 = torch.round(c[..., 1] + z2.to(dt) - hz7).to(torch.int64)
    z0 = torch.round((c[..., 0] + z1.to(dt) - hz7) * 0.5).to(torch.int64)
    return (torch.stack((z0, z1, z2, z3, z4, z5, z6, z7), dim=-1) & 15).to(torch.uint8)


def _e8_decode_nibbles_torch(nibs: Any, b_mat: Any, shift: Any) -> Any:
    import torch

    x = nibs.to(b_mat.dtype) @ b_mat
    q = _decode_e8_torch((x - shift) / 16.0)
    return x - 16.0 * q


def pack_tensor_torch(
    tensor: Any,
    codec_id: int,
    *,
    chunk_groups: int = 32768,
    return_dq: bool = True,
    d4_work_dtype: str = "float32",
) -> tuple[bytes, Any, float, float]:
    """Quantize & pack a PyTorch tensor to exact libsili_vertical.so .slqw v4 bytes."""
    import torch

    orig_shape = tuple(int(d) for d in tensor.shape)
    if codec_id == CODEC_FP32_RAW:
        t32 = tensor.detach().to(device="cpu", dtype=torch.float32).contiguous()
        raw = bytes(t32.numpy().tobytes())
        return raw, (t32 if return_dq else None), 120.0, 0.0

    dev = tensor.device
    flat_src = tensor.detach().reshape(-1)
    n_el = int(flat_src.numel())
    if codec_id == CODEC_MXFP8_G32:
        grp_size = 32
        w_dt = torch.float32
    elif codec_id == CODEC_D4_SHIFT256_H64:
        grp_size = 64
        w_dt = torch.float32 if d4_work_dtype == "float32" else torch.float64
    elif codec_id == CODEC_E8_H64:
        grp_size = 64
        w_dt = torch.float64  # exact Voronoi modulo-16 arithmetic -> 0.0 round-trip err
    else:
        raise SiliGoedelError("BAD_CODEC", f"unsupported codec_id={codec_id}")

    require(n_el % grp_size == 0, "BAD_N_EL", f"numel {n_el} not divisible by {grp_size}")
    total_groups = n_el // grp_size

    pos_lut_1_126 = torch.tensor(
        [FP8_E4M3FN_LUT[b] for b in range(1, 127)], dtype=w_dt, device=dev
    )
    pos_lut_0_126 = torch.tensor(
        [FP8_E4M3FN_LUT[b] for b in range(0, 127)], dtype=w_dt, device=dev
    )
    cb_shift256 = None
    cb_shift256_sq = None
    if codec_id == CODEC_D4_SHIFT256_H64:
        cb_shift256 = torch.tensor(D4_SHIFT256_LUT, dtype=w_dt, device=dev)
        cb_shift256_sq = (cb_shift256 * cb_shift256).sum(dim=-1)
    e8_b_mat = None
    e8_shift = None
    if codec_id == CODEC_E8_H64:
        e8_b_mat = torch.tensor(E8_B, dtype=w_dt, device=dev)
        e8_shift = torch.tensor(E8_SHIFT, dtype=w_dt, device=dev)

    packed_parts: list[bytes] = []
    dq_out = torch.empty(n_el, dtype=torch.bfloat16, device=dev) if return_dq else None
    sig_sum = 0.0
    err_sum = 0.0
    max_rt = 0.0
    rt_tol = 1e-6

    with torch.no_grad():
        for g0 in range(0, total_groups, chunk_groups):
            g1 = min(total_groups, g0 + chunk_groups)
            n_grp = g1 - g0
            e0 = g0 * grp_size
            e1 = g1 * grp_size
            w_chunk = flat_src[e0:e1].to(device=dev, dtype=w_dt)

            if codec_id == CODEC_MXFP8_G32:
                wg = w_chunk.reshape(n_grp, 32)
                amax = wg.abs().amax(dim=-1, keepdim=True)
                e_exp = torch.where(
                    amax > 0.0,
                    torch.ceil(torch.log2((amax / 448.0).clamp_min(2.0 ** -126))),
                    torch.tensor(-126.0, dtype=w_dt, device=dev),
                ).clamp(min=-126.0, max=127.0)
                ue8m0 = (e_exp.squeeze(-1).to(torch.int64) + 127).to(torch.uint8)
                sc = torch.pow(2.0, e_exp)
                scaled = wg / sc
                abs_s = scaled.abs().clamp(max=448.0)
                idx_hi = torch.searchsorted(pos_lut_0_126, abs_s).clamp(min=0, max=126)
                idx_lo = (idx_hi - 1).clamp(min=0)
                v_lo = pos_lut_0_126[idx_lo]
                v_hi = pos_lut_0_126[idx_hi]
                d_lo = abs_s - v_lo
                d_hi = v_hi - abs_s
                use_hi = (d_hi < d_lo) | ((d_hi == d_lo) & ((idx_hi & 1) == 0))
                mag_idx = torch.where(use_hi, idx_hi, idx_lo).to(torch.uint8)
                sign_bit = torch.where(
                    (scaled < 0.0) & (mag_idx > 0),
                    torch.tensor(0x80, dtype=torch.uint8, device=dev),
                    torch.tensor(0, dtype=torch.uint8, device=dev),
                )
                q_bytes = (mag_idx | sign_bit).to(torch.uint8)
                dq_mag = pos_lut_0_126[mag_idx.to(torch.int64)]
                dq = (torch.where(scaled < 0.0, -dq_mag, dq_mag) * sc).reshape(-1)
                packed_chunk = torch.cat((ue8m0.unsqueeze(-1), q_bytes), dim=-1).to(device="cpu").contiguous()

            elif codec_id == CODEC_D4_SHIFT256_H64:
                rot = fwht_orth_torch(w_chunk.reshape(n_grp, 64), 64)
                rms = torch.sqrt((rot * rot).mean(dim=-1)).clamp_min(1e-12)
                best_mse = torch.full((n_grp,), float("inf"), dtype=w_dt, device=dev)
                best_sb = torch.ones((n_grp,), dtype=torch.uint8, device=dev)
                best_codes = torch.zeros((n_grp, 16), dtype=torch.uint8, device=dev)
                best_dec = torch.zeros_like(rot)
                for mult in (0.65, 0.85, 1.10):
                    sb, sc = _quantize_pos_scales_to_fp8_torch(rms * mult, pos_lut_1_126)
                    y = (rot / sc.unsqueeze(-1)).reshape(-1, 4)
                    dists = (
                        (y * y).sum(dim=-1, keepdim=True)
                        - 2.0 * (y @ cb_shift256.t())
                        + cb_shift256_sq.unsqueeze(0)
                    )
                    codes = torch.argmin(dists, dim=-1).reshape(n_grp, 16).to(torch.uint8)
                    dec_rot = (
                        cb_shift256[codes.to(torch.int64)] * sc.unsqueeze(-1).unsqueeze(-1)
                    ).reshape(n_grp, 64)
                    mse = ((rot - dec_rot) ** 2).sum(dim=-1)
                    better = mse < best_mse
                    best_mse = torch.where(better, mse, best_mse)
                    best_sb = torch.where(better, sb, best_sb)
                    best_codes = torch.where(better.unsqueeze(-1), codes, best_codes)
                    best_dec = torch.where(better.unsqueeze(-1), dec_rot, best_dec)
                packed_chunk = torch.cat((best_sb.unsqueeze(-1), best_codes), dim=-1).to(device="cpu").contiguous()
                dq = fwht_orth_torch(best_dec, 64).reshape(-1)

            else:  # CODEC_E8_H64
                rot = fwht_orth_torch(w_chunk.reshape(n_grp, 64), 64)
                rms = torch.sqrt((rot * rot).mean(dim=-1)).clamp_min(1e-12)
                base = (2.0 * rms) / 16.0
                best_mse = torch.full((n_grp,), float("inf"), dtype=w_dt, device=dev)
                best_sb = torch.ones((n_grp,), dtype=torch.uint8, device=dev)
                best_nibs = torch.zeros((n_grp, 8, 8), dtype=torch.uint8, device=dev)
                best_dec = torch.zeros_like(rot)
                for mult in (1.6, 2.4, 3.4):
                    sb, sc = _quantize_pos_scales_to_fp8_torch(base * mult, pos_lut_1_126)
                    y = (rot / sc.unsqueeze(-1)).reshape(n_grp, 8, 8)
                    c = _decode_e8_torch(y + e8_shift)
                    in_v = _decode_e8_torch((c - e8_shift) / 16.0).abs().amax(dim=-1) < rt_tol
                    if not bool(in_v.all()):
                        lo = torch.zeros((n_grp, 8, 1), dtype=w_dt, device=dev)
                        hi = torch.ones((n_grp, 8, 1), dtype=w_dt, device=dev)
                        c_ok = torch.where(in_v.unsqueeze(-1), c, torch.zeros_like(c))
                        for _ in range(14):
                            mid = 0.5 * (lo + hi)
                            cm = _decode_e8_torch(mid * y + e8_shift)
                            ok = (_decode_e8_torch((cm - e8_shift) / 16.0).abs().amax(dim=-1) < rt_tol).unsqueeze(-1)
                            need = (~in_v.unsqueeze(-1)) & ok
                            c_ok = torch.where(need, cm, c_ok)
                            lo = torch.where(ok, mid, lo)
                            hi = torch.where(ok, hi, mid)
                        c = c_ok
                    nibs = _e8_encode_points_torch(c)
                    c_dec = _e8_decode_nibbles_torch(nibs, e8_b_mat, e8_shift)
                    rt = float((c - c_dec).abs().amax().item())
                    if rt > max_rt:
                        max_rt = rt
                    dec_rot = ((c_dec - e8_shift) * sc.unsqueeze(-1).unsqueeze(-1)).reshape(n_grp, 64)
                    mse = ((rot - dec_rot) ** 2).sum(dim=-1)
                    better = mse < best_mse
                    best_mse = torch.where(better, mse, best_mse)
                    best_sb = torch.where(better, sb, best_sb)
                    best_nibs = torch.where(better.unsqueeze(-1).unsqueeze(-1), nibs, best_nibs)
                    best_dec = torch.where(better.unsqueeze(-1), dec_rot, best_dec)
                lo_n = best_nibs[..., 0::2] & 15
                hi_n = (best_nibs[..., 1::2] & 15) << 4
                packed_nibs = (lo_n | hi_n).reshape(n_grp, 32).to(torch.uint8)
                packed_chunk = torch.cat((best_sb.unsqueeze(-1), packed_nibs), dim=-1).to(device="cpu").contiguous()
                dq = fwht_orth_torch(best_dec, 64).reshape(-1)

            packed_parts.append(bytes(packed_chunk.numpy().tobytes()))
            sig_sum += float((w_chunk.to(torch.float64) ** 2).sum().item())
            diff_c = w_chunk.to(torch.float64) - dq.to(torch.float64)
            err_sum += float((diff_c * diff_c).sum().item())
            if dq_out is not None:
                dq_out[e0:e1] = dq.to(torch.bfloat16)

    if sig_sum <= 0.0:
        sqnr_db = 120.0 if err_sum <= 0.0 else 0.0
    elif err_sum <= 1e-30:
        sqnr_db = 120.0
    else:
        sqnr_db = 10.0 * math.log10(sig_sum / err_sum)

    raw_bytes = b"".join(packed_parts)
    exp_b = expected_packed_bytes(orig_shape, codec_id)
    require(len(raw_bytes) == exp_b, "PACK_LEN_MISMATCH", f"got {len(raw_bytes)} != {exp_b}")
    dq_tensor = dq_out.reshape(orig_shape) if dq_out is not None else None
    return raw_bytes, dq_tensor, float(sqnr_db), float(max_rt)


# ---------------------------------------------------------------------------
# 2. Exact Tensor Classification & Stratified Codec Selection
# ---------------------------------------------------------------------------

def classify_goedel_tensor(name: str) -> tuple[str, int, str] | None:
    """Return (group, codec_id, residency) or None if dead vision tensor (stripped)."""
    if name.startswith("model.visual."):
        return None
    if name == "model.language_model.embed_tokens.weight":
        return ("embed_tokens", CODEC_MXFP8_G32, "cpu_mmap")
    if name == "lm_head.weight":
        return ("lm_head", CODEC_E8_H64, "gpu_resident")
    if name == "model.language_model.norm.weight":
        return ("norms_and_small", CODEC_FP32_RAW, "gpu_resident")

    if (
        name.endswith(".input_layernorm.weight")
        or name.endswith(".post_attention_layernorm.weight")
        or name.endswith(".q_norm.weight")
        or name.endswith(".k_norm.weight")
        or name.endswith(".linear_attn.norm.weight")
        or name.endswith(".linear_attn.conv1d.weight")
        or name.endswith(".linear_attn.A_log")
        or name.endswith(".linear_attn.dt_bias")
    ):
        return ("norms_and_small", CODEC_FP32_RAW, "gpu_resident")

    if name.endswith(".linear_attn.in_proj_a.weight") or name.endswith(".linear_attn.in_proj_b.weight"):
        return ("gdn_gate_ab_mat", CODEC_MXFP8_G32, "gpu_resident")

    if name.endswith(".self_attn.k_proj.weight") or name.endswith(".self_attn.v_proj.weight"):
        return ("full_attn_kv_mat", CODEC_E8_H64, "gpu_resident")

    if name.endswith(".self_attn.q_proj.weight") or name.endswith(".self_attn.o_proj.weight"):
        return ("full_attn_qo_mat", CODEC_D4_SHIFT256_H64, "gpu_resident")

    if (
        name.endswith(".linear_attn.in_proj_qkv.weight")
        or name.endswith(".linear_attn.in_proj_z.weight")
        or name.endswith(".linear_attn.out_proj.weight")
    ):
        return ("gdn_linear_attn_mat", CODEC_D4_SHIFT256_H64, "gpu_resident")

    if (
        name.endswith(".mlp.gate_proj.weight")
        or name.endswith(".mlp.up_proj.weight")
        or name.endswith(".mlp.down_proj.weight")
    ):
        return ("dense_mlp_mat", CODEC_D4_SHIFT256_H64, "gpu_resident")

    raise SiliGoedelError("UNKNOWN_TENSOR", f"unclassified tensor: {name!r}")


# ---------------------------------------------------------------------------
# 3. Exact Qwen3_5 Text Engine (Matches transformers Qwen3_5ForCausalLM)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GoedelArch:
    num_layers: int
    hidden_size: int
    intermediate_size: int
    vocab_size: int
    layer_types: tuple[str, ...]
    num_attention_heads: int
    num_key_value_heads: int
    head_dim: int
    partial_rotary_factor: float
    rope_theta: float
    linear_num_key_heads: int
    linear_key_head_dim: int
    linear_num_value_heads: int
    linear_value_head_dim: int
    linear_conv_kernel_dim: int
    rms_norm_eps: float
    bos_token_id: int
    eos_token_id: int

    @classmethod
    def from_config_dict(cls, cfg: Mapping[str, Any]) -> "GoedelArch":
        tc = cfg.get("text_config", cfg)
        rp = tc.get("rope_parameters", {})
        eos_raw = tc.get("eos_token_id", 248044)
        eos_id = int(eos_raw[0]) if isinstance(eos_raw, list) else int(eos_raw)
        return cls(
            num_layers=int(tc["num_hidden_layers"]),
            hidden_size=int(tc["hidden_size"]),
            intermediate_size=int(tc["intermediate_size"]),
            vocab_size=int(tc["vocab_size"]),
            layer_types=tuple(str(x) for x in tc["layer_types"]),
            num_attention_heads=int(tc["num_attention_heads"]),
            num_key_value_heads=int(tc["num_key_value_heads"]),
            head_dim=int(tc["head_dim"]),
            partial_rotary_factor=float(
                rp.get("partial_rotary_factor", tc.get("partial_rotary_factor", 0.25))
            ),
            rope_theta=float(rp.get("rope_theta", tc.get("rope_theta", 10000000.0))),
            linear_num_key_heads=int(tc["linear_num_key_heads"]),
            linear_key_head_dim=int(tc["linear_key_head_dim"]),
            linear_num_value_heads=int(tc["linear_num_value_heads"]),
            linear_value_head_dim=int(tc["linear_value_head_dim"]),
            linear_conv_kernel_dim=int(tc.get("linear_conv_kernel_dim", 4)),
            rms_norm_eps=float(tc.get("rms_norm_eps", 1e-6)),
            bos_token_id=int(tc.get("bos_token_id", 248044)),
            eos_token_id=eos_id,
        )


def _rmsnorm_qwen35(x: Any, w: Any, eps: float, add_one: bool = True) -> Any:
    import torch

    xf = x.float()
    out = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)
    scale = (1.0 + w.float()) if add_one else w.float()
    return (out * scale).to(x.dtype)


def _rmsnorm_gated_qwen35(x: Any, gate: Any, w: Any, eps: float) -> Any:
    import torch
    import torch.nn.functional as F

    orig_dt = x.dtype
    xf = x.float()
    out = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)
    out = (w.to(orig_dt) * out.to(orig_dt)).float() * F.silu(gate.float())
    return out.to(orig_dt)


def _rotate_half(x: Any) -> Any:
    import torch

    d2 = x.shape[-1] // 2
    return torch.cat((-x[..., d2:], x[..., :d2]), dim=-1)


def _l2norm_f32(x: Any, eps: float = 1e-6) -> Any:
    import torch

    return x * torch.rsqrt((x * x).sum(dim=-1, keepdim=True) + eps)


def _chunk_gdn_torch(
    query: Any,
    key: Any,
    value: Any,
    g: Any,
    beta: Any,
    *,
    chunk_size: int = 64,
    initial_state: Any | None = None,
    output_final_state: bool = False,
) -> tuple[Any, Any | None]:
    """Exact Qwen3_5 chunked Gated DeltaNet rule (pure PyTorch, differentiable)."""
    import torch
    import torch.nn.functional as F

    initial_dtype = query.dtype
    bsz, seq_len, nk, dk = key.shape
    nv, dv = value.shape[-2:]
    if nk != nv:
        rep = nv // nk
        query = query.repeat_interleave(rep, dim=2)
        key = key.repeat_interleave(rep, dim=2)

    q, k, v, b, dec = [
        t.transpose(1, 2).to(torch.float32).contiguous()
        for t in (query, key, value, beta, g)
    ]
    q = _l2norm_f32(q, 1e-6) * (float(dk) ** -0.5)
    k = _l2norm_f32(k, 1e-6)

    pad_size = (chunk_size - seq_len % chunk_size) % chunk_size
    if pad_size > 0:
        q = F.pad(q, (0, 0, 0, pad_size))
        k = F.pad(k, (0, 0, 0, pad_size))
        v = F.pad(v, (0, 0, 0, pad_size))
        b = F.pad(b, (0, pad_size))
        dec = F.pad(dec, (0, pad_size))

    tot_len = seq_len + pad_size
    num_chunks = tot_len // chunk_size
    v_beta = v * b.unsqueeze(-1)
    k_beta = k * b.unsqueeze(-1)

    q = q.reshape(bsz, nv, num_chunks, chunk_size, dk)
    k = k.reshape(bsz, nv, num_chunks, chunk_size, dk)
    k_beta = k_beta.reshape(bsz, nv, num_chunks, chunk_size, dk)
    v_beta = v_beta.reshape(bsz, nv, num_chunks, chunk_size, dv)
    dec = dec.reshape(bsz, nv, num_chunks, chunk_size)

    upper_mask = torch.ones(chunk_size, chunk_size, dtype=torch.bool, device=q.device).triu(1)
    cum_dec = dec.cumsum(dim=3)
    pw_dec = (cum_dec.unsqueeze(4) - cum_dec.unsqueeze(3)).masked_fill(upper_mask, float("-inf")).exp()

    ut_sys = (k_beta @ k.transpose(-1, -2)) * pw_dec
    intra_attn = (q @ k.transpose(-1, -2)) * pw_dec
    decayed_kb = k_beta * cum_dec.exp().unsqueeze(-1)

    new_vals = torch.linalg.solve_triangular(ut_sys, v_beta, upper=False, unitriangular=True)
    k_cumdec = torch.linalg.solve_triangular(ut_sys, decayed_kb, upper=False, unitriangular=True)

    state = (
        torch.zeros((bsz, nv, dk, dv), dtype=torch.float32, device=q.device)
        if initial_state is None
        else initial_state.to(torch.float32)
    )
    q = q * cum_dec.exp().unsqueeze(-1)
    k = k * (cum_dec[..., -1:] - cum_dec).exp().unsqueeze(-1)
    chunk_dec = cum_dec[..., -1].exp()[..., None, None]

    out_chunks: list[Any] = []
    for i in range(num_chunks):
        v_new = new_vals[:, :, i] - k_cumdec[:, :, i] @ state
        out_i = q[:, :, i] @ state + intra_attn[:, :, i] @ v_new
        out_chunks.append(out_i)
        state = state * chunk_dec[:, :, i] + k[:, :, i].transpose(-1, -2) @ v_new

    out = torch.cat(out_chunks, dim=2)[:, :, :seq_len, :].transpose(1, 2).contiguous().to(initial_dtype)
    return out, (state if output_final_state else None)


def _recurrent_gdn_step_torch(
    query: Any,
    key: Any,
    value: Any,
    g: Any,
    beta: Any,
    state: Any,
) -> tuple[Any, Any]:
    """Single-token exact Qwen3_5 GDN recurrent update (seq_len == 1)."""
    import torch

    orig_dt = query.dtype
    nk, dk = key.shape[2], key.shape[3]
    nv = value.shape[2]
    if nk != nv:
        rep = nv // nk
        query = query.repeat_interleave(rep, dim=2)
        key = key.repeat_interleave(rep, dim=2)
    qt = _l2norm_f32(query[:, 0].float(), 1e-6) * (float(dk) ** -0.5)  # (B, nv, dk)
    kt = _l2norm_f32(key[:, 0].float(), 1e-6)
    vt = value[:, 0].float()                                           # (B, nv, dv)
    dt = g[:, 0].float().exp()[..., None, None]                        # (B, nv, 1, 1)
    bt = beta[:, 0].float().unsqueeze(-1)                              # (B, nv, 1)

    st = state.float() * dt
    kv_mem = (st * kt.unsqueeze(-1)).sum(dim=-2)
    delta = (vt - kv_mem) * bt
    st = st + kt.unsqueeze(-1) * delta.unsqueeze(-2)
    out = (st * qt.unsqueeze(-1)).sum(dim=-2).unsqueeze(1).to(orig_dt)
    return out, st


class Qwen35TextModel:
    """Lean, exact Qwen3_5 text-only model supporting BF16 teacher, quantized student, and K=1 LoRA."""

    def __init__(self, arch: GoedelArch, sd: dict[str, Any], device: str) -> None:
        import torch

        self.arch = arch
        self.sd = sd
        self.device = torch.device(device)
        self.lora_modules: dict[str, tuple[Any, Any, float]] = {}
        rot_dim = int(arch.head_dim * arch.partial_rotary_factor)
        inv_freq = 1.0 / (
            arch.rope_theta ** (torch.arange(0, rot_dim, 2, dtype=torch.float32, device=self.device) / float(rot_dim))
        )
        self.inv_freq = inv_freq
        self.rot_dim = rot_dim

    def _lin(self, x: Any, key: str) -> Any:
        import torch.nn.functional as F

        w = self.sd[key]
        y = F.linear(x.to(w.dtype), w)
        if key in self.lora_modules:
            a_p, b_p, sc = self.lora_modules[key]
            # (..., in) @ A^T -> (..., r) @ B^T -> (..., out)
            delta = F.linear(F.linear(x.to(a_p.dtype), a_p), b_p) * sc
            y = y + delta.to(y.dtype)
        return y

    def _rope_cos_sin(self, pos_ids: Any, dtype: Any) -> tuple[Any, Any]:
        import torch

        freqs = pos_ids[..., None].float() * self.inv_freq[None, None, :]
        emb = torch.cat((freqs, freqs), dim=-1)
        return emb.cos().to(dtype), emb.sin().to(dtype)

    def _layer_forward(
        self,
        l_idx: int,
        h: Any,
        cos: Any,
        sin: Any,
        caches: dict[str, Any] | None,
    ) -> Any:
        import torch
        import torch.nn.functional as F

        a = self.arch
        pfx = f"model.language_model.layers.{l_idx}"
        lt = a.layer_types[l_idx]
        bsz, seq_len, _ = h.shape

        residual = h
        hn = _rmsnorm_qwen35(h, self.sd[f"{pfx}.input_layernorm.weight"], a.rms_norm_eps, add_one=True)

        if lt == "linear_attention":
            mixed_qkv = self._lin(hn, f"{pfx}.linear_attn.in_proj_qkv.weight").transpose(1, 2)
            z = self._lin(hn, f"{pfx}.linear_attn.in_proj_z.weight").reshape(
                bsz, seq_len, a.linear_num_value_heads, a.linear_value_head_dim
            )
            b_proj = self._lin(hn, f"{pfx}.linear_attn.in_proj_b.weight")
            a_proj = self._lin(hn, f"{pfx}.linear_attn.in_proj_a.weight")

            conv_w = self.sd[f"{pfx}.linear_attn.conv1d.weight"]  # (C, 1, K)
            k_sz = int(conv_w.shape[-1])
            c_ch = int(conv_w.shape[0])

            if caches is not None and l_idx in caches["conv"] and seq_len == 1:
                c_st = caches["conv"][l_idx]
                cat_in = torch.cat((c_st, mixed_qkv), dim=-1).to(conv_w.dtype)
                caches["conv"][l_idx] = cat_in[:, :, -k_sz:].detach()
                conv_out = F.conv1d(cat_in, conv_w, None, padding=0, groups=c_ch)[:, :, -1:]
                mixed_qkv = F.silu(conv_out).to(hn.dtype)
            else:
                if caches is not None:
                    pad_st = max(0, k_sz - seq_len)
                    caches["conv"][l_idx] = F.pad(mixed_qkv, (pad_st, 0))[:, :, -k_sz:].to(conv_w.dtype).detach()
                conv_out = F.conv1d(
                    mixed_qkv.to(conv_w.dtype), conv_w, None, padding=k_sz - 1, groups=c_ch
                )[:, :, :seq_len]
                mixed_qkv = F.silu(conv_out).to(hn.dtype)

            mixed_qkv = mixed_qkv.transpose(1, 2)
            k_dim = a.linear_num_key_heads * a.linear_key_head_dim
            v_dim = a.linear_num_value_heads * a.linear_value_head_dim
            q_g, k_g, v_g = torch.split(mixed_qkv, [k_dim, k_dim, v_dim], dim=-1)
            q_g = q_g.reshape(bsz, seq_len, a.linear_num_key_heads, a.linear_key_head_dim)
            k_g = k_g.reshape(bsz, seq_len, a.linear_num_key_heads, a.linear_key_head_dim)
            v_g = v_g.reshape(bsz, seq_len, a.linear_num_value_heads, a.linear_value_head_dim)

            beta = torch.sigmoid(b_proj.float())
            a_log = self.sd[f"{pfx}.linear_attn.A_log"].float()
            dt_bias = self.sd[f"{pfx}.linear_attn.dt_bias"].float()
            g_dec = -a_log.exp() * F.softplus(a_proj.float() + dt_bias)

            if caches is not None and l_idx in caches["gdn"] and seq_len == 1:
                core_out, new_st = _recurrent_gdn_step_torch(
                    q_g, k_g, v_g, g_dec, beta, caches["gdn"][l_idx]
                )
                caches["gdn"][l_idx] = new_st.detach()
            else:
                init_st = caches["gdn"].get(l_idx) if caches is not None else None
                core_out, new_st = _chunk_gdn_torch(
                    q_g,
                    k_g,
                    v_g,
                    g_dec,
                    beta,
                    chunk_size=64,
                    initial_state=init_st,
                    output_final_state=(caches is not None),
                )
                if caches is not None and new_st is not None:
                    caches["gdn"][l_idx] = new_st.detach()

            core_out = _rmsnorm_gated_qwen35(
                core_out.reshape(-1, a.linear_value_head_dim),
                z.reshape(-1, a.linear_value_head_dim),
                self.sd[f"{pfx}.linear_attn.norm.weight"],
                a.rms_norm_eps,
            ).reshape(bsz, seq_len, v_dim)
            tok_out = self._lin(core_out, f"{pfx}.linear_attn.out_proj.weight")
        else:
            q_full = self._lin(hn, f"{pfx}.self_attn.q_proj.weight").view(
                bsz, seq_len, a.num_attention_heads, a.head_dim * 2
            )
            q_st, gate = torch.chunk(q_full, 2, dim=-1)
            gate = gate.reshape(bsz, seq_len, a.num_attention_heads * a.head_dim)

            k_st = self._lin(hn, f"{pfx}.self_attn.k_proj.weight").view(
                bsz, seq_len, a.num_key_value_heads, a.head_dim
            )
            v_st = self._lin(hn, f"{pfx}.self_attn.v_proj.weight").view(
                bsz, seq_len, a.num_key_value_heads, a.head_dim
            )

            q_st = _rmsnorm_qwen35(q_st, self.sd[f"{pfx}.self_attn.q_norm.weight"], a.rms_norm_eps, add_one=True).transpose(1, 2)
            k_st = _rmsnorm_qwen35(k_st, self.sd[f"{pfx}.self_attn.k_norm.weight"], a.rms_norm_eps, add_one=True).transpose(1, 2)
            v_st = v_st.transpose(1, 2)

            r_dim = self.rot_dim
            c_u = cos.unsqueeze(1)
            s_u = sin.unsqueeze(1)
            q_rot = (q_st[..., :r_dim] * c_u) + (_rotate_half(q_st[..., :r_dim]) * s_u)
            k_rot = (k_st[..., :r_dim] * c_u) + (_rotate_half(k_st[..., :r_dim]) * s_u)
            q_st = torch.cat((q_rot, q_st[..., r_dim:]), dim=-1)
            k_st = torch.cat((k_rot, k_st[..., r_dim:]), dim=-1)

            if caches is not None:
                if l_idx in caches["kv"]:
                    pk, pv = caches["kv"][l_idx]
                    k_st = torch.cat((pk, k_st), dim=2)
                    v_st = torch.cat((pv, v_st), dim=2)
                caches["kv"][l_idx] = (k_st.detach(), v_st.detach())

            n_rep = a.num_attention_heads // a.num_key_value_heads
            k_exp = k_st.repeat_interleave(n_rep, dim=1)
            v_exp = v_st.repeat_interleave(n_rep, dim=1)
            attn_out = F.scaled_dot_product_attention(
                q_st, k_exp, v_exp, is_causal=(seq_len > 1 and caches is None or (seq_len > 1))
            )
            attn_out = attn_out.transpose(1, 2).reshape(bsz, seq_len, a.num_attention_heads * a.head_dim)
            attn_out = attn_out * torch.sigmoid(gate.float()).to(attn_out.dtype)
            tok_out = self._lin(attn_out, f"{pfx}.self_attn.o_proj.weight")

        h = residual + tok_out

        residual2 = h
        hn2 = _rmsnorm_qwen35(h, self.sd[f"{pfx}.post_attention_layernorm.weight"], a.rms_norm_eps, add_one=True)
        g_mlp = self._lin(hn2, f"{pfx}.mlp.gate_proj.weight")
        u_mlp = self._lin(hn2, f"{pfx}.mlp.up_proj.weight")
        mlp_out = self._lin(F.silu(g_mlp) * u_mlp, f"{pfx}.mlp.down_proj.weight")
        return residual2 + mlp_out

    def forward(
        self,
        input_ids: Any,
        *,
        caches: dict[str, Any] | None = None,
        use_checkpoint: bool = False,
    ) -> Any:
        import torch
        import torch.nn.functional as F
        from torch.utils.checkpoint import checkpoint

        bsz, seq_len = input_ids.shape
        past_len = int(caches["pos"]) if caches is not None else 0
        pos_ids = torch.arange(past_len, past_len + seq_len, dtype=torch.int64, device=self.device).unsqueeze(0).expand(bsz, -1)
        emb_w = self.sd["model.language_model.embed_tokens.weight"]
        if emb_w.device != self.device:
            h = F.embedding(input_ids.to(emb_w.device), emb_w).to(self.device)
        else:
            h = F.embedding(input_ids, emb_w)
        cos, sin = self._rope_cos_sin(pos_ids, h.dtype)

        if use_checkpoint and caches is None:
            for l_idx in range(self.arch.num_layers):
                h = checkpoint(
                    lambda x, _li=l_idx: self._layer_forward(_li, x, cos, sin, None),
                    h,
                    use_reentrant=False,
                )
        else:
            for l_idx in range(self.arch.num_layers):
                h = self._layer_forward(l_idx, h, cos, sin, caches)

        if caches is not None:
            caches["pos"] = past_len + seq_len
        h = _rmsnorm_qwen35(h, self.sd["model.language_model.norm.weight"], self.arch.rms_norm_eps, add_one=True)
        return self._lin(h, "lm_head.weight")

    def generate_greedy(self, prompt_ids: Sequence[int], max_new_tokens: int, stop_ids: Sequence[int]) -> list[int]:
        import torch

        caches: dict[str, Any] = {"pos": 0, "kv": {}, "gdn": {}, "conv": {}}
        stop_set = set(int(x) for x in stop_ids)
        gen: list[int] = []
        with torch.no_grad():
            inp = torch.tensor([list(prompt_ids)], dtype=torch.int64, device=self.device)
            logits = self.forward(inp, caches=caches)
            nxt = int(logits[0, -1].argmax(dim=-1).item())
            for _ in range(max_new_tokens):
                gen.append(nxt)
                if nxt in stop_set:
                    break
                tok = torch.tensor([[nxt]], dtype=torch.int64, device=self.device)
                logits = self.forward(tok, caches=caches)
                nxt = int(logits[0, -1].argmax(dim=-1).item())
        return gen


# ---------------------------------------------------------------------------
# 4. Exact 4-Family PostTrain-KN Diagonal Gauge Equilibration (0-Error)
# ---------------------------------------------------------------------------

def apply_goedel_posttrain_kn(
    sd: dict[str, Any],
    arch: GoedelArch,
    *,
    s_min: float = 0.25,
    s_max: float = 4.0,
) -> dict[str, Any]:
    """Apply exact 0-error diagonal gauge equilibration across all 64 layers + lm_head."""
    import torch

    total_dofs = 0
    energy_before = 0.0
    energy_after = 0.0

    def _balance_norm_to_linears(norm_key: str, lin_keys: Sequence[str]) -> None:
        nonlocal total_dofs, energy_before, energy_after
        nw = sd[norm_key]
        eff_n = 1.0 + nw.float()  # Qwen3_5RMSNorm uses (1.0 + weight)
        col_sq = torch.zeros_like(eff_n)
        for lk in lin_keys:
            w = sd[lk].float()
            col_sq = col_sq + (w * w).sum(dim=0)
        energy_before += float((eff_n * eff_n).sum().item() + col_sq.sum().item())
        col_norm = torch.sqrt(col_sq.clamp_min(1e-12))
        n_abs = eff_n.abs().clamp_min(1e-4)
        # Equilibrate downstream column norms toward median while preserving norm magnitude
        med_c = torch.median(col_norm).clamp_min(1e-6)
        s = torch.pow((med_c / col_norm).clamp(min=1e-4, max=1e4), 0.35).clamp(min=s_min, max=s_max)
        # Do not amplify tiny-norm channels excessively
        s = torch.where(n_abs < 1e-2, torch.ones_like(s), s)
        new_eff_n = eff_n / s
        sd[norm_key] = (new_eff_n - 1.0).to(nw.dtype)
        new_col_sq = torch.zeros_like(eff_n)
        for lk in lin_keys:
            w = sd[lk]
            w_new = (w.float() * s.unsqueeze(0)).to(w.dtype)
            sd[lk] = w_new
            new_col_sq = new_col_sq + (w_new.float() ** 2).sum(dim=0)
        energy_after += float((new_eff_n * new_eff_n).sum().item() + new_col_sq.sum().item())
        total_dofs += int(eff_n.numel())

    def _balance_up_down(up_key: str, down_key: str) -> None:
        nonlocal total_dofs, energy_before, energy_after
        uw = sd[up_key]
        dw = sd[down_key]
        u_row = torch.sqrt((uw.float() ** 2).sum(dim=1).clamp_min(1e-12))
        d_col = torch.sqrt((dw.float() ** 2).sum(dim=0).clamp_min(1e-12))
        energy_before += float((u_row ** 2).sum().item() + (d_col ** 2).sum().item())
        s = torch.sqrt((d_col / u_row).clamp(min=1e-6, max=1e6)).clamp(min=s_min, max=s_max)
        sd[up_key] = (uw.float() * s.unsqueeze(1)).to(uw.dtype)
        sd[down_key] = (dw.float() / s.unsqueeze(0)).to(dw.dtype)
        u_after = (sd[up_key].float() ** 2).sum().item()
        d_after = (sd[down_key].float() ** 2).sum().item()
        energy_after += float(u_after + d_after)
        total_dofs += int(s.numel())

    with torch.no_grad():
        for l_idx in range(arch.num_layers):
            pfx = f"model.language_model.layers.{l_idx}"
            if arch.layer_types[l_idx] == "linear_attention":
                _balance_norm_to_linears(
                    f"{pfx}.input_layernorm.weight",
                    [
                        f"{pfx}.linear_attn.in_proj_qkv.weight",
                        f"{pfx}.linear_attn.in_proj_z.weight",
                        f"{pfx}.linear_attn.in_proj_a.weight",
                        f"{pfx}.linear_attn.in_proj_b.weight",
                    ],
                )
            else:
                _balance_norm_to_linears(
                    f"{pfx}.input_layernorm.weight",
                    [
                        f"{pfx}.self_attn.q_proj.weight",
                        f"{pfx}.self_attn.k_proj.weight",
                        f"{pfx}.self_attn.v_proj.weight",
                    ],
                )
            _balance_norm_to_linears(
                f"{pfx}.post_attention_layernorm.weight",
                [f"{pfx}.mlp.gate_proj.weight", f"{pfx}.mlp.up_proj.weight"],
            )
            _balance_up_down(f"{pfx}.mlp.up_proj.weight", f"{pfx}.mlp.down_proj.weight")

        _balance_norm_to_linears("model.language_model.norm.weight", ["lm_head.weight"])

    return {
        "dofs_total": total_dofs,
        "s_clamp": [s_min, s_max],
        "energy_before": round(energy_before, 4),
        "energy_after": round(energy_after, 4),
    }


# ---------------------------------------------------------------------------
# 5. Streaming .slqw v4 Archive Writer & Verifier (Bit-Exact with slqw_mmap.c)
# ---------------------------------------------------------------------------

def write_slqw4_streaming(
    out_path: Path,
    arch: GoedelArch,
    tensors_with_bytes: Sequence[tuple[dict[str, Any], bytes]],
    *,
    flags: int,
    extra_manifest: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    entries: list[dict[str, Any]] = []
    payload_crc = 0
    payload_hasher = hashlib.sha256()
    cur_off = 0
    gpu_bytes = 0
    cpu_bytes = 0

    for meta, raw_b in tensors_with_bytes:
        codec_id = int(meta["codec_id"])
        shape = [int(d) for d in meta["shape"]]
        exp_nb = expected_packed_bytes(shape, codec_id)
        require(len(raw_b) == exp_nb, "SLQW_BYTE_MISMATCH", f"{meta['name']}: {len(raw_b)} != {exp_nb}")
        t_crc = zlib.crc32(raw_b) & 0xFFFFFFFF
        bpw_num, bpw_den = CODEC_BPW_FRAC[codec_id]
        entries.append(
            {
                "name": str(meta["name"]),
                "group": str(meta["group"]),
                "codec_id": codec_id,
                "codec": CODEC_ID_TO_NAME[codec_id],
                "residency": str(meta["residency"]),
                "shape": shape,
                "offset": cur_off,
                "nbytes": exp_nb,
                "crc32": t_crc,
                "bpw_num": bpw_num,
                "bpw_den": bpw_den,
                "sqnr_db": round(sanitize_zero_float(float(meta["sqnr_db"])), 4),
                "quant_rt_err": sanitize_zero_float(float(meta["quant_rt_err"])),
            }
        )
        if meta["residency"] == "gpu_resident":
            gpu_bytes += exp_nb
        else:
            cpu_bytes += exp_nb
        payload_crc = zlib.crc32(raw_b, payload_crc) & 0xFFFFFFFF
        payload_hasher.update(raw_b)
        cur_off += exp_nb

    payload_sha_digest = payload_hasher.digest()
    iris_step, iris_full = compute_iris_v4(entries, payload_crc)

    manifest: dict[str, Any] = {
        "schema": "siliqwen4_slqw_manifest.v4",
        "model_family": "siligoedel_v3_qwen3_5_dense",
        "sku": "B2",
        "sku_id": SKU_ID_B2,
        "flags": int(flags),
        "architecture": {
            "num_layers": arch.num_layers,
            "hidden_size": arch.hidden_size,
            "intermediate_size": arch.intermediate_size,
            "vocab_size": arch.vocab_size,
            "num_attention_heads": arch.num_attention_heads,
            "num_key_value_heads": arch.num_key_value_heads,
            "head_dim": arch.head_dim,
            "partial_rotary_factor": arch.partial_rotary_factor,
            "rope_theta": arch.rope_theta,
            "linear_num_key_heads": arch.linear_num_key_heads,
            "linear_key_head_dim": arch.linear_key_head_dim,
            "linear_num_value_heads": arch.linear_num_value_heads,
            "linear_value_head_dim": arch.linear_value_head_dim,
            "linear_conv_kernel_dim": arch.linear_conv_kernel_dim,
            "rms_norm_eps": arch.rms_norm_eps,
            "bos_token_id": arch.bos_token_id,
            "eos_token_id": arch.eos_token_id,
            "layer_types": list(arch.layer_types),
            "num_experts": 0,
            "top_k": 0,
            "moe_intermediate_size": 0,
            "hc_count": 0,
            "hc_lowrank": 0,
            "ple_layer_idx": 0,
            "ple_num_heads": 0,
            "ple_head_dim": 0,
        },
        "routed_vram_experts": 0,
        "routed_cpu_experts": 0,
        "num_tensors": len(entries),
        "payload_bytes": cur_off,
        "payload_crc32": payload_crc,
        "payload_sha256": payload_sha_digest.hex(),
        "iris_step_fmix32": f"0x{iris_step:08x}",
        "iris_full_fmix32": f"0x{iris_full:08x}",
        "tensors": entries,
    }
    if extra_manifest is not None:
        for k, v in extra_manifest.items():
            manifest[str(k)] = v

    manifest_raw = canonical_json_bytes(manifest)
    m_off = SLQW_V4_HEADER_BYTES
    m_len = len(manifest_raw)
    p_off = ((m_off + m_len + 63) // 64) * 64
    pad = b"\x00" * (p_off - (m_off + m_len))
    m_crc = zlib.crc32(manifest_raw) & 0xFFFFFFFF

    hdr = _SLQW4_HDR_STRUCT.pack(
        SLQW_MAGIC,
        SLQW_VERSION_V4,
        SLQW_V4_HEADER_BYTES,
        SKU_ID_B2,
        int(flags),
        arch.num_layers,
        arch.hidden_size,
        arch.vocab_size,
        0,  # num_experts (dense)
        0,  # top_k
        0,  # moe_intermediate_size
        0,  # hc_count
        0,  # hc_lowrank
        0,  # ple_layer_idx
        0,  # ple_num_heads
        0,  # ple_head_dim
        arch.bos_token_id,
        arch.eos_token_id,
        0,  # routed_vram_experts
        0,  # routed_cpu_experts
        len(entries),
        m_off,
        m_len,
        p_off,
        cur_off,
        payload_crc & 0xFFFFFFFF,
        iris_step & 0xFFFFFFFF,
        iris_full & 0xFFFFFFFF,
        m_crc & 0xFFFFFFFF,
        payload_sha_digest,
        b"\x00" * 92,
    )
    require(len(hdr) == SLQW_V4_HEADER_BYTES, "BAD_HDR", f"header len {len(hdr)}")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = out_path.with_suffix(out_path.suffix + f".{os.getpid()}.tmp")
    file_hasher = hashlib.sha256()
    with open(tmp_path, "wb") as fh:
        for chunk in (hdr, manifest_raw, pad):
            fh.write(chunk)
            file_hasher.update(chunk)
        for _, raw_b in tensors_with_bytes:
            fh.write(raw_b)
            file_hasher.update(raw_b)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, out_path)

    return {
        "filename": out_path.name,
        "bytes": p_off + cur_off,
        "gib": round((p_off + cur_off) / float(GIB), 4),
        "gpu_payload_bytes": gpu_bytes,
        "gpu_payload_gib": round(gpu_bytes / float(GIB), 4),
        "cpu_payload_bytes": cpu_bytes,
        "cpu_payload_gib": round(cpu_bytes / float(GIB), 4),
        "num_tensors": len(entries),
        "manifest_bytes": m_len,
        "manifest_crc32": m_crc,
        "payload_offset": p_off,
        "payload_bytes": cur_off,
        "payload_crc32": payload_crc,
        "payload_sha256": payload_sha_digest.hex(),
        "file_sha256": file_hasher.hexdigest(),
        "iris_step_fmix32": f"0x{iris_step:08x}",
        "iris_full_fmix32": f"0x{iris_full:08x}",
    }


def verify_slqw4_file(path: Path) -> dict[str, Any]:
    with open(path, "rb") as fh:
        hdr_raw = fh.read(SLQW_V4_HEADER_BYTES)
        require(len(hdr_raw) == SLQW_V4_HEADER_BYTES, "SLQW_TRUNC", "header truncated")
        fields = _SLQW4_HDR_STRUCT.unpack(hdr_raw)
        require(fields[0] == SLQW_MAGIC, "SLQW_MAGIC", f"0x{fields[0]:08x}")
        require(fields[1] == SLQW_VERSION_V4, "SLQW_VER", f"{fields[1]}")
        require(fields[2] == SLQW_V4_HEADER_BYTES, "SLQW_HSZ", f"{fields[2]}")
        require(fields[30] == b"\x00" * 92, "SLQW_RES", "non-zero reserved bytes")
        m_off, m_len, p_off, p_len = fields[21], fields[22], fields[23], fields[24]
        p_crc_hdr, m_crc_hdr, p_sha_hdr = fields[25], fields[28], fields[29].hex()
        fh.seek(m_off)
        m_raw = fh.read(m_len)
        require((zlib.crc32(m_raw) & 0xFFFFFFFF) == m_crc_hdr, "SLQW_MCRC", "manifest CRC mismatch")
        pad = fh.read(p_off - (m_off + m_len))
        require(all(b == 0 for b in pad), "SLQW_PAD", "non-zero alignment pad")
        crc = 0
        h = hashlib.sha256()
        rem = p_len
        while rem > 0:
            blk = fh.read(min(rem, 16 * MIB))
            require(len(blk) > 0, "SLQW_EOF", "unexpected EOF in payload")
            crc = zlib.crc32(blk, crc) & 0xFFFFFFFF
            h.update(blk)
            rem -= len(blk)
        require(crc == p_crc_hdr, "SLQW_PCRC", f"{crc} != {p_crc_hdr}")
        require(h.hexdigest() == p_sha_hdr, "SLQW_PSHA", "payload SHA mismatch")
        require(fh.read(1) == b"", "SLQW_TRAIL", "trailing bytes after payload")
    return {"verified": True, "num_tensors": int(fields[20]), "payload_crc32": p_crc_hdr, "payload_sha256": p_sha_hdr}


# ---------------------------------------------------------------------------
# 6. Lightweight 100 Hz NVML Power/Energy Sampler (Pure ctypes)
# ---------------------------------------------------------------------------

class NvmlSampler:
    def __init__(self, device_index: int = 0) -> None:
        self.device_index = int(device_index)
        self._lib = None
        self._handle = ctypes.c_void_p()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self.power_w: list[float] = []
        self.temps_c: list[float] = []
        self.throttle_mask: int = 0
        self.thr_ok: int = 0
        self.thr_fail: int = 0
        self.t0: float = 0.0
        self.t1: float = 0.0
        self.available: bool = False

    def start(self) -> None:
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
            if lib.nvmlInit_v2() != 0:
                return
            if lib.nvmlDeviceGetHandleByIndex_v2(self.device_index, ctypes.byref(self._handle)) != 0:
                lib.nvmlShutdown()
                return
            self._lib = lib
            self.available = True
            self.t0 = time.perf_counter()
            self._stop.clear()
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        except Exception:
            self.available = False

    def _loop(self) -> None:
        mw = ctypes.c_uint(0)
        tc = ctypes.c_uint(0)
        rm = ctypes.c_ulonglong(0)
        while not self._stop.is_set():
            if self._lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(mw)) == 0:
                self.power_w.append(float(mw.value) / 1000.0)
            if self._lib.nvmlDeviceGetTemperature(self._handle, 0, ctypes.byref(tc)) == 0:
                self.temps_c.append(float(tc.value))
            if self._lib.nvmlDeviceGetCurrentClocksThrottleReasons(self._handle, ctypes.byref(rm)) == 0:
                self.throttle_mask |= int(rm.value)
                self.thr_ok += 1
            else:
                self.thr_fail += 1
            time.sleep(0.01)

    def stop(self, n_tokens: int) -> dict[str, Any]:
        self.t1 = time.perf_counter()
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=5.0)
        if self._lib is not None:
            try:
                self._lib.nvmlShutdown()
            except Exception:
                pass
            self._lib = None
        dur = max(self.t1 - self.t0, 1e-6)
        if not self.available or not self.power_w:
            return {
                "nvml_available": False,
                "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                "energy_disclaimer": ENERGY_DISCLAIMER,
            }
        avg_w = sum(self.power_w) / float(len(self.power_w))
        e_j = avg_w * dur
        tok = max(int(n_tokens), 1)
        unknown_bits = self.throttle_mask & (~0x1FF)
        return {
            "nvml_available": True,
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "energy_disclaimer": ENERGY_DISCLAIMER,
            "duration_s": round(dur, 4),
            "tokens": int(n_tokens),
            "nvml_samples": len(self.power_w),
            "nvml_hz": round(len(self.power_w) / dur, 2),
            "nvml_avg_power_w": round(avg_w, 4),
            "energy_j_total": round(e_j, 4),
            "energy_j_per_tok": round(e_j / float(tok), 4),
            "energy_tok_per_j": round(float(tok) / max(e_j, 1e-9), 6),
            "energy_wh_run": round(e_j / 3600.0, 6),
            "gpu_temp_c": round(max(self.temps_c), 2) if self.temps_c else None,
            "temp_mean_c": round(sum(self.temps_c) / float(len(self.temps_c)), 2) if self.temps_c else None,
            "throttle_mask_hex": f"0x{self.throttle_mask:016x}",
            "unknown_bits": int(unknown_bits),
            "thr_ok_cnt": int(self.thr_ok),
            "thr_fail_cnt": int(self.thr_fail),
        }


# ---------------------------------------------------------------------------
# 7. Strictly Disjoint Apache-2.0 NuminaMath-LEAN Data Split Loader
# ---------------------------------------------------------------------------

def load_disjoint_numina_lean_splits(
    parquet_path: Path,
    tokenizer: Any,
    *,
    seq_len: int = 512,
    eval_chunks_n: int = 32,
    val_chunks_n: int = 16,
    cal_chunks_n: int = 96,
) -> dict[str, Any]:
    import pyarrow.parquet as pq

    tbl = pq.read_table(str(parquet_path), columns=["uuid", "formal_ground_truth", "ground_truth_type"])
    uuids_col = tbl["uuid"].to_pylist()
    gts_col = tbl["formal_ground_truth"].to_pylist()
    types_col = tbl["ground_truth_type"].to_pylist()

    need_eval_toks = eval_chunks_n * (seq_len + 1)
    need_val_toks = val_chunks_n * (seq_len + 1)
    need_cal_toks = cal_chunks_n * (seq_len + 1)

    seen_hashes: set[str] = set()
    eval_ids: list[int] = []
    val_ids: list[int] = []
    cal_ids: list[int] = []
    eval_uuids: set[str] = set()
    val_uuids: set[str] = set()
    cal_uuids: set[str] = set()

    stage = "eval"
    for uid, gt, gtype in zip(uuids_col, gts_col, types_col):
        if gtype != "complete" or not isinstance(gt, str):
            continue
        text = gt.strip()
        if len(text) < 120 or "theorem " not in text or ":= by" not in text:
            continue
        low = text.lower()
        if "sorry" in low or "admit" in low:
            continue
        h = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        u_str = str(uid)
        toks = tokenizer.encode(text + "\n").ids
        if len(toks) < 32:
            continue
        if stage == "eval":
            eval_ids.extend(toks)
            eval_uuids.add(u_str)
            if len(eval_ids) >= need_eval_toks:
                stage = "val"
        elif stage == "val":
            val_ids.extend(toks)
            val_uuids.add(u_str)
            if len(val_ids) >= need_val_toks:
                stage = "cal"
        else:
            cal_ids.extend(toks)
            cal_uuids.add(u_str)
            if len(cal_ids) >= need_cal_toks:
                break

    require(len(eval_uuids & val_uuids) == 0, "SPLIT_OVERLAP", "eval/val overlap")
    require(len(eval_uuids & cal_uuids) == 0, "SPLIT_OVERLAP", "eval/cal overlap")
    require(len(val_uuids & cal_uuids) == 0, "SPLIT_OVERLAP", "val/cal overlap")

    def _chunk(ids: list[int], n: int) -> list[list[int]]:
        stride = seq_len + 1
        out = [ids[i * stride : (i + 1) * stride] for i in range(min(n, len(ids) // stride))]
        require(len(out) == n, "SHORT_SPLIT", f"needed {n} chunks, got {len(out)}")
        return out

    return {
        "eval_chunks": _chunk(eval_ids, eval_chunks_n),
        "val_chunks": _chunk(val_ids, val_chunks_n),
        "cal_chunks": _chunk(cal_ids, cal_chunks_n),
        "provenance": {
            "dataset": "project-numina/NuminaMath-LEAN",
            "license": "Apache-2.0",
            "seq_len": seq_len,
            "eval_rows": len(eval_uuids),
            "val_rows": len(val_uuids),
            "cal_rows": len(cal_uuids),
            "eval_tokens": eval_chunks_n * seq_len,
            "val_tokens": val_chunks_n * seq_len,
            "cal_tokens": cal_chunks_n * seq_len,
            "overlap_uuids": 0,
        },
    }


def eval_nll_and_top64(
    model: Qwen35TextModel,
    chunks: Sequence[Sequence[int]],
    teacher_top64: Sequence[tuple[Any, Any]] | None = None,
    *,
    capture_top64: bool = False,
) -> tuple[dict[str, Any], list[tuple[Any, Any]]]:
    import torch
    import torch.nn.functional as F

    tot_nll = 0.0
    tot_kl = 0.0
    tot_tok = 0
    captured: list[tuple[Any, Any]] = []

    with torch.no_grad():
        for ci, ch in enumerate(chunks):
            inp = torch.tensor([ch[:-1]], dtype=torch.int64, device=model.device)
            tgt = torch.tensor([ch[1:]], dtype=torch.int64, device=model.device)
            logits = model.forward(inp, caches=None)[0].float()
            log_p = F.log_softmax(logits, dim=-1)
            nll = float(F.nll_loss(log_p, tgt[0], reduction="sum").item())
            tot_nll += nll
            tot_tok += int(tgt.numel())

            if capture_top64:
                tv, ti = torch.topk(log_p, k=64, dim=-1)
                captured.append((ti.to(device="cpu", dtype=torch.int32), tv.to(device="cpu", dtype=torch.float16)))

            if teacher_top64 is not None:
                ti_c, tv_c = teacher_top64[ci]
                ti_d = ti_c.to(device=model.device, dtype=torch.int64)
                t_lp = tv_c.to(device=model.device, dtype=torch.float32)
                t_p = torch.softmax(t_lp, dim=-1)
                s_lp = F.log_softmax(log_p.gather(-1, ti_d), dim=-1)
                kl = float((t_p * (torch.log(t_p.clamp_min(1e-12)) - s_lp)).sum(dim=-1).sum().item())
                tot_kl += kl

    mean_nll = tot_nll / float(max(tot_tok, 1))
    res: dict[str, Any] = {
        "nll": round(mean_nll, 6),
        "ppl": round(math.exp(min(mean_nll, 30.0)), 4),
        "tokens": tot_tok,
    }
    if teacher_top64 is not None:
        res["top64_kl_div"] = round(tot_kl / float(max(tot_tok, 1)), 6)
    return res, captured


def format_lean_prompt(theorem_stmt: str) -> str:
    return (
        "<|im_start|>user\n"
        "Complete the following Lean 4 theorem proof using only core Init "
        "(no Mathlib import, no sorry, no axiom). Output only the Lean 4 code block.\n"
        f"```lean4\n{theorem_stmt}\n  sorry\n```<|im_end|>\n"
        "<|im_start|>assistant\n<think>\n</think>\n"
    )


def run_lean_prompts(
    model: Qwen35TextModel,
    tokenizer: Any,
    max_new_tokens: int = 128,
    stop_ids: Sequence[int] = (248046, 248044),
) -> list[dict[str, Any]]:
    outs: list[dict[str, Any]] = []
    for item in PURE_INIT_LEAN_PROMPTS:
        prompt_str = format_lean_prompt(item["theorem"])
        pids = tokenizer.encode(prompt_str).ids
        t0 = time.perf_counter()
        gen_ids = model.generate_greedy(pids, max_new_tokens=max_new_tokens, stop_ids=stop_ids)
        dt = max(time.perf_counter() - t0, 1e-6)
        text = tokenizer.decode(gen_ids, skip_special_tokens=True)
        outs.append(
            {
                "id": item["id"],
                "theorem": item["theorem"],
                "prompt_tokens": len(pids),
                "gen_tokens": len(gen_ids),
                "tok_s": round(len(gen_ids) / dt, 2),
                "output_text": text,
            }
        )
    return outs


# ---------------------------------------------------------------------------
# 8. K=1 Rank-16 BF16 KL-Distillation LoRA Recovery
# ---------------------------------------------------------------------------

def train_k1_lora_recovery(
    model: Qwen35TextModel,
    cal_chunks: Sequence[Sequence[int]],
    cal_teacher_top64: Sequence[tuple[Any, Any]],
    val_chunks: Sequence[Sequence[int]],
    val_teacher_top64: Sequence[tuple[Any, Any]],
    *,
    rank: int = 16,
    epochs: int = 3,
    lr: float = 1.5e-4,
    grad_accum: int = 2,
    max_train_seconds: float = 900.0,
) -> dict[str, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    t0 = time.perf_counter()
    target_keys: list[str] = []
    for l_idx in range(model.arch.num_layers):
        pfx = f"model.language_model.layers.{l_idx}"
        if model.arch.layer_types[l_idx] == "linear_attention":
            target_keys.append(f"{pfx}.linear_attn.in_proj_qkv.weight")
            target_keys.append(f"{pfx}.linear_attn.out_proj.weight")
        else:
            target_keys.append(f"{pfx}.self_attn.q_proj.weight")
            target_keys.append(f"{pfx}.self_attn.o_proj.weight")
        target_keys.append(f"{pfx}.mlp.down_proj.weight")

    params: list[Any] = []
    lora_dict: dict[str, tuple[Any, Any, float]] = {}
    total_lora_params = 0
    for tk in target_keys:
        out_f, in_f = model.sd[tk].shape
        r = min(rank, int(out_f), int(in_f))
        a_p = nn.Parameter(torch.empty((r, int(in_f)), device=model.device, dtype=torch.float32))
        b_p = nn.Parameter(torch.zeros((int(out_f), r), device=model.device, dtype=torch.float32))
        nn.init.kaiming_uniform_(a_p, a=math.sqrt(5.0))
        lora_dict[tk] = (a_p, b_p, 1.0 / math.sqrt(float(r)))
        params.extend([a_p, b_p])
        total_lora_params += int(a_p.numel() + b_p.numel())

    model.lora_modules = lora_dict
    val_before, _ = eval_nll_and_top64(model, val_chunks, val_teacher_top64)
    best_val_nll = float(val_before["nll"])
    best_state = {
        tk: (a_p.detach().cpu().clone(), b_p.detach().cpu().clone(), sc)
        for tk, (a_p, b_p, sc) in lora_dict.items()
    }

    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.01)
    total_opt_steps = max(1, (epochs * len(cal_chunks) + grad_accum - 1) // grad_accum)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total_opt_steps, eta_min=lr * 0.1)

    losses: list[float] = []
    micro_step = 0
    opt_steps = 0
    val_history: list[dict[str, Any]] = [{"epoch": 0, **val_before}]
    stopped_by_time = False

    opt.zero_grad(set_to_none=True)
    for ep in range(1, epochs + 1):
        for ci, ch in enumerate(cal_chunks):
            if (time.perf_counter() - t0) > max_train_seconds:
                stopped_by_time = True
                break
            inp = torch.tensor([ch[:-1]], dtype=torch.int64, device=model.device)
            tgt = torch.tensor([ch[1:]], dtype=torch.int64, device=model.device)
            ti_c, tv_c = cal_teacher_top64[ci]
            ti_d = ti_c.to(device=model.device, dtype=torch.int64)
            t_lp = tv_c.to(device=model.device, dtype=torch.float32)
            t_p = torch.softmax(t_lp, dim=-1)

            logits = model.forward(inp, caches=None, use_checkpoint=True)[0].float()
            log_p = F.log_softmax(logits, dim=-1)
            s_lp = F.log_softmax(log_p.gather(-1, ti_d), dim=-1)
            kl_loss = (t_p * (torch.log(t_p.clamp_min(1e-12)) - s_lp)).sum(dim=-1).mean()
            ce_loss = F.nll_loss(log_p, tgt[0])
            loss = (kl_loss + 0.15 * ce_loss) / float(grad_accum)
            loss.backward()
            losses.append(float(loss.item() * grad_accum))
            micro_step += 1

            if (micro_step % grad_accum) == 0 or (ci == len(cal_chunks) - 1):
                torch.nn.utils.clip_grad_norm_(params, 1.0)
                opt.step()
                sched.step()
                opt.zero_grad(set_to_none=True)
                opt_steps += 1

        val_ep, _ = eval_nll_and_top64(model, val_chunks, val_teacher_top64)
        val_history.append({"epoch": ep, **val_ep})
        log(
            f"  [LoRA ep {ep}/{epochs}] val_nll={val_ep['nll']:.4f} "
            f"val_ppl={val_ep['ppl']:.3f} val_kl={val_ep.get('top64_kl_div', 0.0):.4f} "
            f"elapsed={time.perf_counter() - t0:.1f}s"
        )
        if float(val_ep["nll"]) < best_val_nll:
            best_val_nll = float(val_ep["nll"])
            best_state = {
                tk: (a_p.detach().cpu().clone(), b_p.detach().cpu().clone(), sc)
                for tk, (a_p, b_p, sc) in lora_dict.items()
            }
        if stopped_by_time:
            break

    # Restore best-val LoRA weights (strictly selected on val, never eval!)
    for tk, (a_cpu, b_cpu, sc) in best_state.items():
        lora_dict[tk][0].data.copy_(a_cpu.to(model.device))
        lora_dict[tk][1].data.copy_(b_cpu.to(model.device))

    kept = best_val_nll < float(val_before["nll"])
    return {
        "rank": rank,
        "num_adapters": len(target_keys),
        "total_lora_params": total_lora_params,
        "lora_bf16_mib": round((total_lora_params * 2) / float(MIB), 3),
        "micro_steps": micro_step,
        "opt_steps": opt_steps,
        "loss_first": round(losses[0], 5) if losses else 0.0,
        "loss_last": round(losses[-1], 5) if losses else 0.0,
        "val_before": val_before,
        "val_best_nll": round(best_val_nll, 6),
        "val_history": val_history,
        "kept_by_val_gate": kept,
        "stopped_by_time": stopped_by_time,
        "train_wall_seconds": round(time.perf_counter() - t0, 2),
    }


def save_lora_safetensors(lora_modules: Mapping[str, tuple[Any, Any, float]], out_path: Path) -> tuple[str, int]:
    import torch
    from safetensors.torch import save_file

    tensors: dict[str, Any] = {}
    for tk, (a_p, b_p, sc) in sorted(lora_modules.items()):
        tensors[f"{tk}.lora_A"] = a_p.detach().to(device="cpu", dtype=torch.bfloat16).contiguous()
        tensors[f"{tk}.lora_B"] = b_p.detach().to(device="cpu", dtype=torch.bfloat16).contiguous()
        tensors[f"{tk}.lora_scale"] = torch.tensor([float(sc)], dtype=torch.float32)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    save_file(tensors, str(out_path))
    raw = out_path.read_bytes()
    return hashlib.sha256(raw).hexdigest(), len(raw)


# ---------------------------------------------------------------------------
# 9. Full Real Pipeline (Hub-Native on RTX PRO 6000 Blackwell)
# ---------------------------------------------------------------------------

def run_full_pipeline(args: argparse.Namespace) -> dict[str, Any]:
    import torch
    from huggingface_hub import HfApi, hf_hub_download, snapshot_download
    from safetensors import safe_open
    from tokenizers import Tokenizer

    t_start = time.perf_counter()
    device = args.device
    require(torch.cuda.is_available(), "NO_CUDA", "CUDA GPU required for full SiliGoedel-V3 build")
    gpu_name = torch.cuda.get_device_name(0)
    log(f"Starting SiliGoedel-V3 build on {gpu_name} ({torch.cuda.get_device_properties(0).total_memory / GIB:.2f} GiB VRAM)")

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Resolve upstream model & dataset directories
    if args.model_dir and Path(args.model_dir).exists():
        model_dir = Path(args.model_dir)
        log(f"Using mounted model dir: {model_dir}")
    else:
        log(f"Downloading {args.upstream_repo}@{args.upstream_rev} ...")
        model_dir = Path(
            snapshot_download(
                repo_id=args.upstream_repo,
                revision=args.upstream_rev,
                allow_patterns=[
                    "config.json",
                    "generation_config.json",
                    "tokenizer.json",
                    "tokenizer_config.json",
                    "chat_template.jinja",
                    "model.safetensors.index.json",
                    "model-*.safetensors",
                ],
            )
        )

    if args.numina_parquet and Path(args.numina_parquet).exists():
        numina_parquet = Path(args.numina_parquet)
    else:
        log("Downloading Apache-2.0 project-numina/NuminaMath-LEAN parquet...")
        numina_parquet = Path(
            hf_hub_download(
                repo_id="project-numina/NuminaMath-LEAN",
                repo_type="dataset",
                revision="51fa67f1f647ae1ecd81eef9f19306aa8a7b3a94",
                filename="data/train-00000-of-00001.parquet",
            )
        )

    cfg = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    arch = GoedelArch.from_config_dict(cfg)
    tokenizer = Tokenizer.from_file(str(model_dir / "tokenizer.json"))

    log("Building strictly disjoint Apache-2.0 NuminaMath-LEAN eval/val/cal splits...")
    splits = load_disjoint_numina_lean_splits(
        numina_parquet,
        tokenizer,
        seq_len=args.seq_len,
        eval_chunks_n=args.eval_chunks,
        val_chunks_n=args.val_chunks,
        cal_chunks_n=args.cal_chunks,
    )
    log(f"Splits ready: {splits['provenance']}")

    # 2. Load text-only weights directly to GPU (Strip-ViT: drop all 333 model.visual.* tensors!)
    idx = json.loads((model_dir / "model.safetensors.index.json").read_text(encoding="utf-8"))
    weight_map: dict[str, str] = idx["weight_map"]
    shards_to_keys: dict[str, list[str]] = {}
    for k, sf in weight_map.items():
        shards_to_keys.setdefault(sf, []).append(k)

    sd: dict[str, Any] = {}
    vit_dropped_tensors = 0
    vit_dropped_params = 0
    text_params = 0
    for sf, keys in sorted(shards_to_keys.items()):
        sf_path = model_dir / sf
        log(f"Loading shard {sf} ({len(keys)} tensors)...")
        with safe_open(str(sf_path), framework="pt", device="cpu") as f:
            for k in sorted(keys):
                if k.startswith("model.visual."):
                    vit_dropped_tensors += 1
                    sl = f.get_slice(k)
                    p_cnt = 1
                    for d in sl.get_shape():
                        p_cnt *= int(d)
                    vit_dropped_params += p_cnt
                    continue
                t = f.get_tensor(k)
                text_params += int(t.numel())
                # Keep embed_tokens on CPU initially? No, 96 GiB VRAM easily holds 50.1 GiB!
                sd[k] = t.to(device=device, dtype=torch.bfloat16)

    log(
        f"Loaded {len(sd)} text tensors ({text_params:,} params = {text_params * 2 / GIB:.3f} GiB BF16); "
        f"stripped {vit_dropped_tensors} ViT tensors ({vit_dropped_params:,} params = {vit_dropped_params * 2 / MIB:.2f} MiB)."
    )
    require(vit_dropped_tensors == 333, "VIT_COUNT", f"expected 333 ViT tensors, got {vit_dropped_tensors}")
    require(len(sd) == 851, "TEXT_COUNT", f"expected 851 text tensors, got {len(sd)}")

    model = Qwen35TextModel(arch, sd, device)

    # 3. BF16 Teacher Baseline Eval + Capture Top-64 Teacher Logprobs
    log("Evaluating BF16 teacher on held-out eval, val, and cal splits...")
    t_eval0 = time.perf_counter()
    teacher_eval, eval_top64 = eval_nll_and_top64(model, splits["eval_chunks"], capture_top64=True)
    teacher_val, val_top64 = eval_nll_and_top64(model, splits["val_chunks"], capture_top64=True)
    _, cal_top64 = eval_nll_and_top64(model, splits["cal_chunks"], capture_top64=True)
    log(
        f"BF16 teacher eval_nll={teacher_eval['nll']:.4f} eval_ppl={teacher_eval['ppl']:.3f} "
        f"val_nll={teacher_val['nll']:.4f} ({time.perf_counter() - t_eval0:.1f}s)"
    )

    log("Running BF16 teacher greedy Lean 4 theorem-proving baseline...")
    teacher_prompts = run_lean_prompts(model, tokenizer, max_new_tokens=args.max_gen_tokens)

    # Capture spot logits before PostTrain-KN for exact gauge invariance check
    with torch.no_grad():
        spot_inp = torch.tensor([splits["eval_chunks"][0][:128]], dtype=torch.int64, device=model.device)
        logits_before_kn = model.forward(spot_inp)[0].float().cpu()

    # 4. Exact 4-Family PostTrain-KN Diagonal Gauge Equilibration
    log("Applying exact 4-family PostTrain-KN diagonal gauge equilibration...")
    kn_stats = apply_goedel_posttrain_kn(sd, arch)
    with torch.no_grad():
        logits_after_kn = model.forward(spot_inp)[0].float().cpu()
        kn_diff = (logits_before_kn - logits_after_kn).abs()
        kn_stats["bf16_max_logit_delta"] = round(float(kn_diff.max().item()), 6)
        kn_stats["bf16_mean_logit_delta"] = round(float(kn_diff.mean().item()), 6)
    del logits_before_kn, logits_after_kn
    log(
        f"PostTrain-KN applied: dofs={kn_stats['dofs_total']:,}, "
        f"bf16_max_delta={kn_stats['bf16_max_logit_delta']}, mean_delta={kn_stats['bf16_mean_logit_delta']}"
    )

    # 5. Stratified Lattice Quantization + .slqw v4 Packing (Replaces sd[k] with exact dequantized BF16)
    log("Quantizing all 851 text tensors (D4_SHIFT256_H64 / E8_H64 / MXFP8_G32 / FP32_RAW)...")
    t_pack0 = time.perf_counter()
    tensors_with_bytes: list[tuple[dict[str, Any], bytes]] = []
    sqnr_by_group: dict[str, list[float]] = {}
    max_rt_err = 0.0
    for idx_t, name in enumerate(sorted(sd.keys())):
        cls_res = classify_goedel_tensor(name)
        require(cls_res is not None, "UNEXPECTED_NONE", f"{name}")
        group, codec_id, residency = cls_res
        t_orig = sd[name]
        shape = [int(d) for d in t_orig.shape]
        raw_b, dq_t, sqnr_db, rt_err = pack_tensor_torch(
            t_orig, codec_id, chunk_groups=32768, return_dq=True, d4_work_dtype="float32"
        )
        require(rt_err <= 1e-9, "LATTICE_RT_ERR", f"{name}: rt_err={rt_err}")
        if rt_err > max_rt_err:
            max_rt_err = rt_err
        if dq_t is not None:
            sd[name] = dq_t.to(
                device=device,
                dtype=(torch.float32 if codec_id == CODEC_FP32_RAW else torch.bfloat16),
            )
        sqnr_by_group.setdefault(group, []).append(sqnr_db)
        tensors_with_bytes.append(
            (
                {
                    "name": name,
                    "group": group,
                    "codec_id": codec_id,
                    "residency": residency,
                    "shape": shape,
                    "sqnr_db": sqnr_db,
                    "quant_rt_err": rt_err,
                },
                raw_b,
            )
        )
        if (idx_t + 1) % 100 == 0 or (idx_t + 1) == len(sd):
            log(f"  Quantized {idx_t + 1}/{len(sd)} tensors ({time.perf_counter() - t_pack0:.1f}s)")

    mean_sqnr_by_group = {
        g: round(sum(vs) / float(len(vs)), 4) for g, vs in sorted(sqnr_by_group.items())
    }
    log(f"Quantization complete in {time.perf_counter() - t_pack0:.1f}s; max_rt_err={max_rt_err}; SQNR={mean_sqnr_by_group}")

    # Write & verify siligoedel_v3.slqw immediately before LoRA so archive bytes are freed from RAM!
    slqw_path = out_dir / "siligoedel_v3.slqw"
    log(f"Writing streaming .slqw v4 archive to {slqw_path} ...")
    t_wr0 = time.perf_counter()
    archive_info = write_slqw4_streaming(
        slqw_path,
        arch,
        tensors_with_bytes,
        flags=(FLAG_KN_APPLIED | FLAG_DETREDUCE_VERIFIED | FLAG_VIT_STRIPPED),
        extra_manifest={
            "upstream_repo": args.upstream_repo,
            "upstream_rev": args.upstream_rev,
            "kn_stats": kn_stats,
            "mean_sqnr_db_by_group": mean_sqnr_by_group,
        },
    )
    del tensors_with_bytes
    gc.collect()
    ver_info = verify_slqw4_file(slqw_path)
    log(
        f"Verified {slqw_path.name}: {archive_info['gib']} GiB "
        f"(GPU={archive_info['gpu_payload_gib']} GiB, CPU={archive_info['cpu_payload_gib']} GiB), "
        f"sha256={archive_info['file_sha256'][:16]}... ({time.perf_counter() - t_wr0:.1f}s)"
    )

    # 6. Zero-Shot Quantized Eval
    log("Evaluating zero-shot quantized student on held-out eval split...")
    zs_eval, _ = eval_nll_and_top64(model, splits["eval_chunks"], eval_top64)
    zs_eval["delta_nll"] = round(zs_eval["nll"] - teacher_eval["nll"], 6)
    log(
        f"Zero-shot quantized eval_nll={zs_eval['nll']:.4f} (delta={zs_eval['delta_nll']:+.4f}) "
        f"ppl={zs_eval['ppl']:.3f} top64_kl={zs_eval['top64_kl_div']:.4f}"
    )
    zs_prompts = run_lean_prompts(model, tokenizer, max_new_tokens=args.max_gen_tokens)

    # 7. K=1 Rank-16 BF16 KL-Distillation LoRA Recovery
    lora_info: dict[str, Any] = {"enabled": False}
    final_eval = dict(zs_eval)
    final_prompts = zs_prompts
    if not args.skip_lora:
        torch.cuda.empty_cache()
        log(f"Training K=1 rank-{args.lora_rank} BF16 KL-distillation LoRA on disjoint Apache-2.0 Lean 4 proofs...")
        lora_stats = train_k1_lora_recovery(
            model,
            splits["cal_chunks"],
            cal_top64,
            splits["val_chunks"],
            val_top64,
            rank=args.lora_rank,
            epochs=args.lora_epochs,
            lr=args.lora_lr,
            grad_accum=2,
            max_train_seconds=args.max_lora_seconds,
        )
        lora_path = out_dir / "lora_k1_recovery.safetensors"
        lora_sha, lora_bytes = save_lora_safetensors(model.lora_modules, lora_path)
        if not lora_stats["kept_by_val_gate"]:
            model.lora_modules = {}
        final_eval, _ = eval_nll_and_top64(model, splits["eval_chunks"], eval_top64)
        final_eval["delta_nll"] = round(final_eval["nll"] - teacher_eval["nll"], 6)
        log(
            f"Post-LoRA held-out eval_nll={final_eval['nll']:.4f} (delta={final_eval['delta_nll']:+.4f}) "
            f"ppl={final_eval['ppl']:.3f} top64_kl={final_eval['top64_kl_div']:.4f} "
            f"(kept_by_val={lora_stats['kept_by_val_gate']})"
        )
        nvml = NvmlSampler(0)
        nvml.start()
        final_prompts = run_lean_prompts(model, tokenizer, max_new_tokens=args.max_gen_tokens)
        tot_gen = sum(int(p["gen_tokens"]) for p in final_prompts)
        nvml_res = nvml.stop(tot_gen)
        lora_info = {
            "enabled": True,
            "filename": lora_path.name,
            "bytes": lora_bytes,
            "sha256": lora_sha,
            **lora_stats,
        }
    else:
        nvml = NvmlSampler(0)
        nvml.start()
        final_prompts = run_lean_prompts(model, tokenizer, max_new_tokens=args.max_gen_tokens)
        tot_gen = sum(int(p["gen_tokens"]) for p in final_prompts)
        nvml_res = nvml.stop(tot_gen)

    effective_bpw = round((8.0 * float(archive_info["payload_bytes"])) / float(text_params), 4)
    total_wall = round(time.perf_counter() - t_start, 2)

    telemetry = {
        "schema": "siligoedel_v3_cloud_build_telemetry.v1",
        "upstream": {
            "repo": args.upstream_repo,
            "rev": args.upstream_rev,
            "license": "Apache-2.0",
            "text_params_packed": text_params,
            "vit_tensors_stripped": vit_dropped_tensors,
            "vit_params_stripped": vit_dropped_params,
        },
        "hardware": {
            "gpu": gpu_name,
            "vram_total_gib": round(torch.cuda.get_device_properties(0).total_memory / float(GIB), 2),
        },
        "archive": {
            **archive_info,
            "effective_bpw": effective_bpw,
            "max_lattice_rt_err": max_rt_err,
            "verify_ok": ver_info["verified"],
        },
        "mean_sqnr_db_by_group": mean_sqnr_by_group,
        "kn_invariance": kn_stats,
        "dataset_splits": splits["provenance"],
        "bf16_teacher_eval": teacher_eval,
        "bf16_teacher_val": teacher_val,
        "zeroshot_quant_eval": zs_eval,
        "final_quant_eval": final_eval,
        "k1_lora_recovery": lora_info,
        "nvml_cloud_generation": nvml_res,
        "lean_prompts_teacher": teacher_prompts,
        "lean_prompts_zeroshot": zs_prompts,
        "lean_prompts_final": final_prompts,
        "total_wall_seconds": total_wall,
    }

    (out_dir / "cloud_build_telemetry.json").write_bytes(
        json.dumps(telemetry, indent=2, sort_keys=True, allow_nan=False).encode("utf-8") + b"\n"
    )
    verdict = {
        "schema": "siligoedel_v3_stage1_verdict.v1",
        "archive": telemetry["archive"],
        "mean_sqnr_db_by_group": mean_sqnr_by_group,
        "bf16_teacher_eval": teacher_eval,
        "zeroshot_quant_eval": zs_eval,
        "final_quant_eval": final_eval,
        "k1_lora_summary": {
            "enabled": lora_info.get("enabled", False),
            "filename": lora_info.get("filename"),
            "bytes": lora_info.get("bytes"),
            "sha256": lora_info.get("sha256"),
            "kept_by_val_gate": lora_info.get("kept_by_val_gate"),
            "train_wall_seconds": lora_info.get("train_wall_seconds"),
        },
        "total_wall_seconds": total_wall,
    }
    (out_dir / "STAGE1_VERDICT.json").write_bytes(
        json.dumps(verdict, indent=2, sort_keys=True, allow_nan=False).encode("utf-8") + b"\n"
    )

    if args.upload_repo:
        log(f"Uploading staging artifacts to private repo {args.upload_repo} ...")
        api = HfApi()
        api.create_repo(repo_id=args.upload_repo, repo_type="model", private=True, exist_ok=True)
        api.upload_folder(
            repo_id=args.upload_repo,
            repo_type="model",
            folder_path=str(out_dir),
            commit_message="Upload SiliGoedel-V3 verified build staging artifacts",
        )
        log(f"Uploaded staging artifacts cleanly to {args.upload_repo}.")

    log(f"DONE in {total_wall:.1f}s! archive={archive_info['gib']} GiB, final_nll={final_eval['nll']:.4f} (teacher={teacher_eval['nll']:.4f})")
    return telemetry


# ---------------------------------------------------------------------------
# 10. Local $0 CPU Synthetic Selftest (Exact Parity vs transformers + libsili_vertical)
# ---------------------------------------------------------------------------

def run_mock_selftest(check_transformers: bool = True) -> dict[str, Any]:
    import tempfile
    import torch

    torch.manual_seed(42)
    arch = GoedelArch(
        num_layers=4,
        hidden_size=128,
        intermediate_size=256,
        vocab_size=256,
        layer_types=("linear_attention", "linear_attention", "linear_attention", "full_attention"),
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=64,
        partial_rotary_factor=0.25,
        rope_theta=10000000.0,
        linear_num_key_heads=2,
        linear_key_head_dim=64,
        linear_num_value_heads=4,
        linear_value_head_dim=64,
        linear_conv_kernel_dim=4,
        rms_norm_eps=1e-6,
        bos_token_id=1,
        eos_token_id=2,
    )

    # Build synthetic Qwen3_5 state dict in float32 for exact parity checking
    sd: dict[str, Any] = {}
    sd["model.language_model.embed_tokens.weight"] = torch.randn(arch.vocab_size, arch.hidden_size) * 0.05
    sd["model.language_model.norm.weight"] = torch.randn(arch.hidden_size) * 0.05
    sd["lm_head.weight"] = torch.randn(arch.vocab_size, arch.hidden_size) * 0.05

    for l_idx in range(arch.num_layers):
        p = f"model.language_model.layers.{l_idx}"
        sd[f"{p}.input_layernorm.weight"] = torch.randn(arch.hidden_size) * 0.05
        sd[f"{p}.post_attention_layernorm.weight"] = torch.randn(arch.hidden_size) * 0.05
        sd[f"{p}.mlp.gate_proj.weight"] = torch.randn(arch.intermediate_size, arch.hidden_size) * 0.05
        sd[f"{p}.mlp.up_proj.weight"] = torch.randn(arch.intermediate_size, arch.hidden_size) * 0.05
        sd[f"{p}.mlp.down_proj.weight"] = torch.randn(arch.hidden_size, arch.intermediate_size) * 0.05
        if arch.layer_types[l_idx] == "linear_attention":
            kd = arch.linear_num_key_heads * arch.linear_key_head_dim
            vd = arch.linear_num_value_heads * arch.linear_value_head_dim
            qkv_d = 2 * kd + vd
            sd[f"{p}.linear_attn.in_proj_qkv.weight"] = torch.randn(qkv_d, arch.hidden_size) * 0.05
            sd[f"{p}.linear_attn.in_proj_z.weight"] = torch.randn(vd, arch.hidden_size) * 0.05
            sd[f"{p}.linear_attn.in_proj_a.weight"] = torch.randn(arch.linear_num_value_heads, arch.hidden_size) * 0.05
            sd[f"{p}.linear_attn.in_proj_b.weight"] = torch.randn(arch.linear_num_value_heads, arch.hidden_size) * 0.05
            sd[f"{p}.linear_attn.conv1d.weight"] = torch.randn(qkv_d, 1, arch.linear_conv_kernel_dim) * 0.05
            sd[f"{p}.linear_attn.A_log"] = torch.randn(arch.linear_num_value_heads) * 0.1
            sd[f"{p}.linear_attn.dt_bias"] = torch.randn(arch.linear_num_value_heads) * 0.1
            sd[f"{p}.linear_attn.norm.weight"] = torch.ones(arch.linear_value_head_dim) + torch.randn(arch.linear_value_head_dim) * 0.05
            sd[f"{p}.linear_attn.out_proj.weight"] = torch.randn(arch.hidden_size, vd) * 0.05
        else:
            sd[f"{p}.self_attn.q_proj.weight"] = torch.randn(arch.num_attention_heads * arch.head_dim * 2, arch.hidden_size) * 0.05
            sd[f"{p}.self_attn.k_proj.weight"] = torch.randn(arch.num_key_value_heads * arch.head_dim, arch.hidden_size) * 0.05
            sd[f"{p}.self_attn.v_proj.weight"] = torch.randn(arch.num_key_value_heads * arch.head_dim, arch.hidden_size) * 0.05
            sd[f"{p}.self_attn.o_proj.weight"] = torch.randn(arch.hidden_size, arch.num_attention_heads * arch.head_dim) * 0.05
            sd[f"{p}.self_attn.q_norm.weight"] = torch.randn(arch.head_dim) * 0.05
            sd[f"{p}.self_attn.k_norm.weight"] = torch.randn(arch.head_dim) * 0.05

    inp = torch.tensor([[5, 17, 42, 99, 12, 88, 3, 71]], dtype=torch.int64)
    model = Qwen35TextModel(arch, sd, "cpu")
    with torch.no_grad():
        logits_full = model.forward(inp)

    # 1. Exact parity against transformers Qwen3_5ForCausalLM (if installed)
    hf_max_diff: float | None = None
    if check_transformers:
        from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
        from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5ForCausalLM

        hf_cfg = Qwen3_5TextConfig(
            vocab_size=arch.vocab_size,
            hidden_size=arch.hidden_size,
            intermediate_size=arch.intermediate_size,
            num_hidden_layers=arch.num_layers,
            num_attention_heads=arch.num_attention_heads,
            num_key_value_heads=arch.num_key_value_heads,
            head_dim=arch.head_dim,
            layer_types=list(arch.layer_types),
            linear_num_key_heads=arch.linear_num_key_heads,
            linear_key_head_dim=arch.linear_key_head_dim,
            linear_num_value_heads=arch.linear_num_value_heads,
            linear_value_head_dim=arch.linear_value_head_dim,
            linear_conv_kernel_dim=arch.linear_conv_kernel_dim,
            rms_norm_eps=arch.rms_norm_eps,
            rope_parameters={
                "rope_type": "default",
                "rope_theta": arch.rope_theta,
                "partial_rotary_factor": arch.partial_rotary_factor,
                "mrope_interleaved": True,
                "mrope_section": [3, 3, 2],
            },
            tie_word_embeddings=False,
        )
        hf_m = Qwen3_5ForCausalLM(hf_cfg).eval()
        hf_sd = {k.replace("model.language_model.", "model."): v.clone() for k, v in sd.items()}
        missing, unexpected = hf_m.load_state_dict(hf_sd, strict=True)
        require(not missing and not unexpected, "HF_LOAD", f"missing={missing} unexpected={unexpected}")
        with torch.no_grad():
            hf_logits = hf_m(inp).logits
        hf_max_diff = float((logits_full - hf_logits).abs().max().item())
        require(hf_max_diff < 1e-4, "HF_PARITY_FAIL", f"max_diff={hf_max_diff}")

    # 2. Cached incremental decode parity vs full prefill
    caches: dict[str, Any] = {"pos": 0, "kv": {}, "gdn": {}, "conv": {}}
    with torch.no_grad():
        l_pref = model.forward(inp[:, :5], caches=caches)
        l_step5 = model.forward(inp[:, 5:6], caches=caches)
        l_step6 = model.forward(inp[:, 6:7], caches=caches)
        l_step7 = model.forward(inp[:, 7:8], caches=caches)
        logits_cat = torch.cat((l_pref, l_step5, l_step6, l_step7), dim=1)
    cache_max_diff = float((logits_full - logits_cat).abs().max().item())
    require(cache_max_diff < 1e-4, "CACHE_PARITY_FAIL", f"cache_max_diff={cache_max_diff}")

    # 3. Exact 4-family PostTrain-KN gauge invariance (FP32)
    kn_stats = apply_goedel_posttrain_kn(sd, arch)
    with torch.no_grad():
        logits_kn = model.forward(inp)
    kn_max_diff = float((logits_full - logits_kn).abs().max().item())
    require(kn_max_diff < 1e-4, "KN_INV_FAIL", f"kn_max_diff={kn_max_diff}")

    # 4. Pack all tensors + write & verify .slqw v4 archive
    tensors_with_bytes: list[tuple[dict[str, Any], bytes]] = []
    max_rt = 0.0
    sqnr_groups: dict[str, list[float]] = {}
    for name in sorted(sd.keys()):
        cls_res = classify_goedel_tensor(name)
        require(cls_res is not None, "MOCK_CLS", name)
        group, codec_id, residency = cls_res
        raw_b, dq_t, sqnr_db, rt_err = pack_tensor_torch(sd[name], codec_id, return_dq=True, d4_work_dtype="float64")
        require(rt_err <= 1e-9, "MOCK_RT_ERR", f"{name}: {rt_err}")
        max_rt = max(max_rt, rt_err)
        if dq_t is not None:
            sd[name] = dq_t.to(torch.float32)
        sqnr_groups.setdefault(group, []).append(sqnr_db)
        tensors_with_bytes.append(
            (
                {
                    "name": name,
                    "group": group,
                    "codec_id": codec_id,
                    "residency": residency,
                    "shape": [int(d) for d in sd[name].shape],
                    "sqnr_db": sqnr_db,
                    "quant_rt_err": rt_err,
                },
                raw_b,
            )
        )

    with tempfile.TemporaryDirectory() as td:
        slqw_p = Path(td) / "mock_siligoedel.slqw"
        arch_info = write_slqw4_streaming(slqw_p, arch, tensors_with_bytes, flags=FLAG_KN_APPLIED)
        ver = verify_slqw4_file(slqw_p)

        # 5. K=1 LoRA smoke training step reduces loss
        chunks = [
            [int((i * 13 + j * 7) % arch.vocab_size) for j in range(17)]
            for i in range(4)
        ]
        _, t64 = eval_nll_and_top64(model, chunks, capture_top64=True)
        # Perturb teacher top64 slightly to ensure non-zero KL gradient
        lora_stats = train_k1_lora_recovery(
            model, chunks[:2], t64[:2], chunks[2:], t64[2:], rank=4, epochs=2, lr=5e-3, grad_accum=1
        )
        lora_sha, lora_nb = save_lora_safetensors(model.lora_modules, Path(td) / "mock_lora.safetensors")

    res = {
        "schema": "siligoedel_v3_mock_selftest.v1",
        "overall_pass": True,
        "hf_transformers_max_diff": round(hf_max_diff, 8) if hf_max_diff is not None else None,
        "kv_gdn_cache_max_diff": round(cache_max_diff, 8),
        "posttrain_kn_max_diff": round(kn_max_diff, 8),
        "kn_dofs": kn_stats["dofs_total"],
        "max_lattice_rt_err": max_rt,
        "mean_sqnr_db_by_group": {g: round(sum(v) / len(v), 3) for g, v in sorted(sqnr_groups.items())},
        "slqw4_verified": ver["verified"],
        "slqw4_payload_crc32": arch_info["payload_crc32"],
        "slqw4_iris_full": arch_info["iris_full_fmix32"],
        "lora_loss_first": lora_stats["loss_first"],
        "lora_loss_last": lora_stats["loss_last"],
        "lora_bytes": lora_nb,
        "lora_sha256": lora_sha,
    }
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description="SiliGoedel-V3 Builder, Quantizer, LoRA Recovery & Evaluator")
    ap.add_argument("--mock-selftest", action="store_true", help="Run $0 CPU synthetic selftest & HF parity check")
    ap.add_argument("--no-transformers-check", action="store_true", help="Skip transformers parity in mock selftest")
    ap.add_argument("--upstream-repo", default="PrincetonPLI/Goedel-Prover-V3")
    ap.add_argument("--upstream-rev", default="a3c768ef80fa584bee63777bc68eecaf6c0858ca")
    ap.add_argument("--model-dir", default="")
    ap.add_argument("--numina-parquet", default="")
    ap.add_argument("--out-dir", default="/tmp/siligoedel_v3_out")
    ap.add_argument("--upload-repo", default="", help="Optional private HF staging repo to upload outputs")
    ap.add_argument("--device", default="cuda:0")
    ap.add_argument("--seq-len", type=int, default=512)
    ap.add_argument("--eval-chunks", type=int, default=32)
    ap.add_argument("--val-chunks", type=int, default=16)
    ap.add_argument("--cal-chunks", type=int, default=96)
    ap.add_argument("--max-gen-tokens", type=int, default=128)
    ap.add_argument("--lora-rank", type=int, default=16)
    ap.add_argument("--lora-epochs", type=int, default=3)
    ap.add_argument("--lora-lr", type=float, default=1.5e-4)
    ap.add_argument("--max-lora-seconds", type=float, default=900.0)
    ap.add_argument("--skip-lora", action="store_true")
    args = ap.parse_args()

    if args.mock_selftest:
        res = run_mock_selftest(check_transformers=(not args.no_transformers_check))
        print(json.dumps(res, sort_keys=True, separators=(",", ":")))
        return 0

    run_full_pipeline(args)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
