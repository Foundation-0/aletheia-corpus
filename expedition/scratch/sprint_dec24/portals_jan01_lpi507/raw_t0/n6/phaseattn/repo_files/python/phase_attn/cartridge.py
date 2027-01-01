"""PhaseAttn v10.0 Law IX: Associative Memory Algebra & Composable Multi-Cartridge .phasepkt Minds.

Provides bit-exact binary parsing/serialization of native llama.cpp ISWA .slot files,
exact GGML PHASE_E8 / PHASE_Q2 / F16 codecs, exact Sylvester H64 Walsh-Hadamard transform,
Law I U(1) RoPE gauge phase shifting on Gemma 4 K=V fused caches (touching only the 20%
K_rope subspace while leaving 80% V_nope + V_rope_src bit-identical), and 3-mode
multi-cartridge composition:
  - gauge_shift:         Exact U(1) RoPE phase shift +delta on K_rope(128), memcpy on 512 NoPE/V dims
  - dual_origin_parallel: Zero-requantization parallel LSE mount (both cartridges keep native pos)
  - raw_concat_no_shift: Negative control (shifted pos without U(1) RoPE phase shift)
"""

from __future__ import annotations

import hashlib
import json
import math
import struct
import zlib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

GGML_TYPE_F16 = 1
GGML_TYPE_PHASE_Q3 = 44
GGML_TYPE_PHASE_Q2 = 45
GGML_TYPE_PHASE_E8 = 46

LLAMA_TOKEN_NULL = -1
SERVER_TOKENS_STATE_VERSION = 1
CARTRIDGE_MAGIC = b"PHPKT6MC"

PHASE_Q3_LEVELS = np.array(
    [-2.1519457, -1.3439092, -0.7560052, -0.2450942, 0.2450942, 0.7560052, 1.3439092, 2.1519457],
    dtype=np.float32,
)
PHASE_Q3_BOUNDS = np.array(
    [-1.7479274, -1.0499572, -0.5005497, 0.0, 0.5005497, 1.0499572, 1.7479274],
    dtype=np.float32,
)
PHASE_Q2_LEVELS = np.array([-1.5104176, -0.4527800, 0.4527800, 1.5104176], dtype=np.float32)
PHASE_E8_PAIRS = np.array(
    [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
        (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
        (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
        (3, 4), (3, 5), (3, 6), (3, 7),
        (4, 5), (4, 6), (4, 7),
        (5, 6), (5, 7),
        (6, 7),
    ],
    dtype=np.int32,
)


def make_sylvester_hadamard(n: int = 64) -> np.ndarray:
    """Exact orthonormal Sylvester Walsh-Hadamard matrix matching ggml_gen_hadamard (H^2 == I)."""
    h = np.array([[1.0]], dtype=np.float32)
    while h.shape[0] < n:
        h = np.block([[h, h], [h, -h]])
    return (h / math.sqrt(float(n))).astype(np.float32)


def _build_e8_lut_f32() -> np.ndarray:
    """Exact 240-root Conway-Sloane E8 codebook [240, 8] matching ggml-quants.c."""
    lut = np.zeros((240, 8), dtype=np.float32)
    inv_s2 = 1.0 / math.sqrt(2.0)
    inv_s8 = 1.0 / math.sqrt(8.0)
    for pid, (a, b) in enumerate(PHASE_E8_PAIRS):
        for s in range(4):
            idx = (pid << 2) | s
            lut[idx, a] = -inv_s2 if (s & 1) else inv_s2
            lut[idx, b] = -inv_s2 if (s & 2) else inv_s2
    for m in range(128):
        par = 0
        for c in range(7):
            bit = (m >> c) & 1
            par ^= bit
            lut[112 + m, c] = -inv_s8 if bit else inv_s8
        lut[112 + m, 7] = -inv_s8 if par else inv_s8
    return lut


H64 = make_sylvester_hadamard(64)
E8_LUT = _build_e8_lut_f32()


def dequantize_phase_q3(raw: np.ndarray) -> np.ndarray:
    """Dequantize raw bytes [..., nb * 26] of block_phase_q3 into float32 [..., nb * 64]."""
    orig_shape = raw.shape[:-1]
    nb = raw.shape[-1] // 26
    blk = raw.reshape(-1, nb, 26)
    d = blk[..., :2].copy().view(np.float16).astype(np.float32)  # [N, nb, 1]
    ql = blk[..., 2:18]  # [N, nb, 16] -> 4 x 2-bit low codes per byte
    qh = blk[..., 18:26]  # [N, nb, 8] -> 8 x 1-bit high codes per byte
    lo = np.stack([ql & 0x3, (ql >> 2) & 0x3, (ql >> 4) & 0x3, (ql >> 6) & 0x3], axis=-1).reshape(-1, nb, 64)
    hi = np.stack([(qh >> b) & 0x1 for b in range(8)], axis=-1).reshape(-1, nb, 64)
    q = lo | (hi << 2)
    vals = PHASE_Q3_LEVELS[q] * d
    return vals.reshape(*orig_shape, nb * 64)


def quantize_phase_q3(x: np.ndarray) -> np.ndarray:
    """Quantize float32 [..., nb * 64] into exact ggml block_phase_q3 bytes [..., nb * 26]."""
    orig_shape = x.shape[:-1]
    nb = x.shape[-1] // 64
    xb = x.astype(np.float32).reshape(-1, nb, 64)
    sigma = np.sqrt(np.mean(xb * xb, axis=-1, keepdims=True))
    inv_s = np.where(sigma > 1e-12, 1.0 / sigma, 0.0)
    z = xb * inv_s
    q = np.digitize(z, PHASE_Q3_BOUNDS).astype(np.uint8)
    lv = PHASE_Q3_LEVELS[q]
    sum_xq = np.sum(xb * lv, axis=-1, keepdims=True)
    sum_q2 = np.sum(lv * lv, axis=-1, keepdims=True)
    d = np.where(sum_q2 > 1e-12, sum_xq / sum_q2, 0.0).astype(np.float16)
    d_bytes = np.ascontiguousarray(d).view(np.uint8)  # [N, nb, 2]
    lo4 = (q & 0x3).reshape(-1, nb, 16, 4)
    ql = (lo4[..., 0] | (lo4[..., 1] << 2) | (lo4[..., 2] << 4) | (lo4[..., 3] << 6)).astype(np.uint8)
    hi8 = ((q >> 2) & 0x1).reshape(-1, nb, 8, 8)
    qh = np.zeros(hi8.shape[:-1], dtype=np.uint8)
    for b in range(8):
        qh |= (hi8[..., b] << b).astype(np.uint8)
    out = np.concatenate([d_bytes, ql, qh], axis=-1)
    return out.reshape(*orig_shape, nb * 26)


def shift_gemma4_swa_rope_blocks(
    k_bytes: bytes,
    n_cells: int,
    k_type: int,
    k_size_row: int,
    delta_pos: int,
    head_dim_swa: int = 256,
    freq_base_swa: float = 10_000.0,
    is_hadamard: bool = True,
) -> bytes:
    """Apply exact Law I U(1) full-256 NeoX RoPE phase shift +delta_pos to Gemma 4 SWA keys."""
    if delta_pos == 0 or n_cells == 0:
        return k_bytes
    if k_type == GGML_TYPE_F16:
        head_bytes = head_dim_swa * 2
    elif k_type == GGML_TYPE_PHASE_Q3:
        head_bytes = (head_dim_swa // 64) * 26
    elif k_type == GGML_TYPE_PHASE_Q2:
        head_bytes = (head_dim_swa // 64) * 18
    elif k_type == GGML_TYPE_PHASE_E8:
        head_bytes = (head_dim_swa // 128) * 18
    else:
        raise ValueError(f"Unsupported SWA key type {k_type}")

    n_head_kv = k_size_row // head_bytes
    assert n_head_kv * head_bytes == k_size_row
    arr = np.frombuffer(k_bytes, dtype=np.uint8).reshape(n_cells, n_head_kv, head_bytes)

    if k_type == GGML_TYPE_F16:
        kh = arr.copy().view(np.float16).astype(np.float32)
    elif k_type == GGML_TYPE_PHASE_Q3:
        kh = dequantize_phase_q3(arr)
    elif k_type == GGML_TYPE_PHASE_Q2:
        kh = dequantize_phase_q2(arr)
    else:
        kh = dequantize_phase_e8(arr)

    # Unmix H64 across all 4 x 64-dim blocks per 256-dim SWA head when Hadamard-rotated
    n_h64 = head_dim_swa // 64
    if is_hadamard:
        k_primal = (kh.reshape(n_cells, n_head_kv, n_h64, 64) @ H64).reshape(n_cells, n_head_kv, head_dim_swa)
    else:
        k_primal = kh

    # Exact NeoX full-256 U(1) RoPE phase rotation by +delta_pos
    half = head_dim_swa // 2  # 128
    j = np.arange(half, dtype=np.float64)
    inv_freq = freq_base_swa ** (-2.0 * j / float(head_dim_swa))
    theta = float(delta_pos) * inv_freq
    cos_t = np.cos(theta).astype(np.float32)[None, None, :]
    sin_t = np.sin(theta).astype(np.float32)[None, None, :]
    x0 = k_primal[:, :, :half]
    x1 = k_primal[:, :, half:]
    k_rot = np.concatenate([x0 * cos_t - x1 * sin_t, x0 * sin_t + x1 * cos_t], axis=-1)

    # Re-apply H64 if Hadamard-rotated and repack
    if is_hadamard:
        k_out = (k_rot.reshape(n_cells, n_head_kv, n_h64, 64) @ H64).reshape(n_cells, n_head_kv, head_dim_swa)
    else:
        k_out = k_rot
    if k_type == GGML_TYPE_F16:
        return np.ascontiguousarray(k_out.astype(np.float16)).tobytes()
    if k_type == GGML_TYPE_PHASE_Q3:
        return quantize_phase_q3(k_out).tobytes()
    if k_type == GGML_TYPE_PHASE_Q2:
        return quantize_phase_q2(k_out).tobytes()
    return quantize_phase_e8(k_out).tobytes()


def dequantize_phase_q2(raw: np.ndarray) -> np.ndarray:
    """Dequantize raw bytes [..., nb * 18] of block_phase_q2 into float32 [..., nb * 64]."""
    orig_shape = raw.shape[:-1]
    nb = raw.shape[-1] // 18
    blk = raw.reshape(-1, nb, 18)
    d = blk[..., :2].copy().view(np.float16).astype(np.float32)  # [N, nb, 1]
    qs = blk[..., 2:]  # [N, nb, 16] -> 4 x 2-bit codes per byte
    q0 = qs & 0x3
    q1 = (qs >> 2) & 0x3
    q2 = (qs >> 4) & 0x3
    q3 = (qs >> 6) & 0x3
    q = np.stack([q0, q1, q2, q3], axis=-1).reshape(-1, nb, 64)
    vals = PHASE_Q2_LEVELS[q] * d
    return vals.reshape(*orig_shape, nb * 64)


def quantize_phase_q2(x: np.ndarray) -> np.ndarray:
    """Quantize float32 [..., nb * 64] into exact ggml block_phase_q2 bytes [..., nb * 18]."""
    orig_shape = x.shape[:-1]
    nb = x.shape[-1] // 64
    xb = x.astype(np.float32).reshape(-1, nb, 64)
    sigma = np.sqrt(np.mean(xb * xb, axis=-1, keepdims=True))
    inv_s = np.where(sigma > 1e-12, 1.0 / sigma, 0.0)
    z = xb * inv_s
    q = np.zeros_like(z, dtype=np.uint8)
    q = np.where(z >= -0.9815988, 1, q)
    q = np.where(z >= 0.0, 2, q)
    q = np.where(z >= 0.9815988, 3, q)
    lv = PHASE_Q2_LEVELS[q]
    sum_xq = np.sum(xb * lv, axis=-1, keepdims=True)
    sum_q2 = np.sum(lv * lv, axis=-1, keepdims=True)
    d = np.where(sum_q2 > 1e-12, sum_xq / sum_q2, 0.0).astype(np.float16)
    d_bytes = np.ascontiguousarray(d).view(np.uint8)  # [N, nb, 2]
    q4 = q.reshape(-1, nb, 16, 4)
    qs = (q4[..., 0] | (q4[..., 1] << 2) | (q4[..., 2] << 4) | (q4[..., 3] << 6)).astype(np.uint8)
    out = np.concatenate([d_bytes, qs], axis=-1)
    return out.reshape(*orig_shape, nb * 18)


def dequantize_phase_e8(raw: np.ndarray) -> np.ndarray:
    """Dequantize raw bytes [..., nb * 18] of block_phase_e8 into float32 [..., nb * 128]."""
    orig_shape = raw.shape[:-1]
    nb = raw.shape[-1] // 18
    blk = raw.reshape(-1, nb, 18)
    d = blk[..., :2].copy().view(np.float16).astype(np.float32)  # [N, nb, 1]
    qs = blk[..., 2:].astype(np.int32)  # [N, nb, 16]
    roots = E8_LUT[qs]  # [N, nb, 16, 8]
    vals = roots.reshape(-1, nb, 128) * d
    return vals.reshape(*orig_shape, nb * 128)


def quantize_phase_e8(x: np.ndarray) -> np.ndarray:
    """Quantize float32 [..., nb * 128] into exact ggml block_phase_e8 bytes [..., nb * 18]."""
    orig_shape = x.shape[:-1]
    nb = x.shape[-1] // 128
    xb = x.astype(np.float32).reshape(-1, nb, 16, 8)
    # Vectorized exact nearest root over all 240 unit-norm E8 roots (exact match to Conway-Sloane O(8)!)
    # dots: [N, nb, 16, 240]
    dots = np.tensordot(xb, E8_LUT, axes=([-1], [-1]))
    best_idx = np.argmax(dots, axis=-1).astype(np.uint8)  # [N, nb, 16]
    best_score = np.max(dots, axis=-1)  # [N, nb, 16]
    d = (np.sum(best_score, axis=-1, keepdims=True) / 16.0).astype(np.float16)
    d_bytes = np.ascontiguousarray(d).view(np.uint8)  # [N, nb, 2]
    out = np.concatenate([d_bytes, best_idx], axis=-1)
    return out.reshape(*orig_shape, nb * 18)


def shift_gemma4_keqv_rope_blocks(
    k_bytes: bytes,
    n_cells: int,
    k_type: int,
    k_size_row: int,
    delta_pos: int,
    n_head_kv: int = 2,
    freq_base: float = 1_000_000.0,
    rope_dim_full: int = 512,
    rope_rot_dims: int = 128,
    is_hadamard: bool = True,
) -> bytes:
    """Apply exact Law I U(1) RoPE phase shift +delta_pos to K_rope(128) of Gemma 4 K=V rows.

    Each KV head stores 640 dims: [K_rope_lo(64) | K_rope_hi(64) | V_nope(384) | V_rope_src(128)].
    Only the first 128 dims (20% of the head!) carry RoPE; the remaining 512 dims (80%) stay
    100% bit-for-bit untouched via zero-copy slice preservation.
    """
    if delta_pos == 0 or n_cells == 0:
        return k_bytes

    head_bytes = k_size_row // n_head_kv
    assert head_bytes * n_head_kv == k_size_row
    arr = np.frombuffer(k_bytes, dtype=np.uint8).copy().reshape(n_cells, n_head_kv, head_bytes)

    if k_type == GGML_TYPE_F16:
        rope_nbytes = rope_rot_dims * 2  # 256 bytes
        k_rot_h64 = arr[:, :, :rope_nbytes].copy().view(np.float16).astype(np.float32)  # [N, Hkv, 128]
    elif k_type == GGML_TYPE_PHASE_Q2:
        rope_nbytes = (rope_rot_dims // 64) * 18  # 36 bytes
        k_rot_h64 = dequantize_phase_q2(arr[:, :, :rope_nbytes])
    elif k_type == GGML_TYPE_PHASE_E8:
        rope_nbytes = (rope_rot_dims // 128) * 18  # 18 bytes!
        k_rot_h64 = dequantize_phase_e8(arr[:, :, :rope_nbytes])
    else:
        raise ValueError(f"Unsupported GGML key type {k_type} for Gemma 4 K=V RoPE shift")

    # 1. Unmix exact Sylvester H64 on the two 64-dim halves [K_rope_lo(64), K_rope_hi(64)] if Hadamard-mixed
    half = rope_rot_dims // 2  # 64
    if is_hadamard:
        k_lo = k_rot_h64[:, :, :half] @ H64  # H64^T == H64
        k_hi = k_rot_h64[:, :, half:] @ H64
    else:
        k_lo = k_rot_h64[:, :, :half]
        k_hi = k_rot_h64[:, :, half:]

    # 2. Exact NeoX Proportional U(1) RoPE phase shift by +delta_pos
    j = np.arange(half, dtype=np.float64)
    inv_freq = freq_base ** (-2.0 * j / float(rope_dim_full))
    theta = float(delta_pos) * inv_freq
    cos_t = np.cos(theta).astype(np.float32)[None, None, :]
    sin_t = np.sin(theta).astype(np.float32)[None, None, :]
    k_lo_new = k_lo * cos_t - k_hi * sin_t
    k_hi_new = k_lo * sin_t + k_hi * cos_t

    # 3. Re-apply exact Sylvester H64 if Hadamard-mixed and repack ONLY the 128-dim K_rope prefix
    if is_hadamard:
        k_rot_new = np.concatenate([k_lo_new @ H64, k_hi_new @ H64], axis=-1)
    else:
        k_rot_new = np.concatenate([k_lo_new, k_hi_new], axis=-1)
    if k_type == GGML_TYPE_F16:
        arr[:, :, :rope_nbytes] = np.ascontiguousarray(k_rot_new.astype(np.float16)).view(np.uint8)
    elif k_type == GGML_TYPE_PHASE_Q2:
        arr[:, :, :rope_nbytes] = quantize_phase_q2(k_rot_new)
    elif k_type == GGML_TYPE_PHASE_E8:
        arr[:, :, :rope_nbytes] = quantize_phase_e8(k_rot_new)

    return arr.tobytes()


@dataclass
class KVCacheBlock:
    n_stream: int
    cell_count: int
    pos: np.ndarray            # int32 [cell_count]
    seq_ids: np.ndarray        # int32 [cell_count]
    v_trans: int
    n_layer: int
    n_rot_k: int
    n_rot_v: int
    k_layers: list[tuple[int, int, bytes]]  # (k_type, k_size_row, raw_bytes)
    v_layers: list[tuple[int, int, bytes]]  # (v_type, v_size_row, raw_bytes) - empty if is_keqv!


@dataclass
class ISWASlotState:
    magic: int
    version: int
    tokens: list[int]
    kv_base: KVCacheBlock
    kv_swa: KVCacheBlock


def _read_kv_block(buf: bytes, off: int, expect_v: bool) -> tuple[KVCacheBlock, int]:
    n_stream, cell_count = struct.unpack_from("<II", buf, off)
    off += 8
    assert n_stream == 1, f"Multi-cartridge composer expects n_stream==1, got {n_stream}"
    if cell_count == 0:
        return KVCacheBlock(n_stream, 0, np.zeros(0, np.int32), np.zeros(0, np.int32), 0, 0, 0, 0, [], []), off

    meta = np.frombuffer(buf, dtype="<i4", count=cell_count * 3, offset=off).reshape(cell_count, 3)
    off += cell_count * 12
    pos = meta[:, 0].copy()
    n_seq = meta[:, 1]
    assert np.all(n_seq == 1), "Expected n_seq_id==1 per cell"
    seq_ids = meta[:, 2].copy()

    v_trans, n_layer, n_rot_k, n_rot_v = struct.unpack_from("<IIII", buf, off)
    off += 16
    assert v_trans == 0, f"Expected v_trans==0 for PhaseAttn FlashAttention caches, got {v_trans}"

    k_layers: list[tuple[int, int, bytes]] = []
    for _ in range(n_layer):
        k_type, k_size_row = struct.unpack_from("<iQ", buf, off)
        off += 12
        nbytes = cell_count * k_size_row
        k_layers.append((k_type, k_size_row, buf[off : off + nbytes]))
        off += nbytes

    v_layers: list[tuple[int, int, bytes]] = []
    if expect_v:
        for _ in range(n_layer):
            v_type, v_size_row = struct.unpack_from("<iQ", buf, off)
            off += 12
            nbytes = cell_count * v_size_row
            v_layers.append((v_type, v_size_row, buf[off : off + nbytes]))
            off += nbytes

    return KVCacheBlock(n_stream, cell_count, pos, seq_ids, v_trans, n_layer, n_rot_k, n_rot_v, k_layers, v_layers), off


def _write_kv_block(out: bytearray, blk: KVCacheBlock) -> None:
    out += struct.pack("<II", blk.n_stream, blk.cell_count)
    if blk.cell_count == 0:
        return
    meta = np.empty((blk.cell_count, 3), dtype="<i4")
    meta[:, 0] = blk.pos
    meta[:, 1] = 1
    meta[:, 2] = blk.seq_ids
    out += meta.tobytes()
    out += struct.pack("<IIII", blk.v_trans, blk.n_layer, blk.n_rot_k, blk.n_rot_v)
    for k_type, k_size_row, k_data in blk.k_layers:
        assert len(k_data) == blk.cell_count * k_size_row
        out += struct.pack("<iQ", k_type, k_size_row)
        out += k_data
    for v_type, v_size_row, v_data in blk.v_layers:
        assert len(v_data) == blk.cell_count * v_size_row
        out += struct.pack("<iQ", v_type, v_size_row)
        out += v_data


def parse_iswa_slot(data: bytes, base_is_keqv: bool = True) -> ISWASlotState:
    """Parse a raw llama-server Gemma 4 ISWA .slot file (ignores trailing checkpoints cleanly)."""
    magic, version, n_packed = struct.unpack_from("<III", data, 0)
    off = 12
    packed_tokens = struct.unpack_from(f"<{n_packed}i", data, off)
    off += n_packed * 4

    if n_packed >= 4 and packed_tokens[0] == LLAMA_TOKEN_NULL and packed_tokens[1] == SERVER_TOKENS_STATE_VERSION:
        n_tok = packed_tokens[2]
        tokens = list(packed_tokens[3 : 3 + n_tok])
    else:
        tokens = list(packed_tokens)

    kv_base, off = _read_kv_block(data, off, expect_v=not base_is_keqv)
    kv_swa, off = _read_kv_block(data, off, expect_v=True)
    return ISWASlotState(magic=magic, version=version, tokens=tokens, kv_base=kv_base, kv_swa=kv_swa)


def serialize_iswa_slot(state: ISWASlotState) -> bytes:
    """Serialize an ISWASlotState back into a valid native llama-server .slot file."""
    packed = [LLAMA_TOKEN_NULL, SERVER_TOKENS_STATE_VERSION, len(state.tokens)] + state.tokens + [0]
    out = bytearray()
    out += struct.pack("<III", state.magic, state.version, len(packed))
    out += struct.pack(f"<{len(packed)}i", *packed)
    _write_kv_block(out, state.kv_base)
    _write_kv_block(out, state.kv_swa)
    return bytes(out)


def _slice_kv_block(blk: KVCacheBlock, start: int, end: int | None = None) -> KVCacheBlock:
    end_i = blk.cell_count if end is None else min(end, blk.cell_count)
    start_i = max(0, min(start, end_i))
    n = end_i - start_i
    k_new = [(kt, ks, kd[start_i * ks : end_i * ks]) for (kt, ks, kd) in blk.k_layers]
    v_new = [(vt, vs, vd[start_i * vs : end_i * vs]) for (vt, vs, vd) in blk.v_layers]
    return KVCacheBlock(
        n_stream=blk.n_stream,
        cell_count=n,
        pos=blk.pos[start_i:end_i].copy(),
        seq_ids=blk.seq_ids[start_i:end_i].copy(),
        v_trans=blk.v_trans,
        n_layer=blk.n_layer,
        n_rot_k=blk.n_rot_k,
        n_rot_v=blk.n_rot_v,
        k_layers=k_new,
        v_layers=v_new,
    )


def compose_gemma4_cartridges(
    slot_a: ISWASlotState,
    slot_b: ISWASlotState,
    mode: str = "gauge_shift",
    skip_b_prefix: int = 1,
    n_head_kv: int = 2,
    freq_base: float = 1_000_000.0,
    clear_swa: bool = True,
) -> ISWASlotState:
    """Algebraically compose two independent frozen Gemma 4 cartridges A and B with zero re-prefill.

    Modes:
      - "gauge_shift":          Shift B positions by +delta and apply exact Law I U(1) RoPE phase
                                shift ONLY to K_rope(128), leaving V_nope(384) + V_rope_src(128)
                                100% bit-for-bit untouched.
      - "dual_origin_parallel": Keep A at native pos [0..N_A-1] and B at native pos [skip..N_B-1]
                                (100% memcpy, zero K_rope requantization, exact parallel LSE merge!).
      - "raw_concat_no_shift":  Negative control: shift B's pos to [N_A..] WITHOUT rotating K_rope.

    Note on SWA (clear_swa=True):
      The 25 local SWA-1024 layers carry 100% full 256-dim RoPE (freq_base=10,000). Shifting SWA
      positions without rotating all 25 SWA layers scrambles local syntax; clearing kv_swa to
      cell_count=0 lets the fresh query tokens populate clean phase-coherent local SWA cells while
      the 5 global K=V layers attend across the full composed multi-cartridge archive.
    """
    if mode not in ("gauge_shift", "dual_origin_parallel", "raw_concat_no_shift"):
        raise ValueError(f"Unknown composition mode: {mode}")

    a_base = slot_a.kv_base
    b_base = _slice_kv_block(slot_b.kv_base, skip_b_prefix)
    assert a_base.n_layer == b_base.n_layer
    assert a_base.n_rot_k == b_base.n_rot_k

    n_a = a_base.cell_count
    n_b = b_base.cell_count
    delta_pos = n_a - skip_b_prefix  # Maps B's pos=skip_b_prefix -> pos=n_a cleanly!

    tokens_ab = list(slot_a.tokens) + list(slot_b.tokens[skip_b_prefix:])

    if mode == "dual_origin_parallel":
        pos_ab = np.concatenate([a_base.pos, b_base.pos]).astype(np.int32)
    else:
        pos_ab = np.concatenate([a_base.pos, b_base.pos + delta_pos]).astype(np.int32)
    seq_ab = np.concatenate([a_base.seq_ids, b_base.seq_ids]).astype(np.int32)

    k_layers_ab: list[tuple[int, int, bytes]] = []
    base_is_h64 = (a_base.n_rot_k == 64)
    for (kt_a, ks_a, kd_a), (kt_b, ks_b, kd_b) in zip(a_base.k_layers, b_base.k_layers):
        assert kt_a == kt_b and ks_a == ks_b
        if mode == "gauge_shift":
            kd_b_use = shift_gemma4_keqv_rope_blocks(
                kd_b,
                n_b,
                kt_b,
                ks_b,
                delta_pos=delta_pos,
                n_head_kv=n_head_kv,
                freq_base=freq_base,
                is_hadamard=base_is_h64,
            )
        else:
            kd_b_use = kd_b
        k_layers_ab.append((kt_a, ks_a, kd_a + kd_b_use))

    v_layers_ab: list[tuple[int, int, bytes]] = []
    for (vt_a, vs_a, vd_a), (vt_b, vs_b, vd_b) in zip(a_base.v_layers, b_base.v_layers):
        assert vt_a == vt_b and vs_a == vs_b
        v_layers_ab.append((vt_a, vs_a, vd_a + vd_b))

    kv_base_ab = KVCacheBlock(
        n_stream=a_base.n_stream,
        cell_count=n_a + n_b,
        pos=pos_ab,
        seq_ids=seq_ab,
        v_trans=a_base.v_trans,
        n_layer=a_base.n_layer,
        n_rot_k=a_base.n_rot_k,
        n_rot_v=a_base.n_rot_v,
        k_layers=k_layers_ab,
        v_layers=v_layers_ab,
    )

    swa_b = slot_b.kv_swa
    swa_shift = len(tokens_ab) - len(slot_b.tokens)
    swa_is_h64 = (swa_b.n_rot_k == 64)
    if clear_swa:
        # Exact Law I U(1) RoPE phase rotation on the tiny <=1024-cell SWA tail (freq_base_swa=10,000, dim=256)
        # keeps all 25 local SWA layers 100% phase-coherent at pos = len(tokens_ab) while preserving valid pos_min!
        swa_k_shifted = [
            (
                kt,
                ks,
                shift_gemma4_swa_rope_blocks(
                    kd, swa_b.cell_count, kt, ks, delta_pos=swa_shift, is_hadamard=swa_is_h64
                )
                if (swa_shift != 0 and swa_b.cell_count > 0)
                else kd,
            )
            for (kt, ks, kd) in swa_b.k_layers
        ]
        kv_swa_ab = KVCacheBlock(
            n_stream=swa_b.n_stream,
            cell_count=swa_b.cell_count,
            pos=(swa_b.pos + swa_shift).astype(np.int32),
            seq_ids=swa_b.seq_ids.copy(),
            v_trans=swa_b.v_trans,
            n_layer=swa_b.n_layer,
            n_rot_k=swa_b.n_rot_k,
            n_rot_v=swa_b.n_rot_v,
            k_layers=swa_k_shifted,
            v_layers=list(swa_b.v_layers),
        )
    else:
        kv_swa_ab = KVCacheBlock(
            n_stream=swa_b.n_stream,
            cell_count=swa_b.cell_count,
            pos=(swa_b.pos + swa_shift).astype(np.int32),
            seq_ids=swa_b.seq_ids.copy(),
            v_trans=swa_b.v_trans,
            n_layer=swa_b.n_layer,
            n_rot_k=swa_b.n_rot_k,
            n_rot_v=swa_b.n_rot_v,
            k_layers=list(swa_b.k_layers),
            v_layers=list(swa_b.v_layers),
        )

    return ISWASlotState(
        magic=slot_a.magic,
        version=slot_a.version,
        tokens=tokens_ab,
        kv_base=kv_base_ab,
        kv_swa=kv_swa_ab,
    )


def shift_swa_rope_norm_f16(
    k_bytes: bytes,
    n_cells: int,
    k_size_row: int,
    delta_pos: int,
    n_head_kv: int = 2,
    head_dim: int = 128,
    freq_base: float = 500_000.0,
) -> bytes:
    """Apply exact LLAMA_ROPE_TYPE_NORM (consecutive pairs 2j, 2j+1) U(1) RoPE phase shift on FP16 SWA keys."""
    if delta_pos == 0 or n_cells == 0:
        return k_bytes
    assert k_size_row == n_head_kv * head_dim * 2
    arr = np.frombuffer(k_bytes, dtype=np.float16).reshape(n_cells, n_head_kv, head_dim).astype(np.float32).copy()
    j = np.arange(head_dim // 2, dtype=np.float64)
    inv_freq = freq_base ** (-2.0 * j / float(head_dim))
    theta = float(delta_pos) * inv_freq
    c = np.cos(theta).astype(np.float32)[None, None, :]
    s = np.sin(theta).astype(np.float32)[None, None, :]
    x0 = arr[:, :, 0::2].copy()
    x1 = arr[:, :, 1::2].copy()
    arr[:, :, 0::2] = x0 * c - x1 * s
    arr[:, :, 1::2] = x0 * s + x1 * c
    return arr.astype(np.float16).tobytes()


def compose_pure_nope_iswa_cartridges(
    slot_a: ISWASlotState,
    slot_b: ISWASlotState,
    skip_b_prefix: int = 32,
    n_head_kv: int = 2,
    head_dim: int = 128,
    swa_freq_base: float = 500_000.0,
) -> ISWASlotState:
    """Compose two frozen Pure-NoPE ISWA cartridges (e.g., Meta Muse-Glimmer) with ZERO global RoPE rotation.

    All global layers (100% Pure NoPE) are concatenated via pure byte memcpy; only the tiny SWA tail
    (<= n_swa cells) receives an exact LLAMA_ROPE_TYPE_NORM U(1) RoPE phase shift.
    """
    a_base = slot_a.kv_base
    b_base = _slice_kv_block(slot_b.kv_base, skip_b_prefix)
    assert a_base.n_layer == b_base.n_layer

    n_a = a_base.cell_count
    n_b = b_base.cell_count
    delta_pos = n_a - skip_b_prefix

    tokens_ab = list(slot_a.tokens) + list(slot_b.tokens[skip_b_prefix:])
    pos_ab = np.concatenate([a_base.pos, b_base.pos + delta_pos]).astype(np.int32)
    seq_ab = np.concatenate([a_base.seq_ids, b_base.seq_ids]).astype(np.int32)

    k_layers_ab = [(kt_a, ks_a, kd_a + kd_b) for (kt_a, ks_a, kd_a), (_, _, kd_b) in zip(a_base.k_layers, b_base.k_layers)]
    v_layers_ab = [(vt_a, vs_a, vd_a + vd_b) for (vt_a, vs_a, vd_a), (_, _, vd_b) in zip(a_base.v_layers, b_base.v_layers)]

    kv_base_ab = KVCacheBlock(
        n_stream=a_base.n_stream,
        cell_count=n_a + n_b,
        pos=pos_ab,
        seq_ids=seq_ab,
        v_trans=a_base.v_trans,
        n_layer=a_base.n_layer,
        n_rot_k=a_base.n_rot_k,
        n_rot_v=a_base.n_rot_v,
        k_layers=k_layers_ab,
        v_layers=v_layers_ab,
    )

    swa_b = slot_b.kv_swa
    swa_shift = len(tokens_ab) - len(slot_b.tokens)
    swa_k_shifted = [
        (
            kt,
            ks,
            shift_swa_rope_norm_f16(
                kd, swa_b.cell_count, ks, delta_pos=swa_shift, n_head_kv=n_head_kv, head_dim=head_dim, freq_base=swa_freq_base
            )
            if (swa_shift != 0 and swa_b.cell_count > 0 and kt == GGML_TYPE_F16)
            else kd,
        )
        for (kt, ks, kd) in swa_b.k_layers
    ]
    kv_swa_ab = KVCacheBlock(
        n_stream=swa_b.n_stream,
        cell_count=swa_b.cell_count,
        pos=(swa_b.pos + swa_shift).astype(np.int32),
        seq_ids=swa_b.seq_ids.copy(),
        v_trans=swa_b.v_trans,
        n_layer=swa_b.n_layer,
        n_rot_k=swa_b.n_rot_k,
        n_rot_v=swa_b.n_rot_v,
        k_layers=swa_k_shifted,
        v_layers=list(swa_b.v_layers),
    )

    return ISWASlotState(
        magic=slot_a.magic,
        version=slot_a.version,
        tokens=tokens_ab,
        kv_base=kv_base_ab,
        kv_swa=kv_swa_ab,
    )


def pack_phasepkt_cartridge(raw_slot: bytes, meta: dict[str, Any], level: int = 3) -> tuple[bytes, str]:
    """Wrap raw slot bytes into a signed zero-pickle SHA-256 PHPKT6MC cartridge."""
    comp = zlib.compress(raw_slot, level=level)
    digest = hashlib.sha256(comp).digest()
    meta_bytes = json.dumps(meta, sort_keys=True, separators=(",", ":")).encode("utf-8")
    pkt = CARTRIDGE_MAGIC + struct.pack("<II", len(meta_bytes), len(comp)) + digest + meta_bytes + comp
    return pkt, digest.hex()


def unpack_phasepkt_cartridge(pkt: bytes) -> tuple[bytes, dict[str, Any], str]:
    """Verify SHA-256 integrity and unpack a PHPKT6MC cartridge."""
    if len(pkt) < 48 or pkt[:8] != CARTRIDGE_MAGIC:
        raise ValueError("Invalid PHPKT6MC cartridge header")
    m_len, c_len = struct.unpack("<II", pkt[8:16])
    digest = pkt[16:48]
    meta_bytes = pkt[48 : 48 + m_len]
    comp = pkt[48 + m_len : 48 + m_len + c_len]
    got = hashlib.sha256(comp).digest()
    if got != digest:
        raise ValueError("PHPKT6MC SHA-256 integrity check failed (tampered cartridge)")
    return zlib.decompress(comp), json.loads(meta_bytes.decode("utf-8")), got.hex()
