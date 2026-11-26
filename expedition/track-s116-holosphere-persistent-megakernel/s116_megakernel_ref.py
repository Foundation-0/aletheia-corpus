#!/usr/bin/env python3
"""Pure-stdlib CPU reference simulator & certifier for Track S116 (`PREREG-S116` + `AMENDMENT1`).

Mirrors BOTH cooperative persistent megakernels in `holosphere_megakernel_sm86.cu`:
  1. `switch`-free Single-Opcode `uniform_cell_megakernel_sm86` (`S116CellOp`):
     - Zero-swizzle 4-thread-group `Siliquant` `A_16 Block-H4` (`2 x uint16_t`/lane)
       + 2-shuffle distributed `[16,11,4]` Extended Hamming parity check
       + UB-safe 4-point Sylvester $H_4$ butterfly -> exact signed `int8`
     - Exact 32-lane Ampere `mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32`
       (`IMMA.16832`) + batch-1 `dp4a.s32.s32` (`IDP`) bit-exact `int32` math
     - Fused `warp_absmax` `S^{31}/S^{15}/S^3 -> s8` quantization (`cvt.rni.sat.s8.f32`)
       capturing full 7.9-bit dynamic range with post-MMA epilogue folding
     - Branchless `flags & 1` (`S116_CELL_IS_KV_RING`, `selp.b32`) 1-in-8 covariant
       canonical `s8` KV-ring exact-copy retrieval (e.g., Lean 4.36 identifiers)
     - Persistent register `S_fast` + pointer-swapped specialist tiles (`scribe ->
       weaver -> prover`) guarded by the `16 B` Pi_{t_0} holonomy rollback checkpoint
  2. `switch(opcode)` Multi-Opcode Control (`holosphere_persistent_vm_sm86`, `S116Inst`):
     - All 9 VM opcodes (`OP_HALT`..`OP_RING_COMMIT`) + `mma.sync.m16n8k16` (BF16)
     - Mapped host-to-GPU UTF-8 byte ring buffer wraparound & acquire/release fences
  3. Exact `GA104M` (`sm_86`) SRAM/L2 residency calculator & fail-closed `ptxas`
     zero-spill + Fixed Launch Envelope register verifier (`R1-R5`).

Zero third-party dependencies (runs cleanly on stock `/usr/bin/python3 -I`).
Zero bare `assert` statements; all invariant checks raise `S116VMError`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import struct
import sys
from dataclasses import dataclass
from enum import IntEnum
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


class S116VMError(ValueError):
    """Fail-closed exception raised for any S116 VM, ISA, or receipt violation."""


class S116Opcode(IntEnum):
    OP_HALT = 0
    OP_EMBED_BYTE = 1
    OP_MMA_TILE = 2
    OP_WARP_NORM_S3_S15_S31 = 3
    OP_SU2_HOLONOMY_STEP = 4
    OP_CAYLEY2X2 = 5
    OP_SILIQUANT_A16_DEQUANT = 6
    OP_SAMPLE_ARGMAX = 7
    OP_RING_COMMIT = 8


S116_FLAG_GRID_BARRIER = 1 << 16
S116_DEQUANT_MODE_INT4 = 1 << 0
S116_DEQUANT_FAIL_CLOSED_ZERO = 1 << 1

# CellOp flags matching holosphere_megakernel_sm86.cu bit-for-bit
S116_CELL_IS_KV_RING = 1 << 0
S116_CELL_CKPT_SAVE = 1 << 1
S116_CELL_CKPT_ROLLBACK = 1 << 2
S116_CELL_FAIL_CLOSED_ZERO = 1 << 3
S116_CELL_GRID_BARRIER = 1 << 4

VALID_OPCODES = frozenset(int(op) for op in S116Opcode)
VALID_NORM_GROUPS = frozenset({4, 16, 32})

GA104M_SPECS: Dict[str, Any] = {
    "arch": "sm_86",
    "gpu_name": "GA104M",
    "num_sms": 48,
    "rf_kib_per_sm": 256.0,
    "smem_kib_per_sm": 100.0,
    "l2_mib": 4.0,
    "gddr6_triad_gb_s": 356.6,
}

REQUIRED_SM86_KERNELS = (
    "uniform_cell_8warp_sm86",
    "uniform_cell_megakernel_sm86",
    "holosphere_persistent_vm_sm86",
    "s116_blockh4_weight_in_a_imma_sm86",
    "s116_fmnmx_onehot_imma_sm86",
    "s116_blockh4_imma_m16n8k32_sm86",
    "s116_blockh4_dp4a_gemv_sm86",
    "s116_mma_m16n8k16_tile_sm86",
    "s116_warp_norm_sm86",
    "s116_su2_cayley_step_sm86",
)

REQUIRED_SASS_MNEMONICS = (
    "IMMA.16832",
    "HMMA.16816",
    "IDP",
    "LDGSTS",
    "SHFL",
    "POPC",
    "SEL",
    "FMNMX",
    "MEMBAR",
)


@dataclass(frozen=True)
class S116Inst:
    opcode: int
    dst: int = 0
    src0: int = 0
    src1: int = 0

    def pack_16b(self) -> bytes:
        for field_name, val in (
            ("opcode", self.opcode),
            ("dst", self.dst),
            ("src0", self.src0),
            ("src1", self.src1),
        ):
            if not isinstance(val, int) or isinstance(val, bool) or val < 0 or val > 0xFFFFFFFF:
                raise S116VMError(f"S116Inst.{field_name} out of u32 range: {val!r}")
        return struct.pack("<4I", self.opcode, self.dst, self.src0, self.src1)


@dataclass(frozen=True)
class S116CellOp:
    specialist_id: str          # specialist tile key ("scribe"/"weaver"/"prover") OR KV-ring key
    in_slot: int = 0
    out_slot: int = 0
    norm_group: int = 4         # 4 (S^3), 16 (S^15), or 32 (S^31)
    flags: int = S116_CELL_FAIL_CLOSED_ZERO
    eigen_alpha: float = 0.125
    decay_eta: float = 0.875


def _check_finite(val: float, name: str = "value") -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise S116VMError(f"{name} must be real numeric, got {type(val).__name__}")
    fval = float(val)
    if not math.isfinite(fval):
        raise S116VMError(f"{name} must be finite, got {fval!r}")
    return fval


def f32(val: float) -> float:
    v = _check_finite(val, "f32_input")
    return struct.unpack("<f", struct.pack("<f", v))[0]


def f32_to_bf16_u16(val: float) -> int:
    v = f32(val)
    bits = struct.unpack("<I", struct.pack("<f", v))[0]
    lsb = (bits >> 16) & 1
    rounded = (bits + 0x7FFF + lsb) & 0xFFFFFFFF
    return (rounded >> 16) & 0xFFFF


def bf16_u16_to_f32(u16: int) -> float:
    if not isinstance(u16, int) or isinstance(u16, bool) or u16 < 0 or u16 > 0xFFFF:
        raise S116VMError(f"bf16_u16 out of range: {u16!r}")
    return struct.unpack("<f", struct.pack("<I", u16 << 16))[0]


def round_bf16(val: float) -> float:
    return bf16_u16_to_f32(f32_to_bf16_u16(val))


def cvt_rni_sat_s8(val: float) -> int:
    """Exact IEEE round-to-nearest-even + saturate to [-128, +127] (matches cvt.rni.sat.s8.f32)."""
    v = f32(val)
    if v >= 127.0:
        return 127
    if v <= -128.0:
        return -128
    r = int(round(v))  # Python round() uses IEEE round-half-to-even!
    return max(-128, min(127, r))


# ---------------------------------------------------------------------------
# Siliquant A_16 [16,11,4] Extended Hamming & 2-Shuffle Block-H4 -> Exact INT8
# ---------------------------------------------------------------------------

def a16_syndrome_u16(cw: int) -> int:
    if not isinstance(cw, int) or isinstance(cw, bool) or cw < 0 or cw > 0xFFFF:
        raise S116VMError(f"A_16 codeword out of u16 range: {cw!r}")
    s0 = (cw & 0xFFFF).bit_count() & 1
    s1 = (cw & 0xAAAA).bit_count() & 1
    s2 = (cw & 0xCCCC).bit_count() & 1
    s3 = (cw & 0xF0F0).bit_count() & 1
    s4 = (cw & 0xFF00).bit_count() & 1
    return s0 | (s1 << 1) | (s2 << 2) | (s3 << 3) | (s4 << 4)


def a16_encode_11bit(msg11: int) -> int:
    if not isinstance(msg11, int) or isinstance(msg11, bool) or msg11 < 0 or msg11 >= 2048:
        raise S116VMError(f"msg11 out of [0, 2047]: {msg11!r}")
    data_positions = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    cw = 0
    for bit_idx, pos in enumerate(data_positions):
        if (msg11 >> bit_idx) & 1:
            cw |= 1 << pos
    for p_bit, mask in ((1, 0xAAAA), (2, 0xCCCC), (4, 0xF0F0), (8, 0xFF00)):
        if (cw & mask).bit_count() & 1:
            cw |= 1 << p_bit
    if (cw & 0xFFFF).bit_count() & 1:
        cw |= 1
    if a16_syndrome_u16(cw) != 0:
        raise S116VMError("Internal encoder error: non-zero syndrome on valid A_16 codeword")
    return cw


def a16_dequant_block_bf16(
    cw: int, scale: float, fail_closed_zero: bool = True
) -> Tuple[List[float], int]:
    sc = f32(scale)
    syn = a16_syndrome_u16(cw)
    eff_sc = 0.0 if (syn != 0 and fail_closed_zero) else sc
    out = [round_bf16(eff_sc if ((cw >> i) & 1) else -eff_sc) for i in range(16)]
    return out, syn


def pack_a16_blockh4_u64(nibbles_16: Sequence[int]) -> int:
    if len(nibbles_16) != 16:
        raise S116VMError(f"Block-H4 requires 16 nibbles, got {len(nibbles_16)}")
    nibs = list(nibbles_16)
    for i, v in enumerate(nibs):
        if not isinstance(v, int) or isinstance(v, bool) or v < -8 or v > 7:
            raise S116VMError(f"Nibble out of [-8, 7] at index {i}: {v!r}")
    data_positions = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    msg11 = 0
    for bit_idx, pos in enumerate(data_positions):
        if (nibs[pos] & 1) != 0:
            msg11 |= 1 << bit_idx
    valid_odd_mask = a16_encode_11bit(msg11)
    for p_pos in (0, 1, 2, 4, 8):
        target_lsb = (valid_odd_mask >> p_pos) & 1
        if (nibs[p_pos] & 1) != target_lsb:
            nibs[p_pos] = nibs[p_pos] - 1 if nibs[p_pos] == 7 else nibs[p_pos] + 1

    w64 = 0
    for j, v in enumerate(nibs):
        w64 |= (v & 0xF) << (j * 4)
    if blockh4_syndrome_u64(w64) != 0:
        raise S116VMError("Internal Block-H4 encoder error: non-zero syndrome")
    return w64


def blockh4_syndrome_u64(w64: int) -> int:
    if not isinstance(w64, int) or isinstance(w64, bool) or w64 < 0 or w64 > 0xFFFFFFFFFFFFFFFF:
        raise S116VMError(f"Block-H4 word out of u64 range: {w64!r}")
    odd = 0
    for j in range(16):
        odd |= ((w64 >> (j * 4)) & 1) << j
    return a16_syndrome_u16(odd)


def blockh4_syndrome_2shfl_ref(w64: int) -> List[int]:
    """Simulate exact 4-thread-group 2-shuffle distributed [16,11,4] syndrome check."""
    if not isinstance(w64, int) or isinstance(w64, bool) or w64 < 0 or w64 > 0xFFFFFFFFFFFFFFFF:
        raise S116VMError(f"Block-H4 word out of u64 range: {w64!r}")
    # Step 0: each lane tid in 0..3 extracts 4 LSBs from its 16-bit chunk shifted by tid*4
    lane_odd: List[int] = []
    for tid in range(4):
        nibs16 = (w64 >> (tid * 16)) & 0xFFFF
        p4 = (
            ((nibs16 >> 0) & 1)
            | (((nibs16 >> 4) & 1) << 1)
            | (((nibs16 >> 8) & 1) << 2)
            | (((nibs16 >> 12) & 1) << 3)
        )
        lane_odd.append(p4 << (tid * 4))
    # Shuffle 1: XOR delta = 1
    step1 = [lane_odd[t] | lane_odd[t ^ 1] for t in range(4)]
    # Shuffle 2: XOR delta = 2
    step2 = [step1[t] | step1[t ^ 2] for t in range(4)]
    return [a16_syndrome_u16(m) for m in step2]


def blockh4_unpack_s8_16(w64: int, fail_closed_zero: bool = True) -> Tuple[List[int], int]:
    syn_lanes = blockh4_syndrome_2shfl_ref(w64)
    syn = syn_lanes[0]
    if syn != 0 and fail_closed_zero:
        return [0] * 16, syn
    out: List[int] = []
    for g in range(4):
        nibs16 = (w64 >> (g * 16)) & 0xFFFF
        cs: List[int] = []
        for k in range(4):
            raw = (nibs16 >> (k * 4)) & 0xF
            cs.append(raw - 16 if raw >= 8 else raw)
        c0, c1, c2, c3 = cs
        s01, d01 = c0 + c1, c0 - c1
        s23, d23 = c2 + c3, c2 - c3
        vals = (s01 + s23, d01 + d23, s01 - s23, d01 - d23)
        for r in vals:
            if r < -128 or r > 127:
                raise S116VMError(f"Block-H4 int8 overflow: {r}")
            out.append(r)
    return out, syn


def dp4a_s32_ref(a4: Sequence[int], b4: Sequence[int], c: int = 0) -> int:
    if len(a4) != 4 or len(b4) != 4:
        raise S116VMError("dp4a requires 4-element signed int8 vectors")
    acc = int(c)
    for x, y in zip(a4, b4):
        if x < -128 or x > 127 or y < -128 or y > 127:
            raise S116VMError(f"dp4a operand out of int8 range: ({x}, {y})")
        acc += int(x) * int(y)
    return acc


def pack_int4_block_16(vals: Sequence[int]) -> Tuple[int, int]:
    if len(vals) != 16:
        raise S116VMError(f"INT4 block must have length 16, got {len(vals)}")
    words = [0, 0]
    for i, v in enumerate(vals):
        if not isinstance(v, int) or isinstance(v, bool) or v < -8 or v > 7:
            raise S116VMError(f"INT4 value out of [-8, 7] at index {i}: {v!r}")
        words[i // 8] |= (v & 0xF) << ((i % 8) * 4)
    return words[0], words[1]


def dequant_int4_block_bf16(w0: int, w1: int, scale: float) -> List[float]:
    for name, w in (("w0", w0), ("w1", w1)):
        if not isinstance(w, int) or isinstance(w, bool) or w < 0 or w > 0xFFFFFFFF:
            raise S116VMError(f"{name} out of u32 range: {w!r}")
    sc = f32(scale)
    out: List[float] = []
    for word in (w0, w1):
        for i in range(8):
            raw = (word >> (i * 4)) & 0xF
            signed_val = raw - 16 if raw >= 8 else raw
            out.append(round_bf16(f32(float(signed_val) * sc)))
    return out


def pack_int4_mma_b_tile(b_16x8_int: Sequence[Sequence[int]]) -> List[Tuple[int, int]]:
    if len(b_16x8_int) != 16 or any(len(row) != 8 for row in b_16x8_int):
        raise S116VMError("B tile must have exact shape 16x8")
    return [pack_int4_block_16([b_16x8_int[k][col] for k in range(16)]) for col in range(8)]


def unpack_int4_mma_b_tile(
    packed_cols: Sequence[Tuple[int, int]], col_scales: Sequence[float]
) -> List[float]:
    if len(packed_cols) != 8 or len(col_scales) != 8:
        raise S116VMError("MMA B tile requires exactly 8 columns and 8 column scales")
    out: List[float] = []
    for (w0, w1), sc in zip(packed_cols, col_scales):
        out.extend(dequant_int4_block_bf16(w0, w1, sc))
    return out


# ---------------------------------------------------------------------------
# Exact 32-Lane Ampere mma.sync.m16n8k32 (INT8->INT32) & m16n8k16 (BF16->FP32)
# ---------------------------------------------------------------------------

def mma_m16n8k32_s8_s32_warp_ref(
    a_row_s8: Sequence[int],
    b_col_s8: Sequence[int],
    c_row_s32: Optional[Sequence[int]] = None,
) -> List[int]:
    if len(a_row_s8) != 512:
        raise S116VMError(f"A s8 tile must have 512 elements (16x32), got {len(a_row_s8)}")
    if len(b_col_s8) != 256:
        raise S116VMError(f"B col-major s8 tile must have 256 elements (8x32), got {len(b_col_s8)}")
    if c_row_s32 is not None and len(c_row_s32) != 128:
        raise S116VMError(f"C s32 tile must have 128 elements (16x8), got {len(c_row_s32)}")
    for v in a_row_s8:
        if not isinstance(v, int) or isinstance(v, bool) or v < -128 or v > 127:
            raise S116VMError(f"A s8 element out of [-128, 127]: {v!r}")
    for v in b_col_s8:
        if not isinstance(v, int) or isinstance(v, bool) or v < -128 or v > 127:
            raise S116VMError(f"B s8 element out of [-128, 127]: {v!r}")
    c_init = [int(x) for x in c_row_s32] if c_row_s32 is not None else [0] * 128

    lane_a: List[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]] = []
    lane_b: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    for lane in range(32):
        gid = lane >> 2
        tid = lane & 3
        k0, k16 = tid * 4, tid * 4 + 16
        lane_a.append((
            tuple(a_row_s8[gid * 32 + k0 + i] for i in range(4)),
            tuple(a_row_s8[(gid + 8) * 32 + k0 + i] for i in range(4)),
            tuple(a_row_s8[gid * 32 + k16 + i] for i in range(4)),
            tuple(a_row_s8[(gid + 8) * 32 + k16 + i] for i in range(4)),
        ))
        lane_b.append((
            tuple(b_col_s8[gid * 32 + k0 + i] for i in range(4)),
            tuple(b_col_s8[gid * 32 + k16 + i] for i in range(4)),
        ))

    d_out = [0] * 128
    for lane in range(32):
        gid = lane >> 2
        tid = lane & 3
        row0, row1 = gid, gid + 8
        col0, col1 = tid * 2, tid * 2 + 1
        for row_idx, r_lo, r_hi in ((row0, 0, 2), (row1, 1, 3)):
            for col_idx in (col0, col1):
                acc = c_init[row_idx * 8 + col_idx]
                for sub_t in range(4):
                    la = (row_idx % 8) * 4 + sub_t
                    lb = col_idx * 4 + sub_t
                    acc = dp4a_s32_ref(lane_a[la][r_lo], lane_b[lb][0], acc)
                    acc = dp4a_s32_ref(lane_a[la][r_hi], lane_b[lb][1], acc)
                d_out[row_idx * 8 + col_idx] = acc
    return d_out


def mma_m16n8k16_bf16_f32_warp_ref(
    a_row_flat: Sequence[float],
    b_col_flat: Sequence[float],
    c_row_flat: Optional[Sequence[float]] = None,
) -> List[float]:
    if len(a_row_flat) != 256:
        raise S116VMError(f"A tile must have 256 elements (16x16), got {len(a_row_flat)}")
    if len(b_col_flat) != 128:
        raise S116VMError(f"B col-major tile must have 128 elements (8x16), got {len(b_col_flat)}")
    if c_row_flat is not None and len(c_row_flat) != 128:
        raise S116VMError(f"C tile must have 128 elements (16x8), got {len(c_row_flat)}")

    a_bf16 = [round_bf16(x) for x in a_row_flat]
    b_bf16 = [round_bf16(x) for x in b_col_flat]
    c_init = [f32(x) for x in c_row_flat] if c_row_flat is not None else [0.0] * 128

    lane_a: List[Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float], Tuple[float, float]]] = []
    lane_b: List[Tuple[Tuple[float, float], Tuple[float, float]]] = []
    for lane in range(32):
        gid = lane >> 2
        tid = lane & 3
        k0, k8 = tid * 2, tid * 2 + 8
        lane_a.append((
            (a_bf16[gid * 16 + k0], a_bf16[gid * 16 + k0 + 1]),
            (a_bf16[(gid + 8) * 16 + k0], a_bf16[(gid + 8) * 16 + k0 + 1]),
            (a_bf16[gid * 16 + k8], a_bf16[gid * 16 + k8 + 1]),
            (a_bf16[(gid + 8) * 16 + k8], a_bf16[(gid + 8) * 16 + k8 + 1]),
        ))
        lane_b.append((
            (b_bf16[gid * 16 + k0], b_bf16[gid * 16 + k0 + 1]),
            (b_bf16[gid * 16 + k8], b_bf16[gid * 16 + k8 + 1]),
        ))

    d_out = [0.0] * 128
    for lane in range(32):
        gid = lane >> 2
        tid = lane & 3
        row0, row1 = gid, gid + 8
        col0, col1 = tid * 2, tid * 2 + 1
        for row_idx, r_lo, r_hi in ((row0, 0, 2), (row1, 1, 3)):
            for col_idx in (col0, col1):
                acc = c_init[row_idx * 8 + col_idx]
                for sub_t in range(4):
                    la = (row_idx % 8) * 4 + sub_t
                    lb = col_idx * 4 + sub_t
                    acc = f32(acc + f32(lane_a[la][r_lo][0] * lane_b[lb][0][0]))
                    acc = f32(acc + f32(lane_a[la][r_lo][1] * lane_b[lb][0][1]))
                    acc = f32(acc + f32(lane_a[la][r_hi][0] * lane_b[lb][1][0]))
                    acc = f32(acc + f32(lane_a[la][r_hi][1] * lane_b[lb][1][1]))
                d_out[row_idx * 8 + col_idx] = acc
    return d_out


# ---------------------------------------------------------------------------
# Warp-Local Norm + Fused warp_absmax S^{31}->s8 Quant, SU(2), & Cayley2x2
# ---------------------------------------------------------------------------

def warp_norm_s3_s15_s31(
    vec: Sequence[float], norm_group: int, eps: float = 1e-6
) -> List[float]:
    normed, _, _ = warp_norm_and_quant_s8_absmax(vec, norm_group, eps)
    return normed


def warp_norm_and_quant_s8_absmax(
    vec: Sequence[float], norm_group: int, eps: float = 1e-6
) -> Tuple[List[float], List[int], List[float]]:
    """Fused S^3/S^15/S^31 norm + full-7.9-bit warp_absmax s8 quant matching CUDA kernel."""
    if norm_group not in VALID_NORM_GROUPS:
        raise S116VMError(f"norm_group must be in {sorted(VALID_NORM_GROUPS)}, got {norm_group!r}")
    eps_f = _check_finite(eps, "eps")
    if eps_f <= 0.0:
        raise S116VMError(f"eps must be > 0, got {eps_f!r}")
    if len(vec) == 0 or (len(vec) % norm_group) != 0:
        raise S116VMError(f"vec len {len(vec)} must be a positive multiple of {norm_group}")

    vals = [f32(x) for x in vec]
    normed: List[float] = []
    q_s8: List[int] = []
    group_scales_div_127: List[float] = []
    eps2 = f32(eps_f * eps_f)

    for start in range(0, len(vals), norm_group):
        chunk = vals[start : start + norm_group]
        sq = 0.0
        amax = 0.0
        for x in chunk:
            sq = f32(sq + f32(x * x))
            amax = max(amax, abs(x))
        inv = f32(1.0 / math.sqrt(f32(sq + eps2)))
        y_chunk = [f32(x * inv) for x in chunk]
        norm_amax = max(f32(amax * inv), eps_f)
        q_scale = f32(127.0 / norm_amax)
        q_chunk = [cvt_rni_sat_s8(f32(y * q_scale)) for y in y_chunk]
        normed.extend(y_chunk)
        q_s8.extend(q_chunk)
        group_scales_div_127.append(f32(norm_amax / 127.0))

    return normed, q_s8, group_scales_div_127


def measure_cross_bank_bleed(vec: Sequence[float], norm_group: int, eps: float = 1e-6) -> float:
    if len(vec) < 8:
        raise S116VMError("Need at least 8 coords (2 float4 quads) to measure cross-bank bleed")
    base = warp_norm_s3_s15_s31(vec, norm_group, eps)
    perturbed = list(vec)
    perturbed[4] = f32(perturbed[4] + 3.5)
    perturbed[5] = f32(perturbed[5] - 2.25)
    after = warp_norm_s3_s15_s31(perturbed, norm_group, eps)
    return max(abs(base[i] - after[i]) for i in range(4))


def q_mul(
    p: Tuple[float, float, float, float], q: Tuple[float, float, float, float]
) -> Tuple[float, float, float, float]:
    px, py, pz, pw = (f32(c) for c in p)
    qx, qy, qz, qw = (f32(c) for c in q)
    return (
        f32(px * qx - py * qy - pz * qz - pw * qw),
        f32(px * qy + py * qx + pz * qw - pw * qz),
        f32(px * qz - py * qw + pz * qx + pw * qy),
        f32(px * qw + py * qz - pz * qy + pw * qx),
    )


def q_norm_safe(q: Tuple[float, float, float, float], eps: float = 1e-6) -> Tuple[float, float, float, float]:
    eps_f = _check_finite(eps, "eps")
    if eps_f <= 0.0:
        raise S116VMError(f"eps must be > 0, got {eps_f!r}")
    x, y, z, w = (f32(c) for c in q)
    n2 = f32(x * x + y * y + z * z + w * w)
    if n2 <= f32(eps_f * eps_f):
        return (1.0, 0.0, 0.0, 0.0)
    inv = f32(1.0 / math.sqrt(n2))
    return (f32(x * inv), f32(y * inv), f32(z * inv), f32(w * inv))


def su2_cayley_unit(w1: float, w2: float, w3: float) -> Tuple[float, float, float, float]:
    a, b, c = f32(w1), f32(w2), f32(w3)
    n2 = f32(a * a + b * b + c * c)
    inv_d = f32(1.0 / f32(1.0 + n2))
    s = f32(2.0 * inv_d)
    return (f32(f32(1.0 - n2) * inv_d), f32(s * a), f32(s * b), f32(s * c))


def cayley2x2_quad(
    x: Tuple[float, float, float, float], w: Tuple[float, float]
) -> Tuple[float, float, float, float]:
    x0, x1, x2, x3 = (f32(c) for c in x)
    w0, w1 = f32(w[0]), f32(w[1])
    w0_2 = f32(w0 * w0)
    d0 = f32(1.0 / f32(1.0 + w0_2))
    c0, s0 = f32(f32(1.0 - w0_2) * d0), f32(f32(2.0 * w0) * d0)
    w1_2 = f32(w1 * w1)
    d1 = f32(1.0 / f32(1.0 + w1_2))
    c1, s1 = f32(f32(1.0 - w1_2) * d1), f32(f32(2.0 * w1) * d1)
    return (
        f32(c0 * x0 + s0 * x1),
        f32(-s0 * x0 + c0 * x1),
        f32(c1 * x2 + s1 * x3),
        f32(-s1 * x2 + c1 * x3),
    )


def sample_argmax_256(logits: Sequence[float]) -> int:
    if len(logits) != 256:
        raise S116VMError(f"OP_SAMPLE_ARGMAX expects 256 byte logits, got {len(logits)}")
    best_val = -math.inf
    best_idx = 0
    for idx, raw in enumerate(logits):
        v = f32(raw)
        if v > best_val:
            best_val = v
            best_idx = idx
    return best_idx


# ---------------------------------------------------------------------------
# Mapped Host-to-GPU UTF-8 Byte Ring Buffer
# ---------------------------------------------------------------------------

class HostMappedByteRing:
    def __init__(self, capacity: int = 16) -> None:
        if not isinstance(capacity, int) or isinstance(capacity, bool) or capacity < 2 or (capacity & (capacity - 1)) != 0:
            raise S116VMError(f"Ring capacity must be power-of-2 >= 2, got {capacity!r}")
        self.capacity = capacity
        self.capacity_mask = capacity - 1
        self.in_bytes = bytearray(capacity)
        self.out_bytes = bytearray(capacity)
        self.in_head = 0
        self.in_tail = 0
        self.out_head = 0
        self.out_tail = 0
        self.stop_flag = 0
        self.tokens_processed = 0
        self.syndrome_errors = 0
        self.fence_log: List[str] = []

    def in_count(self) -> int:
        return (self.in_head - self.in_tail) & 0xFFFFFFFF

    def out_count(self) -> int:
        return (self.out_head - self.out_tail) & 0xFFFFFFFF

    def host_push_byte(self, byte_val: int) -> bool:
        if not isinstance(byte_val, int) or isinstance(byte_val, bool) or byte_val < 0 or byte_val > 255:
            raise S116VMError(f"UTF-8 byte out of [0, 255]: {byte_val!r}")
        if self.in_count() >= self.capacity:
            return False
        self.in_bytes[self.in_head & self.capacity_mask] = byte_val
        self.in_head = (self.in_head + 1) & 0xFFFFFFFF
        self.fence_log.append(f"host_st_release_in_head:{self.in_head}")
        return True

    def host_pop_byte(self) -> Optional[int]:
        if self.out_count() == 0:
            return None
        self.fence_log.append(f"host_ld_acquire_out_head:{self.out_head}")
        b = self.out_bytes[self.out_tail & self.capacity_mask]
        self.out_tail = (self.out_tail + 1) & 0xFFFFFFFF
        return int(b)

    def device_try_poll_byte(self) -> Tuple[str, int]:
        if self.stop_flag != 0:
            return ("stop", 0)
        if self.in_count() > 0 and self.out_count() < self.capacity:
            self.fence_log.append(f"dev_ld_acquire_in_head:{self.in_head}")
            b = int(self.in_bytes[self.in_tail & self.capacity_mask])
            return ("run", b)
        return ("idle", 0)

    def device_commit_byte(self, sampled_byte: int) -> None:
        if sampled_byte < 0 or sampled_byte > 255:
            raise S116VMError(f"Sampled byte out of [0, 255]: {sampled_byte!r}")
        if self.out_count() >= self.capacity:
            raise S116VMError("Device ring commit overflow on full output ring")
        self.out_bytes[self.out_head & self.capacity_mask] = sampled_byte
        self.out_head = (self.out_head + 1) & 0xFFFFFFFF
        self.in_tail = (self.in_tail + 1) & 0xFFFFFFFF
        self.tokens_processed += 1
        self.fence_log.append(f"dev_st_release_out_head:{self.out_head}")


# ---------------------------------------------------------------------------
# Primary Simulator: switch-Free Uniform CellOp Megakernel (S116UniformCellVM)
# ---------------------------------------------------------------------------

class S116UniformCellVM:
    """CPU reference for `uniform_cell_megakernel_sm86` (Block-H4 + 1-in-8 KV-ring)."""

    def __init__(self, n_slots: int = 4, eps: float = 1e-6) -> None:
        eps_f = _check_finite(eps, "eps")
        if eps_f <= 0.0:
            raise S116VMError(f"eps must be > 0, got {eps_f!r}")
        self.n_slots = n_slots
        self.eps = eps_f

        # Pointer-swappable specialist Block-H4 weight tiles (16 x u64 = 8 cols x 32 s8)
        self.specialist_tiles: Dict[str, Tuple[List[int], List[float]]] = {}
        for idx, name in enumerate(("scribe", "weaver", "prover")):
            blocks_u64 = [
                pack_a16_blockh4_u64([(((idx + 1) * 3 + b * 5 + j * 7) % 15) - 7 for j in range(16)])
                for b in range(16)
            ]
            col_scales = [f32(0.125 + 0.03125 * ((idx + c) % 4)) for c in range(8)]
            self.specialist_tiles[name] = (blocks_u64, col_scales)

        # Canonical s8 L2 KV-ring slots (8 x 32 s8) for branchless flags&1 1-in-8 exact copy!
        self.kv_ring_tiles: Dict[str, Tuple[List[int], List[float]]] = {}
        self.write_kv_ring_identifier("kv_lean_ring", b"Nat.add_comm")

        self.act_s8_slots: List[List[int]] = [
            [(((s + 1) * 11 + i * 5) % 31) - 15 for i in range(512)]
            for s in range(n_slots)
        ]
        self.act_f32_slots: List[List[float]] = [[0.0] * 128 for _ in range(n_slots)]
        self.act_absmax_slots: List[float] = [f32(1.0 / 127.0) for _ in range(n_slots)]
        self.s_fast: List[List[float]] = [[0.0, 0.0, 0.0, 0.0] for _ in range(32)]
        self.su2_holonomy: List[Tuple[float, float, float, float]] = [(1.0, 0.0, 0.0, 0.0)] * 32
        self.su2_ckpt_t0: List[Tuple[float, float, float, float]] = [(1.0, 0.0, 0.0, 0.0)] * 32
        self.su2_raw_omega: List[Tuple[float, float, float]] = [
            (f32(0.08 * ((l % 5) - 2)), f32(0.06 * ((l % 3) - 1)), f32(0.05 * ((l % 7) - 3)))
            for l in range(32)
        ]

    def write_kv_ring_identifier(self, ring_key: str, identifier_utf8: bytes) -> None:
        """Pack an exact UTF-8 Lean identifier into an 8x32 canonical s8 KV-ring slice."""
        if len(identifier_utf8) == 0 or len(identifier_utf8) > 32:
            raise S116VMError("KV-ring identifier must be 1..32 bytes")
        # Column 0 stores the canonical signed-shifted identifier bytes; cols 1..7 hold orthogonal keys
        kv_col_s8: List[int] = []
        for col in range(8):
            for k in range(32):
                if col == 0:
                    b = identifier_utf8[k] if k < len(identifier_utf8) else 0
                    kv_col_s8.append(b - 128 if b >= 128 else b)
                else:
                    kv_col_s8.append(1 if k == (col * 4) % 32 else 0)
        self.kv_ring_tiles[ring_key] = (kv_col_s8, [1.0] * 8)

    def execute_cell_op(self, op: S116CellOp, ring: HostMappedByteRing) -> List[int]:
        if op.in_slot < 0 or op.in_slot >= self.n_slots or op.out_slot < 0 or op.out_slot >= self.n_slots:
            raise S116VMError(f"CellOp slot out of range [0, {self.n_slots})")
        if op.norm_group not in VALID_NORM_GROUPS:
            raise S116VMError(f"Invalid CellOp norm_group: {op.norm_group!r}")
        alpha = f32(op.eigen_alpha)
        eta = f32(op.decay_eta)
        is_kv_ring = bool(op.flags & S116_CELL_IS_KV_RING)

        if is_kv_ring:
            if op.specialist_id not in self.kv_ring_tiles:
                raise S116VMError(f"Unknown kv_ring tile: {op.specialist_id!r}")
            b_col_s8, col_scales = self.kv_ring_tiles[op.specialist_id]
            h4_factor = 1.0
        else:
            if op.specialist_id not in self.specialist_tiles:
                raise S116VMError(f"Unknown specialist_id: {op.specialist_id!r}")
            blocks_u64, col_scales = self.specialist_tiles[op.specialist_id]
            fail_zero = bool(op.flags & S116_CELL_FAIL_CLOSED_ZERO)
            b_col_s8 = []
            for blk_u64 in blocks_u64:
                vals16, syn = blockh4_unpack_s8_16(blk_u64, fail_closed_zero=fail_zero)
                if syn != 0:
                    ring.syndrome_errors += 1
                b_col_s8.extend(vals16)
            h4_factor = 0.5

        d_s32 = mma_m16n8k32_s8_s32_warp_ref(self.act_s8_slots[op.in_slot], b_col_s8)
        act_scale = self.act_absmax_slots[op.in_slot]

        lane_quads_trans: List[float] = []
        for lane in range(32):
            gid = lane >> 2
            tid = lane & 3
            col0, col1 = tid * 2, tid * 2 + 1
            sc0 = f32(col_scales[col0] * h4_factor * act_scale)
            sc1 = f32(col_scales[col1] * h4_factor * act_scale)
            i0 = d_s32[gid * 8 + col0]
            i1 = d_s32[gid * 8 + col1]
            i2 = d_s32[(gid + 8) * 8 + col0]
            i3 = d_s32[(gid + 8) * 8 + col1]
            sf = self.s_fast[lane]
            y0 = f32(f32(float(i0) * sc0) + sf[0])
            y1 = f32(f32(float(i1) * sc1) + sf[1])
            y2 = f32(f32(float(i2) * sc0) + sf[2])
            y3 = f32(f32(float(i3) * sc1) + sf[3])

            self.s_fast[lane] = [
                f32(f32(eta * sf[0]) + f32(alpha * y0)),
                f32(f32(eta * sf[1]) + f32(alpha * y1)),
                f32(f32(eta * sf[2]) + f32(alpha * y2)),
                f32(f32(eta * sf[3]) + f32(alpha * y3)),
            ]

            u_cur = self.su2_holonomy[lane]
            if op.flags & S116_CELL_CKPT_SAVE:
                self.su2_ckpt_t0[lane] = u_cur
            if op.flags & S116_CELL_CKPT_ROLLBACK:
                u_cur = self.su2_ckpt_t0[lane]
            else:
                w1, w2, w3 = self.su2_raw_omega[lane]
                du = su2_cayley_unit(w1, w2, w3)
                u_cur = q_norm_safe(q_mul(u_cur, du), self.eps)
            self.su2_holonomy[lane] = u_cur
            lane_quads_trans.extend(q_mul(u_cur, (y0, y1, y2, y3)))

        normed_all, q_s8_all, group_scales = warp_norm_and_quant_s8_absmax(
            lane_quads_trans, op.norm_group, self.eps
        )
        dst = list(self.act_f32_slots[op.out_slot])
        for lane in range(32):
            gid = lane >> 2
            col0 = (lane & 3) * 2
            base = lane * 4
            dst[gid * 8 + col0] = normed_all[base + 0]
            dst[gid * 8 + col0 + 1] = normed_all[base + 1]
            dst[(gid + 8) * 8 + col0] = normed_all[base + 2]
            dst[(gid + 8) * 8 + col0 + 1] = normed_all[base + 3]
        self.act_f32_slots[op.out_slot] = dst
        self.act_s8_slots[op.out_slot][:128] = q_s8_all
        self.act_absmax_slots[op.out_slot] = group_scales[0]
        return d_s32


# ---------------------------------------------------------------------------
# Control Simulator: Multi-Opcode switch(opcode) Persistent VM
# ---------------------------------------------------------------------------

def validate_program(program: Sequence[S116Inst], n_act_slots: int, n_b_slots: int, n_c_slots: int) -> None:
    if len(program) == 0:
        raise S116VMError("VM program must be non-empty")
    has_halt = False
    for pc, inst in enumerate(program):
        if not isinstance(inst, S116Inst):
            raise S116VMError(f"Instruction at pc={pc} must be S116Inst")
        inst.pack_16b()
        if inst.opcode not in VALID_OPCODES:
            raise S116VMError(f"Unknown opcode {inst.opcode} at pc={pc}")
        op = S116Opcode(inst.opcode)
        if op == S116Opcode.OP_HALT:
            has_halt = True
        elif op in (
            S116Opcode.OP_EMBED_BYTE,
            S116Opcode.OP_WARP_NORM_S3_S15_S31,
            S116Opcode.OP_SU2_HOLONOMY_STEP,
            S116Opcode.OP_CAYLEY2X2,
        ):
            if inst.dst >= n_act_slots:
                raise S116VMError(f"dst act slot {inst.dst} >= {n_act_slots} at pc={pc}")
            if op == S116Opcode.OP_WARP_NORM_S3_S15_S31 and inst.src0 not in VALID_NORM_GROUPS:
                raise S116VMError(f"Invalid norm_group {inst.src0} at pc={pc}")
        elif op == S116Opcode.OP_SILIQUANT_A16_DEQUANT:
            if inst.dst >= n_b_slots:
                raise S116VMError(f"dst B-tile slot {inst.dst} >= {n_b_slots} at pc={pc}")
        elif op == S116Opcode.OP_MMA_TILE:
            n_tiles = inst.src0 & 0xFFFF
            if n_tiles <= 0 or inst.dst + n_tiles > n_c_slots:
                raise S116VMError(f"Invalid MMA tile range [{inst.dst}, {inst.dst + n_tiles}) vs {n_c_slots} at pc={pc}")
    if not has_halt:
        raise S116VMError("VM program must terminate with OP_HALT")


class S116MegakernelVM:
    """CPU reference for `holosphere_persistent_vm_sm86` (switch(opcode) control)."""

    def __init__(
        self,
        d_model: int = 256,
        n_act_slots: int = 4,
        n_a_slots: int = 2,
        n_b_slots: int = 2,
        n_c_slots: int = 2,
        eps: float = 1e-6,
    ) -> None:
        if d_model <= 0 or (d_model % 32) != 0:
            raise S116VMError(f"d_model must be a positive multiple of 32, got {d_model!r}")
        eps_f = _check_finite(eps, "eps")
        if eps_f <= 0.0:
            raise S116VMError(f"eps must be > 0, got {eps_f!r}")
        self.d_model = d_model
        self.n_quads = d_model // 4
        self.eps = eps_f

        self.embed_table: List[List[float]] = [
            [round_bf16(math.sin((b + 1) * 0.13 + j * 0.07) * 0.5) for j in range(d_model)]
            for b in range(256)
        ]
        self.act_slots: List[List[float]] = [[0.0] * d_model for _ in range(n_act_slots)]
        self.mma_a_tiles: List[List[float]] = [
            [round_bf16(((t * 17 + i * 3) % 11 - 5) * 0.125) for i in range(256)]
            for t in range(n_a_slots)
        ]
        self.mma_b_tiles: List[List[float]] = [[0.0] * 128 for _ in range(n_b_slots)]
        self.mma_c_tiles: List[List[float]] = [[0.0] * 128 for _ in range(n_c_slots)]
        self.su2_state: List[Tuple[float, float, float, float]] = [(1.0, 0.0, 0.0, 0.0)] * self.n_quads
        self.su2_raw_omega: List[Tuple[float, float, float]] = [
            (f32(0.05 * ((q % 5) - 2)), f32(0.04 * ((q % 3) - 1)), f32(0.03 * ((q % 7) - 3)))
            for q in range(self.n_quads)
        ]
        self.cayley_omega: List[Tuple[float, float]] = [
            (f32(0.1 * ((q % 5) - 2)), f32(-0.08 * ((q % 4) - 1.5)))
            for q in range(self.n_quads)
        ]
        self.a16_codewords: List[int] = [a16_encode_11bit((i * 137 + 42) % 2048) for i in range(16)]
        self.int4_packed: List[Tuple[int, int]] = [
            pack_int4_block_16([((i * 5 + j * 3) % 15) - 7 for j in range(16)])
            for i in range(16)
        ]
        self.quant_scales: List[float] = [f32(0.125 + 0.015625 * (i % 4)) for i in range(16)]
        self.sampled_byte: int = 0

    def _compute_byte_logits(self, act_slot_idx: int) -> List[float]:
        act = self.act_slots[act_slot_idx]
        c_bias = self.mma_c_tiles[0][0] if self.mma_c_tiles else 0.0
        logits: List[float] = []
        for b in range(256):
            row = self.embed_table[b]
            dot = 0.0
            for j in range(self.d_model):
                dot = f32(dot + f32(act[j] * row[j]))
            logits.append(f32(dot + f32(c_bias * 0.01 * ((b % 7) - 3))))
        return logits

    def step_one_byte(self, ring: HostMappedByteRing, program: Sequence[S116Inst]) -> bool:
        validate_program(program, len(self.act_slots), len(self.mma_b_tiles), len(self.mma_c_tiles))
        cmd, cur_byte = ring.device_try_poll_byte()
        if cmd != "run":
            return False

        for inst in program:
            op = S116Opcode(inst.opcode)
            if op == S116Opcode.OP_HALT:
                break
            elif op == S116Opcode.OP_EMBED_BYTE:
                self.act_slots[inst.dst] = list(self.embed_table[cur_byte])
            elif op == S116Opcode.OP_SILIQUANT_A16_DEQUANT:
                n_blocks = inst.src0
                mode_int4 = bool(inst.src1 & S116_DEQUANT_MODE_INT4)
                fail_zero = bool(inst.src1 & S116_DEQUANT_FAIL_CLOSED_ZERO)
                if n_blocks <= 0 or n_blocks > 8:
                    raise S116VMError(f"OP_SILIQUANT_A16_DEQUANT n_blocks must be in [1, 8], got {n_blocks}")
                buf = list(self.mma_b_tiles[inst.dst])
                for blk in range(n_blocks):
                    if not mode_int4:
                        deq, syn = a16_dequant_block_bf16(
                            self.a16_codewords[blk], self.quant_scales[blk], fail_closed_zero=fail_zero
                        )
                        if syn != 0:
                            ring.syndrome_errors += 1
                    else:
                        w0, w1 = self.int4_packed[blk]
                        deq = dequant_int4_block_bf16(w0, w1, self.quant_scales[blk])
                    buf[blk * 16 : (blk + 1) * 16] = deq
                self.mma_b_tiles[inst.dst] = buf
            elif op == S116Opcode.OP_MMA_TILE:
                n_tiles = inst.src0 & 0xFFFF
                acc_flag = bool(inst.src1 & 1)
                for t in range(n_tiles):
                    c_init = self.mma_c_tiles[inst.dst + t] if acc_flag else None
                    self.mma_c_tiles[inst.dst + t] = mma_m16n8k16_bf16_f32_warp_ref(
                        self.mma_a_tiles[t], self.mma_b_tiles[t], c_init
                    )
            elif op == S116Opcode.OP_WARP_NORM_S3_S15_S31:
                self.act_slots[inst.dst] = warp_norm_s3_s15_s31(
                    self.act_slots[inst.dst], inst.src0, self.eps
                )
            elif op == S116Opcode.OP_SU2_HOLONOMY_STEP:
                act = self.act_slots[inst.dst]
                out_act: List[float] = []
                for q in range(self.n_quads):
                    w1, w2, w3 = self.su2_raw_omega[q]
                    du = su2_cayley_unit(w1, w2, w3)
                    u_next = q_norm_safe(q_mul(self.su2_state[q], du), self.eps)
                    self.su2_state[q] = u_next
                    v = (act[q * 4], act[q * 4 + 1], act[q * 4 + 2], act[q * 4 + 3])
                    out_act.extend(q_mul(u_next, v))
                self.act_slots[inst.dst] = out_act
            elif op == S116Opcode.OP_CAYLEY2X2:
                act = self.act_slots[inst.dst]
                out_act = []
                for q in range(self.n_quads):
                    v = (act[q * 4], act[q * 4 + 1], act[q * 4 + 2], act[q * 4 + 3])
                    out_act.extend(cayley2x2_quad(v, self.cayley_omega[q]))
                self.act_slots[inst.dst] = out_act
            elif op == S116Opcode.OP_SAMPLE_ARGMAX:
                logits = self._compute_byte_logits(inst.src0)
                self.sampled_byte = sample_argmax_256(logits)
            elif op == S116Opcode.OP_RING_COMMIT:
                ring.device_commit_byte(self.sampled_byte)

        return True


# ---------------------------------------------------------------------------
# GA104M On-Chip SRAM / L2 Residency Budget Calculator (H16c)
# ---------------------------------------------------------------------------

def compute_ga104m_residency_budget(
    d_model: int = 256,
    d_ff: int = 384,
    l_unique: int = 4,
    vocab_bytes: int = 256,
    kv_seq_len: int = 512,
) -> Dict[str, Any]:
    if d_model <= 0 or d_ff <= 0 or l_unique <= 0 or vocab_bytes <= 0 or kv_seq_len <= 0:
        raise S116VMError("All architecture dimensions must be positive integers")
    if (d_model % 4) != 0:
        raise S116VMError(f"d_model must be divisible by 4, got {d_model}")

    attn_params = l_unique * 4 * d_model * d_model
    holonomy_params = l_unique * (d_model * (3 * d_model // 4) + d_model * (d_model // 2))
    ffn_params = l_unique * 3 * d_model * d_ff
    embed_params = vocab_bytes * d_model
    total_params = attn_params + holonomy_params + ffn_params + embed_params

    mib = float(1024 * 1024)
    bf16_mib = (total_params * 2.0) / mib
    int4_4p5bpp_mib = (total_params * 4.5 / 8.0) / mib
    a16_2p0bpp_mib = (total_params * 2.0 / 8.0) / mib
    kv_bf16_mib = (l_unique * 2 * kv_seq_len * d_model * 2.0) / mib

    smem_total_mib = (GA104M_SPECS["num_sms"] * GA104M_SPECS["smem_kib_per_sm"]) / 1024.0
    rf_total_mib = (GA104M_SPECS["num_sms"] * GA104M_SPECS["rf_kib_per_sm"]) / 1024.0
    l2_mib = float(GA104M_SPECS["l2_mib"])
    total_onchip_sram_mib = l2_mib + smem_total_mib + rf_total_mib

    return {
        "total_unique_params": total_params,
        "bf16_mib": round(bf16_mib, 6),
        "int4_4p5bpp_mib": round(int4_4p5bpp_mib, 6),
        "a16_2p0bpp_mib": round(a16_2p0bpp_mib, 6),
        "kv_bf16_mib": round(kv_bf16_mib, 6),
        "l2_mib": l2_mib,
        "smem_total_mib": round(smem_total_mib, 6),
        "rf_total_mib": round(rf_total_mib, 6),
        "total_onchip_sram_mib": round(total_onchip_sram_mib, 6),
        "int4_fits_l2": int4_4p5bpp_mib < l2_mib,
        "a16_fits_l2": a16_2p0bpp_mib < l2_mib,
        "int4_plus_kv_fits_l2": (int4_4p5bpp_mib + kv_bf16_mib) < l2_mib,
        "super_hbm_threshold_gb_s": float(GA104M_SPECS["gddr6_triad_gb_s"]),
    }


# ---------------------------------------------------------------------------
# Fail-Closed JSON & ptxas Zero-Spill Receipt Certifier (R1-R5)
# ---------------------------------------------------------------------------

def _reject_duplicate_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise S116VMError(f"Duplicate JSON key detected: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite_constant(token: str) -> Any:
    raise S116VMError(f"Non-finite JSON constant forbidden: {token!r}")


def load_strict_json(path: Path) -> Dict[str, Any]:
    if path.is_symlink() or not path.is_file():
        raise S116VMError(f"Path must be a regular non-symlink file: {path.name}")
    raw = path.read_bytes()
    if b"\r" in raw:
        raise S116VMError(f"CRLF forbidden in strict JSON artifact: {path.name}")
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_nonfinite_constant,
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise S116VMError(f"Malformed strict JSON in {path.name}: {exc}") from exc
    if not isinstance(obj, dict):
        raise S116VMError(f"Top-level JSON must be an object in {path.name}")
    return obj


def sha256_file(path: Path) -> str:
    if path.is_symlink() or not path.is_file():
        raise S116VMError(f"Cannot hash symlink or non-file: {path.name}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_ptxas_receipt(receipt_path: Path, cu_path: Path) -> Dict[str, Any]:
    data = load_strict_json(receipt_path)
    actual_cu_sha = sha256_file(cu_path)
    try:
        schema = data["schema"]
        arch = data["arch"]
        recorded_sha = data["source_sha256"]
        kernels = data["kernels"]
        sass_counts = data["sass_instruction_counts"]
    except (KeyError, TypeError) as exc:
        raise S116VMError(f"Missing required field in ptxas receipt: {exc}") from exc

    if schema != "s116_ptxas_zero_spill_receipt_v1":
        raise S116VMError(f"Unexpected receipt schema: {schema!r}")
    if arch != "sm_86":
        raise S116VMError(f"Expected arch sm_86, got {arch!r}")
    if recorded_sha != actual_cu_sha:
        raise S116VMError("source_sha256 in ptxas receipt does not match holosphere_megakernel_sm86.cu")
    if not isinstance(kernels, list) or len(kernels) < len(REQUIRED_SM86_KERNELS):
        raise S116VMError("ptxas receipt kernel list is incomplete")
    if not isinstance(sass_counts, dict):
        raise S116VMError("sass_instruction_counts must be an object")

    regs_by_short: Dict[str, int] = {}
    for k in kernels:
        try:
            name = k["name"]
            regs = k["registers"]
            stack_b = k["stack_frame_bytes"]
            spill_st = k["spill_stores_bytes"]
            spill_ld = k["spill_loads_bytes"]
        except (KeyError, TypeError) as exc:
            raise S116VMError(f"Malformed kernel entry in ptxas receipt: {exc}") from exc
        if not isinstance(name, str) or not name:
            raise S116VMError("Kernel name must be a non-empty string")
        for label, val in (
            ("registers", regs),
            ("stack_frame_bytes", stack_b),
            ("spill_stores_bytes", spill_st),
            ("spill_loads_bytes", spill_ld),
        ):
            if not isinstance(val, int) or isinstance(val, bool) or val < 0:
                raise S116VMError(f"Invalid integer {label}={val!r} on kernel {name}")
        if regs == 0 or regs > 255:
            raise S116VMError(f"Out-of-range register count {regs} on kernel {name}")
        if stack_b != 0 or spill_st != 0 or spill_ld != 0:
            raise S116VMError(
                f"ZERO-SPILL GATE VIOLATED on {name}: stack={stack_b}B, spill_st={spill_st}B, spill_ld={spill_ld}B"
            )
        for req in REQUIRED_SM86_KERNELS:
            if req in name:
                regs_by_short[req] = int(regs)

    for req_kernel in REQUIRED_SM86_KERNELS:
        if req_kernel not in regs_by_short:
            raise S116VMError(f"Required sm_86 kernel missing from ptxas receipt: {req_kernel}")

    for mnemonic in REQUIRED_SASS_MNEMONICS:
        cnt = sass_counts.get(mnemonic)
        if not isinstance(cnt, int) or isinstance(cnt, bool) or cnt <= 0:
            raise S116VMError(f"Required SASS instruction {mnemonic} missing or zero count: {cnt!r}")

    cell_regs = regs_by_short["uniform_cell_megakernel_sm86"]
    vm_regs = regs_by_short["holosphere_persistent_vm_sm86"]
    envelope_reduction_pct = round((vm_regs - cell_regs) / float(vm_regs) * 100.0, 2)

    return {
        "verified": True,
        "source_sha256": actual_cu_sha,
        "kernel_count": len(kernels),
        "uniform_cell_registers": cell_regs,
        "switch_vm_registers": vm_regs,
        "fixed_envelope_register_reduction_pct": envelope_reduction_pct,
        "max_registers": max(int(k["registers"]) for k in kernels),
        "total_spill_bytes": 0,
        "sass_instruction_counts": {m: int(sass_counts[m]) for m in REQUIRED_SASS_MNEMONICS},
    }


def build_default_vm_program(norm_group: int = 4, use_int4: bool = False) -> List[S116Inst]:
    dequant_flags = (S116_DEQUANT_MODE_INT4 if use_int4 else 0) | S116_DEQUANT_FAIL_CLOSED_ZERO
    return [
        S116Inst(S116Opcode.OP_EMBED_BYTE, dst=0, src0=0, src1=S116_FLAG_GRID_BARRIER),
        S116Inst(S116Opcode.OP_SILIQUANT_A16_DEQUANT, dst=0, src0=8, src1=dequant_flags | S116_FLAG_GRID_BARRIER),
        S116Inst(S116Opcode.OP_MMA_TILE, dst=0, src0=1, src1=S116_FLAG_GRID_BARRIER),
        S116Inst(S116Opcode.OP_WARP_NORM_S3_S15_S31, dst=0, src0=norm_group, src1=0),
        S116Inst(S116Opcode.OP_SU2_HOLONOMY_STEP, dst=0, src0=0, src1=0),
        S116Inst(S116Opcode.OP_CAYLEY2X2, dst=0, src0=0, src1=S116_FLAG_GRID_BARRIER),
        S116Inst(S116Opcode.OP_SAMPLE_ARGMAX, dst=0, src0=0, src1=S116_FLAG_GRID_BARRIER),
        S116Inst(S116Opcode.OP_RING_COMMIT, dst=0, src0=0, src1=0),
        S116Inst(S116Opcode.OP_HALT, dst=0, src0=0, src1=0),
    ]


def run_deterministic_preflight_summary(track_dir: Path) -> Dict[str, Any]:
    vm = S116MegakernelVM(d_model=256)
    ring = HostMappedByteRing(capacity=8)
    prog_a16 = build_default_vm_program(norm_group=4, use_int4=False)
    prog_int4 = build_default_vm_program(norm_group=16, use_int4=True)

    payload = b"HoloSphere-sm86!"
    outputs: List[int] = []
    for idx, b in enumerate(payload):
        if not ring.host_push_byte(b):
            raise S116VMError("Unexpected ring push backpressure in serial loop")
        prog = prog_a16 if (idx % 2 == 0) else prog_int4
        if not vm.step_one_byte(ring, prog):
            raise S116VMError("VM failed to step pushed byte")
        out_b = ring.host_pop_byte()
        if out_b is None:
            raise S116VMError("Expected committed output byte after OP_RING_COMMIT")
        outputs.append(out_b)

    # Run switch-free Uniform CellOp VM across scribe -> weaver -> prover + 1-in-8 KV-ring + 16 B rollback
    cell_vm = S116UniformCellVM(n_slots=4)
    cell_ring = HostMappedByteRing(capacity=8)
    cell_vm.execute_cell_op(
        S116CellOp("scribe", 0, 1, norm_group=4, flags=S116_CELL_CKPT_SAVE | S116_CELL_FAIL_CLOSED_ZERO), cell_ring
    )
    ckpt_snapshot = list(cell_vm.su2_ckpt_t0)
    cell_vm.execute_cell_op(
        S116CellOp("weaver", 1, 2, norm_group=16, flags=S116_CELL_FAIL_CLOSED_ZERO), cell_ring
    )
    cell_vm.execute_cell_op(
        S116CellOp("kv_lean_ring", 2, 3, norm_group=32, flags=S116_CELL_IS_KV_RING | S116_CELL_CKPT_ROLLBACK),
        cell_ring,
    )
    rollback_exact = cell_vm.su2_holonomy == ckpt_snapshot

    budget = compute_ga104m_residency_budget()
    ptxas_summary = verify_ptxas_receipt(
        track_dir / "ptxas_s116_zero_spill_receipt.json",
        track_dir / "holosphere_megakernel_sm86.cu",
    )

    bleed_s3 = measure_cross_bank_bleed(vm.act_slots[0], norm_group=4)
    bleed_s15 = measure_cross_bank_bleed(vm.act_slots[0], norm_group=16)

    result = {
        "schema": "s116_cpu_preflight_summary_v3",
        "tokens_streamed": ring.tokens_processed,
        "output_bytes": outputs,
        "syndrome_errors": ring.syndrome_errors + cell_ring.syndrome_errors,
        "cellop_16b_rollback_exact": rollback_exact,
        "bleed_s3": bleed_s3,
        "bleed_s15_gt_zero": bleed_s15 > 0.0,
        "ga104m_budget": budget,
        "ptxas_verified": ptxas_summary,
    }
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":")).encode("utf-8")
    result["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    return result


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S116 CPU reference VM & ptxas certifier")
    parser.add_argument("--check", action="store_true", help="Verify ptxas receipt & run deterministic VM preflight")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    args = parser.parse_args(argv)

    track_dir = Path(__file__).resolve().parent
    if args.check:
        summary = run_deterministic_preflight_summary(track_dir)
        if args.json:
            sys.stdout.write(json.dumps(summary, sort_keys=True, indent=2) + "\n")
        else:
            p = summary["ptxas_verified"]
            sys.stdout.write(
                f"S116_PREFLIGHT_OK tokens={summary['tokens_streamed']} "
                f"kernels={p['kernel_count']} spills={p['total_spill_bytes']}B "
                f"cell_regs={p['uniform_cell_registers']} switch_regs={p['switch_vm_registers']} "
                f"env_delta={p['fixed_envelope_register_reduction_pct']}% "
                f"rollback={summary['cellop_16b_rollback_exact']} "
                f"payload_sha256={summary['payload_sha256']}\n"
            )
        return 0

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
