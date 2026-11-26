#!/usr/bin/env python3
"""
Track S116 (`PREREG-S116` + `silikernels#2` Piece 2):
Step-0 Extended Hamming `[16, 11, 4]` Block-H4 STE Quantizer (`SiliquantA16BlockH4STE`),
Exact `uint64_t` `A_16` Exporter, 4-Lane 2-Shuffle Syndrome Verifier, and `LinearA16BlockH4STE`.

Bit-exact parity with:
  - `hf_reference_sm86_a16_blockh4.cu:142` (`0.5f * __half2float(scale)`)
  - `holosphere_megakernel_sm86.cu:281-330` (`a16_syndrome_u16`, `blockh4_syndrome_2shfl`,
    `blockh4_group_to_packed_s8`, `mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32`)

Works both with PyTorch (`SiliquantA16BlockH4STE`, `LinearA16BlockH4STE`) and in pure Python
stdlib (`torch=None`) for zero-dependency R4/R5 verification.
Zero bare `assert`s, zero unseeded RNG, zero host-path leaks, WEIGHTS = 0.
"""
from __future__ import annotations

import hashlib
import json
import math
import struct
from typing import Any, Sequence

try:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    HAS_TORCH = True
except ImportError:
    torch = None  # type: ignore[assignment]
    nn = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    HAS_TORCH = False


# ---------------------------------------------------------------------------
# Locked Algebraic & Extended Hamming [16, 11, 4] Constants
# ---------------------------------------------------------------------------

H4_ROWS: tuple[tuple[int, int, int, int], ...] = (
    (1, 1, 1, 1),
    (1, -1, 1, -1),
    (1, 1, -1, -1),
    (1, -1, -1, 1),
)

DATA_POS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
PARITY_POS: tuple[int, ...] = (1, 2, 4, 8)
MASKS_P: dict[int, tuple[int, ...]] = {
    1: (3, 5, 7, 9, 11, 13, 15),        # 0xAAAA excluding bit 1
    2: (3, 6, 7, 10, 11, 14, 15),       # 0xCCCC excluding bit 2
    4: (5, 6, 7, 12, 13, 14, 15),       # 0xF0F0 excluding bit 4
    8: (9, 10, 11, 12, 13, 14, 15),     # 0xFF00 excluding bit 8
}

A16_BLOCK_SIZE = 16
SCALE_GROUP_SIZE = 32
FP16_MAX = 65504.0
AMAX_MIN = 1e-6
AMAX_MAX = FP16_MAX * 7.5  # 491,280.0 -> guarantees finite scale_fp16 <= 65504.0


class S116A16Error(Exception):
    """Fail-closed typed error for Track S116 A_16 Block-H4 STE and exporter invariants."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S116A16Error(code, message)


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib IEEE FP16/FP32 & Extended Hamming [16, 11, 4] Primitives
# ---------------------------------------------------------------------------

def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", float(x)))[0]


def round_fp16(x: float) -> float:
    """Exact IEEE-754 binary16 round-to-nearest-even matching torch.float16 / __half."""
    require_ok(math.isfinite(x), "NON_FINITE_FP16", f"non-finite FP16 input: {x!r}")
    clamped = max(-FP16_MAX, min(FP16_MAX, float(x)))
    return struct.unpack("<e", struct.pack("<e", clamped))[0]


def fp16_to_u16(x: float) -> int:
    val = round_fp16(x)
    return struct.unpack("<H", struct.pack("<e", val))[0]


def u16_to_fp16(bits: int) -> float:
    require_ok(0 <= bits <= 0xFFFF, "BAD_FP16_U16", str(bits))
    return struct.unpack("<e", struct.pack("<H", bits))[0]


def a16_syndrome_u16(odd_mask: int) -> int:
    """Exact 5-bit Extended Hamming [16, 11, 4] syndrome matching CUDA a16_parity_check_16."""
    m = odd_mask & 0xFFFF
    p0 = (m & 0xFFFF).bit_count() & 1
    s0 = (m & 0xAAAA).bit_count() & 1
    s1 = (m & 0xCCCC).bit_count() & 1
    s2 = (m & 0xF0F0).bit_count() & 1
    s3 = (m & 0xFF00).bit_count() & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def blockh4_syndrome_u64(w64: int) -> int:
    """Full 64-bit A_16 word 5-bit syndrome over the 16 nibble LSBs."""
    require_ok(0 <= w64 < (1 << 64), "BAD_U64", f"value out of uint64 range: {w64}")
    odd = 0
    for j in range(16):
        odd |= ((w64 >> (j * 4)) & 1) << j
    return a16_syndrome_u16(odd)


def blockh4_syndrome_4lane_2shfl(w64: int) -> tuple[int, int, int, int]:
    """
    Exact pure-Python mirror of CUDA `blockh4_syndrome_2shfl` (holosphere_megakernel_sm86.cu:292-301):
      - Lane `tid` in 0..3 holds 16-bit slice `(w64 >> (tid * 16)) & 0xFFFF` (4 nibbles).
      - Extracts 4 LSB bits into `odd[tid] = p4 << (tid * 4)`.
      - Performs 2 warp XOR-shuffles (`mask=1`, then `mask=2`) to reduce all 16 odd bits.
      - Evaluates `a16_syndrome_u16` independently on all 4 lanes.
    """
    require_ok(0 <= w64 < (1 << 64), "BAD_U64", f"value out of uint64 range: {w64}")
    odd = [0, 0, 0, 0]
    for tid in range(4):
        nibs16 = (w64 >> (tid * 16)) & 0xFFFF
        p4 = (
            ((nibs16 >> 0) & 1)
            | (((nibs16 >> 4) & 1) << 1)
            | (((nibs16 >> 8) & 1) << 2)
            | (((nibs16 >> 12) & 1) << 3)
        )
        odd[tid] = p4 << (tid * 4)
    # Shuffle 1: __shfl_xor_sync(0xffffffff, odd, 1)
    shfl1 = [odd[t] | odd[t ^ 1] for t in range(4)]
    # Shuffle 2: __shfl_xor_sync(0xffffffff, odd, 2)
    shfl2 = [shfl1[t] | shfl1[t ^ 2] for t in range(4)]
    return (
        a16_syndrome_u16(shfl2[0]),
        a16_syndrome_u16(shfl2[1]),
        a16_syndrome_u16(shfl2[2]),
        a16_syndrome_u16(shfl2[3]),
    )


def snap_nibble_to_lsb_scalar(u_p: float, c_p: int, req_lsb: int) -> int:
    """Flip LSB of rounded signed int4 nibble c_p in [-8, +7] toward continuous u_p."""
    require_ok(-8 <= c_p <= 7, "NIBBLE_OOB", f"c_p={c_p} outside [-8, +7]")
    require_ok(req_lsb in (0, 1), "BAD_REQ_LSB", str(req_lsb))
    if (c_p & 1) == req_lsb:
        return c_p
    step = 1 if u_p >= float(c_p) else -1
    if c_p == 7 and step > 0:
        step = -1
    elif c_p == -8 and step < 0:
        step = 1
    out = c_p + step
    require_ok(-8 <= out <= 7 and (out & 1) == req_lsb, "SNAP_INVARIANT_FAIL", f"out={out}")
    return out


def pack_nibbles16_to_u64(c16: Sequence[int], *, verify_syndrome: bool = True) -> int:
    """Pack 16 signed int4 nibbles in [-8, +7] into one uint64_t A_16 word."""
    require_ok(len(c16) == 16, "BAD_NIBBLE_LEN", f"expected 16 nibbles, got {len(c16)}")
    w64 = 0
    for j, val in enumerate(c16):
        iv = int(val)
        require_ok(-8 <= iv <= 7, "NIBBLE_OOB", f"index {j}: {iv} not in [-8, +7]")
        w64 |= (iv & 0xF) << (j * 4)
    if verify_syndrome:
        lanes = blockh4_syndrome_4lane_2shfl(w64)
        require_ok(
            lanes == (0, 0, 0, 0) and blockh4_syndrome_u64(w64) == 0,
            "NONZERO_SYNDROME_EXPORT",
            f"exported uint64_t has non-zero syndrome lanes={lanes}",
        )
    return w64


def unpack_a16_blockh4_u64_to_int8(w64: int, *, fail_closed_zero: bool = True) -> tuple[list[int], int]:
    """
    Unpack one uint64_t A_16 word via 4-lane 2-shuffle syndrome check + 4-point Sylvester H_4 butterfly.
    Matches `hf_reference_sm86_a16_blockh4.cu:118-135` and `holosphere_megakernel_sm86.cu:314-330`.
    Returns (r_int8[16] with each entry strictly in [-32, +30] <= 127, syndrome).
    """
    lanes = blockh4_syndrome_4lane_2shfl(w64)
    syn = lanes[0]
    require_ok(lanes == (syn, syn, syn, syn), "SHFL_LANE_DISAGREE", f"lanes={lanes}")
    if syn != 0 and fail_closed_zero:
        return [0] * 16, syn
    out: list[int] = []
    for g in range(4):
        nibs16 = (w64 >> (g * 16)) & 0xFFFF
        c = []
        for k in range(4):
            raw = (nibs16 >> (k * 4)) & 0xF
            c.append(raw - 16 if raw >= 8 else raw)
        s01 = c[0] + c[1]
        d01 = c[0] - c[1]
        s23 = c[2] + c[3]
        d23 = c[2] - c[3]
        r_vals = (s01 + s23, d01 + d23, s01 - s23, d01 - d23)
        for rv in r_vals:
            require_ok(-128 <= rv <= 127, "INT8_OVERFLOW", f"butterfly output {rv} outside int8")
            out.append(rv)
    return out, syn


def dequant_a16_blockh4_matrix_stdlib(
    packed_u64: Sequence[Sequence[int]],
    scales_fp16: Sequence[Sequence[float]],
    *,
    apply_half_factor: bool = True,
    fail_closed_zero: bool = True,
) -> tuple[list[list[float]], int]:
    """
    Exact hardware-mirror dequantization matching `hf_reference_sm86_a16_blockh4.cu:142`:
      w_dequant = (0.5f * fp32(scale_fp16)) * r_int8
    Returns (w_dequant[out_dim][in_dim], total_syndrome_errors).
    """
    out_dim = len(packed_u64)
    require_ok(out_dim > 0 and len(scales_fp16) == out_dim, "DEQUANT_SHAPE", "row count mismatch")
    n_blk16 = len(packed_u64[0])
    require_ok(n_blk16 > 0 and (n_blk16 % 2 == 0), "DEQUANT_BLK16", f"n_blk16={n_blk16} must be positive even")
    n_grp32 = n_blk16 // 2
    factor = 0.5 if apply_half_factor else 1.0
    w_out: list[list[float]] = []
    err_count = 0
    for r in range(out_dim):
        require_ok(len(packed_u64[r]) == n_blk16, "RAGGED_PACKED", f"row {r}")
        require_ok(len(scales_fp16[r]) == n_grp32, "RAGGED_SCALES", f"row {r}")
        row_f: list[float] = []
        for b in range(n_blk16):
            r_int8, syn = unpack_a16_blockh4_u64_to_int8(packed_u64[r][b], fail_closed_zero=fail_closed_zero)
            if syn != 0:
                err_count += 1
            sc = f32(round_fp16(scales_fp16[r][b >> 1]))
            eff_sc = f32(factor * sc)
            for rv in r_int8:
                row_f.append(f32(float(rv) * eff_sc))
        w_out.append(row_f)
    return w_out, err_count


def emulate_imma_m16n8k32_gemm_stdlib(
    x_int8: Sequence[Sequence[int]],
    x_scales: Sequence[float],
    packed_u64: Sequence[Sequence[int]],
    scales_fp16: Sequence[Sequence[float]],
    *,
    apply_half_factor: bool = True,
    fail_closed_zero: bool = True,
) -> tuple[list[list[float]], int]:
    """
    Bit-exact INT8 Tensor Core `mma.sync.m16n8k32` / `dp4a.s32.s32` dot-product emulator:
      - Unpacks each `32`-weight group (`2 x uint64_t`) into `r_int8[32]` via H_4 butterfly.
      - Accumulates exact `int32` inner product `sum_{k=0..31} x_int8[m, k] * r_int8[n, k]` per K=32 tile.
      - Applies exact epilogue scale `(0.5 * fp32(scale_fp16[n, g32]) * x_scales[m])`.
    Returns (y_f32[M][N], syndrome_errors).
    """
    m_dim = len(x_int8)
    n_dim = len(packed_u64)
    require_ok(m_dim > 0 and n_dim > 0 and len(x_scales) == m_dim, "GEMM_SHAPE", "bad M/N dims")
    n_blk16 = len(packed_u64[0])
    require_ok(n_blk16 > 0 and n_blk16 % 2 == 0, "GEMM_K_DIV32", "K must be divisible by 32")
    k_dim = n_blk16 * 16
    n_grp32 = k_dim // 32
    factor = 0.5 if apply_half_factor else 1.0

    # Pre-unpack weights to int8 tiles + count syndrome faults once
    w_s8_tiles: list[list[list[int]]] = []
    syn_errors = 0
    for n in range(n_dim):
        tiles_n: list[list[int]] = []
        for g32 in range(n_grp32):
            r_lo, syn_lo = unpack_a16_blockh4_u64_to_int8(packed_u64[n][2 * g32], fail_closed_zero=fail_closed_zero)
            r_hi, syn_hi = unpack_a16_blockh4_u64_to_int8(packed_u64[n][2 * g32 + 1], fail_closed_zero=fail_closed_zero)
            if syn_lo != 0:
                syn_errors += 1
            if syn_hi != 0:
                syn_errors += 1
            tiles_n.append(r_lo + r_hi)
        w_s8_tiles.append(tiles_n)

    y_out: list[list[float]] = []
    for m in range(m_dim):
        require_ok(len(x_int8[m]) == k_dim, "GEMM_X_K", f"row {m} len != {k_dim}")
        x_sc = f32(x_scales[m])
        row_y: list[float] = []
        for n in range(n_dim):
            acc = 0.0
            for g32 in range(n_grp32):
                k0 = g32 * 32
                idot = 0
                w_tile = w_s8_tiles[n][g32]
                x_row = x_int8[m]
                for kk in range(32):
                    idot += int(x_row[k0 + kk]) * int(w_tile[kk])
                w_sc = f32(round_fp16(scales_fp16[n][g32]))
                eff = f32(factor * w_sc * x_sc)
                acc = f32(acc + f32(float(idot) * eff))
            row_y.append(acc)
        y_out.append(row_y)
    return y_out, syn_errors


def _py_round_half_to_even(x: float) -> int:
    """Exact round-to-nearest-even matching PyTorch `torch.round`."""
    return int(round(x))


def quantize_and_pack_a16_blockh4_stdlib(w_2d: Sequence[Sequence[float]]) -> dict[str, Any]:
    """
    Pure-stdlib bit-exact mirror of `SiliquantA16BlockH4STE.forward` + `uint64_t` exporter:
      1. `u_raw = 0.5 * (w_blocks32 @ H4)`
      2. Group FP16 scale per 32 weights (`clamp(amax, 1e-6, 65504*7.5) / 7.5` -> FP16)
      3. Nearest-codeword LSB nibble snap across `MASKS_P` + overall parity bit `0`
      4. `r_int8 = c_valid @ H4` (exact signed int8 in [-32, +30])
      5. CRITICAL `0.5 *` FIX: `w_quant = 0.5 * r_int8 * scale`
      6. Exact `uint64_t` export + 4-lane 2-shuffle `syndrome == 0u` verification
    """
    out_dim = len(w_2d)
    require_ok(out_dim > 0, "EMPTY_WEIGHT", "w_2d must be non-empty")
    in_dim = len(w_2d[0])
    require_ok(in_dim > 0 and (in_dim % SCALE_GROUP_SIZE == 0), "IN_DIM_DIV32", f"in_dim={in_dim} must be divisible by 32")

    packed_u64: list[list[int]] = []
    scales_fp16: list[list[float]] = []
    w_quant: list[list[float]] = []
    r_int8_all: list[list[int]] = []
    total_blocks = 0

    for row in w_2d:
        require_ok(len(row) == in_dim, "RAGGED_WEIGHT", "all rows must have length in_dim")
        for v in row:
            require_ok(math.isfinite(float(v)), "NON_FINITE_WEIGHT", f"NaN/Inf forbidden: {v!r}")

        row_u64: list[int] = []
        row_sc: list[float] = []
        row_wq: list[float] = []
        row_r8: list[int] = []

        for g32 in range(in_dim // 32):
            base32 = g32 * 32
            # 1. u_raw = 0.5 * (w_blocks32 @ H4)
            u_raw32: list[float] = []
            for blk4 in range(8):
                b0 = base32 + blk4 * 4
                w0, w1, w2, w3 = (f32(row[b0]), f32(row[b0 + 1]), f32(row[b0 + 2]), f32(row[b0 + 3]))
                for h_row in H4_ROWS:
                    dot = f32(h_row[0] * w0 + h_row[1] * w1 + h_row[2] * w2 + h_row[3] * w3)
                    u_raw32.append(f32(0.5 * dot))

            # 2. Group FP16 scale per 32 weights
            amax = max(abs(x) for x in u_raw32)
            amax_clamped = max(AMAX_MIN, min(AMAX_MAX, amax))
            scale_h = round_fp16(amax_clamped / 7.5)
            scale = f32(scale_h)
            row_sc.append(scale_h)

            # 3-6. Two 16-weight A_16 blocks per 32-weight group
            for half_i in range(2):
                u16 = [f32(u_raw32[half_i * 16 + j] / scale) for j in range(16)]
                c16 = [max(-8, min(7, _py_round_half_to_even(u))) for u in u16]

                # Power-of-2 Hamming parity positions 1, 2, 4, 8
                for p in PARITY_POS:
                    req_p = 0
                    for idx in MASKS_P[p]:
                        req_p ^= (c16[idx] & 1)
                    c16[p] = snap_nibble_to_lsb_scalar(u16[p], c16[p], req_p)

                # Position 0: overall even parity over 1..15
                req_0 = 0
                for j in range(1, 16):
                    req_0 ^= (c16[j] & 1)
                c16[0] = snap_nibble_to_lsb_scalar(u16[0], c16[0], req_0)

                w64 = pack_nibbles16_to_u64(c16, verify_syndrome=True)
                row_u64.append(w64)
                total_blocks += 1

                # Exact integer H4 butterfly + CRITICAL 0.5 * scale reconstruction
                r_int8_16, syn = unpack_a16_blockh4_u64_to_int8(w64, fail_closed_zero=True)
                require_ok(syn == 0, "INTERNAL_SYN_FAIL", f"syn={syn}")
                row_r8.extend(r_int8_16)
                eff_sc = f32(0.5 * scale)
                for rv in r_int8_16:
                    row_wq.append(f32(float(rv) * eff_sc))

        packed_u64.append(row_u64)
        scales_fp16.append(row_sc)
        w_quant.append(row_wq)
        r_int8_all.append(row_r8)

    return {
        "out_dim": out_dim,
        "in_dim": in_dim,
        "total_a16_blocks": total_blocks,
        "syndrome_errors": 0,
        "packed_u64": packed_u64,
        "scales_fp16": scales_fp16,
        "r_int8": r_int8_all,
        "w_quant": w_quant,
    }


# ---------------------------------------------------------------------------
# 2. PyTorch Step-0 Extended Hamming [16, 11, 4] STE & LinearA16BlockH4STE
# ---------------------------------------------------------------------------

if HAS_TORCH:
    H4_TENSOR = torch.tensor(
        [
            [1.0, 1.0, 1.0, 1.0],
            [1.0, -1.0, 1.0, -1.0],
            [1.0, 1.0, -1.0, -1.0],
            [1.0, -1.0, -1.0, 1.0],
        ],
        dtype=torch.float32,
    )


    def snap_nibble_to_lsb(u_p: torch.Tensor, c_p: torch.Tensor, req_lsb: torch.Tensor) -> torch.Tensor:
        """Flip LSB of rounded int4 nibble c_p in [-8, +7] toward continuous u_p (clamped)."""
        cur_lsb = c_p.to(torch.int32) & 1
        mismatch = cur_lsb != req_lsb
        step = torch.where(u_p >= c_p, torch.ones_like(c_p), -torch.ones_like(c_p))
        step = torch.where((c_p == 7.0) & (step > 0), -torch.ones_like(c_p), step)
        step = torch.where((c_p == -8.0) & (step < 0), torch.ones_like(c_p), step)
        return torch.where(mismatch, c_p + step, c_p)


    def _quantize_a16_blockh4_components(
        w_fp32: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """
        Core forward math shared by `SiliquantA16BlockH4STE` and `pack_a16_blockh4_uint64`:
          Returns `(c_valid_i8 [Out, In//16, 16], scale_fp16 [Out, In//32], r_int8 [Out, In], w_quant [Out, In])`.
        """
        require_ok(w_fp32.ndim == 2, "BAD_WEIGHT_NDIM", f"expected 2D [Out, In], got {tuple(w_fp32.shape)}")
        out_dim, in_dim = int(w_fp32.shape[0]), int(w_fp32.shape[1])
        require_ok(
            out_dim > 0 and in_dim > 0 and (in_dim % SCALE_GROUP_SIZE == 0),
            "IN_DIM_DIV32",
            f"weight shape {(out_dim, in_dim)} requires In > 0 and In % 32 == 0",
        )
        wf = w_fp32.to(torch.float32)
        require_ok(bool(torch.isfinite(wf).all().item()), "NON_FINITE_WEIGHT", "NaN/Inf forbidden in weight tensor")

        h4_dev = H4_TENSOR.to(device=wf.device, dtype=torch.float32)

        # 1. Hadamard coefficient domain: (0.5 * H4)^{-1} = 0.5 * H4
        w_blocks32 = wf.reshape(out_dim, in_dim // 32, 8, 4)
        u_raw = 0.5 * torch.matmul(w_blocks32, h4_dev)  # [Out, G32, 8, 4]

        # 2. Group FP16 scale per 32 weights, clamped strictly inside finite positive FP16 range
        amax = u_raw.abs().amax(dim=(-2, -1), keepdim=True).clamp(min=AMAX_MIN, max=AMAX_MAX)
        scale_fp16 = (amax / 7.5).to(torch.float16)
        scale = scale_fp16.to(torch.float32)  # [Out, G32, 1, 1]

        # 3. Continuous nibbles u in [-8, +7] across each 16-weight A_16 block
        u16 = (u_raw / scale).reshape(out_dim, in_dim // 16, 16)
        c16 = u16.round().clamp(-8.0, 7.0)

        # 4. Enforce Extended Hamming [16, 11, 4] on LSBs via restored MASKS_P + pos 0 (0xFFFF)
        c_list = [c16[..., j] for j in range(16)]
        for p in PARITY_POS:
            req_p = torch.zeros_like(c_list[0], dtype=torch.int32)
            for idx in MASKS_P[p]:
                req_p = req_p ^ (c_list[idx].to(torch.int32) & 1)
            c_list[p] = snap_nibble_to_lsb(u16[..., p], c_list[p], req_p)

        req_0 = torch.zeros_like(c_list[0], dtype=torch.int32)
        for j in range(1, 16):
            req_0 = req_0 ^ (c_list[j].to(torch.int32) & 1)
        c_list[0] = snap_nibble_to_lsb(u16[..., 0], c_list[0], req_0)

        c_valid_16 = torch.stack(c_list, dim=-1)  # [Out, In//16, 16]
        c_valid_32 = c_valid_16.reshape(out_dim, in_dim // 32, 8, 4)

        # 5. Exact integer H_4 butterfly -> signed int8 in [-32, +30]
        r_int8_f = torch.matmul(c_valid_32, h4_dev)  # exact integer floats
        # CRITICAL 0.5 * FIX matching hf_reference_sm86_a16_blockh4.cu:142 (`0.5f * __half2float(scale)`)!
        w_quant_f = (0.5 * r_int8_f * scale).reshape(out_dim, in_dim)
        return (
            c_valid_16.to(torch.int8),
            scale_fp16.reshape(out_dim, in_dim // 32),
            r_int8_f.reshape(out_dim, in_dim).to(torch.int8),
            w_quant_f.to(w_fp32.dtype),
        )


    class SiliquantA16BlockH4STE(torch.autograd.Function):
        """
        Step-0 Extended Hamming [16, 11, 4] Block-H4 Straight-Through Estimator (STE).
        Forward computes exact hardware-matched `w_quant = 0.5 * r_int8 * fp16(scale)`;
        Backward passes exact identity gradient `grad_in == grad_out` to master weights.
        """

        @staticmethod
        def forward(ctx: Any, w_fp32: torch.Tensor) -> torch.Tensor:
            _ = ctx
            _, _, _, w_quant = _quantize_a16_blockh4_components(w_fp32)
            return w_quant

        @staticmethod
        def backward(ctx: Any, grad_output: torch.Tensor) -> torch.Tensor:
            _ = ctx
            return grad_output


    @torch.no_grad()
    def pack_a16_blockh4_uint64(
        w_fp32: torch.Tensor,
        *,
        verify_all_blocks: bool = True,
    ) -> dict[str, Any]:
        """
        Export a 2D weight tensor `[Out, In]` (`In % 32 == 0`) into exact `uint64_t` `A_16` words
        (`2 x uint64_t` per 32-weight FP16 scale group), verifying:
          1. `syndrome == 0u` across 100% of exported blocks via exact 4-lane 2-shuffle odd reduction.
          2. `max |dequant_int8_m16n8k32 - w_quant_ste| < 1e-6` bit-for-bit against STE forward.
        """
        c_valid_i8, scale_fp16, r_int8, w_quant = _quantize_a16_blockh4_components(w_fp32.detach())
        out_dim, n_blk16, _ = c_valid_i8.shape
        in_dim = n_blk16 * 16

        c_cpu = c_valid_i8.cpu().tolist()
        s_cpu = scale_fp16.cpu().to(torch.float32).tolist()
        packed_rows: list[list[int]] = []
        total_blocks = 0
        syndrome_errors = 0

        for r in range(out_dim):
            row_u64: list[int] = []
            for b in range(n_blk16):
                w64 = pack_nibbles16_to_u64(c_cpu[r][b], verify_syndrome=False)
                if verify_all_blocks:
                    lanes = blockh4_syndrome_4lane_2shfl(w64)
                    if lanes != (0, 0, 0, 0) or blockh4_syndrome_u64(w64) != 0:
                        syndrome_errors += 1
                row_u64.append(w64)
                total_blocks += 1
            packed_rows.append(row_u64)

        require_ok(
            syndrome_errors == 0,
            "EXPORT_SYNDROME_NONZERO",
            f"syndrome_errors={syndrome_errors} across {total_blocks} A_16 blocks",
        )

        # Verify exact 0.5 * scale reconstruction parity against STE w_quant
        w_deq_list, deq_errs = dequant_a16_blockh4_matrix_stdlib(
            packed_rows, s_cpu, apply_half_factor=True, fail_closed_zero=True
        )
        require_ok(deq_errs == 0, "DEQUANT_SYNDROME_NONZERO", str(deq_errs))
        w_deq_t = torch.tensor(w_deq_list, dtype=torch.float32, device="cpu")
        max_abs_err = float((w_deq_t - w_quant.detach().cpu().to(torch.float32)).abs().max().item())
        require_ok(
            max_abs_err < 1e-6,
            "STE_DEQUANT_MISMATCH",
            f"max |dequant_int8 - w_quant_ste| = {max_abs_err:.3e} >= 1e-6",
        )

        # Also provide raw little-endian bytes for direct cudaMemcpy to uint64_t* / __half*
        u64_buf = bytearray()
        for row in packed_rows:
            for w64 in row:
                u64_buf.extend(struct.pack("<Q", w64))
        fp16_buf = bytearray()
        for row_s in s_cpu:
            for sv in row_s:
                fp16_buf.extend(struct.pack("<e", round_fp16(sv)))

        return {
            "out_dim": out_dim,
            "in_dim": in_dim,
            "n_blk16_per_row": n_blk16,
            "n_grp32_per_row": in_dim // 32,
            "total_a16_blocks": total_blocks,
            "syndrome_errors": syndrome_errors,
            "max_ste_dequant_abs_err": max_abs_err,
            "packed_u64": packed_rows,
            "packed_u64_bytes_sha256": hashlib.sha256(bytes(u64_buf)).hexdigest(),
            "scales_fp16": s_cpu,
            "scales_fp16_bytes_sha256": hashlib.sha256(bytes(fp16_buf)).hexdigest(),
            "r_int8": r_int8.cpu(),
            "w_quant_ste": w_quant.detach().cpu(),
        }


    class LinearA16BlockH4STE(nn.Module):
        """
        Drop-in `nn.Linear` replacement for Track A Step-0 QAT (`15M` native byte-level HoloSphere)
        using `SiliquantA16BlockH4STE` on master weights and exporting bit-exact `uint64_t` `A_16`.
        """

        def __init__(
            self,
            in_features: int,
            out_features: int,
            *,
            bias: bool = False,
            seed: int = 42,
        ) -> None:
            super().__init__()
            require_ok(
                in_features > 0 and (in_features % SCALE_GROUP_SIZE == 0),
                "LINEAR_IN_DIV32",
                f"in_features={in_features} must be positive and divisible by 32",
            )
            require_ok(out_features > 0, "LINEAR_OUT_POS", f"out_features={out_features} must be > 0")
            self.in_features = int(in_features)
            self.out_features = int(out_features)
            g = torch.Generator(device="cpu").manual_seed(seed)
            bound = 1.0 / math.sqrt(float(in_features))
            w_init = torch.empty(out_features, in_features, dtype=torch.float32).uniform_(-bound, bound, generator=g)
            self.weight = nn.Parameter(w_init)
            if bias:
                self.bias: nn.Parameter | None = nn.Parameter(torch.zeros(out_features, dtype=torch.float32))
            else:
                self.register_parameter("bias", None)

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            w_q = SiliquantA16BlockH4STE.apply(self.weight)
            b = None if self.bias is None else self.bias.to(x.dtype)
            return F.linear(x, w_q.to(x.dtype), b)

        @torch.no_grad()
        def export_a16_uint64(self) -> dict[str, Any]:
            return pack_a16_blockh4_uint64(self.weight, verify_all_blocks=True)


def run_deterministic_selftest_summary() -> dict[str, Any]:
    """Deterministic pure-stdlib self-test receipt (zero volatile timestamps)."""
    import random

    rng = random.Random(20261125)
    w_2d = [[rng.gauss(0.0, 0.35) for _ in range(64)] for _ in range(8)]
    q_res = quantize_and_pack_a16_blockh4_stdlib(w_2d)
    w_deq, syn_errs = dequant_a16_blockh4_matrix_stdlib(
        q_res["packed_u64"], q_res["scales_fp16"], apply_half_factor=True, fail_closed_zero=True
    )
    require_ok(syn_errs == 0, "SELFTEST_SYN", str(syn_errs))
    max_err = max(
        abs(w_deq[r][c] - q_res["w_quant"][r][c]) for r in range(8) for c in range(64)
    )
    require_ok(max_err < 1e-6, "SELFTEST_ERR", str(max_err))
    summary: dict[str, Any] = {
        "schema": "aletheia.track_s116.a16_hamming_ste.selftest.v1",
        "out_dim": 8,
        "in_dim": 64,
        "total_a16_blocks": q_res["total_a16_blocks"],
        "syndrome_errors": syn_errs,
        "max_ste_dequant_abs_err": round(max_err, 9),
        "status": "PASS",
    }
    raw = json.dumps(summary, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    summary["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    return summary


if __name__ == "__main__":
    rep = run_deterministic_selftest_summary()
    print(json.dumps(rep, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
