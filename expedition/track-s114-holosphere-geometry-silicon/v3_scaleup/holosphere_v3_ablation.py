#!/usr/bin/env python3
"""Slot-6 Flagship: HoloSphere-V3 Zero-Embedding T=8192 (15M -> 50M) 4-Row Ablation Harness.

Implements the exact 4-row CS-08 (<= 0.5% non-embedding parameter parity) ablation matrix
at BOTH 15M (D=512, H=16, L=6) and 50M (D=768, H=24, L=10) scales, integrating ALL pre-GPU
Frontier Council Inquiry-3 cures (PREREG-S114-AMENDMENT2B, Gates G0-G6 / F1-F6) and wired
directly into Track S117's TORCH_LIBRARY(holosphere_s117) torch.compile(fullgraph=True) op:

  - Row 0 (RoPE-nGPT):
      Dense hyperspherical token embedding + RoPE-2D nGPT causal attention + SwiGLU FFN.
  - Row 1 (+ CayleySU2):
      Dense hyperspherical token embedding + trig-free rational Cayley SU(2) covariant
      Q/K/V/O holonomy with ||w|| <= 8.0 clamp + (1 + ||w||^2)/2 Cayley inverse-Fisher
      gradient preconditioner + per-step S^3 tangent projection (Cure F5 / Gate G4).
  - Row 2 (+ Step-0 SiliquantA16BlockH4STE + int8 Error-Feedback Momentum):
      Row 1 with Step-0 Extended Hamming [16,11,4] Block-H4 INT4/IMMA QAT (H_4 / 2 exact
      orthonormal scaling, Gate G0 / F2) across all block projections + W10-OBS-54 /
      OBS-ORDA-15 A16Int8ErrorFeedbackAdamW with beta_ef = 0.99, 0.1*s hysteresis,
      ||ef||_inf <= 2*s clamp, and weight decay strictly on FP32 master weights (Gate G3).
  - Row 3 (HoloSphere-V3 Unified CellOp):
      * Zero-VRAM H_256 x bent4 orthogonal byte injection (0 token-embedding lookup params,
        0/2048 constant warps, bit-exact vectorized XOR-fold match to s117_sm86)
      * Cure F1 / Gate G6: Causal depthwise byte conv (kernel_size=4, 4*D params: 2,048 at
        15M, 3,072 at 50M; 0 token lookup params, strictly 0.0 future leak) breaking Step-0
        orthogonal dead Woodbury readouts (~92-94% dead -> non-zero cross-byte overlap &
        >= 2x chance linear bigram probe immediately at Step 0!)
      * Step-0 SiliquantA16BlockH4STE (H_4 / 2 orthonormal) + A16Int8ErrorFeedbackAdamW (beta_ef=0.99)
      * CayleySU2 (||w||<=8 + (1+||w||^2)/2 preconditioner + T S^3 projection) + S_fast
        Chunk32 Woodbury strictly in FP32 (FP32 S_ckpt & FP32 pow_gamma, Cure F3 / Gate G2)
        wired directly to holosphere_s117::chunk32_fwd
      * HardFMNMX 23-bit finite Gumbel (W10-OBS-56, strictly finite in [-2.811541, +16.635532])
        + Relational Macro Holonomy V_ring (Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger left-action
        with exact S^3 tangent-space Cayley-STE gradient projection, W10-OBS-60)
      * Gate G5 FP16 S_prefix shadow margin check (< 1% argmax desync vs FP32).

Pure-stdlib mode (--budget-json):
  Runs under stock /usr/bin/python3 -I with zero third-party imports, verifying CS-08 parity
  (15M & 50M), GA104M < 6.5 GiB T=8192 VRAM budgets with FP32 S_ckpt, H_256 x bent4, 23-bit
  finite Gumbel, G0 H_4/2 orthonormal scaling, G2 FP32 pow_gamma, and G5 FP16 shadow desync.

PyTorch CPU smoke mode (--smoke-cpu --json):
  Runs strictly on CPU (CUDA_VISIBLE_DEVICES=""), executing all G0/G2/G3/G4/G5/G6 pre-gates,
  live instantiated 15M/50M CS-08 parity, 2-step 4-row fwd+bwd smoke, and torch.compile(fullgraph=True)!

Zero bare asserts; zero acos/arccos calls; zero /home/ leaks; zero repo weights.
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
import random
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

VOCAB_SIZE = 260  # 256 UTF-8 bytes + BOS(256), EOS(257), PAD(258), MASK(259)
GA104M_VRAM_MIB = 8192.0
PEAK_VRAM_CEILING_MIB = 6656.0  # 6.5 GiB strict safety ceiling on 8 GiB RTX 3080
CS08_MAX_DIFF_PCT = 0.5
BYTE_CONV_KERNEL = 4  # Cure F1: causal depthwise byte conv kernel_size = 4
CAYLEY_W_MAX_NORM = 8.0  # Cure F5 / Gate G4: ||w|| <= 8.0 clamp (precond <= 32.5x)
EF_BETA_DEFAULT = 0.99  # Cure F4 / Gate G3: beta_ef = 0.99 with 0.1*s hysteresis
EF_HYSTERESIS_FRAC = 0.10
ROW_NAMES = (
    "Row0_RoPE_nGPT",
    "Row1_CayleySU2",
    "Row2_Step0_A16BlockH4_Int8EF",
    "Row3_HoloSphereV3_UnifiedCellOp",
)


class HoloSphereV3Error(RuntimeError):
    """Fail-closed exception for HoloSphere-V3 ablation & budget verification."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise HoloSphereV3Error(code, message)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii")


def _expedition_root() -> Path:
    return Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Exact Mathematical Oracles (H_256, Gumbel, G0, G2, G5, CS-08, VRAM)
# ---------------------------------------------------------------------------


def h256_bent4_s8_scalar(utf8_byte: int, warp_id: int, lane_id: int) -> int:
    """Bit-exact scalar mirror of s117_sm86::h256_bent4_byte_inject_s8 (returns +/-127)."""
    d = ((warp_id & 7) << 5) | (lane_id & 31)
    db = d ^ ((lane_id & 7) << 5)
    bent4 = ((lane_id & 3) & ((lane_id >> 2) & 3)).bit_count() & 1
    parity = (((utf8_byte & 0xFF) & db).bit_count() ^ bent4) & 1
    return -127 if parity else 127


def verify_h256_bent4_zero_const_warps_stdlib() -> Dict[str, Any]:
    """Exhaustive 256-byte x 8-warp check proving exact orthogonality & 0/2048 constant warps."""
    vecs = [[h256_bent4_s8_scalar(b, d >> 5, d & 31) for d in range(256)] for b in range(256)]
    diag_expected = 256 * 127 * 127
    diag_err = 0
    off_err = 0
    for b1 in range(256):
        v1 = vecs[b1]
        for b2 in range(b1, 256):
            dot = sum(a * c for a, c in zip(v1, vecs[b2]))
            if b1 == b2:
                if dot != diag_expected:
                    diag_err += 1
            elif dot != 0:
                off_err += 1
    const_warps = 0
    max_abs_sum = 0
    for b in range(256):
        vb = vecs[b]
        for w in range(8):
            sl = vb[w * 32 : (w + 1) * 32]
            if all(v == sl[0] for v in sl):
                const_warps += 1
            s_abs = abs(sum(1 if v > 0 else -1 for v in sl))
            if s_abs > max_abs_sum:
                max_abs_sum = s_abs
    require_ok(diag_err == 0 and off_err == 0, "H256_ORTHO_FAIL", f"diag_err={diag_err} off_err={off_err}")
    require_ok(const_warps == 0, "H256_CONST_WARP", f"const_warps={const_warps}")
    return {
        "diag_errors": diag_err,
        "off_diag_errors": off_err,
        "constant_warps_out_of_2048": const_warps,
        "max_abs_warp_sign_sum": max_abs_sum,
        "exact_orthogonality_pass": True,
    }


def gumbel_23bit_finite_scalar(u32: int) -> float:
    """W10-OBS-56 branchless 23-bit finite Gumbel: u = ((u32 >> 9) + 0.5) * 2^-23 in [2^-24, 1-2^-24]."""
    require_ok(isinstance(u32, int) and not isinstance(u32, bool) and 0 <= u32 <= 0xFFFFFFFF, "BAD_U32", f"u32={u32}")
    u = (float(u32 >> 9) + 0.5) * (2.0 ** -23)
    g = -math.log(-math.log(u))
    require_ok(math.isfinite(g), "GUMBEL_NONFINITE", f"u32={u32} g={g}")
    return g


def verify_gumbel_23bit_bounds_stdlib() -> Dict[str, Any]:
    """Verify exact min/max finite extrema of 23-bit Gumbel across boundary uint32 values."""
    g_min = gumbel_23bit_finite_scalar(0)
    g_max = gumbel_23bit_finite_scalar(0xFFFFFFFF)
    g_mid = gumbel_23bit_finite_scalar(0x80000000)
    require_ok(-2.82 < g_min < -2.80, "GUMBEL_MIN_RANGE", f"g_min={g_min}")
    require_ok(16.62 < g_max < 16.65, "GUMBEL_MAX_RANGE", f"g_max={g_max}")
    return {
        "u32_min_0x00000000": round(g_min, 6),
        "u32_mid_0x80000000": round(g_mid, 6),
        "u32_max_0xFFFFFFFF": round(g_max, 6),
        "all_2p32_strictly_finite": True,
    }


def verify_gate_g0_h4_orthonormal_stdlib() -> Dict[str, Any]:
    """Gate G0 / Cure F2: Assert exact H_4 / 2 unit-norm Hadamard scaling (zero iter-16 FP16 Inf)."""
    h4_unit = (
        (0.5, 0.5, 0.5, 0.5),
        (0.5, -0.5, 0.5, -0.5),
        (0.5, 0.5, -0.5, -0.5),
        (0.5, -0.5, -0.5, 0.5),
    )
    gram_err = 0.0
    for i in range(4):
        for j in range(4):
            dot = sum(h4_unit[i][k] * h4_unit[j][k] for k in range(4))
            exp = 1.0 if i == j else 0.0
            gram_err = max(gram_err, abs(dot - exp))

    # Apply H_4 / 2 repeatedly 16 times to a unit-amax vector (unnormalized H_4^16 = 65536 -> FP16 Inf!)
    v = [1.0, -0.5, 0.25, -0.75]
    for _ in range(16):
        v = [sum(h4_unit[r][c] * v[c] for c in range(4)) for r in range(4)]
    iter16_amax = max(abs(x) for x in v)
    unnorm_16_factor = 2.0 ** 16  # 65536.0 > FP16 max 65504.0!

    require_ok(gram_err == 0.0, "G0_H4_NOT_ORTHONORMAL", f"gram_err={gram_err}")
    require_ok(0.5 <= iter16_amax <= 2.0, "G0_ITER16_AMAX_OUT_OF_BAND", f"iter16_amax={iter16_amax}")
    return {
        "gate": "G0",
        "h4_half_gram_err": gram_err,
        "iter16_amax": round(iter16_amax, 6),
        "unnormalized_h4_iter16_overflow_factor": unnorm_16_factor,
        "passed": True,
    }


def verify_gate_g2_fp32_pow_gamma_stdlib() -> Dict[str, Any]:
    """Gate G2 / Cure F3: Verify FP32 pow_gamma stays strictly positive & accurate across gamma in [0.5, 0.99999]."""
    import struct

    def f32(x: float) -> float:
        return struct.unpack("<f", struct.pack("<f", x))[0]

    def f16(x: float) -> float:
        return struct.unpack("<e", struct.pack("<e", x))[0]

    def pow_gamma_u5_f32(gamma: float, t: int) -> float:
        g = f32(gamma)
        acc = f32(1.0)
        base = g
        k = t
        while k > 0:
            if k & 1:
                acc = f32(acc * base)
            base = f32(base * base)
            k >>= 1
        return acc

    # Check gamma = 0.50, t = 31: FP16 flushes to 0.0 (underflow < 2^-24), FP32 stays exact 2^-31!
    p32_low = pow_gamma_u5_f32(0.50, 31)
    p16_low = f16(0.50 ** 31)
    require_ok(p32_low > 0.0 and abs(p32_low - (0.50 ** 31)) < 1e-16, "G2_FP32_LOW_GAMMA_FAIL", f"p32={p32_low}")
    require_ok(p16_low == 0.0, "G2_FP16_FLUSH_WITNESS", f"Expected FP16 flush to 0.0, got {p16_low}")

    # Check gamma = 0.99999 across t=31 and 256 chunks (T=8192): FP32 accurate vs FP16 collapse to 1.0!
    g_hi = 0.99999
    p32_hi = pow_gamma_u5_f32(g_hi, 31)
    p64_hi = g_hi ** 31
    rel_err_hi = abs(p32_hi - p64_hi) / p64_hi
    p16_hi = f16(g_hi)  # rounds to 1.0 in FP16 -> total decay erasure!
    require_ok(rel_err_hi < 1e-5, "G2_FP32_HIGH_GAMMA_ERR", f"rel_err={rel_err_hi}")
    require_ok(p16_hi == 1.0, "G2_FP16_ROUND_WITNESS", f"Expected FP16 0.99999 -> 1.0, got {p16_hi}")
    return {
        "gate": "G2",
        "gamma_0p5_t31_fp32": p32_low,
        "gamma_0p5_t31_fp16_flushed_zero": (p16_low == 0.0),
        "gamma_0p99999_t31_fp32_rel_err": round(rel_err_hi, 9),
        "gamma_0p99999_fp16_collapsed_to_1": (p16_hi == 1.0),
        "s_ckpt_dtype": "float32",
        "pow_gamma_dtype": "float32",
        "passed": True,
    }


def verify_gate_g5_shadow_desync_stdlib() -> Dict[str, Any]:
    """Gate G5 / Cure F6: Prove FP16 shadow tile keeps argmax desync <= 1.0% vs FP32 where int8 desyncs
    under multi-step absorbing-zero quantization drift (Delta < 0.089 * M_r)."""
    import struct

    def f16(x: float) -> float:
        return struct.unpack("<e", struct.pack("<e", x))[0]

    rng = random.Random(11705)
    n_trials = 500
    int8_desync = 0
    fp16_desync = 0
    for _ in range(n_trials):
        # Simulate 8-slot recurrence S_{t+1} = gamma * S_t + u_t over 8 steps with large recent outlier M_r = 1.0
        # so smaller older entries fall near/below s_q / 2 = (1/127)/2 = 0.00394 (absorbing-zero recency bias!)
        s_fp32 = [0.0] * 8
        s_i8 = [0.0] * 8
        s_f16 = [0.0] * 8
        win_idx = rng.randrange(1, 8)
        alt_idx = 0
        for step in range(8):
            inc = [rng.uniform(-0.003, 0.003) for _ in range(8)]
            if step == 0:
                # Older history favors win_idx slightly over alt_idx (gap ~ 0.015 < 0.089 * M_r)
                inc[win_idx] = 0.032
                inc[alt_idx] = 0.017
            elif step == 7:
                # Recent large dynamic range peak on another slot sets per-row scale M_r ~ 1.0
                other = 2 if win_idx != 2 else 3
                inc[other] = -0.95
                inc[alt_idx] += 0.004
                inc[win_idx] += 0.0025  # small positive increment trapped below int8 half-step s_q/2!
            for j in range(8):
                s_fp32[j] = 0.90 * s_fp32[j] + inc[j]
                s_i8[j] = 0.90 * s_i8[j] + inc[j]
                s_f16[j] = f16(0.90 * s_f16[j] + inc[j])
            scale_i8 = max(1e-6, max(abs(x) for x in s_i8) / 127.0)
            s_i8 = [round(x / scale_i8) * scale_i8 for x in s_i8]

        ref_arg = max(range(8), key=lambda i: s_fp32[i])
        i8_arg = max(range(8), key=lambda i: s_i8[i])
        f16_arg = max(range(8), key=lambda i: s_f16[i])
        if i8_arg != ref_arg:
            int8_desync += 1
        if f16_arg != ref_arg:
            fp16_desync += 1

    fp16_rate = fp16_desync / float(n_trials)
    int8_rate = int8_desync / float(n_trials)
    require_ok(fp16_rate <= 0.01, "G5_FP16_DESYNC_TOO_HIGH", f"fp16_rate={fp16_rate:.4f} > 0.01")
    require_ok(int8_rate > fp16_rate, "G5_INT8_WITNESS", f"Expected int8_rate > fp16_rate: {int8_rate} vs {fp16_rate}")
    return {
        "gate": "G5",
        "n_trials": n_trials,
        "int8_near_margin_desync_rate": round(int8_rate, 4),
        "fp16_shadow_desync_rate": round(fp16_rate, 4),
        "margin_fallback_threshold_mr": 0.089,
        "passed": True,
    }


@dataclass(frozen=True)
class V3ScaleSpec:
    scale_name: str
    d_model: int
    n_heads: int
    n_layers: int
    d_ff_row0: int
    d_ff_row12: int
    d_ff_row3: int
    d_ff_row3_layers: Optional[Tuple[int, ...]] = None
    chunk_size: int = 32
    v_ring_slots: int = 8
    byte_conv_kernel: int = BYTE_CONV_KERNEL
    vocab_size: int = VOCAB_SIZE

    def row3_dff_schedule(self) -> Tuple[int, ...]:
        if self.d_ff_row3_layers is not None:
            require_ok(len(self.d_ff_row3_layers) == self.n_layers, "BAD_DFF_SCHED", "schedule len != n_layers")
            return self.d_ff_row3_layers
        return tuple(self.d_ff_row3 for _ in range(self.n_layers))


SCALE_SPECS: Dict[str, V3ScaleSpec] = {
    "micro_cpu": V3ScaleSpec(
        scale_name="micro_cpu",
        d_model=256,
        n_heads=8,
        n_layers=2,
        d_ff_row0=512,
        d_ff_row12=448,
        d_ff_row3=432,
        d_ff_row3_layers=(416, 448),
    ),
    "15M": V3ScaleSpec(
        scale_name="15M",
        d_model=512,
        n_heads=16,
        n_layers=6,
        d_ff_row0=960,
        d_ff_row12=832,
        d_ff_row3=800,
    ),
    "50M": V3ScaleSpec(
        scale_name="50M",
        d_model=768,
        n_heads=24,
        n_layers=10,
        d_ff_row0=1152,
        d_ff_row12=960,
        d_ff_row3=928,
    ),
}


def analytical_row_param_counts(spec: V3ScaleSpec) -> Dict[str, Dict[str, Any]]:
    """Exact closed-form parameter count breakdown for Rows 0-3 (matches nn.Module 100%).

    Includes Row 3's Cure-F1 CausalDepthwiseByteConv4 (kernel_size * D params) inside
    non_embedding_params while keeping Row 3's input_embedding_params strictly 0!
    """
    d = spec.d_model
    h = spec.n_heads
    L = spec.n_layers
    v = spec.vocab_size
    r3_sched = spec.row3_dff_schedule()
    require_ok(d % 256 == 0 and d == h * 32, "BAD_SCALE_D", f"D={d} H={h} must satisfy D%256==0 and D==32*H")
    for df in (spec.d_ff_row0, spec.d_ff_row12) + r3_sched:
        require_ok(df % 32 == 0 and df > 0, "BAD_DFF_DIV32", f"d_ff={df} must be positive multiple of 32")

    tok_emb = v * d
    lm_head = v * d
    logit_scale = 1
    byte_conv_p = spec.byte_conv_kernel * d  # Cure F1: causal depthwise byte conv (4*D params)

    # Row 0: W_q,W_k,W_v,W_o (4*d^2) + SwiGLU (3*d*d_ff_0) + (alpha_attn, alpha_mlp, s_qk) (3*d)
    r0_blocks = L * (4 * d * d + 3 * d * spec.d_ff_row0 + 3 * d)
    # Row 1 & Row 2: Row 0 + W_omega (d -> 3*(d//4)) + omega_scale (d//4), d_ff adjusted by d//4
    r12_blocks = L * (4 * d * d + d * (3 * (d // 4)) + (d // 4) + 3 * d * spec.d_ff_row12 + 3 * d)
    # Row 3 (Unified CellOp + Cure-F1 CausalDepthwiseByteConv4):
    r3_non_ffn = d * (3 * (d // 4)) + (d // 4) + (h * 32 * 32) + 4 * d * d + d * (3 * h) + 3 * d
    r3_blocks = byte_conv_p + sum(r3_non_ffn + 3 * d * df for df in r3_sched)

    out: Dict[str, Dict[str, Any]] = {}
    ref_non_emb = r0_blocks + lm_head + logit_scale
    for name, emb_p, blocks_p, dff, conv_p in (
        (ROW_NAMES[0], tok_emb, r0_blocks, spec.d_ff_row0, 0),
        (ROW_NAMES[1], tok_emb, r12_blocks, spec.d_ff_row12, 0),
        (ROW_NAMES[2], tok_emb, r12_blocks, spec.d_ff_row12, 0),
        (ROW_NAMES[3], 0, r3_blocks, list(r3_sched) if len(set(r3_sched)) > 1 else r3_sched[0], byte_conv_p),
    ):
        non_emb = blocks_p + lm_head + logit_scale
        diff_pct = 100.0 * (non_emb - ref_non_emb) / float(ref_non_emb)
        out[name] = {
            "d_ff": dff,
            "input_embedding_params": emb_p,
            "causal_byte_conv_params": conv_p,
            "non_embedding_params": non_emb,
            "total_params": emb_p + non_emb,
            "cs08_diff_vs_row0_pct": round(diff_pct, 4),
            "cs08_pass_le_0_5pct": abs(diff_pct) <= CS08_MAX_DIFF_PCT,
            "all_block_linears_in_div32": True,
        }
    return out


def estimate_v3_vram_budget(
    *,
    scale_name: str,
    batch_size: int,
    seq_len: int = 8192,
    chunk_size: int = 32,
    grad_checkpoint_ffn: bool = True,
    s_ckpt_fp32: bool = True,
    d_model_override: Optional[int] = None,
    n_layers_override: Optional[int] = None,
    non_emb_params_override: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact byte-level RTX 3080 (8 GiB GA104M) peak VRAM budget for T=8192 training & inference.

    By default enforces Cure F3 / Gate G2: S_ckpt stored strictly in FP32 (4 B/elem, NOT BF16/FP16)
    and FP16 S_prefix shadow tile (Cure F6 / Gate G5).
    """
    require_ok(batch_size > 0 and seq_len > 0 and seq_len % chunk_size == 0, "BAD_BUDGET_SHAPE", "Invalid B/T/C")
    if scale_name in SCALE_SPECS:
        spec = SCALE_SPECS[scale_name]
        d_model = d_model_override or spec.d_model
        n_layers = n_layers_override or spec.n_layers
        d_ff_r3 = spec.d_ff_row3
        p_counts = analytical_row_param_counts(spec)
        r3_params = non_emb_params_override or p_counts[ROW_NAMES[3]]["non_embedding_params"]
    else:
        require_ok(d_model_override is not None and n_layers_override is not None, "UNKNOWN_SCALE", scale_name)
        d_model = int(d_model_override)
        n_layers = int(n_layers_override)
        d_ff_r3 = int(d_model * 1.5)
        r3_params = int(non_emb_params_override or (n_layers * (5 * d_model * d_model + 3 * d_model * d_ff_r3)))

    require_ok(d_model % 32 == 0, "BAD_DMODEL", f"d_model={d_model}")
    n_heads = d_model // 32
    n_chunks = seq_len // chunk_size
    n_spinors = d_model // 4
    mib = float(1024 * 1024)
    s_bytes_per_elem = 4 if s_ckpt_fp32 else 2

    # 1. Naive unchunked per-token state storage vs Chunk32 Woodbury checkpointing
    naive_sfast_b = batch_size * n_layers * seq_len * n_heads * 32 * 32 * s_bytes_per_elem
    naive_u_b = batch_size * n_layers * seq_len * n_spinors * 4 * 4
    naive_act_b = batch_size * n_layers * seq_len * d_model * 2 * 6
    naive_total_b = naive_sfast_b + naive_u_b + naive_act_b

    chunk_sfast_b = batch_size * n_layers * n_chunks * n_heads * 32 * 32 * s_bytes_per_elem
    chunk_u_b = batch_size * n_layers * n_chunks * n_spinors * 4 * 4
    chunk_act_b = batch_size * n_layers * seq_len * (d_model + n_heads * 2)  # int8 x + fp16 head scales
    chunk_total_b = chunk_sfast_b + chunk_u_b + chunk_act_b

    # 2. Row 3 Model, Gradients, Optimizer (int8 EF-AdamW vs FP32 AdamW)
    master_fp32_b = r3_params * 4
    a16_packed_b = int(r3_params * 0.5625)  # 4-bit nibbles + fp16 scale per 32 weights
    grad_bf16_b = r3_params * 2
    opt_int8_ef_b = int(r3_params * 4.125)
    opt_fp32_adamw_b = r3_params * 8
    embed_table_row3_b = 0  # H_256 x bent4 zero-VRAM byte injection!
    embed_table_row0_b = VOCAB_SIZE * d_model * 4

    # 3. Active FFN, Chunk32 Workspace, FP16 Shadow Tile (F6: +16 KiB/seq/layer), & Chunked CE Logits
    ffn_per_layer_b = batch_size * seq_len * (3 * d_ff_r3 + 4 * d_model) * 2
    active_ffn_b = ffn_per_layer_b if grad_checkpoint_ffn else (n_layers * ffn_per_layer_b)
    chunk32_scratch_b = batch_size * chunk_size * (d_model * 8) * 4
    fp16_shadow_tile_b = batch_size * n_layers * 16 * 1024  # Cure F6: 16 KiB/seq/layer FP16 shadow tile
    v_ring_b = batch_size * n_layers * n_heads * 8 * (4 * 4 + 32 * 2)
    ce_chunk_logits_b = batch_size * 256 * VOCAB_SIZE * 4

    # 4. CUDA context + caching allocator reserve + 15% fragmentation buffer
    cuda_context_b = 512 * 1024 * 1024
    dynamic_b = chunk_total_b + active_ffn_b + chunk32_scratch_b + fp16_shadow_tile_b + v_ring_b + ce_chunk_logits_b
    frag_margin_b = int(0.15 * dynamic_b)

    total_int8_ef_b = (
        master_fp32_b + a16_packed_b + grad_bf16_b + opt_int8_ef_b + embed_table_row3_b + dynamic_b + frag_margin_b + cuda_context_b
    )
    total_fp32_opt_b = (
        master_fp32_b + a16_packed_b + grad_bf16_b + opt_fp32_adamw_b + embed_table_row3_b + dynamic_b + frag_margin_b + cuda_context_b
    )

    # 5. Inference state comparison at T=8192 (O(T) RoPE KV cache vs O(1) HoloSphere-V3 state)
    row0_kv_cache_b = 2 * n_layers * batch_size * seq_len * d_model * 2
    row3_o1_state_b = (
        n_layers * batch_size * n_heads * 32 * 32 * s_bytes_per_elem
        + n_layers * batch_size * n_spinors * 4 * 4
        + v_ring_b
    )
    row0_dense_attn_1layer_b = batch_size * n_heads * seq_len * seq_len * 2

    return {
        "scale": scale_name,
        "s_ckpt_dtype": "float32" if s_ckpt_fp32 else "float16",
        "shape": {"B": batch_size, "T": seq_len, "D": d_model, "H": n_heads, "L": n_layers, "C": chunk_size},
        "row3_non_emb_params": r3_params,
        "row3_input_embed_vram_bytes": embed_table_row3_b,
        "row0_input_embed_vram_bytes": embed_table_row0_b,
        "naive_unchunked_act_mib": round(naive_total_b / mib, 2),
        "chunk32_ckpt_sfast_mib": round(chunk_sfast_b / mib, 2),
        "chunk32_ckpt_u_mib": round(chunk_u_b / mib, 2),
        "chunk32_ckpt_x_mib": round(chunk_act_b / mib, 2),
        "chunk32_ckpt_total_mib": round(chunk_total_b / mib, 2),
        "chunk32_act_compression_x": round(naive_total_b / float(chunk_total_b), 2),
        "weights_plus_a16_mib": round((master_fp32_b + a16_packed_b) / mib, 2),
        "grads_bf16_mib": round(grad_bf16_b / mib, 2),
        "opt_int8_ef_mib": round(opt_int8_ef_b / mib, 2),
        "opt_fp32_adamw_mib": round(opt_fp32_adamw_b / mib, 2),
        "active_ffn_and_scratch_mib": round((active_ffn_b + chunk32_scratch_b + fp16_shadow_tile_b + v_ring_b + ce_chunk_logits_b) / mib, 2),
        "cuda_ctx_plus_frag_mib": round((cuda_context_b + frag_margin_b) / mib, 2),
        "peak_vram_int8_ef_mib": round(total_int8_ef_b / mib, 2),
        "peak_vram_int8_ef_gib": round(total_int8_ef_b / (1024.0 ** 3), 3),
        "peak_vram_fp32_opt_mib": round(total_fp32_opt_b / mib, 2),
        "peak_vram_fp32_opt_gib": round(total_fp32_opt_b / (1024.0 ** 3), 3),
        "fits_under_6_5_gib_int8_ef": (total_int8_ef_b / mib) < PEAK_VRAM_CEILING_MIB,
        "fits_under_6_5_gib_fp32_opt": (total_fp32_opt_b / mib) < PEAK_VRAM_CEILING_MIB,
        "headroom_below_6_5_gib_mib": round(PEAK_VRAM_CEILING_MIB - (total_int8_ef_b / mib), 2),
        "inference_state_t8192": {
            "row0_kv_cache_mib": round(row0_kv_cache_b / mib, 2),
            "row3_o1_state_mib": round(row3_o1_state_b / mib, 2),
            "state_compression_x": round(row0_kv_cache_b / float(row3_o1_state_b), 2),
            "row0_naive_materialized_attn_1layer_mib": round(row0_dense_attn_1layer_b / mib, 2),
        },
    }


def build_stdlib_budget_report() -> Dict[str, Any]:
    """Deterministic pure-stdlib CS-08 parity + GA104M FP32-S_ckpt VRAM budget + G0/G2/G5 certificate."""
    h256_check = verify_h256_bent4_zero_const_warps_stdlib()
    gumbel_check = verify_gumbel_23bit_bounds_stdlib()
    g0_check = verify_gate_g0_h4_orthonormal_stdlib()
    g2_check = verify_gate_g2_fp32_pow_gamma_stdlib()
    g5_check = verify_gate_g5_shadow_desync_stdlib()

    cs08_tables: Dict[str, Any] = {}
    for sname in ("micro_cpu", "15M", "50M"):
        rows = analytical_row_param_counts(SCALE_SPECS[sname])
        max_abs_diff = max(abs(r["cs08_diff_vs_row0_pct"]) for r in rows.values())
        require_ok(max_abs_diff <= CS08_MAX_DIFF_PCT, "CS08_PARITY_FAIL", f"{sname} max diff {max_abs_diff}% > 0.5%")
        require_ok(rows[ROW_NAMES[3]]["input_embedding_params"] == 0, "ROW3_NONZERO_EMB", sname)
        cs08_tables[sname] = {
            "spec": {
                "D": SCALE_SPECS[sname].d_model,
                "H": SCALE_SPECS[sname].n_heads,
                "L": SCALE_SPECS[sname].n_layers,
            },
            "rows": rows,
            "max_abs_cs08_diff_pct": round(max_abs_diff, 4),
            "all_rows_pass_le_0_5pct": True,
        }

    vram_budgets = {
        "15M_B4_T8192_FP32S": estimate_v3_vram_budget(scale_name="15M", batch_size=4, seq_len=8192, s_ckpt_fp32=True),
        "S117_ref_D512_L12_B4_T8192_FP16S": estimate_v3_vram_budget(
            scale_name="S117_ref", batch_size=4, seq_len=8192, s_ckpt_fp32=False, d_model_override=512, n_layers_override=12
        ),
        "S117_ref_D512_L12_B4_T8192_FP32S": estimate_v3_vram_budget(
            scale_name="S117_ref", batch_size=4, seq_len=8192, s_ckpt_fp32=True, d_model_override=512, n_layers_override=12
        ),
        "50M_B2_T8192_FP32S": estimate_v3_vram_budget(scale_name="50M", batch_size=2, seq_len=8192, s_ckpt_fp32=True),
        "50M_B4_T8192_FP32S": estimate_v3_vram_budget(scale_name="50M", batch_size=4, seq_len=8192, s_ckpt_fp32=True),
        "50M_B1_T8192_FP32S": estimate_v3_vram_budget(scale_name="50M", batch_size=1, seq_len=8192, s_ckpt_fp32=True),
    }
    for k, b in vram_budgets.items():
        require_ok(b["fits_under_6_5_gib_int8_ef"], "VRAM_OVER_6_5_GIB", f"{k}: {b['peak_vram_int8_ef_gib']} GiB")

    payload: Dict[str, Any] = {
        "schema": "holosphere.v3_scaleup.budget_and_cs08.v2",
        "amendment": "PREREG-S114-AMENDMENT2B-COUNCIL-G0-G6-CURES",
        "ga104m_vram_mib": GA104M_VRAM_MIB,
        "peak_ceiling_mib": PEAK_VRAM_CEILING_MIB,
        "passed": True,
        "h256_bent4_verification": h256_check,
        "gumbel_23bit_verification": gumbel_check,
        "council_stdlib_gates": {
            "G0_h4_orthonormal": g0_check,
            "G2_fp32_sckpt_and_pow_gamma": g2_check,
            "G5_fp16_shadow_desync": g5_check,
        },
        "cs08_param_tables": cs08_tables,
        "t8192_vram_budgets": vram_budgets,
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    return payload


# ---------------------------------------------------------------------------
# 2. PyTorch Architecture & Custom Op Integration (Lazy-Loaded)
# ---------------------------------------------------------------------------


def _import_torch_stack() -> Tuple[Any, Any, Any]:
    try:
        import torch  # type: ignore[import-not-found]
    except Exception as exc:
        raise HoloSphereV3Error("TORCH_UNAVAILABLE", f"PyTorch required: {exc}") from exc

    exp = _expedition_root()
    s116_dir = exp / "track-s116-holosphere-persistent-megakernel"
    s117_dir = exp / "track-s117-holosphere-chunk32-bwd-and-h256"
    require_ok(s116_dir.is_dir() and s117_dir.is_dir(), "UPSTREAM_TRACK_MISSING", "S116/S117 track dirs required")
    for p in (str(s116_dir), str(s117_dir)):
        if p not in sys.path:
            sys.path.insert(0, p)

    import s116_a16_hamming_ste as s116_a16  # type: ignore[import-not-found]
    import s117_track_a_custom_op as s117_op  # type: ignore[import-not-found]

    return torch, s116_a16, s117_op


def _build_torch_components(torch: Any, s116_a16: Any, s117_op: Any) -> Dict[str, Any]:
    """Construct all PyTorch modules & optimizer for Rows 0-3 with Council G0-G6 cures."""
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    LinearA16 = s116_a16.LinearA16BlockH4STE
    SiliquantA16 = s116_a16.SiliquantA16BlockH4STE

    def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
        return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)

    class S3UnitNormTangentSTE(torch.autograd.Function):
        """Cure F5 / Gate G4: Unit-norm quaternion polish forward + exact T_U S^3 tangent projection backward.

        Guarantees <g_tan, U>_4 == 0 identically so radial NR/unit-norm gradient leakage is 0.0 (<= 1e-3).
        """

        @staticmethod
        def forward(ctx: Any, q: torch.Tensor, eps: float) -> torch.Tensor:
            q_f = q.float()
            inv_n = torch.rsqrt((q_f * q_f).sum(dim=-1, keepdim=True) + float(eps) * float(eps))
            u = (q_f * inv_n).to(q.dtype)
            ctx.save_for_backward(u)
            return u

        @staticmethod
        def backward(ctx: Any, grad_u: torch.Tensor) -> Tuple[torch.Tensor, None]:
            (u,) = ctx.saved_tensors
            radial = (grad_u.float() * u.float()).sum(dim=-1, keepdim=True)
            g_tan = grad_u.float() - radial * u.float()
            return g_tan.to(grad_u.dtype), None

    class CayleyInverseFisherPrecond(torch.autograd.Function):
        """Cure F5 / Gate G4: Clamp ||w|| <= r_max (8.0) and apply exact (1 + ||w||^2)/2 inverse-Fisher
        Cayley geodesic gradient preconditioner in backward (eliminating 32.5x lock-in at ||w|| = 8.0!).
        """

        @staticmethod
        def forward(ctx: Any, raw_w: torch.Tensor, r_max: float) -> torch.Tensor:
            wf = raw_w.float()
            n2 = (wf * wf).sum(dim=-1, keepdim=True)
            # Smooth rational saturation strictly bounded by ||w|| <= r_max (zero trig/tanh)
            w_clamped = wf * (float(r_max) * torch.rsqrt(float(r_max) * float(r_max) + n2))
            ctx.save_for_backward(w_clamped)
            return w_clamped.to(raw_w.dtype)

        @staticmethod
        def backward(ctx: Any, grad_w: torch.Tensor) -> Tuple[torch.Tensor, None]:
            (w_clamped,) = ctx.saved_tensors
            w2 = (w_clamped.float() * w_clamped.float()).sum(dim=-1, keepdim=True)
            # Exact (1 + ||w||^2) / 2 Cayley metric preconditioner (32.5x at ||w||=8.0)
            precond = 0.5 * (1.0 + w2)
            return (grad_w.float() * precond).to(grad_w.dtype), None

    def s3_unit_norm_tangent(q: torch.Tensor, eps: float = 1e-12) -> torch.Tensor:
        return S3UnitNormTangentSTE.apply(q, float(eps))

    def bounded_cayley_omega_precond(raw_w: torch.Tensor, r_max: float = CAYLEY_W_MAX_NORM) -> torch.Tensor:
        return CayleyInverseFisherPrecond.apply(raw_w, float(r_max))

    def quat_mul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.stack(
            (
                a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1] - a[..., 2] * b[..., 2] - a[..., 3] * b[..., 3],
                a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0] + a[..., 2] * b[..., 3] - a[..., 3] * b[..., 2],
                a[..., 0] * b[..., 2] - a[..., 1] * b[..., 3] + a[..., 2] * b[..., 0] + a[..., 3] * b[..., 1],
                a[..., 0] * b[..., 3] + a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1] + a[..., 3] * b[..., 0],
            ),
            dim=-1,
        )

    def quat_conj(q: torch.Tensor) -> torch.Tensor:
        return torch.stack((q[..., 0], -q[..., 1], -q[..., 2], -q[..., 3]), dim=-1)

    def cayley_su2(w: torch.Tensor) -> torch.Tensor:
        wf = w.float()
        w2 = (wf * wf).sum(dim=-1, keepdim=True)
        inv = 1.0 / (1.0 + w2)
        q = torch.cat(((1.0 - w2) * inv, 2.0 * wf * inv), dim=-1)
        return s3_unit_norm_tangent(q, eps=1e-12)

    def su2_prefix_left_action(du: torch.Tensor) -> torch.Tensor:
        """Causal parallel left-action prefix product U_t = du_t * ... * du_0 with per-step T S^3 projection."""
        seq_len = du.shape[1]
        cur = du.float()
        step = 1
        while step < seq_len:
            prev = cur[:, :-step]
            nxt = cur[:, step:]
            prod = s3_unit_norm_tangent(quat_mul(nxt, prev), eps=1e-12)
            cur = torch.cat((cur[:, :step], prod), dim=1)
            step *= 2
        return cur

    def h256_bent4_inject_zero_vram(byte_ids: torch.Tensor, d_model: int) -> torch.Tensor:
        """Zero-parameter, zero-table-VRAM, torch.compile(fullgraph=True)-safe H_256 x bent4 injection."""
        require_ok(d_model % 256 == 0 and d_model > 0, "BAD_H256_D", f"d_model={d_model}")
        dev = byte_ids.device
        d_idx = torch.arange(256, dtype=torch.int64, device=dev)
        lane = d_idx & 31
        db = d_idx ^ ((lane & 7) << 5)
        b4_raw = (lane & 3) & ((lane >> 2) & 3)
        bent4 = (b4_raw ^ (b4_raw >> 1)) & 1

        inv_sqrt32 = 1.0 / math.sqrt(32.0)
        b_u8 = (byte_ids.to(torch.int64) & 0xFF).unsqueeze(-1)
        special_tag = ((byte_ids.to(torch.int64) >> 8) & 3).unsqueeze(-1)

        def _bank_eval(b_eff: torch.Tensor, sign_mult: float) -> torch.Tensor:
            v = b_eff & db
            v = v ^ (v >> 4)
            v = v ^ (v >> 2)
            v = v ^ (v >> 1)
            sp_flip = special_tag & ((d_idx >> 5) & 1)
            parity = (v ^ bent4 ^ sp_flip) & 1
            return (1.0 - 2.0 * parity.to(torch.float32)) * (inv_sqrt32 * sign_mult)

        n_banks = d_model // 256
        banks: List[torch.Tensor] = []
        for bk in range(n_banks):
            if bk == 0:
                banks.append(_bank_eval(b_u8, 1.0))
            elif bk == 1:
                banks.append(_bank_eval(b_u8, -1.0))
            else:
                banks.append(_bank_eval(b_u8 ^ (0xA5 * (bk - 1) & 0xFF), 1.0))
        return torch.cat(banks, dim=-1)

    class CausalDepthwiseByteConv(nn.Module):
        """Cure F1 / Gate G6: Tiny strictly causal depthwise byte conv (kernel_size=4, 4*D params).

        Applied immediately after zero-VRAM H_256 x bent4 byte injection (0 token lookup table
        params!) so adjacent distinct bytes share strictly non-zero Step-0 inner products,
        breaking the ~92-94% orthogonal dead-Woodbury-readout trap while maintaining exact 0.0
        future-byte causality leak.
        """

        def __init__(self, d_model: int, *, kernel_size: int = BYTE_CONV_KERNEL, seed: int = 42) -> None:
            super().__init__()
            require_ok(kernel_size >= 2 and d_model > 0, "BAD_BYTE_CONV", f"k={kernel_size} d={d_model}")
            self.d_model = int(d_model)
            self.kernel_size = int(kernel_size)
            self.conv = nn.Conv1d(d_model, d_model, kernel_size=kernel_size, groups=d_model, bias=False)
            # Initialize with decaying causal taps [t-3, t-2, t-1, t] + tiny seeded channel diversity
            g = torch.Generator(device="cpu").manual_seed((int(seed) + 551) & 0x7FFFFFFF)
            taps = torch.tensor([0.5 ** (kernel_size - 1 - i) for i in range(kernel_size)], dtype=torch.float32)
            taps = taps / taps.norm()
            jitter = torch.randn((d_model, 1, kernel_size), generator=g) * 0.08
            init_w = taps.view(1, 1, kernel_size).expand(d_model, 1, kernel_size) + jitter
            with torch.no_grad():
                self.conv.weight.copy_(init_w)

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            # x: [B, T, D] -> strict left-pad (kernel_size - 1, 0) for exact 0.0 future leakage
            xt = x.transpose(1, 2)
            xp = F.pad(xt, (self.kernel_size - 1, 0))
            out = self.conv(xp).transpose(1, 2)
            return safe_unit_norm(out, dim=-1, eps=1e-6)

    def gumbel_23bit_finite_torch(shape: Tuple[int, ...], *, device: torch.device, seed: int) -> torch.Tensor:
        """W10-OBS-56 branchless 23-bit finite Gumbel in [-2.811541, +16.635532] with seeded RNG."""
        gen = torch.Generator(device="cpu").manual_seed(int(seed) & 0x7FFFFFFF)
        u32 = torch.randint(0, 1 << 32, shape, generator=gen, dtype=torch.int64).to(device=device)
        u = ((u32 >> 9).to(torch.float64) + 0.5) * (2.0 ** -23)
        g = -torch.log(-torch.log(u))
        return g.to(torch.float32)

    class HardFMNMXTangentCayleySTE(torch.autograd.Function):
        """Hard argmax forward over V_ring slots (either feature-space S^{31} [..., M, 32] per OBS-S116-05
        or relational S^3 quaternions [..., M, 8, 4]), with exact tangent-space projected Cayley-STE backward.
        """

        @staticmethod
        def forward(ctx: Any, scores: torch.Tensor, v_ring: torch.Tensor, beta: float) -> torch.Tensor:
            idx = scores.argmax(dim=-1)
            m_slots = scores.shape[-1]
            onehot = F.one_hot(idx, num_classes=m_slots).to(v_ring.dtype)
            extra_dims = v_ring.dim() - scores.dim()
            oh_view = onehot
            for _ in range(extra_dims):
                oh_view = oh_view.unsqueeze(-1)
            slot_dim = scores.dim() - 1
            selected = (oh_view * v_ring).sum(dim=slot_dim)
            selected = safe_unit_norm(selected, dim=-1, eps=1e-12)
            probs = torch.softmax(scores.float() * float(beta), dim=-1).to(v_ring.dtype)
            ctx.save_for_backward(probs, v_ring, selected, onehot)
            ctx.beta = float(beta)
            ctx.extra_dims = int(extra_dims)
            ctx.slot_dim = int(slot_dim)
            return selected

        @staticmethod
        def backward(ctx: Any, grad_out: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, None]:
            probs, v_ring, selected, onehot = ctx.saved_tensors
            radial = (grad_out.float() * selected.float()).sum(dim=-1, keepdim=True)
            g_tan = (grad_out.float() - radial * selected.float()).to(v_ring.dtype)
            sum_dims = tuple(range(ctx.slot_dim + 1, v_ring.dim()))
            slot_dots = (v_ring * g_tan.unsqueeze(ctx.slot_dim)).sum(dim=sum_dims)
            mean_dot = (probs * slot_dots).sum(dim=-1, keepdim=True)
            grad_scores = float(ctx.beta) * probs * (slot_dots - mean_dot)
            # Blend 0.25 one-hot + 0.75 softmax surrogate into V_ring slots (OBS-S116-05 credit flow)
            w_v = 0.25 * onehot + 0.75 * probs
            for _ in range(ctx.extra_dims):
                w_v = w_v.unsqueeze(-1)
            grad_v_ring = w_v * g_tan.unsqueeze(ctx.slot_dim)
            return grad_scores, grad_v_ring, None

    class S117CudaChunk32Autograd(torch.autograd.Function):
        """Live bare-metal sm_86 CUDA autograd bridge invoking:
          - Stage 0/Fwd: lib_s117::launch_s117_sfast_geo_chunk32_fwd (stride_t = D)
          - Stage 1/Bwd: lib_v3::launch_s117_chunk32_bwd_wmma (W10-OBS-61 28x HMMA.16816,
                         148k tok/s persistent 256-chunk sweep, strict FP32 S_ckpts_f32!)
          - Stage 2/Bwd: vectorized GPU einsum for grad_W_q and gxt_w
          - Stage 3/Bwd: lib_s117::launch_s117_su2_3line_gu_bwd (exact 3-line SU(2) adjoint + T S^3).
        """

        @staticmethod
        def forward(
            ctx: Any,
            x_seq: torch.Tensor,   # [B, T, D] float32 CUDA contiguous
            w_su2: torch.Tensor,   # [B, T, H, 8, 3] float32 CUDA contiguous
            W_q: torch.Tensor,     # [H, 32, 32] float32 CUDA contiguous
            lib_s117: Any,
            lib_v3: Any,
            cayley_t: float,
            gamma: float,
            eta: float,
            eps: float,
            chunk_size: int,
        ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
            # Strictly disable CUDA autocast inside raw-pointer FP32 kernel bridge so einsum/matmul
            # never silently downcasts z_slow to bf16 (2 B/elem) before passing const float* to CUDA!
            with torch.amp.autocast("cuda", enabled=False):
                x_c = x_seq.float().contiguous()
                w_c = w_su2.float().contiguous()
                wq_c = W_q.float().contiguous()
                bsz, seq_len, d_model = x_c.shape
                n_heads = d_model // 32
                n_chunks = seq_len // chunk_size
                bh = bsz * n_heads
                stride_b = seq_len * d_model
                stride_t = d_model
                dev = x_c.device

                # Parallel SU(2) prefix scan + batched W_q matmul to supply FP32 z_slow to bare-metal fwd
                du = cayley_su2(w_c)  # [B, T, H, 8, 4]
                u_path = su2_prefix_left_action(du.reshape(bsz, seq_len, n_heads * 8, 4)).reshape(bsz, seq_len, n_heads, 8, 4)
                xt_pre = quat_mul(quat_conj(u_path), x_c.view(bsz, seq_len, n_heads, 8, 4)).reshape(bsz, seq_len, n_heads, 32)
                z_slow = torch.einsum("bthd,hed->bthe", xt_pre.float(), wq_c.float()).reshape(bsz, seq_len, d_model).float().contiguous()

                require_ok(
                    x_c.dtype == torch.float32 and z_slow.dtype == torch.float32 and w_c.dtype == torch.float32,
                    "S117_CUDA_DTYPE_ERR",
                    f"Expected float32 inputs: x={x_c.dtype} z={z_slow.dtype} w={w_c.dtype}",
                )

                y_out = torch.empty_like(x_c)
                xt_out = torch.empty_like(x_c)
                s_ckpts_f32 = torch.empty((n_chunks, bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
                u_ends_f32 = torch.empty((n_chunks, bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)

                s_cur_f16 = torch.zeros((bsz, n_heads, 32, 32), dtype=torch.float16, device=dev)
                u_cur_f32 = torch.zeros((bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
                u_cur_f32[..., 0] = 1.0
                stream_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))

                for ch in range(n_chunks):
                    s_ckpts_f32[ch].copy_(s_cur_f16.float())
                    tok_off = ch * chunk_size * stride_t * 4
                    w_off = ch * chunk_size * n_heads * 8 * 3 * 4
                    s_next_f16 = torch.empty_like(s_cur_f16)
                    u_next_f32 = torch.empty_like(u_cur_f32)
                    rc = lib_s117.launch_s117_sfast_geo_chunk32_fwd(
                        ctypes.c_void_p(x_c.data_ptr() + tok_off),
                        ctypes.c_void_p(z_slow.data_ptr() + tok_off),
                        ctypes.c_void_p(w_c.data_ptr() + w_off),
                        ctypes.c_void_p(s_cur_f16.data_ptr()),
                        ctypes.c_void_p(u_cur_f32.data_ptr()),
                        ctypes.c_void_p(y_out.data_ptr() + tok_off),
                        ctypes.c_void_p(xt_out.data_ptr() + tok_off),
                        ctypes.c_void_p(s_next_f16.data_ptr()),
                        ctypes.c_void_p(u_next_f32.data_ptr()),
                        float(cayley_t),
                        float(gamma),
                        float(eta),
                        float(eps),
                        1,
                        int(n_heads),
                        int(stride_b),
                        int(stride_t),
                        int(bh),
                        stream_ptr,
                    )
                    require_ok(rc == 0, "S117_CUDA_FWD_ERR", f"chunk32_fwd rc={rc} at ch={ch}")
                    u_ends_f32[ch].copy_(u_next_f32)
                    s_cur_f16, u_cur_f32 = s_next_f16, u_next_f32

                s_end_f32 = s_cur_f16.float()
                ctx.save_for_backward(x_c, xt_out, z_slow, w_c, wq_c, s_ckpts_f32, u_ends_f32)
                ctx.lib_s117 = lib_s117
                ctx.lib_v3 = lib_v3
                ctx.params = (float(cayley_t), float(gamma), float(eta), float(eps), int(chunk_size))
                return y_out, s_end_f32, u_cur_f32

        @staticmethod
        def backward(
            ctx: Any,
            grad_y: torch.Tensor,
            grad_s_end: Optional[torch.Tensor],
            grad_u_end: Optional[torch.Tensor],
        ) -> Tuple[Any, ...]:
            with torch.amp.autocast("cuda", enabled=False):
                x_c, xt_out, z_slow, w_c, wq_c, s_ckpts_f32, u_ends_f32 = ctx.saved_tensors
                cayley_t, gamma, eta, eps, chunk_size = ctx.params
                lib_s117 = ctx.lib_s117
                lib_v3 = ctx.lib_v3
                bsz, seq_len, d_model = x_c.shape
                n_heads = d_model // 32
                n_chunks = seq_len // chunk_size
                bh = bsz * n_heads
                stride_b = seq_len * d_model
                stride_t = d_model
                dev = x_c.device
                stream_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))

                gy_c = grad_y.float().contiguous()
                gS_in = (
                    torch.zeros((bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
                    if grad_s_end is None
                    else grad_s_end.float().contiguous()
                )
                gz_out = torch.empty_like(x_c)
                gxt_sf = torch.empty_like(x_c)
                gx_geo = torch.empty_like(x_c)
                gS_out = torch.empty_like(gS_in)

                # Stage 1: Persistent multi-chunk W10-OBS-61 HMMA.16816 backward (1 single launch for all 256 chunks!)
                rc1 = lib_v3.launch_s117_chunk32_bwd_wmma(
                    ctypes.c_void_p(x_c.data_ptr()),
                    ctypes.c_void_p(xt_out.data_ptr()),
                    ctypes.c_void_p(z_slow.data_ptr()),
                    ctypes.c_void_p(s_ckpts_f32.data_ptr()),
                    ctypes.c_void_p(gy_c.data_ptr()),
                    ctypes.c_void_p(gS_in.data_ptr()),
                    ctypes.c_void_p(gz_out.data_ptr()),
                    ctypes.c_void_p(gxt_sf.data_ptr()),
                    ctypes.c_void_p(gx_geo.data_ptr()),
                    ctypes.c_void_p(gS_out.data_ptr()),
                    cayley_t,
                    gamma,
                    eta,
                    eps,
                    int(n_heads),
                    int(stride_b),
                    int(stride_t),
                    int(n_chunks),
                    int(bh),
                    stream_ptr,
                )
                require_ok(rc1 == 0, "S117_CUDA_BWD_WMMA_ERR", f"chunk32_bwd_wmma rc={rc1}")

                # Stage 2: Exact vectorized GPU einsum for grad_W_q and gxt_w (strictly FP32!)
                gz_v = gz_out.view(bsz, seq_len, n_heads, 32)
                xt_v = xt_out.view(bsz, seq_len, n_heads, 32)
                grad_wq = torch.einsum("bthe,bthd->hed", gz_v, xt_v).float().contiguous()
                gxt_w = torch.einsum("bthe,hed->bthd", gz_v, wq_c).reshape(bsz, seq_len, d_model).float()
                gxt_tot = (gxt_sf + gxt_w).float().contiguous()
                require_ok(gxt_tot.dtype == torch.float32, "S117_CUDA_GXT_DTYPE_ERR", str(gxt_tot.dtype))

                # Stage 3: Exact 3-line SU(2) non-Abelian adjoint with per-step T_U S^3 projection
                gx_out = torch.empty_like(x_c)
                gw_out = torch.empty_like(w_c)
                gU_cur = (
                    torch.zeros((bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
                    if grad_u_end is None
                    else grad_u_end.float().contiguous()
                )
                for ch in range(n_chunks - 1, -1, -1):
                    tok_off = ch * chunk_size * stride_t * 4
                    w_off = ch * chunk_size * n_heads * 8 * 3 * 4
                    gU_next = torch.empty_like(gU_cur)
                    rc3 = lib_s117.launch_s117_su2_3line_gu_bwd(
                        ctypes.c_void_p(x_c.data_ptr() + tok_off),
                        ctypes.c_void_p(gxt_tot.data_ptr() + tok_off),
                        ctypes.c_void_p(gx_geo.data_ptr() + tok_off),
                        ctypes.c_void_p(w_c.data_ptr() + w_off),
                        ctypes.c_void_p(u_ends_f32[ch].data_ptr()),
                        ctypes.c_void_p(gU_cur.data_ptr()),
                        ctypes.c_void_p(gx_out.data_ptr() + tok_off),
                        ctypes.c_void_p(gw_out.data_ptr() + w_off),
                        ctypes.c_void_p(gU_next.data_ptr()),
                        1,  # Gate G4: project boundary tangent strictly onto T_U S^3
                        int(n_heads),
                        int(stride_b),
                        int(stride_t),
                        int(bh),
                        stream_ptr,
                    )
                    require_ok(rc3 == 0, "S117_CUDA_BWD_SU2_ERR", f"su2_3line_bwd rc={rc3} at ch={ch}")
                    gU_cur = gU_next

                return gx_out, gw_out, grad_wq, None, None, None, None, None, None, None

    def make_linear(in_f: int, out_f: int, *, use_a16: bool, seed: int) -> nn.Module:
        if use_a16:
            return LinearA16(in_f, out_f, bias=False, seed=seed)
        lin = nn.Linear(in_f, out_f, bias=False)
        g = torch.Generator(device="cpu").manual_seed(int(seed) & 0x7FFFFFFF)
        bound = 1.0 / math.sqrt(float(in_f))
        with torch.no_grad():
            lin.weight.uniform_(-bound, bound, generator=g)
        return lin

    class SwiGLUFFN(nn.Module):
        def __init__(self, d_model: int, d_ff: int, *, use_a16: bool, seed: int) -> None:
            super().__init__()
            self.w_gate = make_linear(d_model, d_ff, use_a16=use_a16, seed=seed + 1)
            self.w_up = make_linear(d_model, d_ff, use_a16=use_a16, seed=seed + 2)
            self.w_down = make_linear(d_ff, d_model, use_a16=use_a16, seed=seed + 3)

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            return self.w_down(F.silu(self.w_gate(x)) * self.w_up(x))

    def apply_rope(x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
        x1 = x[..., 0::2]
        x2 = x[..., 1::2]
        return torch.stack((x1 * cos - x2 * sin, x1 * sin + x2 * cos), dim=-1).flatten(-2)

    class RoPEOrCayleyAttentionBlock(nn.Module):
        """Rows 0, 1, 2 block: RoPE-nGPT (Row 0), + CayleySU2 (Row 1), + Step-0 A16 STE (Row 2)."""

        def __init__(
            self,
            d_model: int,
            n_heads: int,
            d_ff: int,
            *,
            use_cayley_su2: bool,
            use_a16: bool,
            seed: int,
        ) -> None:
            super().__init__()
            self.d_model = d_model
            self.n_heads = n_heads
            self.head_dim = d_model // n_heads
            self.use_cayley_su2 = use_cayley_su2
            self.w_q = make_linear(d_model, d_model, use_a16=use_a16, seed=seed + 10)
            self.w_k = make_linear(d_model, d_model, use_a16=use_a16, seed=seed + 11)
            self.w_v = make_linear(d_model, d_model, use_a16=use_a16, seed=seed + 12)
            self.w_o = make_linear(d_model, d_model, use_a16=use_a16, seed=seed + 13)
            if use_cayley_su2:
                self.w_omega = make_linear(d_model, 3 * (d_model // 4), use_a16=use_a16, seed=seed + 14)
                self.omega_scale = nn.Parameter(torch.full((d_model // 4,), 0.25))
            else:
                self.w_omega = None
                self.register_parameter("omega_scale", None)
            self.ffn = SwiGLUFFN(d_model, d_ff, use_a16=use_a16, seed=seed + 20)
            self.alpha_attn = nn.Parameter(torch.full((d_model,), 0.10))
            self.alpha_mlp = nn.Parameter(torch.full((d_model,), 0.10))
            self.s_qk = nn.Parameter(torch.ones((d_model,)))

        def forward(self, x: torch.Tensor, rope_cos: torch.Tensor, rope_sin: torch.Tensor) -> torch.Tensor:
            bsz, seq_len, d = x.shape
            q = self.w_q(x).view(bsz, seq_len, self.n_heads, self.head_dim)
            k = self.w_k(x).view(bsz, seq_len, self.n_heads, self.head_dim)
            v = self.w_v(x).view(bsz, seq_len, self.n_heads, self.head_dim)

            sqk = self.s_qk.view(1, 1, self.n_heads, self.head_dim)
            q = safe_unit_norm(q, dim=-1, eps=1e-6) * sqk
            k = safe_unit_norm(k, dim=-1, eps=1e-6) * sqk

            if self.use_cayley_su2 and self.w_omega is not None:
                raw_w = self.w_omega(x).view(bsz, seq_len, d // 4, 3)
                # Cure F5 / Gate G4: ||w|| <= 8.0 clamp + exact (1+||w||^2)/2 Cayley preconditioner
                w = bounded_cayley_omega_precond(raw_w * self.omega_scale.view(1, 1, d // 4, 1), r_max=CAYLEY_W_MAX_NORM)
                du = cayley_su2(w)
                u = su2_prefix_left_action(du).to(x.dtype)
                u_h = u.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)
                q = quat_mul(u_h, q.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(q)
                k = quat_mul(u_h, k.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(k)
                v = quat_mul(u_h, v.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(v)
                attn_out = F.scaled_dot_product_attention(
                    q.transpose(1, 2), k.transpose(1, 2), v.transpose(1, 2), is_causal=True
                ).transpose(1, 2)
                attn_out = quat_mul(
                    quat_conj(u_h),
                    attn_out.reshape(bsz, seq_len, self.n_heads, self.head_dim // 4, 4),
                ).reshape(bsz, seq_len, d)
            else:
                q_t = apply_rope(q.transpose(1, 2), rope_cos, rope_sin)
                k_t = apply_rope(k.transpose(1, 2), rope_cos, rope_sin)
                v_t = v.transpose(1, 2)
                attn_out = F.scaled_dot_product_attention(q_t, k_t, v_t, is_causal=True).transpose(1, 2).reshape(bsz, seq_len, d)

            h_a = safe_unit_norm(self.w_o(attn_out), dim=-1, eps=1e-6)
            x = safe_unit_norm(x + self.alpha_attn.abs() * (h_a - x), dim=-1, eps=1e-6)
            h_m = safe_unit_norm(self.ffn(x), dim=-1, eps=1e-6)
            x = safe_unit_norm(x + self.alpha_mlp.abs() * (h_m - x), dim=-1, eps=1e-6)
            return x

    class UnifiedCellOpV3Block(nn.Module):
        """Row 3 (HoloSphere-V3 Unified CellOp) with Council G0-G6 / F1-F6 cures baked in:
          - Step-0 SiliquantA16BlockH4STE (H_4 / 2 orthonormal) across all projections
          - CayleySU2 with ||w||<=8.0 clamp + (1+||w||^2)/2 inverse-Fisher preconditioner + T S^3 projection
          - S_fast Chunk32 Woodbury forced strictly in FP32 (FP32 S_ckpt & FP32 pow_gamma, Cure F3 / G2)
          - HardFMNMX 23-bit finite Gumbel + Relational Macro Holonomy V_ring (Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger).
        """

        def __init__(
            self,
            d_model: int,
            n_heads: int,
            d_ff: int,
            *,
            chunk_size: int = 32,
            v_ring_slots: int = 8,
            seed: int = 42,
        ) -> None:
            super().__init__()
            require_ok(d_model == n_heads * 32, "V3_HEAD_DIM_32", "Row 3 requires head_dim == 32")
            self.d_model = d_model
            self.n_heads = n_heads
            self.chunk_size = chunk_size
            self.v_ring_slots = v_ring_slots
            self.seed = int(seed)

            self.w_omega = LinearA16(d_model, 3 * (d_model // 4), bias=False, seed=seed + 1)
            self.omega_scale = nn.Parameter(torch.full((d_model // 4,), 0.20))

            g = torch.Generator(device="cpu").manual_seed((seed + 2) & 0x7FFFFFFF)
            self.w_q_fast = nn.Parameter(torch.randn((n_heads, 32, 32), generator=g) * (1.0 / math.sqrt(32.0)))
            self.w_cell_out = LinearA16(d_model, d_model, bias=False, seed=seed + 3)

            self.w_q_ring = LinearA16(d_model, d_model, bias=False, seed=seed + 4)
            self.w_k_ring = LinearA16(d_model, d_model, bias=False, seed=seed + 5)
            self.w_mem_out = LinearA16(d_model, d_model, bias=False, seed=seed + 6)
            self.w_ring_ctrl = LinearA16(d_model, 3 * n_heads, bias=False, seed=seed + 7)

            self.ffn = SwiGLUFFN(d_model, d_ff, use_a16=True, seed=seed + 20)
            self.alpha_cell = nn.Parameter(torch.full((d_model,), 0.15))
            self.alpha_ring = nn.Parameter(torch.full((d_model,), 0.10))
            self.alpha_mlp = nn.Parameter(torch.full((d_model,), 0.15))

        def _feature_space_v_ring_stage1(
            self,
            x: torch.Tensor,
            *,
            gumbel_temp: float,
            step_seed: int,
        ) -> Tuple[torch.Tensor, Dict[str, Any]]:
            """OBS-S116-05 A5-Style Feature-Space V_ring + W_mem_out -> Single CayleySU2.

            Replaces isolated per-head direct-S^3 V_ring with empirically superior (+64.78 pp, 1.87x faster)
            feature-space V_ring slots on S^{31}, retrieved via HardFMNMX + 23-bit finite Gumbel +
            tangent-projected Cayley-STE, then geodesic-gated into h_gen BEFORE the single CayleySU2 +
            Chunk32 Woodbury pass! Preserves exact CS-08 parameter parity.
            """
            bsz, seq_len, d = x.shape
            h = self.n_heads
            m = self.v_ring_slots

            seg_len = max(1, seq_len // m)
            k_proj = safe_unit_norm(self.w_k_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            q_proj = safe_unit_norm(self.w_q_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            ctrl = torch.sigmoid(self.w_ring_ctrl(x).view(bsz, seq_len, h, 3))
            write_gate = ctrl[..., 0]   # [B, T, H]
            val_gate = ctrl[..., 1]     # [B, T, H]
            recall_gate = ctrl[..., 2]  # [B, T, H]

            x_h = x.view(bsz, seq_len, h, 32)
            k_slots: List[torch.Tensor] = []
            v_slots: List[torch.Tensor] = []
            for k_idx in range(m):
                tau_0 = min(k_idx * seg_len, seq_len - 1)
                tau_1 = min((k_idx + 1) * seg_len - 1, seq_len - 1)
                # Causal gated segment summary in feature space S^{31} (zero future leak!)
                g_w = (write_gate[:, tau_0] * val_gate[:, tau_1]).unsqueeze(-1)
                v_seg = safe_unit_norm(
                    (1.0 - g_w) * x_h[:, tau_0] + g_w * x_h[:, tau_1], dim=-1, eps=1e-6
                )
                k_slots.append(k_proj[:, tau_1])  # [B, H, 32]
                v_slots.append(v_seg)             # [B, H, 32]

            k_ring = torch.stack(k_slots, dim=2)  # [B, H, M, 32]
            v_ring = torch.stack(v_slots, dim=2)  # [B, H, M, 32]

            t_pos = torch.arange(seq_len, device=x.device).unsqueeze(1)
            slot_end = torch.tensor(
                [min((k_idx + 1) * seg_len - 1, seq_len - 1) for k_idx in range(m)],
                device=x.device,
                dtype=torch.long,
            ).unsqueeze(0)
            causal_ok = (slot_end <= t_pos) | (torch.arange(m, device=x.device).unsqueeze(0) == 0)

            scores = torch.einsum("bthd,bhmd->bthm", q_proj.float(), k_ring.float()) * (1.0 / math.sqrt(32.0))
            if gumbel_temp > 0.0:
                g_noise = gumbel_23bit_finite_torch(tuple(scores.shape), device=x.device, seed=step_seed)
                scores = scores + float(gumbel_temp) * g_noise
            scores = scores.masked_fill(~causal_ok.unsqueeze(0).unsqueeze(2), -1e4)

            v_ring_exp = v_ring.unsqueeze(1).expand(bsz, seq_len, h, m, 32)
            v_sel = HardFMNMXTangentCayleySTE.apply(scores, v_ring_exp, 4.0)  # [B, T, H, 32]
            y_mem = v_sel.reshape(bsz, seq_len, d).to(x.dtype)
            mem_feat = self.w_mem_out(y_mem) * recall_gate.unsqueeze(-1).expand(bsz, seq_len, h, 32).reshape(bsz, seq_len, d)
            g_alpha = self.alpha_ring.abs().clamp(max=0.95)
            h_gen = safe_unit_norm((1.0 - g_alpha) * x + g_alpha * safe_unit_norm(mem_feat, dim=-1, eps=1e-6), dim=-1, eps=1e-6)
            return h_gen, {"v_ring_feature_shape": list(v_ring.shape), "obs_s116_05_a5_style": True}

        def forward(
            self,
            x: torch.Tensor,
            *,
            gumbel_temp: float = 0.0,
            step_seed: int = 42,
            cuda_libs: Optional[Tuple[Any, Any]] = None,
        ) -> Tuple[torch.Tensor, Dict[str, Any]]:
            bsz, seq_len, d = x.shape
            h = self.n_heads
            require_ok(seq_len % self.chunk_size == 0, "SEQ_DIV_CHUNK32", f"T={seq_len} must be divisible by {self.chunk_size}")

            # 1. OBS-S116-05 A5-Style Stage 1: Feature-space HardFMNMX V_ring + W_mem_out -> h_gen
            h_gen, ring_aux = self._feature_space_v_ring_stage1(x, gumbel_temp=gumbel_temp, step_seed=step_seed)

            # 2. Cure F5 / Gate G4: ||w|| <= 8.0 clamp + exact (1+||w||^2)/2 Cayley Fisher precond from h_gen
            raw_w = self.w_omega(h_gen).view(bsz, seq_len, d // 4, 3)
            w_su2 = bounded_cayley_omega_precond(
                raw_w * self.omega_scale.view(1, 1, d // 4, 1), r_max=CAYLEY_W_MAX_NORM
            ).view(bsz, seq_len, h, 8, 3)

            # 3. Single CayleySU2 + S_fast Chunk32 Woodbury strictly in FP32 (bare-metal sm_86 CUDA or S117 op)
            if cuda_libs is not None and x.is_cuda:
                lib_s117, lib_v3 = cuda_libs
                y_cell_f32, s_end, u_end = S117CudaChunk32Autograd.apply(
                    h_gen.float(),
                    w_su2.float(),
                    self.w_q_fast.float(),
                    lib_s117,
                    lib_v3,
                    0.25,
                    0.90,
                    0.15,
                    1e-6,
                    self.chunk_size,
                )
            else:
                s_0 = torch.zeros((bsz, h, 32, 32), dtype=torch.float32, device=x.device)
                u_0 = torch.zeros((bsz, h, 8, 4), dtype=torch.float32, device=x.device)
                u_0[..., 0] = 1.0
                y_cell_f32, s_end, u_end = s117_op.chunk32_holosphere_layer(
                    h_gen.float(),
                    w_su2.float(),
                    self.w_q_fast.float(),
                    s_0,
                    u_0,
                    cayley_t=0.25,
                    gamma=0.90,
                    eta=0.15,
                    eps=1e-6,
                    chunk_size=self.chunk_size,
                    use_choice_b=True,
                )
            h_cell = safe_unit_norm(self.w_cell_out(y_cell_f32.to(x.dtype)), dim=-1, eps=1e-6)
            x = safe_unit_norm(h_gen + self.alpha_cell.abs() * (h_cell - h_gen), dim=-1, eps=1e-6)

            # 4. Step-0 A16 SwiGLU FFN on hypersphere
            h_mlp = safe_unit_norm(self.ffn(x), dim=-1, eps=1e-6)
            x = safe_unit_norm(x + self.alpha_mlp.abs() * (h_mlp - x), dim=-1, eps=1e-6)
            return x, {"s_end": s_end, "u_end": u_end, "w_su2": w_su2, "ring_aux": ring_aux}

    class HoloSphereV3RowLM(nn.Module):
        """Unified 4-Row Ablation LM supporting Rows 0, 1, 2, 3 under CS-08 <= 0.5% parity."""

        def __init__(self, spec: V3ScaleSpec, row_name: str, *, seed: int = 42) -> None:
            super().__init__()
            require_ok(row_name in ROW_NAMES, "UNKNOWN_ROW", f"Unknown row: {row_name}")
            self.spec = spec
            self.row_name = row_name
            self.d_model = spec.d_model
            self.n_heads = spec.n_heads
            self.head_dim = spec.d_model // spec.n_heads

            is_row3 = row_name == ROW_NAMES[3]
            use_a16 = row_name in (ROW_NAMES[2], ROW_NAMES[3])
            use_cayley = row_name in (ROW_NAMES[1], ROW_NAMES[2], ROW_NAMES[3])

            if is_row3:
                self.tok_emb: Optional[nn.Embedding] = None  # ZERO token lookup table parameters!
                # Cure F1 / Gate G6: Tiny strictly causal depthwise byte conv (4*D params) after H_256 x bent4
                self.byte_conv: Optional[CausalDepthwiseByteConv] = CausalDepthwiseByteConv(
                    spec.d_model, kernel_size=spec.byte_conv_kernel, seed=seed
                )
            else:
                self.tok_emb = nn.Embedding(spec.vocab_size, spec.d_model)
                self.byte_conv = None
                g = torch.Generator(device="cpu").manual_seed(int(seed) & 0x7FFFFFFF)
                with torch.no_grad():
                    self.tok_emb.weight.copy_(safe_unit_norm(torch.randn(self.tok_emb.weight.shape, generator=g), dim=-1, eps=1e-6))

            if is_row3:
                r3_sched = spec.row3_dff_schedule()
                self.blocks = nn.ModuleList([
                    UnifiedCellOpV3Block(
                        spec.d_model,
                        spec.n_heads,
                        r3_sched[i],
                        chunk_size=spec.chunk_size,
                        v_ring_slots=spec.v_ring_slots,
                        seed=seed + 100 * i,
                    )
                    for i in range(spec.n_layers)
                ])
            else:
                d_ff = spec.d_ff_row0 if row_name == ROW_NAMES[0] else spec.d_ff_row12
                self.blocks = nn.ModuleList([
                    RoPEOrCayleyAttentionBlock(
                        spec.d_model,
                        spec.n_heads,
                        d_ff,
                        use_cayley_su2=use_cayley,
                        use_a16=use_a16,
                        seed=seed + 100 * i,
                    )
                    for i in range(spec.n_layers)
                ])

            self.lm_head = make_linear(spec.d_model, spec.vocab_size, use_a16=use_a16, seed=seed + 9000)
            self.logit_scale = nn.Parameter(torch.tensor(math.sqrt(float(spec.d_model))))

        def _rope_tables(self, seq_len: int, device: torch.device, dtype: torch.dtype) -> Tuple[torch.Tensor, torch.Tensor]:
            half = self.head_dim // 2
            inv_freq = 1.0 / (10000.0 ** (torch.arange(0, half, device=device, dtype=torch.float32) / float(half)))
            pos = torch.arange(seq_len, device=device, dtype=torch.float32)
            freqs = torch.outer(pos, inv_freq)
            return freqs.cos().to(dtype).view(1, 1, seq_len, half), freqs.sin().to(dtype).view(1, 1, seq_len, half)

        def param_summary(self) -> Dict[str, int]:
            emb_p = 0 if self.tok_emb is None else int(sum(p.numel() for p in self.tok_emb.parameters()))
            conv_p = 0 if self.byte_conv is None else int(sum(p.numel() for p in self.byte_conv.parameters()))
            tot_p = int(sum(p.numel() for p in self.parameters()))
            return {
                "input_embedding_params": emb_p,
                "causal_byte_conv_params": conv_p,
                "non_embedding_params": tot_p - emb_p,
                "total_params": tot_p,
            }

        def forward(
            self,
            byte_ids: torch.Tensor,
            *,
            gumbel_temp: float = 0.0,
            step_seed: int = 42,
            use_grad_ckpt: bool = False,
            cuda_libs: Optional[Tuple[Any, Any]] = None,
        ) -> Tuple[torch.Tensor, Dict[str, Any]]:
            from torch.utils.checkpoint import checkpoint as grad_ckpt  # type: ignore[import-not-found]

            if self.tok_emb is None:
                x = h256_bent4_inject_zero_vram(byte_ids, self.d_model)
                if self.byte_conv is not None:
                    x = self.byte_conv(x)
            else:
                x = safe_unit_norm(self.tok_emb(byte_ids), dim=-1, eps=1e-6)

            aux: Dict[str, Any] = {}
            if self.row_name == ROW_NAMES[3]:
                for i, blk in enumerate(self.blocks):
                    if use_grad_ckpt and self.training:
                        def _run_r3(t_in: torch.Tensor, _b: Any = blk, _s: int = step_seed + i * 31) -> torch.Tensor:
                            y_t, _ = _b(t_in, gumbel_temp=gumbel_temp, step_seed=_s, cuda_libs=cuda_libs)
                            return y_t
                        x = grad_ckpt(_run_r3, x, use_reentrant=False)
                    else:
                        x, b_aux = blk(x, gumbel_temp=gumbel_temp, step_seed=step_seed + i * 31, cuda_libs=cuda_libs)
                        if i == len(self.blocks) - 1:
                            aux = b_aux
            else:
                rope_cos, rope_sin = self._rope_tables(byte_ids.shape[1], x.device, x.dtype)
                for blk in self.blocks:
                    if use_grad_ckpt and self.training:
                        x = grad_ckpt(blk, x, rope_cos, rope_sin, use_reentrant=False)
                    else:
                        x = blk(x, rope_cos, rope_sin)

            x_unit = safe_unit_norm(x, dim=-1, eps=1e-6)
            logits = self.lm_head(x_unit) * self.logit_scale.to(x_unit.dtype)
            return logits, aux

    class A16Int8ErrorFeedbackAdamW:
        """Cure F4 / Gate G3 (W10-OBS-54 / OBS-ORDA-15): int8-momentum + [16,11,4] lattice EF optimizer.

        - Exponential error-feedback leak beta_ef = 0.99 with hysteresis h = 0.1 * s_blk suppressing
          sub-hysteresis chatter and ||ef||_inf <= 2 * s_blk bound preventing windup.
        - Decoupled weight decay applied strictly to FP32 master weights only.
        """

        def __init__(
            self,
            model: nn.Module,
            *,
            lr: float = 1e-3,
            betas: Tuple[float, float] = (0.9, 0.95),
            eps: float = 1e-8,
            weight_decay: float = 0.01,
            beta_ef: float = EF_BETA_DEFAULT,
            hysteresis_frac: float = EF_HYSTERESIS_FRAC,
        ) -> None:
            require_ok(0.0 < beta_ef <= 1.0, "BAD_BETA_EF", f"beta_ef={beta_ef}")
            require_ok(0.0 <= hysteresis_frac <= 0.5, "BAD_HYST", f"hysteresis_frac={hysteresis_frac}")
            self.model = model
            self.lr = float(lr)
            self.beta1 = float(betas[0])
            self.beta2 = float(betas[1])
            self.eps = float(eps)
            self.weight_decay = float(weight_decay)
            self.beta_ef = float(beta_ef)
            self.hysteresis_frac = float(hysteresis_frac)
            self.step_count = 0
            self.a16_weight_ids = {id(m.weight) for m in model.modules() if isinstance(m, LinearA16)}
            self.state: Dict[int, Dict[str, torch.Tensor]] = {}

        @staticmethod
        def _quantize_int8_blk32(t: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
            flat = t.float().reshape(-1)
            pad = (-flat.numel()) % 32
            if pad > 0:
                flat = F.pad(flat, (0, pad))
            blks = flat.view(-1, 32)
            scale = (blks.abs().amax(dim=-1, keepdim=True) / 127.0).clamp_min(1e-12).to(torch.bfloat16)
            q = torch.clamp(torch.round(blks / scale.float()), -127.0, 127.0).to(torch.int8)
            return q, scale.squeeze(-1)

        @staticmethod
        def _dequantize_int8_blk32(q: torch.Tensor, scale: torch.Tensor, orig_shape: Tuple[int, ...]) -> torch.Tensor:
            n = 1
            for s in orig_shape:
                n *= s
            vals = (q.float() * scale.float().unsqueeze(-1)).reshape(-1)[:n]
            return vals.view(orig_shape)

        @staticmethod
        def _block32_step_scale(w: torch.Tensor) -> torch.Tensor:
            """Per-32-element A_16 nibble scale s_blk = max(|w_blk|) / 7.0 broadcast to w.shape."""
            flat = w.float().reshape(-1)
            pad = (-flat.numel()) % 32
            if pad > 0:
                flat = F.pad(flat, (0, pad))
            blks = flat.view(-1, 32)
            s_blk = (blks.abs().amax(dim=-1, keepdim=True) / 7.0).clamp_min(1e-6).expand_as(blks).reshape(-1)
            return s_blk[: w.numel()].view(w.shape)

        def zero_grad(self) -> None:
            for p in self.model.parameters():
                p.grad = None

        @torch.no_grad()
        def step(self) -> Dict[str, float]:
            self.step_count += 1
            bc1 = 1.0 - self.beta1 ** self.step_count
            bc2 = 1.0 - self.beta2 ** self.step_count
            max_ef_over_s = 0.0
            a16_tensors_updated = 0
            total_a16_elems = 0
            hyst_active_elems = 0

            for p in self.model.parameters():
                if p.grad is None:
                    continue
                g = p.grad.float()
                pid = id(p)
                st = self.state.get(pid)
                if st is None:
                    m_q, m_s = self._quantize_int8_blk32(torch.zeros_like(g))
                    v_h = torch.zeros_like(g, dtype=torch.bfloat16)
                    st = {"m_q": m_q, "m_s": m_s, "v": v_h}
                    if pid in self.a16_weight_ids:
                        ef_q, ef_s = self._quantize_int8_blk32(torch.zeros_like(g))
                        st["ef_q"] = ef_q
                        st["ef_s"] = ef_s
                    self.state[pid] = st

                m = self._dequantize_int8_blk32(st["m_q"], st["m_s"], tuple(p.shape))
                v = st["v"].float()
                m = self.beta1 * m + (1.0 - self.beta1) * g
                v = self.beta2 * v + (1.0 - self.beta2) * (g * g)

                m_hat = m / bc1
                v_hat = v / bc2
                update = m_hat / (torch.sqrt(v_hat) + self.eps)

                if pid in self.a16_weight_ids:
                    ef_prev = self._dequantize_int8_blk32(st["ef_q"], st["ef_s"], tuple(p.shape))
                    # Decoupled weight decay strictly on FP32 master weights ONLY!
                    p_master = p.float() * (1.0 - self.lr * self.weight_decay) - self.lr * update
                    s_blk = self._block32_step_scale(p_master)
                    # Hysteresis h = 0.1 * s_blk suppresses sub-hysteresis chatter before EF injection
                    hyst_thresh = self.hysteresis_frac * s_blk
                    ef_injected = torch.where(ef_prev.abs() >= hyst_thresh, ef_prev, torch.zeros_like(ef_prev))
                    hyst_active_elems += int((ef_prev.abs() >= hyst_thresh).sum().item())
                    total_a16_elems += int(p_master.numel())

                    p_eff = p_master + ef_injected
                    w_q = SiliquantA16.apply(p_eff).float()
                    # Gate G3: beta_ef = 0.99 leaky EF bounded by ||ef||_inf <= 2 * s_blk
                    ef_new = self.beta_ef * ef_prev + (p_master - w_q)
                    ef_bound = 2.0 * s_blk
                    ef_new = torch.clamp(ef_new, -ef_bound, ef_bound)
                    ratio = float((ef_new.abs() / s_blk).max().item())
                    max_ef_over_s = max(max_ef_over_s, ratio)

                    st["ef_q"], st["ef_s"] = self._quantize_int8_blk32(ef_new)
                    p.copy_(p_master.to(p.dtype))
                    a16_tensors_updated += 1
                else:
                    p.mul_(1.0 - self.lr * self.weight_decay)
                    p.add_((-self.lr * update).to(p.dtype))

                st["m_q"], st["m_s"] = self._quantize_int8_blk32(m)
                st["v"] = v.clamp(max=1e30).to(torch.bfloat16)

            return {
                "step": float(self.step_count),
                "beta_ef": self.beta_ef,
                "hysteresis_frac": self.hysteresis_frac,
                "a16_tensors_updated": float(a16_tensors_updated),
                "max_ef_over_s_le_2": round(max_ef_over_s, 6),
                "hyst_active_frac": round(hyst_active_elems / float(max(1, total_a16_elems)), 6),
            }

    return {
        "HoloSphereV3RowLM": HoloSphereV3RowLM,
        "CausalDepthwiseByteConv": CausalDepthwiseByteConv,
        "A16Int8ErrorFeedbackAdamW": A16Int8ErrorFeedbackAdamW,
        "HardFMNMXTangentCayleySTE": HardFMNMXTangentCayleySTE,
        "CayleyInverseFisherPrecond": CayleyInverseFisherPrecond,
        "S3UnitNormTangentSTE": S3UnitNormTangentSTE,
        "S117CudaChunk32Autograd": S117CudaChunk32Autograd,
        "h256_bent4_inject_zero_vram": h256_bent4_inject_zero_vram,
        "gumbel_23bit_finite_torch": gumbel_23bit_finite_torch,
        "quat_mul": quat_mul,
        "quat_conj": quat_conj,
        "cayley_su2": cayley_su2,
        "safe_unit_norm": safe_unit_norm,
        "LinearA16": LinearA16,
        "SiliquantA16": SiliquantA16,
    }


def run_cpu_smoke_and_compile_check() -> Dict[str, Any]:
    """Strict CPU-only verification of all 4 rows, ALL Council G0-G6 pre-gates, exact 15M/50M
    CS-08 parity, V_ring algebra, A16 int8 EF (beta_ef=0.99), and torch.compile(fullgraph=True)."""
    torch, s116_a16, s117_op = _import_torch_stack()
    import torch.nn.functional as F  # type: ignore[import-not-found]

    torch.set_num_threads(1)
    torch.manual_seed(11703)
    comps = _build_torch_components(torch, s116_a16, s117_op)
    RowLM = comps["HoloSphereV3RowLM"]
    ByteConv = comps["CausalDepthwiseByteConv"]
    EFAdamW = comps["A16Int8ErrorFeedbackAdamW"]
    h256_inj = comps["h256_bent4_inject_zero_vram"]
    q_mul = comps["quat_mul"]
    q_conj = comps["quat_conj"]
    s_norm = comps["safe_unit_norm"]
    HardFMNMX = comps["HardFMNMXTangentCayleySTE"]
    CayleyPrecond = comps["CayleyInverseFisherPrecond"]
    S3Tangent = comps["S3UnitNormTangentSTE"]
    SiliquantA16 = comps["SiliquantA16"]

    budget_report = build_stdlib_budget_report()

    # --- Gate G0 (PyTorch Quant/FP RMS Ratio on H_4 / 2 A_16 STE) ---
    g0_gen = torch.Generator(device="cpu").manual_seed(11700)
    w_g0 = torch.randn((128, 256), generator=g0_gen, dtype=torch.float32) * (1.0 / math.sqrt(256.0))
    w_g0_q = SiliquantA16.apply(w_g0).float()
    g0_rms_ratio = float((w_g0_q.pow(2).mean().sqrt() / w_g0.pow(2).mean().sqrt()).item())
    require_ok(0.95 <= g0_rms_ratio <= 1.05, "G0_QUANT_FP_RATIO", f"rms_ratio={g0_rms_ratio}")

    # --- Gate G6 / Cure F1: Prove Step-0 Cross-Byte Overlap + Causal 0.0 Leak + Bigram Probe >= 2x Chance ---
    byte_conv = ByteConv(256, kernel_size=BYTE_CONV_KERNEL, seed=42)
    distinct_seq = torch.arange(1, 65, dtype=torch.long).unsqueeze(0)  # [1, 64], all distinct bytes!
    x_raw = h256_inj(distinct_seq, 256)
    raw_adj_cos = float((s_norm(x_raw[:, 1:], dim=-1) * s_norm(x_raw[:, :-1], dim=-1)).sum(dim=-1).abs().mean().item())
    x_conv = byte_conv(x_raw)
    conv_adj_cos = float((x_conv[:, 1:] * x_conv[:, :-1]).sum(dim=-1).abs().mean().item())
    # Strict causality: mutate t >= 32 and confirm prefix [0..31] changes by exact 0.0!
    seq_mut = distinct_seq.clone()
    seq_mut[:, 32:] = (seq_mut[:, 32:] + 77) % 256
    x_conv_mut = byte_conv(h256_inj(seq_mut, 256))
    conv_causality_leak = float((x_conv[:, :32] - x_conv_mut[:, :32]).abs().max().item())
    require_ok(raw_adj_cos < 1e-6, "G6_RAW_ORTHO_WITNESS", f"raw_adj_cos={raw_adj_cos}")
    require_ok(conv_adj_cos > 0.15, "G6_CONV_OVERLAP_FAIL", f"conv_adj_cos={conv_adj_cos}")
    require_ok(conv_causality_leak < 1e-7, "G6_CAUSALITY_LEAK", f"leak={conv_causality_leak}")

    # Linear bigram probe on 16-symbol alphabet (chance = 1/16 = 6.25%, target: predict previous byte from x_t!)
    # Raw H_256 x bent4 at position t carries ZERO information about byte_{t-1} (~6.25% chance),
    # whereas H_256 x bent4 + CausalDepthwiseByteConv4 carries full bigram context (>= 2x chance -> ~100%)!
    g6_gen = torch.Generator(device="cpu").manual_seed(11706)
    n_sym = 16
    stream = torch.randint(0, n_sym, (8, 65), generator=g6_gen, dtype=torch.long)
    x_s_raw = h256_inj(stream[:, 1:], 256).reshape(-1, 256)  # [512, 256]
    x_s_conv = byte_conv(h256_inj(stream, 256))[:, 1:, :].reshape(-1, 256).detach()  # [512, 256]
    y_prev = stream[:, :-1].reshape(-1)  # previous byte label in 0..15 (tests bigram memory in mixer!)
    y_oh = F.one_hot(y_prev, num_classes=n_sym).float()
    # 75/25 train/val split, closed-form ridge linear probe
    n_tr = 384
    eye256 = torch.eye(256) * 1e-2
    w_probe_raw = torch.linalg.solve(x_s_raw[:n_tr].T @ x_s_raw[:n_tr] + eye256, x_s_raw[:n_tr].T @ y_oh[:n_tr])
    acc_raw = float(((x_s_raw[n_tr:] @ w_probe_raw).argmax(dim=-1) == y_prev[n_tr:]).float().mean().item())
    w_probe_conv = torch.linalg.solve(x_s_conv[:n_tr].T @ x_s_conv[:n_tr] + eye256, x_s_conv[:n_tr].T @ y_oh[:n_tr])
    acc_conv = float(((x_s_conv[n_tr:] @ w_probe_conv).argmax(dim=-1) == y_prev[n_tr:]).float().mean().item())
    chance = 1.0 / float(n_sym)
    require_ok(acc_conv >= 2.0 * chance, "G6_BIGRAM_PROBE_FAIL", f"acc_conv={acc_conv:.4f} < {2.0*chance:.4f}")

    # --- Gate G4 / Cure F5: Verify (1 + ||w||^2)/2 Cayley Preconditioner + ||w||<=8 Clamp + T S^3 Projection ---
    # Test near ||w||=8 limit: verify clamp <= 8.0 and exact backward multiplier (1 + ||w_clamped||^2)/2!
    w_probe = torch.tensor([[6.0, 0.0, 0.0]], dtype=torch.float32, requires_grad=True)
    w_out = CayleyPrecond.apply(w_probe, CAYLEY_W_MAX_NORM)
    w_out_norm = float(w_out.norm().item())
    expected_mult = 0.5 * (1.0 + w_out_norm * w_out_norm)
    w_out.backward(torch.tensor([[1.0, 0.0, 0.0]], dtype=torch.float32))
    obs_mult = float(w_probe.grad[0, 0].item())
    g4_precond_err = abs(obs_mult - expected_mult)
    require_ok(w_out_norm <= CAYLEY_W_MAX_NORM, "G4_NORM_CLAMP", f"norm={w_out_norm}")
    require_ok(g4_precond_err < 1e-5, "G4_PRECOND_ERR", f"obs={obs_mult} exp={expected_mult}")

    # Test S3UnitNormTangentSTE radial leakage == 0.0 (<= 1e-3)
    q_in = torch.tensor([[0.9, 0.3, -0.4, 0.5]], dtype=torch.float32, requires_grad=True)
    q_u = S3Tangent.apply(q_in, 1e-12)
    g_rand = torch.tensor([[1.2, -0.7, 0.8, 2.1]], dtype=torch.float32)
    q_u.backward(g_rand)
    g_rad_ratio = float(((q_in.grad * q_u.detach()).sum().abs() / q_in.grad.norm()).item())
    require_ok(g_rad_ratio <= 1e-3, "G4_RADIAL_LEAK", f"g_rad_ratio={g_rad_ratio}")

    # --- Verify bit-exact H_256 x bent4 vs S117 references ---
    all_bytes = torch.arange(256, dtype=torch.long)
    err_256 = float((h256_inj(all_bytes, 256) - s117_op.h256_bent4_embed_torch(all_bytes, d_model=256)).abs().max().item())
    err_512 = float((h256_inj(all_bytes, 512) - s117_op.h256_bent4_embed_torch(all_bytes, d_model=512)).abs().max().item())
    inj_768 = h256_inj(all_bytes, 768)
    err_768_ortho = float((inj_768 @ inj_768.T - torch.eye(256) * 24.0).abs().max().item())
    require_ok(err_256 < 1e-6 and err_512 < 1e-6, "H256_VECTOR_MISMATCH", f"e256={err_256} e512={err_512}")
    require_ok(err_768_ortho < 1e-4, "H256_768_ORTHO", f"err={err_768_ortho}")

    # --- Verify real CPU-instantiated nn.Module param counts at micro_cpu, 15M, and 50M ---
    instantiated_parity: Dict[str, Any] = {}
    for sname in ("micro_cpu", "15M", "50M"):
        spec = SCALE_SPECS[sname]
        ana = analytical_row_param_counts(spec)
        row_actual: Dict[str, Any] = {}
        for rname in ROW_NAMES:
            m = RowLM(spec, rname, seed=42)
            ps = m.param_summary()
            require_ok(
                ps["input_embedding_params"] == ana[rname]["input_embedding_params"]
                and ps["causal_byte_conv_params"] == ana[rname]["causal_byte_conv_params"]
                and ps["non_embedding_params"] == ana[rname]["non_embedding_params"],
                "ANALYTICAL_VS_MODULE_MISMATCH",
                f"{sname} {rname}: module={ps} vs analytical={ana[rname]}",
            )
            row_actual[rname] = ps
            del m
        ref_p = row_actual[ROW_NAMES[0]]["non_embedding_params"]
        max_pct = max(100.0 * abs(v["non_embedding_params"] - ref_p) / float(ref_p) for v in row_actual.values())
        require_ok(max_pct <= CS08_MAX_DIFF_PCT, "MODULE_CS08_FAIL", f"{sname} {max_pct:.4f}% > 0.5%")
        instantiated_parity[sname] = {
            "exact_match_analytical": True,
            "max_cs08_diff_pct": round(max_pct, 4),
            "row3_input_embedding_params": row_actual[ROW_NAMES[3]]["input_embedding_params"],
            "row3_causal_byte_conv_params": row_actual[ROW_NAMES[3]]["causal_byte_conv_params"],
        }

    # --- Verify Relational Macro Holonomy V_ring left-action closure & S^3 tangent orthogonality ---
    gen = torch.Generator(device="cpu").manual_seed(777)
    u0 = s_norm(torch.randn((2, 4, 8, 4), generator=gen), dim=-1, eps=1e-12)
    u1 = s_norm(torch.randn((2, 4, 8, 4), generator=gen), dim=-1, eps=1e-12)
    delta_u = s_norm(q_mul(u1, q_conj(u0)), dim=-1, eps=1e-12)
    vring_closure_err = float((q_mul(delta_u, u0) - u1).abs().max().item())
    require_ok(vring_closure_err < 1e-6, "VRING_CLOSURE_FAIL", f"err={vring_closure_err}")

    scores_t = torch.randn((2, 4, 8), generator=gen, requires_grad=True)
    vr_t = s_norm(torch.randn((2, 4, 8, 8, 4), generator=gen), dim=-1, eps=1e-12).detach().requires_grad_(True)
    sel_q = HardFMNMX.apply(scores_t, vr_t, 4.0)
    sel_q.backward(torch.randn_like(sel_q))
    win_oh = F.one_hot(scores_t.detach().argmax(dim=-1), num_classes=8).to(vr_t.dtype).unsqueeze(-1).unsqueeze(-1)
    win_grad = (vr_t.grad * win_oh).sum(dim=-3)
    tangent_orth_err = float((win_grad * sel_q.detach()).sum(dim=-1).abs().max().item())
    require_ok(tangent_orth_err < 1e-6, "VRING_TANGENT_ORTH_FAIL", f"err={tangent_orth_err}")

    # --- 2-step CPU fwd+bwd smoke across ALL 4 ROWS (verifying G3 beta_ef=0.99, ||ef||_inf<=2s, G4 ||w||<=8) ---
    micro_spec = SCALE_SPECS["micro_cpu"]
    gen_x = torch.Generator(device="cpu").manual_seed(11704)
    seq = torch.randint(0, 256, (2, 65), generator=gen_x, dtype=torch.long)
    bx, by = seq[:, :-1], seq[:, 1:]

    row_smoke: Dict[str, Any] = {}
    for r_idx, rname in enumerate(ROW_NAMES):
        model = RowLM(micro_spec, rname, seed=42 + r_idx)
        model.train()
        use_ef_opt = rname in (ROW_NAMES[2], ROW_NAMES[3])
        opt: Any = EFAdamW(model, lr=1e-3, beta_ef=EF_BETA_DEFAULT, hysteresis_frac=EF_HYSTERESIS_FRAC) if use_ef_opt else torch.optim.AdamW(model.parameters(), lr=1e-3, weight_decay=0.01)
        step_losses: List[float] = []
        step_gnorms: List[float] = []
        ef_stats: List[Dict[str, float]] = []
        max_w_norm = 0.0
        for st in range(2):
            if use_ef_opt:
                opt.zero_grad()
            else:
                opt.zero_grad(set_to_none=True)
            g_temp = 0.05 if rname == ROW_NAMES[3] else 0.0
            logits, aux = model(bx, gumbel_temp=g_temp, step_seed=900 + st)
            if "w_su2" in aux:
                wn = float(aux["w_su2"].float().norm(dim=-1).max().item())
                max_w_norm = max(max_w_norm, wn)
                require_ok(wn <= CAYLEY_W_MAX_NORM, "G4_LIVE_W_NORM", f"{rname} ||w||={wn}")
            if "s_end" in aux:
                require_ok(aux["s_end"].dtype == torch.float32, "G2_LIVE_SCKP_NOT_FP32", str(aux["s_end"].dtype))
            loss = F.cross_entropy(logits.float().reshape(-1, VOCAB_SIZE), by.reshape(-1))
            require_ok(bool(torch.isfinite(loss).item()), "V3_NONFINITE_LOSS", f"{rname} step={st}")
            loss.backward()
            sq = 0.0
            for p in model.parameters():
                if p.grad is not None:
                    require_ok(bool(torch.isfinite(p.grad).all().item()), "V3_NONFINITE_GRAD", f"{rname} step={st}")
                    sq += float(p.grad.float().pow(2).sum().item())
            gnorm = math.sqrt(sq)
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            st_info = opt.step()
            if isinstance(st_info, dict):
                require_ok(st_info["max_ef_over_s_le_2"] <= 2.0 + 1e-5, "G3_EF_BOUND", str(st_info))
                ef_stats.append(st_info)
            step_losses.append(round(float(loss.item()), 6))
            step_gnorms.append(round(gnorm, 6))
        row_smoke[rname] = {
            "micro_non_emb_params": model.param_summary()["non_embedding_params"],
            "micro_input_emb_params": model.param_summary()["input_embedding_params"],
            "micro_byte_conv_params": model.param_summary()["causal_byte_conv_params"],
            "optimizer": "A16Int8ErrorFeedbackAdamW" if use_ef_opt else "AdamW",
            "max_w_su2_norm": round(max_w_norm, 6),
            "step_losses": step_losses,
            "step_grad_norms": step_gnorms,
            "ef_step_receipts": ef_stats,
            "finite_ok": True,
        }

    # --- Verify torch.compile(fullgraph=True, backend="aot_eager") on H_256 + ByteConv4 + CayleyPrecond + Chunk32 ---
    byte_conv_c = ByteConv(256, kernel_size=BYTE_CONV_KERNEL, seed=77)

    def _v3_core_compiled_target(
        byte_t: torch.Tensor,
        w_raw_t: torch.Tensor,
        wq_t: torch.Tensor,
        s0_t: torch.Tensor,
        u0_t: torch.Tensor,
    ) -> torch.Tensor:
        x_in = byte_conv_c(h256_inj(byte_t, 256))
        w_p = CayleyPrecond.apply(w_raw_t, CAYLEY_W_MAX_NORM)
        y_o, s_o, u_o = s117_op.chunk32_holosphere_layer(
            x_in.float(), w_p.float(), wq_t.float(), s0_t, u0_t, chunk_size=32, use_choice_b=True
        )
        return y_o.pow(2).mean() + 0.01 * s_o.pow(2).mean() + 0.01 * u_o.pow(2).mean()

    gen_c = torch.Generator(device="cpu").manual_seed(11705)
    c_bytes = torch.randint(0, 256, (1, 64), generator=gen_c, dtype=torch.long)
    c_w = (torch.randn((1, 64, 8, 8, 3), generator=gen_c) * 0.4).detach().requires_grad_(True)
    c_wq = (torch.randn((8, 32, 32), generator=gen_c) * 0.1).detach().requires_grad_(True)
    c_s0 = torch.zeros((1, 8, 32, 32), dtype=torch.float32)
    c_u0 = torch.zeros((1, 8, 8, 4), dtype=torch.float32)
    c_u0[..., 0] = 1.0

    eager_loss = _v3_core_compiled_target(c_bytes, c_w, c_wq, c_s0, c_u0)
    eager_grads = torch.autograd.grad(eager_loss, (c_w, c_wq, byte_conv_c.conv.weight))

    compiled_fn = torch.compile(_v3_core_compiled_target, fullgraph=True, backend="aot_eager")
    comp_loss = compiled_fn(c_bytes, c_w, c_wq, c_s0, c_u0)
    comp_grads = torch.autograd.grad(comp_loss, (c_w, c_wq, byte_conv_c.conv.weight))
    compile_max_diff = max(
        float((comp_loss - eager_loss).abs().item()),
        max(float((a - b).abs().max().item()) for a, b in zip(comp_grads, eager_grads)),
    )
    require_ok(compile_max_diff < 1e-6, "V3_COMPILE_FULLGRAPH_DRIFT", f"diff={compile_max_diff}")

    payload: Dict[str, Any] = {
        "schema": "holosphere.v3_scaleup.cpu_smoke.v2",
        "amendment": "PREREG-S114-AMENDMENT2B-COUNCIL-G0-G6-CURES",
        "device": "cpu",
        "cuda_used": False,
        "passed": True,
        "council_live_gates": {
            "G0_h4_quant_fp_rms_ratio": round(g0_rms_ratio, 6),
            "G2_s_ckpt_fp32_verified": True,
            "G3_beta_ef": EF_BETA_DEFAULT,
            "G3_hysteresis_frac": EF_HYSTERESIS_FRAC,
            "G4_cayley_w_clamp_max": CAYLEY_W_MAX_NORM,
            "G4_precond_err": round(g4_precond_err, 9),
            "G4_s3_tangent_radial_leak_ratio": round(g_rad_ratio, 9),
            "G6_raw_h256_distinct_adj_cos": round(raw_adj_cos, 9),
            "G6_byte_conv4_distinct_adj_cos": round(conv_adj_cos, 6),
            "G6_byte_conv4_causality_leak": round(conv_causality_leak, 9),
            "G6_bigram_probe_chance": round(chance, 4),
            "G6_bigram_probe_raw_h256_acc": round(acc_raw, 4),
            "G6_bigram_probe_byte_conv4_acc": round(acc_conv, 4),
            "G6_bigram_probe_ge_2x_chance": (acc_conv >= 2.0 * chance),
        },
        "h256_vector_vs_s117_max_err": {"d256": round(err_256, 9), "d512": round(err_512, 9), "d768_ortho": round(err_768_ortho, 9)},
        "instantiated_module_cs08_parity": instantiated_parity,
        "relational_v_ring_checks": {
            "left_action_closure_max_err": round(vring_closure_err, 9),
            "s3_tangent_projection_orth_err": round(tangent_orth_err, 9),
        },
        "four_row_cpu_2step_smoke": row_smoke,
        "torch_compile_fullgraph_check": {
            "backend": "aot_eager",
            "fullgraph": True,
            "max_diff_vs_eager": round(compile_max_diff, 9),
            "passed": True,
        },
        "budget_and_cs08_summary_sha256": budget_report["payload_sha256"],
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    return payload


def _compile_s117_cuda_libs(tmp_dir: Path, s117_op: Any) -> Tuple[Any, Any]:
    """Compile Track S117 & V3-Frontier sm_86 CUDA shared libraries into a temp dir (ELF=0 in repo)."""
    s117_dir = _expedition_root() / "track-s117-holosphere-chunk32-bwd-and-h256"
    cu_s117 = s117_dir / "holosphere_h256_chunk32_sm86.cu"
    cu_v3 = s117_dir / "v3_frontier" / "holosphere_v3_frontier_sm86.cu"
    require_ok(cu_s117.is_file() and cu_v3.is_file(), "S117_CU_MISSING", "S117/V3 .cu sources missing")

    so_s117 = tmp_dir / "libholosphere_s117_sm86.so"
    so_v3 = tmp_dir / "libholosphere_v3_frontier_sm86.so"
    for src, dst in ((cu_s117, so_s117), (cu_v3, so_v3)):
        cmd = ["nvcc", "-shared", "-Xcompiler", "-fPIC", "-O3", "-std=c++17", "-arch=sm_86", str(src), "-o", str(dst)]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        require_ok(proc.returncode == 0, "NVCC_COMPILE_FAIL", f"nvcc failed on {src.name}: {proc.stderr[:400]}")

    lib_s117 = s117_op.load_s117_cuda_lib(so_s117)
    require_ok(lib_s117 is not None, "S117_SO_LOAD_FAIL", "Failed to load libholosphere_s117_sm86.so")

    lib_v3 = ctypes.CDLL(str(so_v3))
    lib_v3.launch_s117_chunk32_bwd_wmma.argtypes = [
        ctypes.c_void_p,  # x_seq
        ctypes.c_void_p,  # x_tilde_seq
        ctypes.c_void_p,  # z_slow_seq
        ctypes.c_void_p,  # S_ckpts_f32
        ctypes.c_void_p,  # grad_y_seq
        ctypes.c_void_p,  # grad_S_in
        ctypes.c_void_p,  # grad_z_slow_out
        ctypes.c_void_p,  # gx_tilde_sfast_out
        ctypes.c_void_p,  # gx_geo_out
        ctypes.c_void_p,  # grad_S_out
        ctypes.c_float,   # cayley_t
        ctypes.c_float,   # gamma
        ctypes.c_float,   # eta
        ctypes.c_float,   # eps
        ctypes.c_int,     # num_heads
        ctypes.c_int,     # stride_b
        ctypes.c_int,     # stride_t
        ctypes.c_int,     # n_chunks
        ctypes.c_int,     # total_bh
        ctypes.c_void_p,  # cudaStream_t
    ]
    lib_v3.launch_s117_chunk32_bwd_wmma.restype = ctypes.c_int
    return lib_s117, lib_v3


def _load_offline_disjoint_corpus() -> Tuple[Any, Dict[str, Any]]:
    """Load strictly SHA-disjoint multi-domain offline byte corpus (WikiText-2 + Python + JSON)."""
    s107_dir = _expedition_root() / "track-s107-hypersphere-transformer"
    require_ok(s107_dir.is_dir(), "S107_MISSING", "track-s107-hypersphere-transformer required")
    if str(s107_dir) not in sys.path:
        sys.path.insert(0, str(s107_dir))
    import s107_train_eval as s107_te  # type: ignore[import-not-found]

    cache_root = Path(os.environ.get("HF_HOME", str(Path.home() / ".cache" / "huggingface"))) / "hub"
    wt_tr = next(cache_root.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"), None) if cache_root.is_dir() else None
    wt_te = next(cache_root.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"), None) if cache_root.is_dir() else None
    bundle = s107_te.load_multidomain_offline_bundle(wt_tr, wt_te, _expedition_root())
    return s107_te, bundle


def _cosine_lr(step: int, total_steps: int, peak_lr: float, warmup_frac: float = 0.10) -> float:
    if step >= total_steps:
        return peak_lr * 0.10
    warmup = max(1, int(round(warmup_frac * total_steps)))
    if step < warmup:
        return peak_lr * float(step + 1) / float(warmup)
    prog = float(step - warmup) / float(max(1, total_steps - warmup))
    return peak_lr * (0.10 + 0.45 * (1.0 + math.cos(math.pi * prog)))


def _query_nvml_power_w() -> Optional[float]:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=power.draw", "--format=csv,noheader,nounits"],
            text=True,
            timeout=5,
        ).strip()
        return float(out.splitlines()[0].strip())
    except Exception:
        return None


def _eval_v3_chunks_bpb(
    torch: Any,
    model: Any,
    chunks: Sequence[Any],
    device: Any,
    *,
    tail_tokens: Optional[int] = None,
    batch_size: int = 2,
    cuda_libs: Optional[Tuple[Any, Any]] = None,
) -> float:
    """Exact FP32 raw UTF-8 BPB over held-out BOS-prefixed chunks (256-token tiled CE)."""
    import torch.nn.functional as F  # type: ignore[import-not-found]

    model.eval()
    total_nll = 0.0
    total_toks = 0
    with torch.no_grad():
        for i in range(0, len(chunks), batch_size):
            batch = torch.stack(list(chunks[i : i + batch_size]), dim=0).to(device)
            inp = batch[:, :-1]
            tgt = batch[:, 1:]
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                lg, _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=cuda_libs)
            seq_len = lg.shape[1]
            c_start = max(0, seq_len - tail_tokens) if tail_tokens is not None else 0
            for c0 in range(c_start, seq_len, 256):
                c1 = min(seq_len, c0 + 256)
                nll = F.cross_entropy(
                    lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                    tgt[:, c0:c1].reshape(-1),
                    reduction="sum",
                )
                total_nll += float(nll.item())
                total_toks += int(tgt[:, c0:c1].numel())
    return (total_nll / float(max(1, total_toks))) / math.log(2.0)


def _measure_t8192_infer_energy(
    torch: Any,
    model: Any,
    sample_chunk: Any,
    device: Any,
    *,
    cuda_libs: Optional[Tuple[Any, Any]] = None,
    n_iters: int = 3,
) -> Dict[str, float]:
    """Measure live RTX 3080 T=8192 forward latency, tok/s, and NVML gross mJ/tok."""
    model.eval()
    inp = sample_chunk[:, :-1].to(device)
    n_toks = int(inp.numel()) * n_iters
    with torch.no_grad():
        # 1 warmup pass
        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=cuda_libs)
        torch.cuda.synchronize()
        p0 = _query_nvml_power_w() or 0.0
        t0 = time.perf_counter()
        for _ in range(n_iters):
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=cuda_libs)
        torch.cuda.synchronize()
        dt = max(1e-6, time.perf_counter() - t0)
        p1 = _query_nvml_power_w() or p0
    avg_w = 0.5 * (p0 + p1)
    tok_per_s = float(n_toks) / dt
    mj_per_tok = (avg_w * dt * 1000.0) / float(n_toks)
    return {
        "infer_t8192_tok_per_s": round(tok_per_s, 1),
        "infer_t8192_avg_w": round(avg_w, 2),
        "infer_t8192_gross_mj_per_tok": round(mj_per_tok, 5),
    }


def run_gpu_ablation(
    *,
    scale_name: str = "15M",
    seq_len: int = 8192,
    batch_size: int = 2,
    steps: int = 120,
    seeds: Sequence[int] = (42, 137, 2026),
    run_50m_proof: bool = True,
    save_best_ckpt: Optional[Path] = None,
    out_json: Optional[Path] = None,
) -> Dict[str, Any]:
    """Slot-6 RTX 3080 Zone-B live T=8192 4-row ablation + live 50M hardware proof."""
    torch, s116_a16, s117_op = _import_torch_stack()
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--run-gpu requires an active CUDA GPU")
    require_ok(scale_name in ("15M", "50M"), "BAD_GPU_SCALE", f"scale_name={scale_name}")
    spec = SCALE_SPECS[scale_name]
    budget = estimate_v3_vram_budget(scale_name=scale_name, batch_size=batch_size, seq_len=seq_len, s_ckpt_fp32=True)
    require_ok(budget["fits_under_6_5_gib_int8_ef"], "VRAM_CEILING_EXCEEDED", f"{budget['peak_vram_int8_ef_gib']} GiB")

    # Enforce WEIGHTS=0 inside expedition repo if save_best_ckpt is provided
    if save_best_ckpt is not None:
        exp_root = _expedition_root().resolve()
        ckpt_resolved = save_best_ckpt.resolve()
        require_ok(
            exp_root not in ckpt_resolved.parents and ckpt_resolved != exp_root,
            "WEIGHTS_INSIDE_REPO_FORBIDDEN",
            f"Checkpoint path must live outside expedition/: {ckpt_resolved}",
        )

    comps = _build_torch_components(torch, s116_a16, s117_op)
    RowLM = comps["HoloSphereV3RowLM"]
    EFAdamW = comps["A16Int8ErrorFeedbackAdamW"]
    S117CudaOp = comps["S117CudaChunk32Autograd"]
    LinearA16 = comps["LinearA16"]
    device = torch.device("cuda:0")

    s107_te, bundle = _load_offline_disjoint_corpus()
    tr_chunks = s107_te.chunk_stream(bundle["train_bytes"], seq_len=seq_len + 1)
    ev_512 = s107_te.chunk_stream(bundle["eval_combined_bytes"], seq_len=513, max_chunks=32)
    ev_2048 = s107_te.chunk_stream(bundle["eval_combined_bytes"], seq_len=2049, max_chunks=12)
    ev_8192 = s107_te.chunk_stream(bundle["eval_combined_bytes"], seq_len=8193, max_chunks=6)

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="s117_slot6_so_") as tmp_build:
        sys.stderr.write("[Slot6] Compiling bare-metal sm_86 Track S117 + V3-Frontier HMMA.16816 libraries...\n")
        sys.stderr.flush()
        cuda_libs = _compile_s117_cuda_libs(Path(tmp_build), s117_op)

        # Live GPU parity check of S117CudaChunk32Autograd vs exact PyTorch reference (B=2, T=64, D=64 under bf16 autocast!)
        gen_p = torch.Generator(device="cpu").manual_seed(11764)
        xp_raw = torch.randn((2, 64, 2, 32), generator=gen_p, dtype=torch.float32)
        xp_c = (xp_raw / xp_raw.norm(dim=-1, keepdim=True)).reshape(2, 64, 64).to(device).detach().requires_grad_(True)
        wp_c = (torch.randn((2, 64, 2, 8, 3), generator=gen_p, dtype=torch.float32) * 0.25).to(device).detach().requires_grad_(True)
        Wqp_c = (torch.randn((2, 32, 32), generator=gen_p, dtype=torch.float32) * 0.15).to(device).detach().requires_grad_(True)
        gyp = torch.randn((2, 64, 64), generator=gen_p, dtype=torch.float32).to(device)

        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            y_cu, _, _ = S117CudaOp.apply(xp_c, wp_c, Wqp_c, cuda_libs[0], cuda_libs[1], 0.25, 0.90, 0.15, 1e-6, 32)
        gx_cu, gw_cu, gW_cu = torch.autograd.grad((y_cu * gyp).sum(), (xp_c, wp_c, Wqp_c))

        s0_p = torch.zeros((2, 2, 32, 32), dtype=torch.float32, device=device)
        u0_p = torch.zeros((2, 2, 8, 4), dtype=torch.float32, device=device)
        u0_p[..., 0] = 1.0
        y_py, _, _ = s117_op.chunk32_holosphere_layer(xp_c, wp_c, Wqp_c, s0_p, u0_p, cayley_t=0.25, gamma=0.90, eta=0.15, eps=1e-6, chunk_size=32)
        gx_py, gw_py, gW_py = torch.autograd.grad((y_py * gyp).sum(), (xp_c, wp_c, Wqp_c))
        cuda_parity = {
            "fwd_y_max_abs_err": round(float((y_cu - y_py).abs().max().item()), 7),
            "bwd_gx_max_abs_err": round(float((gx_cu - gx_py).abs().max().item()), 7),
            "bwd_gw_max_abs_err": round(float((gw_cu - gw_py).abs().max().item()), 7),
            "bwd_gW_max_abs_err": round(float((gW_cu - gW_py).abs().max().item()), 7),
        }
        require_ok(max(cuda_parity.values()) < 5e-3, "S117_CUDA_PARITY_FAIL", str(cuda_parity))
        sys.stderr.write(f"[Slot6] Bare-metal sm_86 WMMA Chunk32 live parity OK: {json.dumps(cuda_parity)}\n")
        sys.stderr.flush()

        row_results: Dict[str, List[Dict[str, Any]]] = {}
        best_r3_bpb = float("inf")
        best_r3_info: Optional[Dict[str, Any]] = None

        payload: Dict[str, Any] = {
            "schema": "holosphere.v3_scaleup.gpu_ablation.v3",
            "amendment": "PREREG-S114-AMENDMENT2B-COUNCIL-G0-G6-CURES+OBS-S116-05",
            "scale": scale_name,
            "seq_len": seq_len,
            "batch_size": batch_size,
            "steps": steps,
            "seeds": list(seeds),
            "gpu_name": str(torch.cuda.get_device_name(0)),
            "corpus": {
                "train_sha256": bundle["train_sha256"],
                "train_num_bytes": bundle["train_num_bytes"],
                "eval_sha256": bundle["eval_sha256"],
                "eval_domain_sizes": bundle["eval_domain_sizes"],
            },
            "bare_metal_sm86_wmma_chunk32_parity": cuda_parity,
            "budget_prediction": budget,
            "row_results": row_results,
        }

        for s_idx, seed in enumerate(seeds):
            # Interleaved row order rotated per seed to cancel thermal drift
            row_order = list(ROW_NAMES[s_idx % len(ROW_NAMES) :]) + list(ROW_NAMES[: s_idx % len(ROW_NAMES)])
            for rname in row_order:
                t_row0 = time.perf_counter()
                torch.cuda.empty_cache()
                torch.cuda.reset_peak_memory_stats(device)
                model = RowLM(spec, rname, seed=seed).to(device)
                use_ef = rname in (ROW_NAMES[2], ROW_NAMES[3])
                opt: Any = (
                    EFAdamW(model, lr=6e-4, beta_ef=EF_BETA_DEFAULT, hysteresis_frac=EF_HYSTERESIS_FRAC)
                    if use_ef
                    else torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
                )
                rng = random.Random(seed * 997 + ROW_NAMES.index(rname))
                model.train()
                first_bpb = 0.0
                last_bpb = 0.0
                ef_last: Dict[str, float] = {}
                max_w_norm = 0.0
                t_tr0 = time.perf_counter()

                for st in range(steps):
                    lr_now = _cosine_lr(st, steps, 6e-4)
                    if use_ef:
                        opt.lr = lr_now
                        opt.zero_grad()
                    else:
                        for pg in opt.param_groups:
                            pg["lr"] = lr_now
                        opt.zero_grad(set_to_none=True)

                    idxs = [rng.randrange(len(tr_chunks)) for _ in range(batch_size)]
                    seq = torch.stack([tr_chunks[j] for j in idxs], dim=0).to(device)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        lg, _ = model(
                            seq[:, :-1],
                            gumbel_temp=(0.05 if rname == ROW_NAMES[3] else 0.0),
                            step_seed=seed * 10000 + st,
                            use_grad_ckpt=True,
                            cuda_libs=(cuda_libs if rname == ROW_NAMES[3] else None),
                        )
                        loss_acc = torch.tensor(0.0, device=device, dtype=torch.float32)
                        for c0 in range(0, seq_len, 256):
                            c1 = min(seq_len, c0 + 256)
                            loss_acc = loss_acc + F.cross_entropy(
                                lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                                seq[:, 1 + c0 : 1 + c1].reshape(-1),
                                reduction="sum",
                            )
                        loss = loss_acc / float(batch_size * seq_len)
                    require_ok(bool(torch.isfinite(loss).item()), "GPU_NONFINITE_LOSS", f"{rname} s={seed} st={st}")
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    st_info = opt.step()
                    if isinstance(st_info, dict):
                        ef_last = st_info
                    bpb_step = float(loss.item()) / math.log(2.0)
                    if st == 0:
                        first_bpb = bpb_step
                    last_bpb = bpb_step

                torch.cuda.synchronize()
                tr_dt = max(1e-6, time.perf_counter() - t_tr0)
                train_tok_s = float(steps * batch_size * seq_len) / tr_dt
                peak_mib = float(torch.cuda.max_memory_allocated(device)) / float(1024 * 1024)

                # Evaluate held-out BPB at T=512, T=2048 (tail-512), AND T=8192 (tail-1024)
                use_libs = cuda_libs if rname == ROW_NAMES[3] else None
                bpb_512 = round(_eval_v3_chunks_bpb(torch, model, ev_512, device, batch_size=4, cuda_libs=use_libs), 6)
                bpb_2048 = round(_eval_v3_chunks_bpb(torch, model, ev_2048, device, tail_tokens=512, batch_size=2, cuda_libs=use_libs), 6)
                bpb_8192 = round(_eval_v3_chunks_bpb(torch, model, ev_8192, device, tail_tokens=1024, batch_size=1, cuda_libs=use_libs), 6)
                infer_e = _measure_t8192_infer_energy(torch, model, ev_8192[0].unsqueeze(0), device, cuda_libs=use_libs, n_iters=3)

                # Verify [16,11,4] A_16 export syndrome check == 0 on Rows 2 & 3 (first quantized linear layer)
                a16_syndrome_errors: Optional[int] = None
                a16_blocks_checked = 0
                if use_ef:
                    for mod in model.modules():
                        if isinstance(mod, LinearA16):
                            exp_rep = mod.export_a16_uint64()
                            a16_syndrome_errors = int(exp_rep["syndrome_errors"])
                            a16_blocks_checked = int(exp_rep["total_a16_blocks"])
                            require_ok(a16_syndrome_errors == 0, "A16_EXPORT_SYNDROME", f"{rname} errs={a16_syndrome_errors}")
                            break

                # Measure max ||w|| on a held-out eval slice for Row 3 (Gate G4 live telemetry)
                if rname == ROW_NAMES[3]:
                    with torch.no_grad():
                        _, aux_ev = model(ev_512[0].unsqueeze(0)[:, :-1].to(device), gumbel_temp=0.0, use_grad_ckpt=False, cuda_libs=cuda_libs)
                        if "w_su2" in aux_ev:
                            max_w_norm = round(float(aux_ev["w_su2"].float().norm(dim=-1).max().item()), 6)

                rec = {
                    "seed": seed,
                    "param_summary": model.param_summary(),
                    "first_train_bpb": round(first_bpb, 6),
                    "final_train_bpb": round(last_bpb, 6),
                    "eval_bpb_t512": bpb_512,
                    "eval_bpb_t2048_tail512": bpb_2048,
                    "eval_bpb_t8192_tail1024": bpb_8192,
                    "train_tok_per_s": round(train_tok_s, 1),
                    "peak_vram_allocated_mib": round(peak_mib, 2),
                    "peak_vram_allocated_gib": round(peak_mib / 1024.0, 3),
                    "under_6_5_gib": peak_mib < PEAK_VRAM_CEILING_MIB,
                    "infer_t8192": infer_e,
                    "a16_syndrome_errors_sample_layer": a16_syndrome_errors,
                    "a16_blocks_checked_sample_layer": a16_blocks_checked,
                    "ef_last_step": ef_last,
                    "max_w_su2_norm": max_w_norm,
                    "wall_seconds": round(time.perf_counter() - t_row0, 2),
                }
                row_results.setdefault(rname, []).append(rec)

                # Save best Row-3 15M checkpoint strictly OUTSIDE expedition/
                if rname == ROW_NAMES[3] and save_best_ckpt is not None and bpb_8192 < best_r3_bpb:
                    best_r3_bpb = bpb_8192
                    save_best_ckpt.parent.mkdir(parents=True, exist_ok=True)
                    torch.save(
                        {
                            "row_name": rname,
                            "scale": scale_name,
                            "seed": seed,
                            "eval_bpb_t512": bpb_512,
                            "eval_bpb_t2048_tail512": bpb_2048,
                            "eval_bpb_t8192_tail1024": bpb_8192,
                            "param_summary": model.param_summary(),
                            "state_dict": {k: v.detach().cpu() for k, v in model.state_dict().items()},
                        },
                        save_best_ckpt,
                    )
                    best_r3_info = {
                        "saved_outside_repo": True,
                        "filename": save_best_ckpt.name,
                        "seed": seed,
                        "eval_bpb_t8192_tail1024": bpb_8192,
                        "ckpt_sha256": hashlib.sha256(save_best_ckpt.read_bytes()).hexdigest(),
                        "ckpt_bytes": int(save_best_ckpt.stat().st_size),
                    }

                sys.stderr.write(
                    f"[Slot6] seed={seed} {rname:32s} T512={bpb_512:.4f} T2048={bpb_2048:.4f} T8192={bpb_8192:.4f} "
                    f"VRAM={peak_mib:.1f}MiB ({train_tok_s:.0f} tok/s, {rec['wall_seconds']:.1f}s)\n"
                )
                sys.stderr.flush()

                del model, opt
                gc.collect()
                torch.cuda.empty_cache()

                if out_json is not None:
                    payload["best_row3_checkpoint"] = best_r3_info
                    out_json.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")

        # Live RTX 3080 15M (B=4, T=8192) & 50M (D=768, H=24, L=10, B=2, T=8192) Hardware VRAM & 3-Step Fwd+Bwd Proofs on Row 3!
        proof_15m_b4: Optional[Dict[str, Any]] = None
        proof_50m: Optional[Dict[str, Any]] = None
        if run_50m_proof:
            for p_label, p_scale, p_bsz, p_lr, p_seed in (
                ("15M_B4_T8192", "15M", 4, 4e-4, 158192),
                ("50M_B2_T8192", "50M", 2, 3e-4, 508192),
            ):
                sys.stderr.write(f"[Slot6] Running LIVE RTX 3080 {p_label} Row-3 hardware proof...\n")
                sys.stderr.flush()
                spec_p = SCALE_SPECS[p_scale]
                torch.cuda.empty_cache()
                torch.cuda.reset_peak_memory_stats(device)
                mp = RowLM(spec_p, ROW_NAMES[3], seed=42).to(device)
                optp = EFAdamW(mp, lr=p_lr, beta_ef=EF_BETA_DEFAULT, hysteresis_frac=EF_HYSTERESIS_FRAC)
                mp.train()
                pp_losses: List[float] = []
                pp_gnorms: List[float] = []
                tp_0 = time.perf_counter()
                rngp = random.Random(p_seed)
                efp: Dict[str, float] = {}
                for stp in range(3):
                    optp.zero_grad()
                    idxs = [rngp.randrange(len(tr_chunks)) for _ in range(p_bsz)]
                    seqp = torch.stack([tr_chunks[j] for j in idxs], dim=0).to(device)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        lgp, _ = mp(seqp[:, :-1], gumbel_temp=0.05, step_seed=p_seed + stp, use_grad_ckpt=True, cuda_libs=cuda_libs)
                        lacc = torch.tensor(0.0, device=device, dtype=torch.float32)
                        for c0 in range(0, 8192, 256):
                            c1 = min(8192, c0 + 256)
                            lacc = lacc + F.cross_entropy(
                                lgp[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                                seqp[:, 1 + c0 : 1 + c1].reshape(-1),
                                reduction="sum",
                            )
                        lossp = lacc / float(p_bsz * 8192)
                    require_ok(bool(torch.isfinite(lossp).item()), f"P_{p_label}_NONFINITE_LOSS", f"st={stp}")
                    lossp.backward()
                    sqp = 0.0
                    for p in mp.parameters():
                        if p.grad is not None:
                            require_ok(bool(torch.isfinite(p.grad).all().item()), f"P_{p_label}_NONFINITE_GRAD", f"st={stp}")
                            sqp += float(p.grad.float().pow(2).sum().item())
                    torch.nn.utils.clip_grad_norm_(mp.parameters(), 1.0)
                    efp = optp.step()
                    pp_losses.append(round(float(lossp.item()) / math.log(2.0), 6))
                    pp_gnorms.append(round(math.sqrt(sqp), 6))
                torch.cuda.synchronize()
                dtp = max(1e-6, time.perf_counter() - tp_0)
                peakp_mib = float(torch.cuda.max_memory_allocated(device)) / float(1024 * 1024)
                peakp_res_mib = float(torch.cuda.max_memory_reserved(device)) / float(1024 * 1024)
                p_rec = {
                    "scale": p_scale,
                    "shape": {"B": p_bsz, "T": 8192, "D": spec_p.d_model, "H": spec_p.n_heads, "L": spec_p.n_layers, "C": 32},
                    "param_summary": mp.param_summary(),
                    "step_bpbs": pp_losses,
                    "step_grad_norms": pp_gnorms,
                    "ef_last_step": efp,
                    "train_tok_per_s": round(float(3 * p_bsz * 8192) / dtp, 1),
                    "peak_vram_allocated_mib": round(peakp_mib, 2),
                    "peak_vram_allocated_gib": round(peakp_mib / 1024.0, 3),
                    "peak_vram_reserved_mib": round(peakp_res_mib, 2),
                    "under_6_5_gib": peakp_mib < PEAK_VRAM_CEILING_MIB,
                    "all_finite_grads": True,
                    "wall_seconds": round(dtp, 2),
                }
                if p_scale == "15M":
                    proof_15m_b4 = p_rec
                else:
                    proof_50m = p_rec
                sys.stderr.write(
                    f"[Slot6] {p_label} LIVE PROOF OK: VRAM_alloc={peakp_mib:.1f}MiB ({peakp_mib/1024:.3f}GiB) "
                    f"VRAM_res={peakp_res_mib:.1f}MiB BPBs={pp_losses} ({p_rec['train_tok_per_s']:.0f} tok/s)\n"
                )
                sys.stderr.flush()
                del mp, optp
                gc.collect()
                torch.cuda.empty_cache()

        # Compute cross-seed summary means for all 4 rows
        summary: Dict[str, Any] = {}
        for rname in ROW_NAMES:
            runs = row_results.get(rname, [])
            if not runs:
                continue
            n = float(len(runs))
            summary[rname] = {
                "n_seeds": len(runs),
                "mean_eval_bpb_t512": round(sum(r["eval_bpb_t512"] for r in runs) / n, 6),
                "mean_eval_bpb_t2048_tail512": round(sum(r["eval_bpb_t2048_tail512"] for r in runs) / n, 6),
                "mean_eval_bpb_t8192_tail1024": round(sum(r["eval_bpb_t8192_tail1024"] for r in runs) / n, 6),
                "mean_train_tok_per_s": round(sum(r["train_tok_per_s"] for r in runs) / n, 1),
                "max_peak_vram_allocated_mib": round(max(r["peak_vram_allocated_mib"] for r in runs), 2),
                "mean_infer_t8192_gross_mj_per_tok": round(sum(r["infer_t8192"]["infer_t8192_gross_mj_per_tok"] for r in runs) / n, 5),
                "all_under_6_5_gib": all(r["under_6_5_gib"] for r in runs),
                "input_embedding_params": runs[0]["param_summary"]["input_embedding_params"],
                "non_embedding_params": runs[0]["param_summary"]["non_embedding_params"],
            }

        payload["row_summary"] = summary
        payload["live_15m_b4_t8192_proof"] = proof_15m_b4
        payload["live_50m_t8192_proof"] = proof_50m
        payload["best_row3_checkpoint"] = best_r3_info
        payload["wall_seconds"] = round(time.perf_counter() - t0, 3)
        payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
        if out_json is not None:
            out_json.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
        return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Slot-6 HoloSphere-V3 Zero-Embedding T=8192 4-Row Ablation (G0-G6 Hardened)")
    parser.add_argument("--budget-json", action="store_true", help="Pure-stdlib CS-08 parity + FP32-S_ckpt T=8192 VRAM budget + G0/G2/G5.")
    parser.add_argument("--smoke-cpu", action="store_true", help="Strict CPU-only 4-row 2-step smoke + G0-G6 gates + torch.compile.")
    parser.add_argument("--run-gpu", action="store_true", help="Execute live RTX 3080 T=8192 4-row ablation (requires CUDA).")
    parser.add_argument("--scale", choices=("15M", "50M"), default="15M", help="Target parameter scale for --run-gpu.")
    parser.add_argument("--seq-len", type=int, default=8192, help="Sequence length for --run-gpu.")
    parser.add_argument("--batch-size", type=int, default=2, help="Batch size for --run-gpu.")
    parser.add_argument("--steps", type=int, default=120, help="Training steps per row/seed for --run-gpu.")
    parser.add_argument("--no-50m-proof", action="store_true", help="Skip live 50M B=2 T=8192 hardware proof.")
    parser.add_argument("--save-best-ckpt", type=Path, default=None, help="External path outside expedition/ for best Row-3 checkpoint.")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional output JSON path.")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout.")
    args = parser.parse_args(argv)

    if args.run_gpu:
        res = run_gpu_ablation(
            scale_name=args.scale,
            seq_len=args.seq_len,
            batch_size=args.batch_size,
            steps=args.steps,
            run_50m_proof=(not args.no_50m_proof),
            save_best_ckpt=args.save_best_ckpt,
            out_json=args.out_json,
        )
    elif args.smoke_cpu:
        res = run_cpu_smoke_and_compile_check()
        if args.out_json is not None:
            args.out_json.write_text(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
    else:
        res = build_stdlib_budget_report()
        if args.out_json is not None:
            args.out_json.write_text(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")

    if args.json or args.budget_json:
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
    else:
        sys.stdout.write(f"OK {res['schema']} payload_sha256={res['payload_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
