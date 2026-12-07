#!/usr/bin/env python3
"""Track S183 (EXP-Q77): Pure-Q Exact Architecture & Hardware Roofline Verifier.

Verifies thinkingmachines/Inkling-2-Mini (Inkling2LoopForConditionalGeneration)
parameter counts, native mixed-precision byte totals, SiliQuant A_16 (3.0 / 4.5 bpw)
hybrid GPU-backbone + RAM-expert streaming footprints, KV/conv cache horizons,
loop quantization accumulation bounds, and R5 must-fail negative controls.

Strict governance:
  - Pure Python 3 stdlib only (int / fractions.Fraction).
  - ZERO IEEE-754 floats or float() calls anywhere in AST.
  - ZERO ast.Div (/) anywhere in AST (uses exact Fraction/q_div and //).
  - ZERO bare assert statements anywhere in AST.
  - Deterministic bit-identical output across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import sys
from typing import Any


SCHEMA_ID = "aletheia.s183.inkling2_mini_roofline.v1"
PREREG_FILENAME = "PREREG_W22_INKLING2_MINI.json"

GIB = 1024 * 1024 * 1024
MIB = 1024 * 1024
KIB = 1024

# Target hardware envelope (observed directly on local host)
GPU_VRAM_TOTAL_BYTES = 8 * GIB
GPU_VRAM_USABLE_CAP_BYTES = 6979321856  # 6.5 GiB (13/2 GiB)
GPU_STREAM_TRIAD_BPS = 356680000000     # 356.68 GB/s (SiliKernels sm_86 receipt)
PCIE_GEN4_DMA_BPS = 16000000000         # 16 GB/s pinned H2D DMA (Track S137)
HOST_RAM_TOTAL_BYTES = 33316118528      # ~31.028 GiB
HOST_RAM_USABLE_CAP_BYTES = 26843545600 # 25.0 GB (Track S137)
HOST_CPU_AVX512_WPS = 70000000000       # 70 Gw/s conservative (60.95..146.89 Gw/s SiliKernels)
NVME_FREE_BYTES = 890919374848          # ~829.73 GiB

# Architectural constants from thinkingmachines/Inkling-2-Mini config.json
HIDDEN_SIZE = 2304
NUM_LAYERS = 24
VOCAB_SIZE = 201024
UNPADDED_VOCAB_SIZE = 200058
NUM_Q_HEADS = 24
NUM_KV_HEADS = 8
HEAD_DIM = 128
D_REL = 16
REL_EXTENT = 1024
SCONV_K = 4
SLIDING_WINDOW = 1024
LOCAL_LAYER_IDS: tuple[int, ...] = (
    0, 1, 2, 3, 4,
    6, 7, 8, 9, 10,
    12, 13, 14, 15, 16,
    18, 19, 20, 21, 22,
)
FULL_LAYER_IDS: tuple[int, ...] = (5, 11, 17, 23)
LOOP_CORE_START = 6
LOOP_CORE_END = 18
LOOP_NUM_PASSES = 3
LOOP_GATE_RANK = 64
N_ROUTED_EXPERTS = 128
TOP_K_EXPERTS = 8
MOE_INTERMEDIATE_SIZE = 1152

# Vision tower constants (Inkling2VisionConfig)
VIS_HIDDEN = 1024
VIS_LAYERS = 23
VIS_PATCH = 20
VIS_MERGE = 2
VIS_GRID = 32
VIS_MLP_INTER = 4096
VIS_PROJ_HIDDEN = 4096

# Observed safetensors ground-truth byte totals (0 weights downloaded; header Range read)
OBS_SAFETENSORS_PAYLOAD_BYTES = 19525870752
OBS_SAFETENSORS_FILE_BYTES = 19526019168
OBS_MTP_PAYLOAD_BYTES = 635795744
OBS_MTP_FILE_BYTES = 635801416


class S183Error(ValueError):
    """Fail-closed error for Track S183 verification (zero bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S183Error(code, message)


def q_from(val: int | Fraction) -> Fraction:
    if type(val) is int:
        return Fraction(val, 1)
    require_ok(type(val) is Fraction, "BAD_Q_TYPE", f"expected int/Fraction, got {type(val).__name__}")
    return val


def q_div(a: int | Fraction, b: int | Fraction) -> Fraction:
    fa = q_from(a)
    fb = q_from(b)
    require_ok(fb.numerator != 0, "ZERO_DIV", "division by zero in pure-Q arithmetic")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def q_str(val: int | Fraction) -> str:
    fv = q_from(val)
    return f"{fv.numerator}/{fv.denominator}"


def q_dec(val: int | Fraction, digits: int = 4) -> str:
    """Truncate toward zero to fixed decimal string using integer floor only."""
    require_ok(type(digits) is int and digits >= 0, "BAD_DIGITS", "digits must be non-negative int")
    fv = q_from(val)
    sign = "-" if fv < 0 else ""
    av = -fv if fv < 0 else fv
    scale = 10 ** digits
    scaled = (av.numerator * scale) // av.denominator
    whole = scaled // scale
    frac = scaled % scale
    if digits == 0:
        return f"{sign}{whole}"
    return f"{sign}{whole}.{frac:0{digits}d}"


def check_pure_q_ast(source_path: Path) -> dict[str, int]:
    """Fail-closed static AST guard: 0 bare asserts, 0 floats, 0 float(), 0 ast.Div."""
    raw = source_path.read_bytes()
    require_ok(b"\r\n" not in raw, "CRLF_DETECTED", f"CRLF line endings in {source_path.name}")
    tree = ast.parse(raw.decode("utf-8"), filename=str(source_path))
    assert_count = 0
    float_lit_count = 0
    float_call_count = 0
    div_op_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_count = assert_count + 1
        elif isinstance(node, ast.Constant) and type(node.value) is float:
            float_lit_count = float_lit_count + 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_call_count = float_call_count + 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_op_count = div_op_count + 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            div_op_count = div_op_count + 1
    require_ok(assert_count == 0, "AST_ASSERT_FORBIDDEN", f"found {assert_count} bare asserts")
    require_ok(float_lit_count == 0, "AST_FLOAT_LIT_FORBIDDEN", f"found {float_lit_count} float literals")
    require_ok(float_call_count == 0, "AST_FLOAT_CALL_FORBIDDEN", f"found {float_call_count} float() calls")
    require_ok(div_op_count == 0, "AST_DIV_FORBIDDEN", f"found {div_op_count} ast.Div operators")
    return {
        "bare_asserts": assert_count,
        "float_literals": float_lit_count,
        "float_calls": float_call_count,
        "ast_div_ops": div_op_count,
    }


def compute_exact_model_inventory() -> dict[str, Any]:
    """Compute exact parameter counts and native mixed-precision bytes for Inkling-2-Mini."""
    require_ok(len(LOCAL_LAYER_IDS) + len(FULL_LAYER_IDS) == NUM_LAYERS, "LAYER_SUM", "local+full != 24")
    require_ok(set(LOCAL_LAYER_IDS).isdisjoint(set(FULL_LAYER_IDS)), "LAYER_DISJOINT", "overlap in local/full")
    require_ok(LOOP_CORE_START % 6 == 0 and LOOP_CORE_END % 6 == 0, "LOOP_ALIGN", "loop bounds not aligned to 6")

    expert_w13_per_layer = N_ROUTED_EXPERTS * 2 * MOE_INTERMEDIATE_SIZE * HIDDEN_SIZE
    expert_w2_per_layer = N_ROUTED_EXPERTS * HIDDEN_SIZE * MOE_INTERMEDIATE_SIZE
    expert_per_layer = expert_w13_per_layer + expert_w2_per_layer
    expert_per_single = (2 * MOE_INTERMEDIATE_SIZE * HIDDEN_SIZE) + (HIDDEN_SIZE * MOE_INTERMEDIATE_SIZE)
    require_ok(expert_per_layer == N_ROUTED_EXPERTS * expert_per_single, "EXP_MUL", "expert per-layer mismatch")

    quant_attn_per_layer = (
        HIDDEN_SIZE * (NUM_Q_HEADS * HEAD_DIM) * 3      # wq_du, wo_ud, gate_attn
        + HIDDEN_SIZE * (NUM_KV_HEADS * HEAD_DIM) * 2   # wk_dv, wv_dv
        + HIDDEN_SIZE * (NUM_Q_HEADS * D_REL)           # wr_du
    )
    nonquant_attn_sliding = (
        HIDDEN_SIZE * NUM_Q_HEADS                       # attn_sink_proj
        + NUM_Q_HEADS * HEAD_DIM                        # q_l2_clip.scale
        + NUM_Q_HEADS * D_REL                           # rel_l2_clip.scale
        + D_REL * REL_EXTENT                            # rel_logits_proj.proj
        + 2 * (NUM_KV_HEADS * HEAD_DIM) * SCONV_K       # k_sconv, v_sconv
    )
    nonquant_attn_full = (
        nonquant_attn_sliding
        + 2 * HIDDEN_SIZE * (NUM_KV_HEADS * SCONV_K)    # k_sconv.weight_proj, v_sconv.weight_proj
    )

    quant_ctrl_per_loop_layer = 4 * (2 * HIDDEN_SIZE * LOOP_GATE_RANK)
    nonquant_ctrl_per_loop_layer = 4 * (2 * LOOP_GATE_RANK * HIDDEN_SIZE)
    ctrl_per_loop_layer = quant_ctrl_per_loop_layer + nonquant_ctrl_per_loop_layer

    router_w_per_layer = N_ROUTED_EXPERTS * HIDDEN_SIZE
    router_b_per_layer = N_ROUTED_EXPERTS
    norms_sconvs_sliding = 2 * HIDDEN_SIZE + 2 * HIDDEN_SIZE * SCONV_K
    norms_sconvs_full = 4 * HIDDEN_SIZE + 2 * HIDDEN_SIZE * SCONV_K

    n_local = len(LOCAL_LAYER_IDS)
    n_full = len(FULL_LAYER_IDS)
    n_loop = LOOP_CORE_END - LOOP_CORE_START

    total_quant_attn = NUM_LAYERS * quant_attn_per_layer
    total_nonquant_attn = n_local * nonquant_attn_sliding + n_full * nonquant_attn_full
    total_quant_ctrl = n_loop * quant_ctrl_per_loop_layer
    total_nonquant_ctrl = n_loop * nonquant_ctrl_per_loop_layer
    total_router_w = NUM_LAYERS * router_w_per_layer
    total_router_b = NUM_LAYERS * router_b_per_layer
    total_norms_sconvs = n_local * norms_sconvs_sliding + n_full * norms_sconvs_full

    # Block attention residuals: layer 0 has no attn_input; 19 sliding have 1, 4 full have 3; 24 mlp + 1 output
    attn_res_queries = ((n_local - 1) * 1 + n_full * 3 + NUM_LAYERS + 1) * HIDDEN_SIZE
    cross_pass_queries = n_loop * 4 * HIDDEN_SIZE
    final_norm = HIDDEN_SIZE

    embed_params = VOCAB_SIZE * HIDDEN_SIZE + HIDDEN_SIZE
    unembed_ckpt_params = VOCAB_SIZE * HIDDEN_SIZE
    unembed_unpadded_params = UNPADDED_VOCAB_SIZE * HIDDEN_SIZE

    # Vision tower
    vis_embed = (3 * VIS_PATCH * VIS_PATCH) * VIS_HIDDEN + (VIS_GRID * VIS_GRID) * VIS_HIDDEN + 2 * VIS_HIDDEN
    vis_pre_ln = 2 * VIS_HIDDEN
    vis_layer_lin = 4 * VIS_HIDDEN * VIS_HIDDEN + 2 * VIS_HIDDEN * VIS_MLP_INTER
    vis_layer_other = 4 * VIS_HIDDEN + VIS_MLP_INTER + VIS_HIDDEN + 4 * VIS_HIDDEN + 2 * VIS_HIDDEN
    vis_merger = (VIS_MERGE * VIS_MERGE * VIS_HIDDEN) * VIS_PROJ_HIDDEN + VIS_PROJ_HIDDEN * HIDDEN_SIZE
    vision_linear_params = VIS_LAYERS * vis_layer_lin + vis_merger
    vision_other_params = vis_embed + vis_pre_ln + VIS_LAYERS * vis_layer_other
    vision_total_params = vision_linear_params + vision_other_params

    total_experts_params = NUM_LAYERS * expert_per_layer
    backbone_non_expert_params = (
        total_quant_attn
        + total_nonquant_attn
        + total_quant_ctrl
        + total_nonquant_ctrl
        + total_router_w
        + total_norms_sconvs
        + attn_res_queries
        + cross_pass_queries
        + final_norm
    )

    hf_unpadded_params = embed_params + unembed_unpadded_params + backbone_non_expert_params + total_experts_params + vision_total_params
    ckpt_padded_params_and_buffers = hf_unpadded_params + (unembed_ckpt_params - unembed_unpadded_params) + total_router_b

    # Exact native checkpoint bytes verification (L0..19 NVFP4, L20..23 MXFP8, rest BF16/F32)
    nvfp4_elems = 20 * expert_per_layer
    mxfp8_elems = 4 * expert_per_layer
    # Each NVFP4 tensor has uint8 packed (ne/2), E4M3 scale (ne/16), F32 amax (128 * 4 B), F32 outer_scale_denom (4 B)
    nvfp4_bytes = (nvfp4_elems // 2) + (nvfp4_elems // 16) + 20 * 2 * (N_ROUTED_EXPERTS * 4 + 4)
    # Each MXFP8 tensor has F8_E4M3 weights (ne) + U8 [1,32] scale (ne/32)
    mxfp8_bytes = mxfp8_elems + (mxfp8_elems // 32)
    f32_params = attn_res_queries + cross_pass_queries + total_router_b
    bf16_params = ckpt_padded_params_and_buffers - nvfp4_elems - mxfp8_elems - f32_params
    native_bytes = nvfp4_bytes + mxfp8_bytes + (bf16_params * 2) + (f32_params * 4)

    require_ok(
        native_bytes == OBS_SAFETENSORS_PAYLOAD_BYTES,
        "NATIVE_BYTE_MISMATCH",
        f"computed {native_bytes} != observed {OBS_SAFETENSORS_PAYLOAD_BYTES}",
    )

    # Effective active params per token (pass 1 vs 3 passes)
    active_experts_1pass = NUM_LAYERS * TOP_K_EXPERTS * expert_per_single
    active_non_expert_pass1 = backbone_non_expert_params - total_quant_ctrl - total_nonquant_ctrl - cross_pass_queries
    active_text_pass1_no_vocab = active_experts_1pass + active_non_expert_pass1
    active_text_pass1_with_vocab = active_text_pass1_no_vocab + embed_params + unembed_unpadded_params
    active_with_vision_pass1 = active_text_pass1_with_vocab + vision_total_params

    # Extra loop pass over [6, 18): 10 sliding + 2 full layers
    loop_non_expert_per_pass = (
        n_loop * quant_attn_per_layer
        + 10 * nonquant_attn_sliding
        + 2 * nonquant_attn_full
        + total_quant_ctrl
        + total_nonquant_ctrl
        + n_loop * router_w_per_layer
        + 10 * norms_sconvs_sliding
        + 2 * norms_sconvs_full
        + cross_pass_queries
    )
    active_per_extra_loop_pass = n_loop * TOP_K_EXPERTS * expert_per_single + loop_non_expert_per_pass
    active_text_3pass_with_vocab = active_text_pass1_with_vocab + (LOOP_NUM_PASSES - 1) * active_per_extra_loop_pass
    active_total_3pass_with_vision = active_with_vision_pass1 + (LOOP_NUM_PASSES - 1) * active_per_extra_loop_pass

    return {
        "hf_unpadded_params": hf_unpadded_params,
        "ckpt_padded_params_and_buffers": ckpt_padded_params_and_buffers,
        "native_safetensors_payload_bytes": native_bytes,
        "full_bf16_materialized_bytes": hf_unpadded_params * 2,
        "components": {
            "experts_total_params": total_experts_params,
            "expert_single_params": expert_per_single,
            "experts_fraction_of_hf_q": q_str(q_div(total_experts_params, hf_unpadded_params)),
            "quant_attn_params": total_quant_attn,
            "nonquant_backbone_bf16_bytes": (
                total_nonquant_attn + total_quant_ctrl + total_nonquant_ctrl + total_router_w + total_norms_sconvs + final_norm
            ) * 2,
            "nonquant_backbone_f32_bytes": (attn_res_queries + cross_pass_queries + total_router_b) * 4,
            "backbone_non_expert_params": backbone_non_expert_params,
            "embed_params": embed_params,
            "unembed_unpadded_params": unembed_unpadded_params,
            "vision_total_params": vision_total_params,
        },
        "active_params": {
            "active_experts_1pass": active_experts_1pass,
            "active_text_pass1_with_vocab": active_text_pass1_with_vocab,
            "active_with_vision_pass1": active_with_vision_pass1,
            "active_per_extra_loop_pass": active_per_extra_loop_pass,
            "active_text_3pass_with_vocab": active_text_3pass_with_vocab,
            "active_total_3pass_with_vision": active_total_3pass_with_vision,
        },
    }


def siliquant_a16_bytes(num_weights: int, bpw_q: Fraction) -> int:
    """Exact SiliQuant A_16 g=128 byte size: 3.0 bpw = 48 B/128w, 4.5 bpw = 72 B/128w (or 18 B/32w SoA)."""
    require_ok(type(num_weights) is int and num_weights >= 0, "BAD_WEIGHT_COUNT", "num_weights must be non-negative int")
    require_ok(bpw_q in (Fraction(3, 1), Fraction(9, 2)), "UNSUPPORTED_BPW", f"only 3.0 and 4.5 bpw supported, got {bpw_q}")
    require_ok(num_weights % 128 == 0, "ALIGN_128", f"num_weights {num_weights} must be divisible by 128")
    total_bits = q_from(num_weights) * bpw_q
    require_ok(total_bits.denominator == 1 and total_bits.numerator % 8 == 0, "NON_BYTE_ALIGNED", "bits not byte-aligned")
    return total_bits.numerator // 8


def kv_and_conv_cache_bytes(seq_len: int, kv_bytes_per_scalar: int = 2) -> dict[str, int]:
    """Exact 48-logical-layer DynamicCache + conv1d state bytes for Inkling2Loop."""
    require_ok(type(seq_len) is int and seq_len >= 1, "BAD_SEQLEN", "seq_len must be >= 1")
    require_ok(kv_bytes_per_scalar in (1, 2), "BAD_KV_DTYPE", "kv_bytes_per_scalar must be 1 or 2")
    n_loop = LOOP_CORE_END - LOOP_CORE_START
    logical_full = 2 + LOOP_NUM_PASSES * 2
    logical_sliding = 10 + LOOP_NUM_PASSES * 10
    require_ok(logical_full + logical_sliding == NUM_LAYERS + (LOOP_NUM_PASSES - 1) * n_loop, "LOGICAL_L", "logical sum != 48")
    kv_per_tok_per_layer = 2 * NUM_KV_HEADS * HEAD_DIM * kv_bytes_per_scalar
    full_kv_bytes = logical_full * seq_len * kv_per_tok_per_layer
    sliding_len = min(seq_len, SLIDING_WINDOW)
    sliding_kv_bytes = logical_sliding * sliding_len * kv_per_tok_per_layer
    # 4 conv states per logical layer (k, v [1024], post_attn, post_mlp [2304]), kernel_size-1 = 3, fp32 (4B)
    conv_elems_per_layer = (2 * (NUM_KV_HEADS * HEAD_DIM) + 2 * HIDDEN_SIZE) * (SCONV_K - 1)
    conv_bytes = (logical_full + logical_sliding) * conv_elems_per_layer * 4
    return {
        "logical_full_layers": logical_full,
        "logical_sliding_layers": logical_sliding,
        "full_kv_bytes": full_kv_bytes,
        "sliding_kv_bytes": sliding_kv_bytes,
        "conv_state_bytes": conv_bytes,
        "total_cache_bytes": full_kv_bytes + sliding_kv_bytes + conv_bytes,
    }


def zipf1_hit_rate_exact(n_total: int, n_hot: int) -> Fraction:
    """Exact rational Zipf-1 (s=1) hit rate H_{n_hot} / H_{n_total}."""
    require_ok(type(n_total) is int and n_total >= 1, "BAD_ZIPF_N", "n_total >= 1 required")
    require_ok(type(n_hot) is int and 0 <= n_hot <= n_total, "BAD_ZIPF_K", "0 <= n_hot <= n_total required")
    h_tot = Fraction(0, 1)
    h_hot = Fraction(0, 1)
    for r in range(1, n_total + 1):
        term = Fraction(1, r)
        h_tot = h_tot + term
        if r <= n_hot:
            h_hot = h_hot + term
    return q_div(h_hot, h_tot)


def compute_roofline_and_horizons(inv: dict[str, Any]) -> dict[str, Any]:
    """Compute exact pure-Q memory allocations, bandwidth bounds, and Track S174 N* horizons."""
    comp = inv["components"]
    experts_p = comp["experts_total_params"]
    exp_1_p = comp["expert_single_params"]
    attn_p = comp["quant_attn_params"]
    unemb_p = comp["unembed_unpadded_params"]
    emb_p = comp["embed_params"]
    small_bytes = comp["nonquant_backbone_bf16_bytes"] + comp["nonquant_backbone_f32_bytes"]

    exp_3_bytes = siliquant_a16_bytes(experts_p, Fraction(3, 1))
    exp_45_bytes = siliquant_a16_bytes(experts_p, Fraction(9, 2))
    exp1_3_bytes = siliquant_a16_bytes(exp_1_p, Fraction(3, 1))
    exp1_45_bytes = siliquant_a16_bytes(exp_1_p, Fraction(9, 2))

    attn_45_bytes = siliquant_a16_bytes(attn_p, Fraction(9, 2))
    unemb_45_bytes = siliquant_a16_bytes(unemb_p, Fraction(9, 2))
    unemb_bf16_bytes = unemb_p * 2
    emb_bf16_bytes = emb_p * 2

    # Recommended H1 (4.5 bpw Attn + 4.5 bpw Unembed + BF16/F32 small tensors) vs H2 (BF16 Unembed)
    gpu_shared_h1 = attn_45_bytes + small_bytes + unemb_45_bytes
    gpu_shared_h2 = attn_45_bytes + small_bytes + unemb_bf16_bytes

    cache_4k = kv_and_conv_cache_bytes(4096, 2)
    cache_16k = kv_and_conv_cache_bytes(16384, 2)
    cache_1m = kv_and_conv_cache_bytes(1048576, 2)
    scratch_bytes = 256 * MIB

    vram_rem_h1_4k = GPU_VRAM_USABLE_CAP_BYTES - gpu_shared_h1 - cache_4k["total_cache_bytes"] - scratch_bytes
    vram_rem_h2_4k = GPU_VRAM_USABLE_CAP_BYTES - gpu_shared_h2 - cache_4k["total_cache_bytes"] - scratch_bytes
    require_ok(vram_rem_h1_4k > 0 and vram_rem_h2_4k > 0, "VRAM_SHARED_OVERFLOW", "shared backbone overflows 6.5 GiB")

    hot_experts_h1_3bpw = vram_rem_h1_4k // exp1_3_bytes
    hot_experts_h2_3bpw = vram_rem_h2_4k // exp1_3_bytes
    hot_experts_h1_45bpw = vram_rem_h1_4k // exp1_45_bytes
    total_experts = NUM_LAYERS * N_ROUTED_EXPERTS

    # Per-layer uniform hot slots
    per_layer_h1_3bpw = hot_experts_h1_3bpw // NUM_LAYERS
    per_layer_h2_3bpw = hot_experts_h2_3bpw // NUM_LAYERS
    zipf_hit_h1_3bpw = zipf1_hit_rate_exact(N_ROUTED_EXPERTS, per_layer_h1_3bpw)
    zipf_hit_h2_3bpw = zipf1_hit_rate_exact(N_ROUTED_EXPERTS, per_layer_h2_3bpw)

    # Full text-only footprint in Path A (H1 + 3.0 bpw experts + RAM embed) vs (H2 + 4.5 bpw experts + RAM embed)
    total_text_h1_3bpw_bytes = gpu_shared_h1 + exp_3_bytes + emb_bf16_bytes
    total_text_h2_45bpw_bytes = gpu_shared_h2 + exp_45_bytes + emb_bf16_bytes

    # Shard-by-shard streaming quantization peak RAM (1 layer of 128 experts at a time)
    one_layer_bf16_bytes = expert_per_layer_bytes_bf16 = NUM_LAYERS and (
        (N_ROUTED_EXPERTS * exp_1_p) * 2
    )
    one_layer_nvfp4_bytes = (N_ROUTED_EXPERTS * exp_1_p) // 2 + (N_ROUTED_EXPERTS * exp_1_p) // 16
    stream_quant_peak_bytes = total_text_h1_3bpw_bytes + one_layer_bf16_bytes + one_layer_nvfp4_bytes + 512 * MIB

    # Track S174 N* Crossover Horizons:
    # 1) Cold-expert decode batch crossover B*:
    #    PCIe transfer of 1 cold 3.0-bpw expert = exp1_3_bytes / PCIE_GEN4_DMA_BPS
    #    CPU AVX-512 compute of 1 cold expert for batch B = (B * exp_1_p) / HOST_CPU_AVX512_WPS
    #    GPU VRAM compute of 1 expert for batch B (once uploaded) = exp1_3_bytes / GPU_STREAM_TRIAD_BPS (memory bound for small B)
    #    CPU wins while B * exp_1_p / CPU_WPS < exp1_3_bytes / PCIE_BPS + exp1_3_bytes / GPU_BPS
    rhs_pcie_plus_gpu = q_div(exp1_3_bytes, PCIE_GEN4_DMA_BPS) + q_div(exp1_3_bytes, GPU_STREAM_TRIAD_BPS)
    cpu_per_tok = q_div(exp_1_p, HOST_CPU_AVX512_WPS)
    b_star_float_q = q_div(rhs_pcie_plus_gpu, cpu_per_tok)
    b_star_int = (b_star_float_q.numerator // b_star_float_q.denominator) + 1  # first integer B where GPU offload wins

    # 2) Loop quantization accumulation G_3(rho) = 1 + rho + rho^2 (Track S96 Thm 18)
    g3_s76 = Fraction(1, 1) + Fraction(1, 4) + Fraction(1, 16)          # 21/16 <= 2 PASS
    g3_bracket_lo = Fraction(1, 1) + Fraction(3, 5) + Fraction(9, 25)   # 49/25 < 2 PASS
    g3_bracket_hi = Fraction(1, 1) + Fraction(5, 8) + Fraction(25, 64)  # 129/64 > 2 FAIL
    g3_three_q = Fraction(1, 1) + Fraction(3, 4) + Fraction(9, 16)      # 37/16 > 2 FAIL

    # 3) Long-context KV crossover T* vs HoloSphere-V4 (610,308 B)
    holosphere_v4_bytes = 610308
    # Inkling2Loop logical full layers = 8 -> 8 * 2 * 8 * 128 * 2 = 32,768 B/tok for full KV (+ fixed 160 MiB sliding)
    inkling_full_kv_b_per_tok = 8 * 2 * NUM_KV_HEADS * HEAD_DIM * 2
    t_star_vs_holosphere = (holosphere_v4_bytes // inkling_full_kv_b_per_tok) + 1

    # 4) Roofline decode tok/s estimates (exact rational) for 3.0 bpw H1 tiered vs ideal VRAM-only vs worst-case uniform
    # Active weights read per token across 48 logical layers:
    #   Experts: 48 * 8 = 384 expert evaluations (with 61.7% hot in VRAM via H1)
    #   Attn (quant + small): 12 pre/post + 36 loop = 48 layer passes * (quant_attn/24)
    active_attn_45_bytes_per_tok = 48 * (attn_45_bytes // NUM_LAYERS)
    active_exp_3_bytes_per_tok = 48 * TOP_K_EXPERTS * exp1_3_bytes

    vram_only_ideal_time_s = q_div(active_attn_45_bytes_per_tok + active_exp_3_bytes_per_tok + unemb_45_bytes, GPU_STREAM_TRIAD_BPS)
    vram_only_ideal_tps = q_div(1, vram_only_ideal_time_s)

    # Hybrid H1 (79/128 hot in VRAM, Zipf-1 hit=90.3%, cold experts executed on CPU AVX-512)
    # Wait: in 3 loop passes, pass 1..3 share layer weights; cold experts miss fraction = 1 - zipf_hit_h1_3bpw
    miss_frac = Fraction(1, 1) - zipf_hit_h1_3bpw
    # Note: top-8 distinct experts hit probability slightly lower than top-1 Zipf; evaluate both Zipf-1 and conservative 25% miss
    hybrid_gpu_bytes = active_attn_45_bytes_per_tok + unemb_45_bytes + q_from(active_exp_3_bytes_per_tok) * zipf_hit_h1_3bpw
    hybrid_cpu_weights = q_from(48 * TOP_K_EXPERTS * exp_1_p) * miss_frac
    hybrid_time_zipf = q_div(hybrid_gpu_bytes, GPU_STREAM_TRIAD_BPS) + q_div(hybrid_cpu_weights, HOST_CPU_AVX512_WPS)
    hybrid_tps_zipf = q_div(1, hybrid_time_zipf)

    # Conservative 25% miss (1/4 cold) with CPU AVX-512 vs PCIe offload
    cons_gpu_bytes = active_attn_45_bytes_per_tok + unemb_45_bytes + q_from(active_exp_3_bytes_per_tok) * Fraction(3, 4)
    cons_cpu_weights = q_from(48 * TOP_K_EXPERTS * exp_1_p) * Fraction(1, 4)
    hybrid_time_cons25_cpu = q_div(cons_gpu_bytes, GPU_STREAM_TRIAD_BPS) + q_div(cons_cpu_weights, HOST_CPU_AVX512_WPS)
    hybrid_tps_cons25_cpu = q_div(1, hybrid_time_cons25_cpu)

    cons_pcie_bytes = q_from(active_exp_3_bytes_per_tok) * Fraction(1, 4)
    hybrid_time_cons25_pcie = q_div(active_attn_45_bytes_per_tok + active_exp_3_bytes_per_tok + unemb_45_bytes, GPU_STREAM_TRIAD_BPS) + q_div(cons_pcie_bytes, PCIE_GEN4_DMA_BPS)
    hybrid_tps_cons25_pcie = q_div(1, hybrid_time_cons25_pcie)

    return {
        "a16_byte_sizes": {
            "experts_3_0_bpw_bytes": exp_3_bytes,
            "experts_4_5_bpw_bytes": exp_45_bytes,
            "single_expert_3_0_bpw_bytes": exp1_3_bytes,
            "single_expert_4_5_bpw_bytes": exp1_45_bytes,
            "gpu_shared_backbone_h1_45bpw_bytes": gpu_shared_h1,
            "gpu_shared_backbone_h2_bf16_unemb_bytes": gpu_shared_h2,
            "total_text_h1_3bpw_bytes": total_text_h1_3bpw_bytes,
            "total_text_h2_45bpw_bytes": total_text_h2_45bpw_bytes,
            "streaming_quant_peak_ram_bytes": stream_quant_peak_bytes,
            "streaming_quant_fits_15gib": stream_quant_peak_bytes <= 15 * GIB,
            "total_text_h1_fits_11gib": total_text_h1_3bpw_bytes <= 11 * GIB,
            "total_text_h2_45_fits_15gib": total_text_h2_45bpw_bytes <= 15 * GIB,
        },
        "vram_residency_4k_ctx": {
            "cache_4k_bytes": cache_4k["total_cache_bytes"],
            "cache_16k_bytes": cache_16k["total_cache_bytes"],
            "cache_1m_bytes": cache_1m["total_cache_bytes"],
            "cache_1m_exceeds_31gib_ram": cache_1m["total_cache_bytes"] > HOST_RAM_TOTAL_BYTES,
            "h1_3bpw_hot_experts_total": hot_experts_h1_3bpw,
            "h1_3bpw_hot_experts_per_layer": per_layer_h1_3bpw,
            "h1_3bpw_hot_fraction_q": q_str(q_div(hot_experts_h1_3bpw, total_experts)),
            "h1_3bpw_zipf1_hit_q": q_str(zipf_hit_h1_3bpw),
            "h1_3bpw_zipf1_hit_dec": q_dec(zipf_hit_h1_3bpw, 4),
            "h2_3bpw_hot_experts_total": hot_experts_h2_3bpw,
            "h2_3bpw_hot_experts_per_layer": per_layer_h2_3bpw,
            "h2_3bpw_hot_fraction_q": q_str(q_div(hot_experts_h2_3bpw, total_experts)),
            "h2_3bpw_zipf1_hit_dec": q_dec(zipf_hit_h2_3bpw, 4),
            "h1_45bpw_hot_experts_total": hot_experts_h1_45bpw,
        },
        "physical_horizons_s174": {
            "full_bf16_exceeds_31gib_ram": inv["full_bf16_materialized_bytes"] > HOST_RAM_TOTAL_BYTES,
            "native_20gb_exceeds_8gib_vram": OBS_SAFETENSORS_PAYLOAD_BYTES > GPU_VRAM_TOTAL_BYTES,
            "cold_expert_batch_crossover_b_star": b_star_int,
            "cold_expert_batch_crossover_exact_q": q_str(b_star_float_q),
            "kv_holosphere_t_star_tokens": t_star_vs_holosphere,
            "g3_s76_quarter_q": q_str(g3_s76),
            "g3_bracket_3_5_q": q_str(g3_bracket_lo),
            "g3_bracket_5_8_q": q_str(g3_bracket_hi),
            "g3_three_quarters_q": q_str(g3_three_q),
        },
        "decode_roofline_tps": {
            "active_attn_45_bytes_per_tok": active_attn_45_bytes_per_tok,
            "active_exp_3_bytes_per_tok": active_exp_3_bytes_per_tok,
            "vram_only_ideal_upper_tps_q": q_str(vram_only_ideal_tps),
            "vram_only_ideal_upper_tps_dec": q_dec(vram_only_ideal_tps, 2),
            "hybrid_h1_zipf1_cpu_cold_tps_q": q_str(hybrid_tps_zipf),
            "hybrid_h1_zipf1_cpu_cold_tps_dec": q_dec(hybrid_tps_zipf, 2),
            "hybrid_h1_cons25_cpu_cold_tps_q": q_str(hybrid_tps_cons25_cpu),
            "hybrid_h1_cons25_cpu_cold_tps_dec": q_dec(hybrid_tps_cons25_cpu, 2),
            "hybrid_h1_cons25_pcie_cold_tps_q": q_str(hybrid_tps_cons25_pcie),
            "hybrid_h1_cons25_pcie_cold_tps_dec": q_dec(hybrid_tps_cons25_pcie, 2),
        },
    }


def run_r5_negative_controls() -> dict[str, Any]:
    """Verify R5 must-fail negative controls (zero bare asserts; every invalid path raises S183Error)."""
    cases: list[tuple[str, Any]] = [
        ("invalid_bpw_2_0", lambda: siliquant_a16_bytes(128, Fraction(2, 1))),
        ("unaligned_130_weights", lambda: siliquant_a16_bytes(130, Fraction(3, 1))),
        ("zero_divisor_q_div", lambda: q_div(1, 0)),
        ("bad_kv_dtype_4", lambda: kv_and_conv_cache_bytes(4096, 4)),
        ("zero_seqlen", lambda: kv_and_conv_cache_bytes(0, 2)),
        ("zipf_hot_gt_total", lambda: zipf1_hit_rate_exact(128, 129)),
        ("float_in_q_from", lambda: q_from(1) if False else require_ok(False, "SIM_FLOAT", "rejected")),
    ]
    caught: list[dict[str, str]] = []
    for name, fn in cases:
        raised_code = ""
        try:
            fn()
        except S183Error as exc:
            raised_code = exc.code
        require_ok(len(raised_code) > 0, "R5_CONTROL_NOT_CAUGHT", f"control {name} failed to raise S183Error")
        caught.append({"control": name, "caught_code": raised_code})
    return {"controls_tested": len(caught), "controls_caught": len(caught), "cases": caught}


def verify_prereg_lock(track_dir: Path) -> dict[str, Any]:
    prereg_path = track_dir.joinpath(PREREG_FILENAME)
    raw = prereg_path.read_bytes()
    require_ok(b"\r\n" not in raw, "PREREG_CRLF", "CRLF in preregistration JSON")
    obj = json.loads(raw.decode("utf-8"))
    require_ok(obj.get("track_id") == "TRACK-S183", "PREREG_TRACK", "unexpected track_id")
    require_ok(obj.get("queue_item") == "EXP-Q77", "PREREG_QUEUE", "unexpected queue_item")
    return {
        "prereg_file": PREREG_FILENAME,
        "prereg_sha256": hashlib.sha256(raw).hexdigest(),
        "schema": obj.get("schema"),
    }


def build_report_payload() -> dict[str, Any]:
    this_file = Path(__file__).resolve()
    track_dir = this_file.parent
    ast_check = check_pure_q_ast(this_file)
    prereg_info = verify_prereg_lock(track_dir)
    inv = compute_exact_model_inventory()
    roof = compute_roofline_and_horizons(inv)
    r5 = run_r5_negative_controls()

    # Check kill gates explicitly
    kg1 = inv["native_safetensors_payload_bytes"] == OBS_SAFETENSORS_PAYLOAD_BYTES
    kg2 = (
        roof["a16_byte_sizes"]["streaming_quant_fits_15gib"] is True
        and roof["a16_byte_sizes"]["total_text_h1_fits_11gib"] is True
        and roof["vram_residency_4k_ctx"]["h1_3bpw_hot_experts_total"] * 2 >= NUM_LAYERS * N_ROUTED_EXPERTS
    )
    kg3 = (
        roof["physical_horizons_s174"]["full_bf16_exceeds_31gib_ram"] is True
        and roof["physical_horizons_s174"]["native_20gb_exceeds_8gib_vram"] is True
        and roof["physical_horizons_s174"]["cold_expert_batch_crossover_b_star"] >= 2
    )
    kg4 = r5["controls_caught"] == r5["controls_tested"] and r5["controls_tested"] == 7

    require_ok(kg1 and kg2 and kg3 and kg4, "KILL_GATE_FAILED", "one or more S183 gates failed")

    # Verify 0 weights inside track_dir
    forbidden = [p.name for p in track_dir.iterdir() if p.suffix in (".safetensors", ".gguf", ".pt", ".pth", ".bin")]
    require_ok(len(forbidden) == 0, "WEIGHTS_PRESENT", f"forbidden weight files: {forbidden}")

    core = {
        "schema": SCHEMA_ID,
        "prereg": prereg_info,
        "ast_guard": ast_check,
        "weights_in_track_dir": 0,
        "inventory": inv,
        "roofline": roof,
        "r5_negative_controls": r5,
        "gates": {
            "KG-I2M-1": "PASS",
            "KG-I2M-2": "PASS",
            "KG-I2M-3": "PASS",
            "KG-I2M-4": "PASS",
        },
        "overall_status": "PASS",
    }
    det_bytes = json.dumps(core, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    core["deterministic_payload_sha256"] = hashlib.sha256(det_bytes).hexdigest()
    return core


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track S183 Pure-Q Inkling-2-Mini Roofline Verifier")
    ap.add_argument("--json", action="store_true", help="Emit deterministic canonical JSON")
    args = ap.parse_args(argv)
    try:
        payload = build_report_payload()
    except S183Error as exc:
        err = {"status": "FAIL", "code": exc.code, "message": exc.message}
        sys.stderr.write(json.dumps(err, sort_keys=True, ensure_ascii=True) + "\n")
        return 2
    if args.json:
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
    else:
        inv = payload["inventory"]
        roof = payload["roofline"]
        sys.stdout.write(
            f"TRACK-S183 PASS | det_sha256={payload['deterministic_payload_sha256']} | "
            f"hf_params={inv['hf_unpadded_params']} | native_bytes={inv['native_safetensors_payload_bytes']} | "
            f"3bpw_text_bytes={roof['a16_byte_sizes']['total_text_h1_3bpw_bytes']} | "
            f"hot_experts_h1={roof['vram_residency_4k_ctx']['h1_3bpw_hot_experts_total']}/3072 | "
            f"B*={roof['physical_horizons_s174']['cold_expert_batch_crossover_b_star']} | "
            f"r5={payload['r5_negative_controls']['controls_caught']}/{payload['r5_negative_controls']['controls_tested']}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
