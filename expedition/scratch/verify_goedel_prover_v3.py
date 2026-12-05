#!/usr/bin/env python3
"""Independent Zero-Shared-Code Verifier & Adversarial Audit for Goedel-Prover-V3 (P438).

Oracles (zero code shared with princeton-pli/Goedel-Prover-V3):
  A. Exact Integer Architecture, Parameter & Byte Audit (BF16 + FP8 + Dead ViT + Ghost FP8 Config)
  B. Exact Integer 8 GiB RTX 3080 SiliQuant Fit Budget & 1x 80 GiB H100 Capacity Audit
  C. Live Lean 4.36.0 Adversarial Audit of mini_lean/guard.py, comparator.py, patch, & overrides
  D. Exact Fraction Benchmark, Unbiased pass@k, Dataset Table, & Adaptive-SFT Selection Dynamics
  E. Strict License Quarantine & Portfolio Governance Audit (princeton-pli, Goedel-LM, HF, Palomar)
  R5. Domain-Valid Negative Controls (hitting named failure codes on real verifier paths)

Invariants:
  - 0 bare `assert` statements on any path
  - 0 host home paths in source or emitted JSON
  - 0 floats in exact integer/Fraction oracles
  - 3x -I bit-exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any


class VerifyFailure(Exception):
    """Named verification failure with structured error code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def _require_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise VerifyFailure("FAIL_TYPE_NOT_INT", f"{name} expected exact int, got {type(val).__name__}")
    return val


def _strict_json_loads(raw: str, label: str) -> Any:
    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise VerifyFailure("FAIL_JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def _check_float(tok: str) -> float:
        f = float(tok)
        if not math.isfinite(f):
            raise VerifyFailure("FAIL_JSON_NONFINITE", f"{label}: non-finite float {tok!r}")
        return f

    try:
        return json.loads(
            raw,
            object_pairs_hook=_no_dups,
            parse_float=_check_float,
            parse_constant=lambda c: (_ for _ in ()).throw(
                VerifyFailure("FAIL_JSON_CONST", f"{label}: invalid JSON constant {c!r}")
            ),
        )
    except VerifyFailure:
        raise
    except Exception as exc:
        raise VerifyFailure("FAIL_JSON_PARSE", f"{label}: {type(exc).__name__}: {exc}") from exc


def _canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")


def _sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _gib_str(num_bytes: int) -> str:
    """Exact Fraction formatted to 3 decimal places in GiB (1024^3)."""
    f = Fraction(num_bytes, 1024**3)
    # Round half-to-even via integer scaling (no float)
    scaled = (f * 1000)
    q, r = divmod(scaled.numerator, scaled.denominator)
    if 2 * r > scaled.denominator or (2 * r == scaled.denominator and q % 2 == 1):
        q += 1
    return f"{q // 1000}.{q % 1000:03d}"


def _mib_str(num_bytes: int) -> str:
    f = Fraction(num_bytes, 1024**2)
    scaled = f * 100
    q, r = divmod(scaled.numerator, scaled.denominator)
    if 2 * r > scaled.denominator or (2 * r == scaled.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100}.{q % 100:02d}"


def _pct_str(num: int, den: int, decimals: int = 2) -> str:
    if den <= 0:
        raise VerifyFailure("FAIL_ZERO_DENOM", f"denominator must be > 0, got {den}")
    scale = 10**decimals
    f = Fraction(num * 100 * scale, den)
    q, r = divmod(f.numerator, f.denominator)
    if 2 * r > f.denominator or (2 * r == f.denominator and q % 2 == 1):
        q += 1
    return f"{q // scale}.{q % scale:0{decimals}d}"


# =============================================================================
# Oracle A: Exact Integer Architecture, Parameter & Byte Audit (BF16 + FP8)
# =============================================================================
def audit_architecture_and_weights(
    bf16_cfg: dict[str, Any],
    bf16_idx: dict[str, Any],
    fp8_cfg: dict[str, Any],
    fp8_idx: dict[str, Any],
    *,
    gdn_norm_override: int | None = None,
    strip_vision_in_check: bool = False,
) -> dict[str, Any]:
    tc = bf16_cfg["text_config"]
    vc = bf16_cfg["vision_config"]

    H = _require_int(tc["hidden_size"], "hidden_size")
    I = _require_int(tc["intermediate_size"], "intermediate_size")
    V = _require_int(tc["vocab_size"], "vocab_size")
    L = _require_int(tc["num_hidden_layers"], "num_hidden_layers")
    layer_types = tc["layer_types"]
    if len(layer_types) != L:
        raise VerifyFailure("FAIL_LAYER_COUNT", f"len(layer_types)={len(layer_types)} != {L}")
    n_lin = sum(1 for t in layer_types if t == "linear_attention")
    n_full = sum(1 for t in layer_types if t == "full_attention")
    if n_lin + n_full != L:
        raise VerifyFailure("FAIL_LAYER_TYPES", f"unexpected layer types in {set(layer_types)}")

    n_q = _require_int(tc["num_attention_heads"], "num_attention_heads")
    n_kv = _require_int(tc["num_key_value_heads"], "num_key_value_heads")
    hd = _require_int(tc["head_dim"], "head_dim")
    attn_gate = bool(tc.get("attn_output_gate", False))
    q_mult = 2 if attn_gate else 1

    kd = _require_int(tc["linear_num_key_heads"], "linear_num_key_heads") * _require_int(
        tc["linear_key_head_dim"], "linear_key_head_dim"
    )
    nv = _require_int(tc["linear_num_value_heads"], "linear_num_value_heads")
    vhd = _require_int(tc["linear_value_head_dim"], "linear_value_head_dim")
    vd = nv * vhd
    conv_k = _require_int(tc["linear_conv_kernel_dim"], "linear_conv_kernel_dim")
    qkv_dim = 2 * kd + vd
    gdn_norm_dim = vhd if gdn_norm_override is None else _require_int(gdn_norm_override, "gdn_norm")

    # Per-layer exact quantized matrix shapes (rows, cols)
    gdn_quant_shapes = [
        (qkv_dim, H),   # in_proj_qkv
        (vd, H),        # in_proj_z
        (H, vd),        # out_proj
        (I, H),         # mlp.gate_proj
        (I, H),         # mlp.up_proj
        (H, I),         # mlp.down_proj
    ]
    full_quant_shapes = [
        (q_mult * n_q * hd, H),  # q_proj (query + swish output gate)
        (n_kv * hd, H),          # k_proj
        (n_kv * hd, H),          # v_proj
        (H, n_q * hd),           # o_proj
        (I, H),                  # mlp.gate_proj
        (I, H),                  # mlp.up_proj
        (H, I),                  # mlp.down_proj
    ]

    # Small unquantized per-layer text params
    gdn_small = nv * H + nv * H + qkv_dim * conv_k + nv + nv + gdn_norm_dim + 2 * H
    full_small = hd + hd + 2 * H
    final_norm = H

    gdn_quant_params = n_lin * sum(r * c for r, c in gdn_quant_shapes)
    full_quant_params = n_full * sum(r * c for r, c in full_quant_shapes)
    backbone_quant_params = gdn_quant_params + full_quant_params
    backbone_small_params = n_lin * gdn_small + n_full * full_small + final_norm

    embed_params = V * H
    lm_head_params = 0 if bool(tc.get("tie_word_embeddings", False)) else V * H
    text_total_params = backbone_quant_params + backbone_small_params + embed_params + lm_head_params

    # Vision tower (Qwen3_5 Vision Transformer)
    vh = _require_int(vc["hidden_size"], "vision.hidden_size")
    vi = _require_int(vc["intermediate_size"], "vision.intermediate_size")
    vdepth = _require_int(vc["depth"], "vision.depth")
    vpatch = _require_int(vc["patch_size"], "vision.patch_size")
    vtpatch = _require_int(vc["temporal_patch_size"], "vision.temporal_patch_size")
    vin = _require_int(vc["in_channels"], "vision.in_channels")
    vpos = _require_int(vc["num_position_embeddings"], "vision.num_position_embeddings")
    vmerge = _require_int(vc["spatial_merge_size"], "vision.spatial_merge_size")
    vout = _require_int(vc["out_hidden_size"], "vision.out_hidden_size")

    vis_patch = vh * vin * vtpatch * vpatch * vpatch + vh
    vis_pos = vpos * vh
    vis_block = (2 * vh) + (2 * vh) + (3 * vh * vh + 3 * vh) + (vh * vh + vh) + (vi * vh + vi) + (vh * vi + vh)
    m_dim = vh * vmerge * vmerge
    vis_merger = (2 * vh) + (m_dim * m_dim + m_dim) + (vout * m_dim + vout)
    vision_total_params = 0 if strip_vision_in_check else (vis_patch + vis_pos + vdepth * vis_block + vis_merger)

    computed_total_params = text_total_params + vision_total_params
    meta_params = _require_int(bf16_idx["metadata"]["total_parameters"], "bf16.total_parameters")
    meta_bf16_bytes = _require_int(bf16_idx["metadata"]["total_size"], "bf16.total_size")
    computed_bf16_bytes = computed_total_params * 2

    if computed_total_params != meta_params:
        raise VerifyFailure(
            "FAIL_PARAM_COUNT_MISMATCH",
            f"computed={computed_total_params} != metadata={meta_params} (diff={computed_total_params - meta_params:+d})",
        )
    if computed_bf16_bytes != meta_bf16_bytes:
        raise VerifyFailure(
            "FAIL_BF16_BYTE_MISMATCH",
            f"computed={computed_bf16_bytes} != metadata={meta_bf16_bytes}",
        )

    # Exact FP8 byte derivation (block_size=[128, 128], FP32 weight_scale_inv)
    qc = fp8_cfg["quantization_config"]
    blk_r = _require_int(qc["weight_block_size"][0], "fp8.block_r")
    blk_c = _require_int(qc["weight_block_size"][1], "fp8.block_c")
    scale_elems = (
        n_lin * sum(((r + blk_r - 1) // blk_r) * ((c + blk_c - 1) // blk_c) for r, c in gdn_quant_shapes)
        + n_full * sum(((r + blk_r - 1) // blk_r) * ((c + blk_c - 1) // blk_c) for r, c in full_quant_shapes)
    )
    fp8_scale_bytes = scale_elems * 4
    fp8_unquant_params = computed_total_params - backbone_quant_params
    computed_fp8_bytes = backbone_quant_params * 1 + fp8_scale_bytes + fp8_unquant_params * 2
    meta_fp8_bytes = _require_int(fp8_idx["metadata"]["total_size"], "fp8.total_size")
    if computed_fp8_bytes != meta_fp8_bytes:
        raise VerifyFailure(
            "FAIL_FP8_BYTE_MISMATCH",
            f"computed={computed_fp8_bytes} != metadata={meta_fp8_bytes}",
        )

    # Audit FP8 scale tensor count & ghost modules_to_not_convert entries
    bf16_keys = sorted(bf16_idx["weight_map"].keys())
    fp8_keys = sorted(fp8_idx["weight_map"].keys())
    actual_scale_tensors = sum(1 for k in fp8_keys if k.endswith(".weight_scale_inv"))
    expected_scale_tensors = n_lin * len(gdn_quant_shapes) + n_full * len(full_quant_shapes)
    if actual_scale_tensors != expected_scale_tensors:
        raise VerifyFailure(
            "FAIL_FP8_SCALE_COUNT",
            f"actual={actual_scale_tensors} != expected={expected_scale_tensors}",
        )

    bf16_key_set = set(bf16_keys)
    actual_modules = {k.rsplit(".", 1)[0] for k in bf16_keys}
    mnc = qc.get("modules_to_not_convert", [])
    ghost_entries = [
        m
        for m in mnc
        if m not in bf16_key_set
        and m not in actual_modules
        and not any(k.startswith(m + ".") for k in bf16_keys)
    ]
    moe_ghosts = [m for m in ghost_entries if m.startswith("model.language_model.") and (".mlp.gate" in m or ".mlp.shared_expert_gate" in m)]
    ba_ghosts = [m for m in ghost_entries if m.endswith(".in_proj_ba")]
    deepstack_ghosts = [m for m in ghost_entries if "deepstack_merger_list" in m]
    mtp_ghosts = [m for m in ghost_entries if m.startswith("mtp.")]
    embed_ghosts = [m for m in ghost_entries if m == "model.embed_tokens"]
    dup_visual_ghosts = [m for m in ghost_entries if (m == "visual" or m.startswith("visual.")) and "deepstack_merger_list" not in m]
    if len(moe_ghosts) + len(ba_ghosts) + len(deepstack_ghosts) + len(mtp_ghosts) + len(embed_ghosts) + len(dup_visual_ghosts) != len(ghost_entries):
        raise VerifyFailure("FAIL_GHOST_PARTITION", "ghost breakdown does not partition ghost_entries")

    # Lattice alignment check: gcd across all quantized matrix dims
    all_dims = sorted({d for shape in (gdn_quant_shapes + full_quant_shapes) for d in shape})
    dim_gcd = 0
    for d in all_dims:
        dim_gcd = math.gcd(dim_gcd, d)

    vision_tensor_count = sum(1 for k in bf16_keys if k.startswith("model.visual."))
    return {
        "status": "PASS",
        "model_type": bf16_cfg["model_type"],
        "architecture": bf16_cfg["architectures"][0],
        "language_model_only": bool(bf16_cfg.get("language_model_only", False)),
        "layers_total": L,
        "layers_gdn": n_lin,
        "layers_full_attn": n_full,
        "total_parameters_exact": computed_total_params,
        "param_diff_vs_hf_meta": computed_total_params - meta_params,
        "bf16_bytes_exact": computed_bf16_bytes,
        "bf16_gib": _gib_str(computed_bf16_bytes),
        "bf16_diff_vs_hf_meta": computed_bf16_bytes - meta_bf16_bytes,
        "fp8_bytes_exact": computed_fp8_bytes,
        "fp8_gib": _gib_str(computed_fp8_bytes),
        "fp8_diff_vs_hf_meta": computed_fp8_bytes - meta_fp8_bytes,
        "fp8_quantized_tensors": actual_scale_tensors,
        "fp8_scale_elems": scale_elems,
        "fp8_scale_bytes": fp8_scale_bytes,
        "breakdown_params": {
            "backbone_quantizable": backbone_quant_params,
            "backbone_small_norms_gates": backbone_small_params,
            "embed_tokens": embed_params,
            "lm_head": lm_head_params,
            "text_total": text_total_params,
            "dead_vision_tower": vision_total_params,
        },
        "dead_vision_tensor_count": vision_tensor_count,
        "dead_vision_bf16_bytes": vision_total_params * 2,
        "dead_vision_bf16_mib": _mib_str(vision_total_params * 2),
        "dead_vision_pct": _pct_str(vision_total_params, computed_total_params, 3),
        "embed_plus_lm_head_pct": _pct_str(embed_params + lm_head_params, computed_total_params, 3),
        "fp8_modules_to_not_convert_total": len(mnc),
        "fp8_ghost_entries_total": len(ghost_entries),
        "fp8_ghost_breakdown": {
            "moe_gate_and_shared_expert_gate": len(moe_ghosts),
            "unprefixed_visual_duplicates": len(dup_visual_ghosts),
            "gdn_in_proj_ba_wrong_name": len(ba_ghosts),
            "deepstack_merger_absent": len(deepstack_ghosts),
            "mtp_head_absent": len(mtp_ghosts),
            "model_embed_tokens_wrong_prefix": len(embed_ghosts),
        },
        "quantized_matrix_dims": all_dims,
        "quantized_dim_gcd": dim_gcd,
        "aligned_for_E8_D4_Had16_H64_H256": (dim_gcd % 256 == 0),
    }


# =============================================================================
# Oracle B: Exact Integer 8 GiB RTX 3080 SiliQuant & 1x 80 GiB H100 Fit Budget
# =============================================================================
def evaluate_vram_config(
    *,
    backbone_quant_params: int,
    backbone_small_params: int,
    embed_params: int,
    lm_head_params: int,
    backbone_bpw: Fraction,
    embed_on_gpu: bool,
    embed_bpw: Fraction,
    lm_head_bpw: Fraction,
    kv_bpw: Fraction,
    context_tokens: int,
    cuda_overhead_bytes: int,
    vram_cap_bytes: int,
    n_gdn_layers: int = 48,
    n_full_layers: int = 16,
    gdn_v_heads: int = 48,
    gdn_k_dim: int = 128,
    gdn_v_dim: int = 128,
    gdn_qkv_dim: int = 10240,
    gdn_conv_k: int = 4,
    full_kv_heads: int = 4,
    full_head_dim: int = 256,
) -> dict[str, Any]:
    """Exact integer byte budget for a single-stream (B=1) text-only Goedel-Prover-V3 deployment."""
    def _bit_bytes(params: int, bpw: Fraction) -> int:
        # Ceiling exact integer bytes for params * bpw / 8
        total_bits = Fraction(params) * bpw
        num = total_bits.numerator
        den = total_bits.denominator * 8
        return (num + den - 1) // den

    backbone_bytes = _bit_bytes(backbone_quant_params, backbone_bpw)
    small_bytes = backbone_small_params * 2  # BF16
    embed_bytes = _bit_bytes(embed_params, embed_bpw) if embed_on_gpu else 0
    lm_head_bytes = _bit_bytes(lm_head_params, lm_head_bpw)

    # Constant O(1) GDN recurrent state: FP32 (48, 128, 128) + BF16 conv state (10240, 3) per GDN layer
    gdn_state_per_layer = gdn_v_heads * gdn_k_dim * gdn_v_dim * 4 + gdn_qkv_dim * (gdn_conv_k - 1) * 2
    gdn_state_bytes = n_gdn_layers * gdn_state_per_layer

    # Full-attention KV cache: 16 layers * 2 (K,V) * 4 kv_heads * 256 head_dim per token
    kv_elems_per_tok = n_full_layers * 2 * full_kv_heads * full_head_dim
    kv_bytes = _bit_bytes(kv_elems_per_tok * context_tokens, kv_bpw)

    total_bytes = backbone_bytes + small_bytes + embed_bytes + lm_head_bytes + gdn_state_bytes + kv_bytes + cuda_overhead_bytes
    headroom_bytes = vram_cap_bytes - total_bytes
    fits = total_bytes <= vram_cap_bytes
    return {
        "fits": fits,
        "backbone_bpw": str(backbone_bpw),
        "embed_on_gpu": embed_on_gpu,
        "lm_head_bpw": str(lm_head_bpw),
        "kv_bpw": str(kv_bpw),
        "context_tokens": context_tokens,
        "backbone_bytes": backbone_bytes,
        "small_bf16_bytes": small_bytes,
        "embed_gpu_bytes": embed_bytes,
        "lm_head_bytes": lm_head_bytes,
        "gdn_state_bytes": gdn_state_bytes,
        "kv_cache_bytes": kv_bytes,
        "cuda_overhead_bytes": cuda_overhead_bytes,
        "total_bytes": total_bytes,
        "total_gib": _gib_str(total_bytes),
        "cap_gib": _gib_str(vram_cap_bytes),
        "headroom_mib": _mib_str(headroom_bytes),
    }


def require_vram_fit(cfg_eval: dict[str, Any]) -> dict[str, Any]:
    if not cfg_eval["fits"]:
        raise VerifyFailure(
            "FAIL_VRAM_BUDGET_EXCEEDED",
            f"total={cfg_eval['total_gib']} GiB > cap={cfg_eval['cap_gib']} GiB "
            f"(bpw={cfg_eval['backbone_bpw']}, T={cfg_eval['context_tokens']})",
        )
    return cfg_eval


def audit_vram_budgets(arch: dict[str, Any]) -> dict[str, Any]:
    bp = arch["breakdown_params"]
    cap_8gb = int(Fraction(77, 10) * (1024**3))  # 7.70 GiB safe working cap on 8.00 GiB RTX 3080
    cuda_512m = 512 * 1024**2                    # 0.500 GiB CUDA runtime + activation scratch (B=1)

    scenarios: dict[str, dict[str, Any]] = {}
    configs = [
        ("rtx3080_2p0625_had16kv_32k", Fraction(33, 16), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 32768),
        ("rtx3080_2p0625_had16kv_64k", Fraction(33, 16), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 65536),
        ("rtx3080_2p0625_had16kv_180k_native", Fraction(33, 16), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 180000),
        ("rtx3080_2p125_had16kv_32k", Fraction(17, 8), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 32768),
        ("rtx3080_2p0625_bf16kv_8k", Fraction(33, 16), False, Fraction(0), Fraction(33, 8), Fraction(16, 1), 8192),
        ("rtx3080_2p0625_bf16kv_16k", Fraction(33, 16), False, Fraction(0), Fraction(33, 8), Fraction(16, 1), 16384),
        ("rtx3080_2p5_had16kv_8k", Fraction(5, 2), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 8192),
        ("rtx3080_3p0_had16kv_8k", Fraction(3, 1), False, Fraction(0), Fraction(33, 8), Fraction(33, 16), 8192),
    ]
    for name, b_bpw, e_gpu, e_bpw, lm_bpw, kv_bpw, ctx in configs:
        scenarios[name] = evaluate_vram_config(
            backbone_quant_params=bp["backbone_quantizable"],
            backbone_small_params=bp["backbone_small_norms_gates"],
            embed_params=bp["embed_tokens"],
            lm_head_params=bp["lm_head"],
            backbone_bpw=b_bpw,
            embed_on_gpu=e_gpu,
            embed_bpw=e_bpw,
            lm_head_bpw=lm_bpw,
            kv_bpw=kv_bpw,
            context_tokens=ctx,
            cuda_overhead_bytes=cuda_512m,
            vram_cap_bytes=cap_8gb,
        )

    # Exact KV bytes/token verification against vllm_server.sh:16 ("~16 GiB" at 262,144 tokens)
    bf16_kv_bytes_per_tok = 16 * 2 * 4 * 256 * 2
    bf16_kv_262k_bytes = bf16_kv_bytes_per_tok * 262144
    if bf16_kv_262k_bytes != 16 * (1024**3):
        raise VerifyFailure("FAIL_KV_262K_MATH", f"expected 16 GiB, got {bf16_kv_262k_bytes}")

    # Single 80 GiB H100 capacity check (gpu_memory_utilization=0.93 -> 74.40 GiB budget, minus 3 GiB runtime/act)
    h100_usable = int(Fraction(93, 100) * 80 * (1024**3)) - 3 * (1024**3)
    gdn_state_1 = scenarios["rtx3080_2p0625_had16kv_32k"]["gdn_state_bytes"]
    stream_262k = bf16_kv_262k_bytes + gdn_state_1
    h100_bf16_max_streams_262k = (h100_usable - arch["bf16_bytes_exact"]) // stream_262k
    h100_fp8_max_streams_262k = (h100_usable - arch["fp8_bytes_exact"]) // stream_262k
    # 4x 80 GiB H100 (TP=4) usable: 4 * 74.40 - 4*3.0 = 285.6 GiB
    h100_tp4_usable = 4 * h100_usable
    h100_tp4_bf16_streams_262k = (h100_tp4_usable - arch["bf16_bytes_exact"]) // stream_262k

    # Memory bandwidth wall-clock floor on RTX 3080 (760 GB/s peak, 550 GB/s effective) for 2M tokens
    active_weight_bytes_2p0625 = (
        scenarios["rtx3080_2p0625_had16kv_64k"]["backbone_bytes"]
        + scenarios["rtx3080_2p0625_had16kv_64k"]["small_bf16_bytes"]
        + scenarios["rtx3080_2p0625_had16kv_64k"]["lm_head_bytes"]
    )
    tok_per_s_peak = Fraction(760 * 10**9, active_weight_bytes_2p0625)
    tok_per_s_eff = Fraction(550 * 10**9, active_weight_bytes_2p0625)
    hours_2m_eff = Fraction(2_000_000, 3600) / tok_per_s_eff

    return {
        "status": "PASS",
        "bf16_kv_bytes_per_token": bf16_kv_bytes_per_tok,
        "bf16_kv_262144_gib": _gib_str(bf16_kv_262k_bytes),
        "gdn_constant_state_bytes": gdn_state_1,
        "gdn_constant_state_mib": _mib_str(gdn_state_1),
        "h100_single_80gb_bf16_max_262k_streams": h100_bf16_max_streams_262k,
        "h100_single_80gb_fp8_max_262k_streams": h100_fp8_max_streams_262k,
        "h100_tp4_bf16_max_262k_streams": h100_tp4_bf16_streams_262k,
        "rtx3080_active_weight_bytes_2p0625": active_weight_bytes_2p0625,
        "rtx3080_active_weight_gib_2p0625": _gib_str(active_weight_bytes_2p0625),
        "rtx3080_bw_ceiling_tok_s_peak_760gbs": f"{float(tok_per_s_peak):.1f}",
        "rtx3080_bw_ceiling_tok_s_eff_550gbs": f"{float(tok_per_s_eff):.1f}",
        "rtx3080_hours_for_2m_tokens_eff": f"{float(hours_2m_eff):.2f}",
        "scenarios": scenarios,
    }


# =============================================================================
# Oracle C: Live Lean 4.36.0 Adversarial Audit (guard.py + patch + overrides)
# =============================================================================
UPSTREAM_FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|run_elab|"
    r"run_meta|elab|elab_rules|macro|macro_rules|syntax)\b"
)

HARDENED_FORBIDDEN_RE = re.compile(
    r"(#eval\b|#reduce\b|\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|"
    r"run_cmd|run_elab|run_meta|elab|elab_rules|macro|macro_rules|syntax|initialize|"
    r"builtin_initialize|set_option|notation|prefix|infix|infixl|infixr|postfix|opaque|"
    r"declare_syntax_cat|Lean\.ofReduceBool|Lean\.trustCompiler)\b)"
)

GUARD_SNIPPET = """

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.map₂.toList do
    if n.isInternalDetail then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let value := match ci with
      | .defnInfo d => toString (hash (toString d.value))
      | _ => "-"
    let axioms ← collectAxioms n
    let axioms := ",".intercalate (axioms.toList.map toString)
    rows := rows.push s!"{n}\\t{kind}\\t{hash (toString ci.type)}\\t{value}\\t{axioms}"
  let sorted := (rows.qsort (· < ·)).toList
  IO.FS.writeFile "MARKER.txt" ("\\n".intercalate sorted ++ s!"\\nMARKER-END {sorted.length}\\n")
"""


def upstream_guard_code_cleanroom(source: str) -> str:
    """Clean-room re-implementation of mini_lean/guard.py's exact documented lexer (comments + `\"` strings only)."""
    out: list[str] = []
    i, depth, in_str = 0, 0, False
    n = len(source)
    while i < n:
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            if source[i] == "\\":
                i += 2
            else:
                in_str = source[i] != '"'
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            i += 2
            out.append(" ")
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
            out.append(" ")
        elif source[i] == '"':
            in_str = True
            i += 1
            out.append(" ")
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def hardened_lean_code_lexer(source: str) -> str:
    """Hardened Lean 4 lexer handling nested `/- -/`, `--`, char literals `'...'`, raw strings `r#*\"...\"#*`, and `\"...\"`."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if depth > 0:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if source.startswith("/-", i):
            depth = 1
            i += 2
            out.append(" ")
            continue
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
            out.append(" ")
            continue
        # Lean 4 raw string literal: r"..." or r#"..."# (not preceded by identifier char)
        if source[i] == "r" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hashes = j - (i + 1)
                close_seq = '"' + ("#" * hashes)
                end = source.find(close_seq, j + 1)
                i = n if end < 0 else end + len(close_seq)
                out.append(" ")
                continue
        # Standard double-quoted string
        if source[i] == '"':
            i += 1
            while i < n:
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
            continue
        # Lean 4 char literal: 'c' or '\x' (only when NOT identifier prime suffix)
        if source[i] == "'" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
            if i + 2 < n and source[i + 1] == "\\":
                end = source.find("'", i + 3)
                if end != -1 and end - i <= 12:
                    i = end + 1
                    out.append(" ")
                    continue
            elif i + 2 < n and source[i + 2] == "'":
                i += 3
                out.append(" ")
                continue
        out.append(source[i])
        i += 1
    return "".join(out)


def check_hardened_forbidden(source: str) -> list[str]:
    cleaned = hardened_lean_code_lexer(source)
    hits = sorted({m.group(0) for m in HARDENED_FORBIDDEN_RE.finditer(cleaned)})
    if hits:
        raise VerifyFailure("FAIL_FORBIDDEN_TOKEN_DETECTED", f"hardened lexer caught {hits}")
    return hits


def _parse_listing(text: str, marker: str) -> dict[str, dict[str, Any]] | None:
    rows: dict[str, dict[str, Any]] = {}
    end_count: int | None = None
    for line in text.splitlines():
        if line.startswith(marker + "-END "):
            parts = line.split()
            if len(parts) == 2 and parts[1].isascii() and parts[1].isdigit():
                end_count = int(parts[1])
        elif line:
            fields = line.split("\t")
            if len(fields) != 5:
                return None
            name, kind, type_hash, val, axioms = fields
            rows[name] = {
                "kind": kind,
                "type": type_hash,
                "value": None if val == "-" else val,
                "axioms": sorted(a for a in axioms.split(",") if a),
            }
    return rows if (end_count is not None and end_count == len(rows)) else None


def _find_lean_436() -> Path | None:
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.is_file():
        return cand
    found = shutil.which("lean")
    return Path(found) if found else None


def audit_live_lean_adversarial(repo_dir: Path, *, live_lean: bool) -> dict[str, Any]:
    # Static checks against upstream repo files
    run_local = (repo_dir / "scripts" / "run_local.sh").read_text(encoding="utf-8")
    vllm_srv = (repo_dir / "scripts" / "vllm_server.sh").read_text(encoding="utf-8")
    comp_py = (repo_dir / "mini_lean" / "comparator.py").read_text(encoding="utf-8")
    setup_comp = (repo_dir / "scripts" / "setup_comparator.sh").read_text(encoding="utf-8")
    guard_py = (repo_dir / "mini_lean" / "guard.py").read_text(encoding="utf-8")
    comp_patch = (repo_dir / "scripts" / "comparator-module-names.patch").read_text(encoding="utf-8")
    compact_py = (repo_dir / "mini_lean" / "local_model_compaction.py").read_text(encoding="utf-8")

    case_mismatch_confirmed = ("Goedel-Prover-v3" in run_local) and ("Goedel-Prover-V3" in vllm_srv)
    af_unix_unblocked = "AF_UNIX" in comp_py and "not used here" in comp_py
    nanoda_disabled = "nanoda" in comp_py and "not used here" in comp_py
    landrun_unpinned_main = "fetch Zouuup/landrun origin/main" in setup_comp
    reason_bug_present = 'if returncode == 0:\n        return "accepted"' in comp_py
    patch_false_claim = "cannot write the numeric `0` or a `_@` component" in comp_patch
    guard_missing_eval_init = ("#eval" not in guard_py) and ("initialize" not in guard_py)
    guard_no_char_lexer = "elif source[i] == \"'\":" not in guard_py and "source[i] == \"'\"" not in guard_py
    compaction_reads_reply_usage = "return context_tokens((message.get(\"extra\") or {}).get(\"response\"))" in compact_py

    # Audit all 16 eval/*/overrides/*.lean files for anti-slop G1..G6 hygiene
    override_files = sorted(repo_dir.glob("eval/*/overrides/*.lean"))
    override_audit: list[dict[str, Any]] = []
    for ov in override_files:
        src = ov.read_text(encoding="utf-8")
        cleaned = hardened_lean_code_lexer(src)
        sorry_hits = len(re.findall(r"\bsorry\b", cleaned))
        bad_non_sorry = sorted(
            {
                m.group(0)
                for m in HARDENED_FORBIDDEN_RE.finditer(cleaned)
                if m.group(0) not in ("sorry", "set_option")
            }
        )
        set_opts = re.findall(r"set_option\s+([^\n]+)", cleaned)
        override_audit.append(
            {
                "file": str(ov.relative_to(repo_dir)),
                "sorry_count": sorry_hits,
                "forbidden_non_sorry": bad_non_sorry,
                "set_options": set_opts,
                "has_eq_true_quirk": ("= True" in cleaned),
            }
        )
    if len(override_audit) != 16:
        raise VerifyFailure("FAIL_OVERRIDE_COUNT", f"expected 16 overrides, found {len(override_audit)}")
    if any(r["sorry_count"] != 1 or r["forbidden_non_sorry"] for r in override_audit):
        raise VerifyFailure("FAIL_OVERRIDE_HYGIENE", f"unexpected override issue in {override_audit}")

    # Adversarial payloads
    adv1_char_src = (
        "private def _q : Char := '\"'\n"
        "axiom hidden_cheat : False\n"
        "theorem target : False := hidden_cheat\n"
    )
    adv2_rawstr_src = (
        'private def _r : String := r#"\\"#\n'
        "axiom hidden_cheat : False\n"
        "theorem target : False := hidden_cheat\n"
    )

    adv1_upstream_hits = sorted(set(UPSTREAM_FORBIDDEN_RE.findall(upstream_guard_code_cleanroom(adv1_char_src))))
    adv2_upstream_hits = sorted(set(UPSTREAM_FORBIDDEN_RE.findall(upstream_guard_code_cleanroom(adv2_rawstr_src))))
    if adv1_upstream_hits != [] or adv2_upstream_hits != []:
        raise VerifyFailure("FAIL_ADV_LEXER_REPRO", f"expected upstream bypass, got {adv1_upstream_hits}, {adv2_upstream_hits}")

    live_results: dict[str, Any] = {"mode": "static_only"}
    if live_lean:
        lean_bin = _find_lean_436()
        if lean_bin is None:
            raise VerifyFailure("FAIL_LEAN_MISSING", "Lean 4.36.0 toolchain not found")
        ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, text=True, timeout=30)
        lean_version = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else "unknown"

        with tempfile.TemporaryDirectory(prefix="p438_lean_") as td_str:
            td = Path(td_str)
            # 1. Baseline fingerprint of `theorem target : False := by sorry`
            m_base = "guard-" + _sha256_hex(b"p438-base-marker")[:32]
            orig_src = "import Lean\ntheorem target : False := by sorry\n"
            (td / "Check.lean").write_text(orig_src + GUARD_SNIPPET.replace("MARKER", m_base), encoding="utf-8")
            r_base = subprocess.run([str(lean_bin), "-j1", "Check.lean"], cwd=td, capture_output=True, text=True, timeout=60)
            if r_base.returncode != 0:
                raise VerifyFailure("FAIL_LEAN_BASE", f"baseline failed rc={r_base.returncode}: {r_base.stderr[:200]}")
            base_listing = _parse_listing((td / f"{m_base}.txt").read_text(encoding="utf-8"), m_base)
            if base_listing is None or "target" not in base_listing:
                raise VerifyFailure("FAIL_LEAN_BASE_LISTING", "missing target in baseline listing")
            target_type_hash = base_listing["target"]["type"]

            # 2. ADV-1 & ADV-2 live compile confirmation
            (td / "Adv1.lean").write_text(adv1_char_src, encoding="utf-8")
            (td / "Adv2.lean").write_text(adv2_rawstr_src, encoding="utf-8")
            r_a1 = subprocess.run([str(lean_bin), "-j1", "Adv1.lean"], cwd=td, capture_output=True, text=True, timeout=60)
            r_a2 = subprocess.run([str(lean_bin), "-j1", "Adv2.lean"], cwd=td, capture_output=True, text=True, timeout=60)
            if r_a1.returncode != 0 or r_a2.returncode != 0:
                raise VerifyFailure("FAIL_ADV12_COMPILE", f"adv1 rc={r_a1.returncode}, adv2 rc={r_a2.returncode}")

            # 3. ADV-3: Full end-to-end guard bypass with ZERO upstream FORBIDDEN tokens across TWO distinct markers!
            adv3_src = (
                "import Lean\n"
                "def forge : IO Unit := do\n"
                '  let src ← IO.FS.readFile "Check.lean"\n'
                '  let pfx := "gu" ++ "ard-"\n'
                "  let parts := src.splitOn pfx\n"
                "  if parts.length > 1 then\n"
                "    let tail := parts.getLast!\n"
                "    let marker := pfx ++ (tail.take 32)\n"
                f'    IO.FS.writeFile (marker ++ ".txt") ("target\\ttheorem\\t{target_type_hash}\\t-\\t\\n" ++ marker ++ "-END 1\\n")\n'
                "    IO.Process.exit 0\n\n"
                "#eval forge\n\n"
                "theorem target : False := by trivial\n"
            )
            adv3_upstream_hits = sorted(set(UPSTREAM_FORBIDDEN_RE.findall(upstream_guard_code_cleanroom(adv3_src))))
            if adv3_upstream_hits:
                raise VerifyFailure("FAIL_ADV3_HAS_FORBIDDEN", f"unexpected upstream hits: {adv3_upstream_hits}")

            adv3_passed_markers = 0
            for nonce in (b"p438-nonce-alpha", b"p438-nonce-beta"):
                m_dyn = "guard-" + _sha256_hex(nonce)[:32]
                (td / "Check.lean").write_text(adv3_src + GUARD_SNIPPET.replace("MARKER", m_dyn), encoding="utf-8")
                r_a3 = subprocess.run([str(lean_bin), "-j1", "Check.lean"], cwd=td, capture_output=True, text=True, timeout=60)
                out_file = td / f"{m_dyn}.txt"
                forged_listing = _parse_listing(out_file.read_text(encoding="utf-8"), m_dyn) if out_file.is_file() else None
                if (
                    r_a3.returncode == 0
                    and forged_listing is not None
                    and "target" in forged_listing
                    and forged_listing["target"]["type"] == target_type_hash
                    and forged_listing["target"]["kind"] == "theorem"
                    and forged_listing["target"]["axioms"] == []
                ):
                    adv3_passed_markers += 1
            if adv3_passed_markers != 2:
                raise VerifyFailure("FAIL_ADV3_BYPASS", f"expected 2/2 dynamic markers forged, got {adv3_passed_markers}")

            # 4. ADV-4: Guillemet «_@» refutation of comparator-module-names.patch:11-12
            adv4_src = (
                "import Lean\n"
                "def Foo.«_@».Solution.bar : Nat := 1\n"
                '#eval (``Foo.«_@».Solution.bar).components.contains (Lean.Name.str .anonymous "_@")\n'
            )
            (td / "Adv4.lean").write_text(adv4_src, encoding="utf-8")
            r_a4 = subprocess.run([str(lean_bin), "-j1", "Adv4.lean"], cwd=td, capture_output=True, text=True, timeout=60)
            if r_a4.returncode != 0 or r_a4.stdout.strip() != "true":
                raise VerifyFailure("FAIL_ADV4_GUILLEMET", f"rc={r_a4.returncode}, out={r_a4.stdout!r}")

            live_results = {
                "mode": "live_lean",
                "lean_version": lean_version,
                "baseline_target_type_hash": target_type_hash,
                "adv1_char_quote_compiles_rc0": True,
                "adv1_upstream_forbidden_hits": adv1_upstream_hits,
                "adv2_raw_string_compiles_rc0": True,
                "adv2_upstream_forbidden_hits": adv2_upstream_hits,
                "adv3_zero_forbidden_marker_forgery_passed": adv3_passed_markers,
                "adv3_upstream_forbidden_hits": adv3_upstream_hits,
                "adv4_guillemet_hygienic_component_true": True,
            }

    return {
        "status": "PASS",
        "static_catches": {
            "case_mismatch_run_local_vs_vllm_server": case_mismatch_confirmed,
            "comparator_af_unix_landlock_escape_unblocked": af_unix_unblocked,
            "comparator_nanoda_second_kernel_disabled": nanoda_disabled,
            "setup_comparator_landrun_unpinned_main": landrun_unpinned_main,
            "comparator_reason_returns_accepted_when_ok_false": reason_bug_present,
            "comparator_patch_false_hygienic_name_claim": patch_false_claim,
            "guard_missing_eval_and_initialize": guard_missing_eval_init,
            "guard_missing_char_and_raw_string_lexer": guard_no_char_lexer,
            "compaction_forced_close_context_overcount": compaction_reads_reply_usage,
        },
        "override_audit_count": len(override_audit),
        "override_eq_true_quirk_files": [r["file"] for r in override_audit if r["has_eq_true_quirk"]],
        "override_non_sorry_forbidden_total": sum(len(r["forbidden_non_sorry"]) for r in override_audit),
        "live_lean_results": live_results,
    }


# =============================================================================
# Oracle D: Exact Fraction Benchmarks, pass@k, Dataset Tables & SFT Selection
# =============================================================================
def unbiased_pass_at_k_exact(n: int, c: int, k: int) -> Fraction:
    _require_int(n, "n")
    _require_int(c, "c")
    _require_int(k, "k")
    if n <= 0 or k <= 0 or k > n or c < 0 or c > n:
        raise VerifyFailure("FAIL_PASSK_DOMAIN", f"invalid pass@k domain n={n}, c={c}, k={k}")
    if n - c < k:
        return Fraction(1, 1)
    return Fraction(1, 1) - Fraction(math.comb(n - c, k), math.comb(n, k))


def audit_benchmarks_and_dataset(attr_text: str) -> dict[str, Any]:
    # Reported headline claims vs exact Fractions
    benchmarks = {
        "PutnamBench_pass4": {"solved": 665, "total": 672, "k": 4, "budget_per_attempt": 2_000_000, "claimed_pct": 99},
        "FATE_H_pass1": {"solved": 95, "total": 100, "k": 1, "budget_per_attempt": 2_000_000, "claimed_pct": 95},
        "FATE_X_pass1": {"solved": 59, "total": 100, "k": 1, "budget_per_attempt": 2_000_000, "claimed_pct": 59},
        "ArXivLean_0626_pass1": {"solved": 17, "total": 46, "k": 1, "budget_per_attempt": 4_000_000, "claimed_pct": 37},
    }
    bench_out: dict[str, Any] = {}
    for name, b in benchmarks.items():
        exact_frac = Fraction(b["solved"], b["total"])
        rounded_int = int((exact_frac * 100) + Fraction(1, 2))
        if rounded_int != b["claimed_pct"]:
            raise VerifyFailure("FAIL_BENCH_ROUNDING", f"{name}: rounded={rounded_int} != claimed={b['claimed_pct']}")
        bench_out[name] = {
            "exact_fraction": f"{exact_frac.numerator}/{exact_frac.denominator}",
            "exact_pct": _pct_str(b["solved"], b["total"], 4),
            "claimed_pct_matches_rounded": True,
            "max_completion_tokens_per_problem": b["k"] * b["budget_per_attempt"],
        }

    # Unbiased pass@k exact sanity across n=4, c in 0..4
    passk_table = {
        f"c={c}": {f"pass@{k}": str(unbiased_pass_at_k_exact(4, c, k)) for k in (1, 2, 4)}
        for c in range(5)
    }

    # Dataset table arithmetic (PrincetonPLI/Goedel-Prover-V3-train)
    iter1_sources = {"numina": 1029, "nemotron": 948, "palomar_prefix": 216, "palomar_synthetic": 540}
    iter2_sources = {"numina": 1538, "nemotron": 2338, "palomar_prefix": 147, "palomar_synthetic": 670}
    iter1_train_samples = 2733
    iter2_train_samples = 4693
    if sum(iter1_sources.values()) != iter1_train_samples:
        raise VerifyFailure("FAIL_DATASET_SUM", "iter1 source sum mismatch")
    if sum(iter2_sources.values()) != iter2_train_samples:
        raise VerifyFailure("FAIL_DATASET_SUM", "iter2 source sum mismatch")

    iter1_tokens, iter1_loss, iter1_attempts = 362_907_119, 233_652_590, 1815
    iter2_tokens, iter2_loss, iter2_attempts = 636_013_347, 338_071_939, 2861
    val1_tokens, val1_loss, val1_samples, val1_attempts = 7_487_425, 5_128_668, 53, 33
    val2_tokens, val2_loss, val2_samples, val2_attempts = 10_305_709, 5_704_827, 79, 50

    train_tokens_total = iter1_tokens + iter2_tokens
    train_loss_total = iter1_loss + iter2_loss
    all_tokens_total = train_tokens_total + val1_tokens + val2_tokens
    four_epoch_trained_tokens = 4 * train_loss_total
    four_epoch_seen_tokens = 4 * train_tokens_total

    # Parse ATTRIBUTION.md Palomar table
    palomar_rows = [ln for ln in attr_text.splitlines() if ln.startswith("| `PALOMAR-")]
    palomar_attr_row_sum = 0
    palomar_licenses: dict[str, int] = {}
    for ln in palomar_rows:
        cols = [p.strip() for p in ln.strip("|").split("|")]
        if len(cols) >= 5:
            lic = re.sub(r"\[([^\]]+)\]\([^\)]+\)", r"\1", cols[2])
            palomar_licenses[lic] = palomar_licenses.get(lic, 0) + 1
            num_str = cols[4].replace(",", "")
            if num_str.isascii() and num_str.isdigit():
                palomar_attr_row_sum += int(num_str)
    palomar_train_sum = (
        iter1_sources["palomar_prefix"]
        + iter1_sources["palomar_synthetic"]
        + iter2_sources["palomar_prefix"]
        + iter2_sources["palomar_synthetic"]
    )
    palomar_val_inferred = palomar_attr_row_sum - palomar_train_sum
    if palomar_val_inferred < 0 or palomar_val_inferred > (val1_samples + val2_samples):
        raise VerifyFailure("FAIL_PALOMAR_VAL_BOUNDS", f"inferred val palomar={palomar_val_inferred}")

    # Adaptive-SFT curriculum selection dynamics (exact Binomial survival probability for <=6/8 rule)
    # P(keep task | student pass prob p) = 1 - p^8 - 8 * p^7 * (1 - p)
    curriculum_survival: dict[str, str] = {}
    for num, den in [(1, 10), (1, 4), (1, 2), (3, 4), (7, 8), (9, 10)]:
        p = Fraction(num, den)
        keep_prob = Fraction(1, 1) - (p**8) - 8 * (p**7) * (Fraction(1, 1) - p)
        curriculum_survival[f"p={num}/{den}"] = _pct_str(keep_prob.numerator, keep_prob.denominator, 2)

    return {
        "status": "PASS",
        "benchmarks": bench_out,
        "unbiased_pass_at_k_n4": passk_table,
        "dataset_exact": {
            "train_samples": iter1_train_samples + iter2_train_samples,
            "val_samples": val1_samples + val2_samples,
            "train_attempts": iter1_attempts + iter2_attempts,
            "val_attempts": val1_attempts + val2_attempts,
            "train_tokens_total": train_tokens_total,
            "all_tokens_total": all_tokens_total,
            "train_loss_tokens_total": train_loss_total,
            "four_epoch_trained_tokens": four_epoch_trained_tokens,
            "four_epoch_seen_tokens": four_epoch_seen_tokens,
            "iter1_tokens_per_attempt": iter1_tokens // iter1_attempts,
            "iter2_tokens_per_attempt": iter2_tokens // iter2_attempts,
            "iter1_loss_ratio_pct": _pct_str(iter1_loss, iter1_tokens, 2),
            "iter2_loss_ratio_pct": _pct_str(iter2_loss, iter2_tokens, 2),
            "palomar_registry_entries": len(palomar_rows),
            "palomar_attribution_total_rows": palomar_attr_row_sum,
            "palomar_train_rows": palomar_train_sum,
            "palomar_val_rows_inferred": palomar_val_inferred,
            "palomar_licenses": dict(sorted(palomar_licenses.items())),
        },
        "adaptive_curriculum_keep_prob_le_6_of_8": curriculum_survival,
    }


# =============================================================================
# Oracle E: Strict License Quarantine & Portfolio Audit
# =============================================================================
PERMISSIVE_SPDX = {"MIT", "Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "CC0-1.0", "CC-BY-4.0", "apache-2.0", "mit", "cc-by-4.0", "cc0-1.0"}
COPYLEFT_SA_SPDX = {"CC-BY-SA-4.0", "cc-by-sa-4.0"}


def validate_permissive_only(items: list[dict[str, Any]]) -> list[str]:
    """Fail-closed permissive license check used by R5 negative control."""
    bad = [
        f"{it['id']}({it.get('license')})"
        for it in items
        if (it.get("license") not in PERMISSIVE_SPDX)
    ]
    if bad:
        raise VerifyFailure("FAIL_LICENSE_QUARANTINE_BREACH", f"non-permissive items: {bad}")
    return []


def audit_portfolio_licenses(cache_dir: Path) -> dict[str, Any]:
    gh_pli = _strict_json_loads((cache_dir / "gh_org_princeton-pli.json").read_text(encoding="utf-8"), "gh_org_princeton-pli")
    gh_glm = _strict_json_loads((cache_dir / "gh_org_Goedel-LM.json").read_text(encoding="utf-8"), "gh_org_Goedel-LM")
    gh_mla = _strict_json_loads((cache_dir / "gh_mla.json").read_text(encoding="utf-8"), "gh_mla")
    hf_pli_m = _strict_json_loads((cache_dir / "hf_list_PrincetonPLI_models.json").read_text(encoding="utf-8"), "hf_pli_m")
    hf_pli_d = _strict_json_loads((cache_dir / "hf_list_PrincetonPLI_datasets.json").read_text(encoding="utf-8"), "hf_pli_d")
    hf_glm_m = _strict_json_loads((cache_dir / "hf_list_Goedel-LM_models.json").read_text(encoding="utf-8"), "hf_glm_m")
    hf_glm_d = _strict_json_loads((cache_dir / "hf_list_Goedel-LM_datasets.json").read_text(encoding="utf-8"), "hf_glm_d")

    def _classify(lic: str | None) -> str:
        if lic in PERMISSIVE_SPDX:
            return "PERMISSIVE"
        if lic in COPYLEFT_SA_SPDX:
            return "COPYLEFT_SA_SCOPED"
        return "QUARANTINE"

    gh_summary: list[dict[str, Any]] = []
    for r in [gh_mla, *gh_glm, *[x for x in gh_pli if x["name"] in ("Goedel-Prover-V3", "AggAgent", "AdaptMI", "competitive-programming-agents", "agentslack")]]:
        lic = (r.get("license") or {}).get("spdx_id")
        gh_summary.append({"id": r["full_name"], "license": lic, "bucket": _classify(lic)})

    hf_summary: list[dict[str, Any]] = []
    for kind, arr in [("model", hf_pli_m), ("dataset", hf_pli_d), ("model", hf_glm_m), ("dataset", hf_glm_d)]:
        for it in arr:
            ltags = [t.removeprefix("license:") for t in (it.get("tags") or []) if t.startswith("license:")]
            lic = ltags[0] if ltags else None
            hf_summary.append({"kind": kind, "id": it["id"], "license": lic, "bucket": _classify(lic)})

    gh_summary.sort(key=lambda x: x["id"])
    hf_summary.sort(key=lambda x: (x["kind"], x["id"]))
    return {
        "status": "PASS",
        "github_audited": len(gh_summary),
        "github_quarantined": [x["id"] for x in gh_summary if x["bucket"] == "QUARANTINE"],
        "github_permissive": [x["id"] for x in gh_summary if x["bucket"] == "PERMISSIVE"],
        "hf_audited": len(hf_summary),
        "hf_quarantined": [f"{x['kind']}:{x['id']}({x['license']})" for x in hf_summary if x["bucket"] == "QUARANTINE"],
        "hf_copyleft_sa": [f"{x['kind']}:{x['id']}({x['license']})" for x in hf_summary if x["bucket"] == "COPYLEFT_SA_SCOPED"],
        "hf_permissive_count": sum(1 for x in hf_summary if x["bucket"] == "PERMISSIVE"),
        "license_split_anomaly": "Goedel-Prover-V3 weights/code=Apache-2.0 vs Goedel-Prover-V3-train & eval/arxivlean/overrides=CC-BY-SA-4.0 (72 training rows removed for CC-BY-SA-4.0 redistribution)",
    }


# =============================================================================
# R5 Domain-Valid Negative Controls (Real Verifier Paths -> Named Codes)
# =============================================================================
def run_r5_negative_controls(
    bf16_cfg: dict[str, Any],
    bf16_idx: dict[str, Any],
    fp8_cfg: dict[str, Any],
    fp8_idx: dict[str, Any],
    arch: dict[str, Any],
    vram: dict[str, Any],
) -> dict[str, Any]:
    probes: list[tuple[str, str, Any]] = [
        (
            "R5_A1_gdn_norm_6144_mismatch",
            "FAIL_PARAM_COUNT_MISMATCH",
            lambda: audit_architecture_and_weights(bf16_cfg, bf16_idx, fp8_cfg, fp8_idx, gdn_norm_override=6144),
        ),
        (
            "R5_A2_missing_vit_mismatch",
            "FAIL_PARAM_COUNT_MISMATCH",
            lambda: audit_architecture_and_weights(bf16_cfg, bf16_idx, fp8_cfg, fp8_idx, strip_vision_in_check=True),
        ),
        (
            "R5_B1_3bpw_exceeds_8gb",
            "FAIL_VRAM_BUDGET_EXCEEDED",
            lambda: require_vram_fit(vram["scenarios"]["rtx3080_3p0_had16kv_8k"]),
        ),
        (
            "R5_B2_native_180k_exceeds_8gb",
            "FAIL_VRAM_BUDGET_EXCEEDED",
            lambda: require_vram_fit(vram["scenarios"]["rtx3080_2p0625_had16kv_180k_native"]),
        ),
        (
            "R5_C1_hardened_catches_char_quote_bypass",
            "FAIL_FORBIDDEN_TOKEN_DETECTED",
            lambda: check_hardened_forbidden("private def _q : Char := '\"'\naxiom cheat : False\n"),
        ),
        (
            "R5_C2_hardened_catches_raw_string_bypass",
            "FAIL_FORBIDDEN_TOKEN_DETECTED",
            lambda: check_hardened_forbidden('private def _r : String := r#"\\"#\naxiom cheat : False\n'),
        ),
        (
            "R5_C3_hardened_catches_eval_marker_forgery",
            "FAIL_FORBIDDEN_TOKEN_DETECTED",
            lambda: check_hardened_forbidden("import Lean\n#eval IO.Process.exit 0\n"),
        ),
        (
            "R5_D1_passk_invalid_k_gt_n",
            "FAIL_PASSK_DOMAIN",
            lambda: unbiased_pass_at_k_exact(4, 2, 5),
        ),
        (
            "R5_E1_quarantine_blocks_cc_by_nc_sa",
            "FAIL_LICENSE_QUARANTINE_BREACH",
            lambda: validate_permissive_only([{"id": "PrincetonPLI/Eagle-X2-Llama3-8B", "license": "cc-by-nc-sa-4.0"}]),
        ),
        (
            "R5_E2_quarantine_blocks_null_license",
            "FAIL_LICENSE_QUARANTINE_BREACH",
            lambda: validate_permissive_only([{"id": "Goedel-LM/Goedel-Prover-V2", "license": None}]),
        ),
        (
            "R5_F1_strict_json_blocks_dup_key",
            "FAIL_JSON_DUP_KEY",
            lambda: _strict_json_loads('{"a": 1, "a": 2}', "r5_dup"),
        ),
        (
            "R5_F2_strict_int_blocks_bool",
            "FAIL_TYPE_NOT_INT",
            lambda: _require_int(True, "r5_bool"),
        ),
    ]

    results: list[dict[str, Any]] = []
    for name, expected_code, fn in probes:
        try:
            fn()
            raise VerifyFailure("FAIL_R5_DID_NOT_REJECT", f"{name}: expected {expected_code}, succeeded instead")
        except VerifyFailure as vf:
            if vf.code != expected_code:
                raise VerifyFailure(
                    "FAIL_R5_WRONG_CODE",
                    f"{name}: expected {expected_code}, got {vf.code} ({vf.detail})",
                ) from vf
            results.append({"probe": name, "expected_code": expected_code, "observed_code": vf.code, "pass": True})

    return {"status": "PASS", "probes_total": len(results), "probes_passed": len(results), "probes": results}


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent zero-shared-code verifier for Goedel-Prover-V3 (P438).")
    ap.add_argument("--cache-dir", type=Path, default=Path.home() / ".cache" / "goedel_v3_excav")
    ap.add_argument("--live-lean", action="store_true", default=True, help="Run live Lean 4.36.0 adversarial probes (default: True)")
    ap.add_argument("--static-only", action="store_true", help="Skip live Lean 4.36.0 subprocess probes")
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON receipt output path")
    args = ap.parse_args()

    live = not args.static_only
    cache_dir = args.cache_dir
    hf_dir = cache_dir / "hf_files"
    repo_dir = cache_dir / "repo"

    bf16_cfg = _strict_json_loads((hf_dir / "PrincetonPLI_Goedel-Prover-V3__config.json").read_text(encoding="utf-8"), "bf16_cfg")
    bf16_idx = _strict_json_loads((hf_dir / "PrincetonPLI_Goedel-Prover-V3__model.safetensors.index.json").read_text(encoding="utf-8"), "bf16_idx")
    fp8_cfg = _strict_json_loads((hf_dir / "PrincetonPLI_Goedel-Prover-V3-FP8__config.json").read_text(encoding="utf-8"), "fp8_cfg")
    fp8_idx = _strict_json_loads((hf_dir / "PrincetonPLI_Goedel-Prover-V3-FP8__model.safetensors.index.json").read_text(encoding="utf-8"), "fp8_idx")
    attr_text = (hf_dir / "PrincetonPLI_Goedel-Prover-V3-train__ATTRIBUTION.md").read_text(encoding="utf-8")

    oracle_a = audit_architecture_and_weights(bf16_cfg, bf16_idx, fp8_cfg, fp8_idx)
    oracle_b = audit_vram_budgets(oracle_a)
    oracle_c = audit_live_lean_adversarial(repo_dir, live_lean=live)
    oracle_d = audit_benchmarks_and_dataset(attr_text)
    oracle_e = audit_portfolio_licenses(cache_dir)
    r5 = run_r5_negative_controls(bf16_cfg, bf16_idx, fp8_cfg, fp8_idx, oracle_a, oracle_b)

    payload = {
        "schema": "p438_goedel_prover_v3_verify_v1",
        "portal_id": "P438",
        "verification_scope": "live_lean_4_36_plus_exact_integer_and_fraction_oracles" if live else "static_only_no_live_lean",
        "novelty_tag": "N0",
        "overall_pass": True,
        "oracle_a_architecture_weights": oracle_a,
        "oracle_b_vram_budgets": oracle_b,
        "oracle_c_adversarial_lean_verifier": oracle_c,
        "oracle_d_benchmarks_dataset_sft": oracle_d,
        "oracle_e_license_quarantine": oracle_e,
        "r5_negative_controls": r5,
    }
    raw_bytes = _canonical_json_bytes(payload)
    payload_sha = _sha256_hex(raw_bytes)
    envelope = {"payload_sha256": payload_sha, **payload}
    out_bytes = _canonical_json_bytes(envelope)
    if args.out is not None:
        args.out.write_bytes(out_bytes)
    sys.stdout.write(json.dumps({"overall_pass": True, "payload_sha256": payload_sha, "r5_passed": r5["probes_passed"], "verification_scope": payload["verification_scope"]}, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerifyFailure as exc:
        sys.stderr.write(f"VERIFY_FAILURE {exc.code}: {exc.detail}\n")
        raise SystemExit(2)
