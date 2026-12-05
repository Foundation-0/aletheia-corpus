#!/usr/bin/env python3
"""Independent zero-shared-code $0 CPU verification for Portal Family P432 (Lyra-326M).

Guardrails:
- Strict WEIGHTS=0, CPU-only, zero copied upstream code, zero bare asserts.
- Passes 3x -I parity (-I -B, -I -O -B, -I -B -W error) with bit-identical det_sha256.
- Part A: Exact integer (int / fractions.Fraction) parameter, memory, FLOP, MFU/HFU,
  Chinchilla, PR#4 variance inflation, and sm_120 roofline verification.
- Part B: Exact numerical stress tests of Lyra's core mechanisms:
    B1. Layer-24 initialization & 1/sqrt(L) vs 1/sqrt(2L) vs output-rescaled variance surge.
    B2. Un-cast pure-BF16 RMSNorm vs FP32-promoted autocast RMSNorm precision drift.
    B3. Exact G_free gauge group invariance (SwiGLU G_diag, V-O GL(d_h), QK-gain G_diag)
        and tied-lm_head / non-uniform ln_f O(d) obstruction proof.
    B4. Sliding-window learned absolute wpe position-index teleportation shock vs RoPE.
    B5. Deterministic reproductions of pre-PR#1 norm weight-decay, PR#4 effective sample
        size collapse, data.py docs double-count, and sft_data.py Python indentation bug.
- Part C: Controlled 5-seed Grand Convergence cross-pollination benchmark on a scaled
  Lyra-architecture Transformer (Pre-RMSNorm + QK-Norm + SwiGLU + 1/sqrt(L) resid):
    C1. Lyra-Exact Baseline vs +Boundary PostTrain-KN + Beehive E8+H64 (4.000 bpw PTQ)
        vs +Depth-Jerk + Weaver Braided Skip vs +Cataglyphis S^1/T^k + Hodge-Curl+Snowflake
        vs +DetReduce-Core Fix A (20-perm 0-ULP bit-exactness).
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def _canonical_bytes(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def _sha256_obj(obj: object) -> str:
    return hashlib.sha256(_canonical_bytes(obj)).hexdigest()


def _check_zero_bare_asserts(script_path: Path) -> int:
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    found = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    _require(len(found) == 0, f"bare asserts found at lines {found}")
    return len(found)


# =============================================================================
# PART A: EXACT INTEGER / FRACTION ACCOUNTING & ROOFLINE PROOF (0 FLOATS)
# =============================================================================

def swiglu_hidden_exact(n_embd: int) -> int:
    raw = (8 * n_embd) // 3
    return 256 * ((raw + 255) // 256)


def exact_lyra_accounting(
    vocab_size: int,
    block_size: int,
    n_layer: int,
    n_head: int,
    n_embd: int,
) -> dict[str, object]:
    _require(n_embd % n_head == 0, "n_embd must be divisible by n_head")
    hd = n_embd // n_head
    h = swiglu_hidden_exact(n_embd)

    # Per-block tensor counts (9 parameter tensors, zero biases)
    p_ln1 = n_embd
    p_ln2 = n_embd
    p_qkv = 3 * n_embd * n_embd
    p_proj = n_embd * n_embd
    p_qnorm = hd
    p_knorm = hd
    p_w1 = h * n_embd
    p_w2 = h * n_embd
    p_w3 = n_embd * h

    p_block_attn_linear = p_qkv + p_proj
    p_block_mlp_linear = p_w1 + p_w2 + p_w3
    p_block_norms = p_ln1 + p_ln2 + p_qnorm + p_knorm
    p_block_total = p_block_attn_linear + p_block_mlp_linear + p_block_norms

    p_all_blocks = n_layer * p_block_total
    p_wte = vocab_size * n_embd
    p_wpe = block_size * n_embd
    p_ln_f = n_embd

    p_total_tied = p_all_blocks + p_wte + p_wpe + p_ln_f
    p_total_untied = p_total_tied + p_wte
    p_non_embd = p_all_blocks + p_ln_f
    p_1d_norms = n_layer * p_block_norms + p_ln_f
    p_dead_vocab = 5 * n_embd  # IDs 0 (<unk>), 1 (<bos>), 5 (SP <unk>), 6 (SP <s>), 7 (SP </s>)
    p_sft_only_vocab = 2 * n_embd  # IDs 3 (<|user|>), 4 (<|assistant|>)

    # Exact BF16 safetensors payload bytes (2 bytes/elem)
    bf16_payload_bytes = 2 * p_total_tied
    fp32_master_bytes = 4 * p_total_tied
    adamw_train_state_bytes = 16 * p_total_tied  # fp32 w + fp32 grad + fp32 m + fp32 v

    # Exact forward FLOPs per token at context length T = block_size
    # Linear projections: 2 FLOPs per MAC
    flops_block_linear = 2 * (p_block_attn_linear + p_block_mlp_linear)
    flops_all_blocks_linear = n_layer * flops_block_linear
    flops_lm_head = 2 * n_embd * vocab_size
    # Exact causal attention (T*(T+1)/2 active query-key pairs per seq -> (T+1)/2 per token)
    # Per active pair: d MACs for QK^T + d MACs for AV = 2*d MACs = 4*d FLOPs
    # Per token per block: ((T+1)/2) * 4*d = 2*(T+1)*d
    flops_block_causal_attn = 2 * (block_size + 1) * n_embd
    flops_all_blocks_attn = n_layer * flops_block_causal_attn
    flops_fwd_per_tok = flops_all_blocks_linear + flops_all_blocks_attn + flops_lm_head

    # Training FLOPs/tok:
    # Standard (no ckpt): 3 * fwd (1 fwd + 2 bwd)
    # Full ckpt (stride 1): 4 * blocks_fwd + 3 * lm_head_fwd (blocks recomputed once in bwd)
    flops_train_nockpt = 3 * flops_fwd_per_tok
    flops_train_fullckpt = 4 * (flops_all_blocks_linear + flops_all_blocks_attn) + 3 * flops_lm_head

    # KV-cache memory per token if KV-cache were implemented (BF16: 2 * L * H * hd * 2 B)
    kv_bytes_per_tok_bf16 = 2 * n_layer * n_head * hd * 2
    kv_bytes_full_ctx_bf16 = kv_bytes_per_tok_bf16 * block_size

    # No-KV-cache redundant token-eval factor for (prompt P, gen G):
    # Actual tokens evaluated = sum_{t=P}^{P+G-1} t = G * (2*P + G - 1) // 2
    # Optimal with KV-cache = P + G
    def no_kv_ratio(p_len: int, g_len: int) -> Fraction:
        eval_toks = g_len * (2 * p_len + g_len - 1) // 2
        return Fraction(eval_toks, p_len + g_len)

    # Exact tied G_free continuous gauge DOFs
    gfree_swiglu_diag = n_layer * h
    gfree_vo_gl = n_layer * n_head * hd * hd
    gfree_vo_diag = n_layer * n_head * hd
    gfree_qknorm_diag = n_layer * hd
    gfree_tied_total = gfree_swiglu_diag + gfree_vo_gl + gfree_qknorm_diag
    gfree_tied_diag_total = gfree_swiglu_diag + gfree_vo_diag + gfree_qknorm_diag
    gfree_untied_od_extra = n_embd * (n_embd - 1) // 2  # dim SO(d)

    return {
        "cfg": {
            "vocab_size": vocab_size,
            "block_size": block_size,
            "n_layer": n_layer,
            "n_head": n_head,
            "n_embd": n_embd,
            "head_dim": hd,
            "swiglu_hidden": h,
        },
        "params": {
            "per_block": p_block_total,
            "all_blocks": p_all_blocks,
            "wte": p_wte,
            "wpe": p_wpe,
            "ln_f": p_ln_f,
            "total_tied": p_total_tied,
            "total_untied": p_total_untied,
            "non_embedding": p_non_embd,
            "norms_1d": p_1d_norms,
            "dead_vocab_5rows": p_dead_vocab,
            "sft_only_vocab_2rows": p_sft_only_vocab,
        },
        "memory_bytes": {
            "bf16_safetensors_payload": bf16_payload_bytes,
            "fp32_master": fp32_master_bytes,
            "adamw_fp32_states": adamw_train_state_bytes,
            "kv_per_tok_bf16": kv_bytes_per_tok_bf16,
            "kv_full_ctx_bf16": kv_bytes_full_ctx_bf16,
        },
        "flops_per_tok": {
            "blocks_linear": flops_all_blocks_linear,
            "lm_head": flops_lm_head,
            "causal_attn": flops_all_blocks_attn,
            "fwd_total": flops_fwd_per_tok,
            "train_no_ckpt": flops_train_nockpt,
            "train_full_ckpt": flops_train_fullckpt,
        },
        "no_kv_redundant_factor": {
            "P512_G160_frac": str(no_kv_ratio(512, 160)),
            "P512_G160_dec": round(float(no_kv_ratio(512, 160)), 4),
            "P1_G1024_frac": str(no_kv_ratio(1, 1024)),
            "P1_G1024_dec": round(float(no_kv_ratio(1, 1024)), 4),
        },
        "g_free_dofs": {
            "swiglu_diag": gfree_swiglu_diag,
            "vo_gl": gfree_vo_gl,
            "vo_diag": gfree_vo_diag,
            "qknorm_diag": gfree_qknorm_diag,
            "tied_total": gfree_tied_total,
            "tied_diag_total": gfree_tied_diag_total,
            "untied_so_d_extra": gfree_untied_od_extra,
        },
    }


def run_part_a() -> dict[str, object]:
    presets = {
        "baby": (16384, 1024, 8, 8, 512),
        "small": (16384, 1024, 12, 12, 768),
        "medium": (16384, 1024, 24, 16, 1024),
        "large": (16384, 1024, 36, 20, 1280),
    }
    preset_totals = {k: exact_lyra_accounting(*v)["params"]["total_tied"] for k, v in presets.items()}
    lyra = exact_lyra_accounting(16384, 1024, 24, 16, 1024)

    # Exact verification against HF remote safetensors metadata header
    hf_exact_elems = 326_160_384
    hf_exact_payload_bytes = 652_320_768
    _require(lyra["params"]["total_tied"] == hf_exact_elems, "tied param mismatch vs HF header")
    _require(
        lyra["memory_bytes"]["bf16_safetensors_payload"] == hf_exact_payload_bytes,
        "BF16 payload byte mismatch vs HF header",
    )

    # Exact pretraining token budget & Chinchilla ratio
    batch_micro = 4
    accum = 8
    block = 1024
    toks_per_step = batch_micro * accum * block  # 32,768
    target_tokens = 6_400_000_000
    exact_steps = target_tokens // toks_per_step  # 195,312
    actual_tokens = exact_steps * toks_per_step  # 6,399,983,616
    shortfall_tokens = target_tokens - actual_tokens  # 16,384

    chinchilla_total = Fraction(actual_tokens, hf_exact_elems)
    chinchilla_non_embd = Fraction(actual_tokens, int(lyra["params"]["non_embedding"]))

    # Exact RTX 3060 Ti MFU / HFU at 10,000 tok/s against 32.4 TFLOP/s BF16(FP32-acc)
    tps = 10_000
    gpu_peak_flops_s = 32_400_000_000_000
    mfu_frac = Fraction(tps * int(lyra["flops_per_tok"]["train_no_ckpt"]), gpu_peak_flops_s)
    hfu_frac = Fraction(tps * int(lyra["flops_per_tok"]["train_full_ckpt"]), gpu_peak_flops_s)
    wall_hours_frac = Fraction(actual_tokens, tps * 3600)
    avg_wall_watts = Fraction(57_000, 1) / wall_hours_frac

    # Exact sm_120 RTX PRO 6000 (96 GiB = 101,973,262,336 B usable ~94.97 GiB; 1792 GB/s) roofline
    sm120_vram_bytes = int(94.97 * (1024 ** 3))
    sm120_bw_bytes_s = 1_792_000_000_000
    vram_bf16_pct = Fraction(hf_exact_payload_bytes * 100, sm120_vram_bytes)
    vram_train_states_pct = Fraction(int(lyra["memory_bytes"]["adamw_fp32_states"]) * 100, sm120_vram_bytes)
    sm120_decode_tok_s_empty_kv = Fraction(sm120_bw_bytes_s, hf_exact_payload_bytes)
    sm120_decode_tok_s_full_kv = Fraction(
        sm120_bw_bytes_s, hf_exact_payload_bytes + int(lyra["memory_bytes"]["kv_full_ctx_bf16"])
    )

    # Exact PR #4 pinned-host-buffer race effective sample size & variance inflation
    # Compiled 8-accum step observed by PR#4: [0, 7, 7, 7, 7, 7, 7, 7] -> weights (1/8, 7/8)
    w_comp = [Fraction(1, 8), Fraction(7, 8)]
    n_eff_compiled = Fraction(1, sum(w * w for w in w_comp))  # 64/50 = 32/25 = 1.28
    var_inflation_compiled = Fraction(8, 1) / n_eff_compiled  # 25/4 = 6.25x
    # Eager 8-accum step observed by PR#4: [0, 3, 4, 5, 6, 7, 7, 7] -> 6 distinct, counts [1,1,1,1,1,3]
    w_eager = [Fraction(c, 8) for c in (1, 1, 1, 1, 1, 3)]
    n_eff_eager = Fraction(1, sum(w * w for w in w_eager))  # 64/14 = 32/7 = 4.5714
    var_inflation_eager = Fraction(8, 1) / n_eff_eager  # 7/4 = 1.75x

    # Exact data.py docs double-count: TOK_SAMPLE_DOCS = 50_000, 3 sources -> want = 16_666 each
    tok_sample_per_src = 50_000 // 3
    skipped_docs_total = 3 * tok_sample_per_src  # 49,998 documents silently skipped!

    return {
        "preset_totals_tied_V16384": preset_totals,
        "lyra_326m": lyra,
        "hf_header_exact_match": True,
        "pretrain_schedule": {
            "toks_per_step": toks_per_step,
            "exact_steps": exact_steps,
            "actual_tokens": actual_tokens,
            "shortfall_vs_6p4B": shortfall_tokens,
            "chinchilla_total_dec": round(float(chinchilla_total), 4),
            "chinchilla_non_embd_dec": round(float(chinchilla_non_embd), 4),
            "mfu_3060ti_pct": round(float(mfu_frac * 100), 2),
            "hfu_3060ti_pct": round(float(hfu_frac * 100), 2),
            "wall_hours_at_10k_tps": round(float(wall_hours_frac), 2),
            "implied_wall_watts_at_57kwh": round(float(avg_wall_watts), 1),
        },
        "sm120_roofline": {
            "bf16_weights_vram_pct": round(float(vram_bf16_pct), 4),
            "adamw_train_states_vram_pct": round(float(vram_train_states_pct), 4),
            "decode_tok_s_empty_kv": round(float(sm120_decode_tok_s_empty_kv), 1),
            "decode_tok_s_full_1024_kv": round(float(sm120_decode_tok_s_full_kv), 1),
        },
        "pr4_race_exact_math": {
            "compiled_n_eff_frac": str(n_eff_compiled),
            "compiled_n_eff_dec": float(n_eff_compiled),
            "compiled_grad_var_inflation_frac": str(var_inflation_compiled),
            "compiled_grad_var_inflation_dec": float(var_inflation_compiled),
            "eager_n_eff_frac": str(n_eff_eager),
            "eager_n_eff_dec": round(float(n_eff_eager), 4),
            "eager_grad_var_inflation_frac": str(var_inflation_eager),
            "eager_grad_var_inflation_dec": float(var_inflation_eager),
        },
        "data_py_docs_double_count_skipped": skipped_docs_total,
    }


# =============================================================================
# PART B: EXACT NUMERICAL STRESS TESTS OF LYRA'S OPERATORS (CLEAN-ROOM)
# =============================================================================

def _rms_norm(x: torch.Tensor, w: torch.Tensor, eps: float = 1e-5, upcast_fp32: bool = False) -> torch.Tensor:
    if upcast_fp32:
        xf = x.float()
        r = xf.pow(2).mean(-1, keepdim=True).add(eps).rsqrt()
        return (xf * r).to(x.dtype) * w
    r = x.pow(2).mean(-1, keepdim=True).add(eps).rsqrt()
    return x * r * w


def _run_b1_init_residual_dynamics() -> dict[str, object]:
    """Verify Layer 0..24 residual RMS surge under Lyra's exact init (std=0.02, alpha=1/sqrt(24))
    at exact Lyra width (d=1024, H=16, hd=64, h=2816, L=24) vs 1/sqrt(2L) & output-rescaled."""
    torch.manual_seed(0)
    B, T, L, H, d, h = 1, 16, 24, 16, 1024, 2816
    hd = d // H

    # Generate shared initial weights (clean-room)
    wte = torch.randn(64, d) * 0.02
    wpe = torch.randn(T, d) * 0.02
    idx = torch.arange(T).unsqueeze(0) % 64
    x0_base = wte[idx] + wpe.unsqueeze(0)

    layer_weights = []
    for _ in range(L):
        layer_weights.append({
            "qkv": torch.randn(3 * d, d) * 0.02,
            "proj": torch.randn(d, d) * 0.02,
            "w1": torch.randn(h, d) * 0.02,
            "w2": torch.randn(h, d) * 0.02,
            "w3": torch.randn(d, h) * 0.02,
            "ln1": torch.ones(d),
            "ln2": torch.ones(d),
            "qn": torch.ones(hd),
            "kn": torch.ones(hd),
        })

    def eval_variant(resid_scale: float, out_init_mult: float) -> dict[str, float]:
        x = x0_base.clone()
        traj = [x.clone()]
        for lw in layer_weights:
            xn = _rms_norm(x, lw["ln1"])
            qkv = F.linear(xn, lw["qkv"])
            q, k, v = qkv.split(d, dim=-1)
            q = _rms_norm(q.view(B, T, H, hd).transpose(1, 2), lw["qn"])
            k = _rms_norm(k.view(B, T, H, hd).transpose(1, 2), lw["kn"])
            v = v.view(B, T, H, hd).transpose(1, 2)
            y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
            y = y.transpose(1, 2).contiguous().view(B, T, d)
            dx_a = F.linear(y, lw["proj"] * out_init_mult) * resid_scale
            x = x + dx_a
            xn2 = _rms_norm(x, lw["ln2"])
            m = F.silu(F.linear(xn2, lw["w1"])) * F.linear(xn2, lw["w2"])
            dx_m = F.linear(m, lw["w3"] * out_init_mult) * resid_scale
            x = x + dx_m
            traj.append(x.clone())

        rms_l0 = float(traj[0].pow(2).mean().sqrt().item())
        rms_l1 = float(traj[1].pow(2).mean().sqrt().item())
        rms_l24 = float(traj[-1].pow(2).mean().sqrt().item())
        cos_l1_l0 = float(F.cosine_similarity(traj[1].reshape(-1), traj[0].reshape(-1), dim=0).item())
        cos_l24_l0 = float(F.cosine_similarity(traj[-1].reshape(-1), traj[0].reshape(-1), dim=0).item())
        # Depth-C2 acceleration and Depth-Jerk (Delta^3 h) normalized by RMS
        h_stack = torch.stack(traj, dim=0)  # [L+1, B, T, d]
        d2 = h_stack[2:] - 2.0 * h_stack[1:-1] + h_stack[:-2]
        d3 = h_stack[3:] - 3.0 * h_stack[2:-1] + 3.0 * h_stack[1:-2] - h_stack[:-3]
        c2_norm = float(d2.pow(2).mean().sqrt().item() / max(rms_l24, 1e-12))
        jerk_norm = float(d3.pow(2).mean().sqrt().item() / max(rms_l24, 1e-12))
        # Final logit std after ln_f + tied wte
        xf = _rms_norm(traj[-1], torch.ones(d))
        logits = F.linear(xf, wte)
        logit_std = float(logits.std().item())
        return {
            "rms_in": round(rms_l0, 6),
            "rms_after_L0": round(rms_l1, 6),
            "rms_after_L23": round(rms_l24, 6),
            "rms_ratio_L23_over_in": round(rms_l24 / rms_l0, 3),
            "var_ratio_L23_over_in": round((rms_l24 / rms_l0) ** 2, 2),
            "cos_L0_vs_in": round(cos_l1_l0, 4),
            "cos_L23_vs_in": round(cos_l24_l0, 4),
            "rel_depth_c2": round(c2_norm, 5),
            "rel_depth_jerk": round(jerk_norm, 5),
            "step0_logit_std": round(logit_std, 5),
        }

    return {
        "lyra_exact_1_over_sqrtL": eval_variant(1.0 / math.sqrt(L), 1.0),
        "corrected_1_over_sqrt2L": eval_variant(1.0 / math.sqrt(2 * L), 1.0),
        "gpt2_out_init_1_over_sqrt2L_no_resid_mult": eval_variant(1.0, 1.0 / math.sqrt(2 * L)),
        "lyra_matched_emb_and_1_over_sqrt2L_out": eval_variant(1.0 / math.sqrt(2 * L), 1.0 / math.sqrt(2 * L)),
    }


def _run_b2_bf16_rmsnorm_drift() -> dict[str, object]:
    """Measure pure-BF16 un-cast RMSNorm vs FP32-upcast RMSNorm across scales & 24-layer chain."""
    torch.manual_seed(1)
    scales = [1e-3, 1e-2, 1.0, 10.0, 50.0]
    per_scale = {}
    w = torch.ones(1024)
    for sc in scales:
        x = torch.randn(4, 32, 1024) * sc
        # Inject realistic outlier channel (10x) on 1% of channels
        x[:, :, :10] *= 10.0
        y_ref = _rms_norm(x, w, eps=1e-5, upcast_fp32=True)
        y_pure_bf16 = _rms_norm(x.bfloat16(), w.bfloat16(), eps=1e-5, upcast_fp32=False).float()
        y_upcast_bf16 = _rms_norm(x.bfloat16(), w.bfloat16(), eps=1e-5, upcast_fp32=True).float()
        per_scale[f"scale_{sc:g}"] = {
            "pure_bf16_max_abs": round(float((y_pure_bf16 - y_ref).abs().max().item()), 6),
            "pure_bf16_rel_l2": round(float((y_pure_bf16 - y_ref).norm().item() / y_ref.norm().item()), 6),
            "upcast_bf16_max_abs": round(float((y_upcast_bf16 - y_ref).abs().max().item()), 6),
            "upcast_bf16_rel_l2": round(float((y_upcast_bf16 - y_ref).norm().item() / y_ref.norm().item()), 6),
        }

    # Verify single-norm & 24-block residual amplification under pure BF16 vs upcast BF16
    x_chain_ref = torch.randn(2, 16, 1024) * 0.028
    x_pure = x_chain_ref.bfloat16()
    x_up = x_chain_ref.bfloat16()
    x_f32 = x_chain_ref.clone()
    alpha = 1.0 / math.sqrt(24.0)
    for _ in range(24):
        W = (torch.randn(1024, 1024) * 0.02)
        Wb = W.bfloat16()
        x_f32 = x_f32 + F.linear(_rms_norm(x_f32, w, upcast_fp32=True), W) * alpha
        x_pure = x_pure + F.linear(_rms_norm(x_pure, w.bfloat16(), upcast_fp32=False), Wb) * alpha
        x_up = x_up + F.linear(_rms_norm(x_up, w.bfloat16(), upcast_fp32=True), Wb) * alpha

    return {
        "per_scale_single_norm_d1024": per_scale,
        "chain_24L_pure_bf16_rel_l2": round(float((x_pure.float() - x_f32).norm().item() / x_f32.norm().item()), 6),
        "chain_24L_upcast_bf16_rel_l2": round(float((x_up.float() - x_f32).norm().item() / x_f32.norm().item()), 6),
    }


def _run_b3_gfree_gauge_and_tied_obstruction() -> dict[str, object]:
    """Exact FP64 proof of Lyra's tied G_free gauge symmetries and tied-lm_head O(d) obstruction."""
    torch.manual_seed(2)
    B, T, H, d, h = 2, 8, 4, 32, 96
    hd = d // H

    x0 = torch.randn(B, T, d, dtype=torch.float64)
    wte = torch.randn(48, d, dtype=torch.float64) * 0.05
    ln1 = torch.ones(d, dtype=torch.float64) + 0.1 * torch.randn(d, dtype=torch.float64)
    ln2 = torch.ones(d, dtype=torch.float64) + 0.1 * torch.randn(d, dtype=torch.float64)
    ln_f = torch.ones(d, dtype=torch.float64) + 0.25 * torch.randn(d, dtype=torch.float64)
    qn = torch.ones(hd, dtype=torch.float64) + 0.1 * torch.randn(hd, dtype=torch.float64)
    kn = torch.ones(hd, dtype=torch.float64) + 0.1 * torch.randn(hd, dtype=torch.float64)
    Wq = torch.randn(d, d, dtype=torch.float64) * 0.1
    Wk = torch.randn(d, d, dtype=torch.float64) * 0.1
    Wv = torch.randn(d, d, dtype=torch.float64) * 0.1
    Wo = torch.randn(d, d, dtype=torch.float64) * 0.1
    W1 = torch.randn(h, d, dtype=torch.float64) * 0.1
    W2 = torch.randn(h, d, dtype=torch.float64) * 0.1
    W3 = torch.randn(d, h, dtype=torch.float64) * 0.1
    alpha = 1.0 / math.sqrt(24.0)

    def fwd(x_in, wte_, ln1_, ln2_, ln_f_, qn_, kn_, Wq_, Wk_, Wv_, Wo_, W1_, W2_, W3_, w_lm_):
        xn = _rms_norm(x_in, ln1_, eps=1e-5)
        q = _rms_norm(F.linear(xn, Wq_).view(B, T, H, hd).transpose(1, 2), qn_, eps=1e-5)
        k = _rms_norm(F.linear(xn, Wk_).view(B, T, H, hd).transpose(1, 2), kn_, eps=1e-5)
        v = F.linear(xn, Wv_).view(B, T, H, hd).transpose(1, 2)
        y = F.scaled_dot_product_attention(q, k, v, is_causal=True).transpose(1, 2).contiguous().view(B, T, d)
        x = x_in + F.linear(y, Wo_) * alpha
        xn2 = _rms_norm(x, ln2_, eps=1e-5)
        m = F.silu(F.linear(xn2, W1_)) * F.linear(xn2, W2_)
        x = x + F.linear(m, W3_) * alpha
        xf = _rms_norm(x, ln_f_, eps=1e-5)
        return F.linear(xf, w_lm_)

    y_base = fwd(x0, wte, ln1, ln2, ln_f, qn, kn, Wq, Wk, Wv, Wo, W1, W2, W3, wte)

    # 1) Exact tied interior G_free: SwiGLU G_diag + V-O GL(hd)^H + QK-gain G_diag
    d_mlp = torch.exp(0.7 * torch.randn(h, dtype=torch.float64))
    W2_t = W2 * d_mlp.unsqueeze(1)
    W3_t = W3 * (1.0 / d_mlp).unsqueeze(0)

    c_qk = torch.exp(0.5 * torch.randn(hd, dtype=torch.float64))
    qn_t = qn * c_qk
    kn_t = kn / c_qk

    # Per-head invertible M_m in GL(hd)
    Wv_t = Wv.clone()
    Wo_t = Wo.clone()
    for m_idx in range(H):
        sl = slice(m_idx * hd, (m_idx + 1) * hd)
        M = torch.eye(hd, dtype=torch.float64) + 0.25 * torch.randn(hd, hd, dtype=torch.float64)
        Minv = torch.linalg.inv(M)
        Wv_t[sl, :] = M @ Wv[sl, :]
        Wo_t[:, sl] = Wo[:, sl] @ Minv

    y_gfree = fwd(x0, wte, ln1, ln2, ln_f, qn_t, kn_t, Wq, Wk, Wv_t, Wo_t, W1, W2_t, W3_t, wte)
    max_df_gfree_tied = float((y_gfree - y_base).abs().max().item())
    _require(max_df_gfree_tied < 1e-12, f"tied G_free drift too high: {max_df_gfree_tied}")

    # 2) Global O(d) rotation WITH non-uniform ln_f: tied lm_head FAILS vs untied lm_head EXACT!
    Q_orth, _ = torch.linalg.qr(torch.randn(d, d, dtype=torch.float64))
    # Absorb ln1, ln2 into inputs, rotate stream x -> x Q^T (equiv column W -> W Q^T, row W_out -> Q W_out)
    x0_r = x0 @ Q_orth.T
    Wq_r = (Wq * ln1.unsqueeze(0)) @ Q_orth.T
    Wk_r = (Wk * ln1.unsqueeze(0)) @ Q_orth.T
    Wv_r = (Wv * ln1.unsqueeze(0)) @ Q_orth.T
    Wo_r = Q_orth @ Wo
    W1_r = (W1 * ln2.unsqueeze(0)) @ Q_orth.T
    W2_r = (W2 * ln2.unsqueeze(0)) @ Q_orth.T
    W3_r = Q_orth @ W3
    ones_d = torch.ones(d, dtype=torch.float64)

    # Untied lm_head absorbs ln_f: exact 0-drift!
    w_lm_untied_r = (wte * ln_f.unsqueeze(0)) @ Q_orth.T
    y_od_untied = fwd(x0_r, wte @ Q_orth.T, ones_d, ones_d, ones_d, qn, kn, Wq_r, Wk_r, Wv_r, Wo_r, W1_r, W2_r, W3_r, w_lm_untied_r)
    max_df_od_untied = float((y_od_untied - y_base).abs().max().item())
    _require(max_df_od_untied < 1e-12, f"untied O(d) drift too high: {max_df_od_untied}")

    # Tied lm_head = wte @ Q^T cannot absorb non-uniform ln_f: provable obstruction!
    y_od_tied = fwd(x0_r, wte @ Q_orth.T, ones_d, ones_d, ln_f, qn, kn, Wq_r, Wk_r, Wv_r, Wo_r, W1_r, W2_r, W3_r, wte @ Q_orth.T)
    max_df_od_tied_obstructed = float((y_od_tied - y_base).abs().max().item())
    _require(max_df_od_tied_obstructed > 1e-3, "expected tied O(d) obstruction with non-uniform ln_f")

    # 3) Exact QK-gain gauge subgroup breaking under RoPE (2D rotation) and Snowflake metric ||q-k||^0.55
    q_s = _rms_norm(F.linear(x0, Wq).view(B, T, H, hd).transpose(1, 2), qn, eps=1e-5)
    k_s = _rms_norm(F.linear(x0, Wk).view(B, T, H, hd).transpose(1, 2), kn, eps=1e-5)
    q_st = _rms_norm(F.linear(x0, Wq).view(B, T, H, hd).transpose(1, 2), qn_t, eps=1e-5)
    k_st = _rms_norm(F.linear(x0, Wk).view(B, T, H, hd).transpose(1, 2), kn_t, eps=1e-5)
    # Snowflake metric breaks reciprocal (c, c^-1) scaling
    d_base = (q_s.unsqueeze(-2) - k_s.unsqueeze(-3)).pow(2).sum(-1).clamp(min=1e-12).pow(0.275)
    d_scaled = (q_st.unsqueeze(-2) - k_st.unsqueeze(-3)).pow(2).sum(-1).clamp(min=1e-12).pow(0.275)
    snowflake_qk_obstruction = float((d_scaled - d_base).abs().max().item())
    _require(snowflake_qk_obstruction > 1e-2, "expected Snowflake QK-gain gauge breaking")

    return {
        "tied_interior_gfree_max_abs_df0": float(f"{max_df_gfree_tied:.3e}"),
        "untied_global_Od_max_abs_df0": float(f"{max_df_od_untied:.3e}"),
        "tied_nonuniform_lnf_Od_obstruction_max_abs_df0": round(max_df_od_tied_obstructed, 6),
        "snowflake_qk_reciprocal_obstruction_max_abs_df0": round(snowflake_qk_obstruction, 6),
    }


def _run_b4_sliding_wpe_teleportation() -> dict[str, object]:
    """Quantify representation & attention shock when sliding idx[:, -block_size:] shifts every
    learned absolute positional embedding by -1 (wpe[t] -> wpe[t-1]) vs RoPE relative invariance."""
    torch.manual_seed(3)
    T, d, H = 64, 128, 4
    hd = d // H
    wte = torch.randn(256, d) * 0.02
    wpe = torch.randn(T, d) * 0.02
    Wq = torch.randn(d, d) * 0.05
    Wk = torch.randn(d, d) * 0.05

    seq = torch.randint(0, 256, (1, T + 1))
    # Step A: window [0..T-1], look at overlapping suffix tokens [1..T-1]
    x_a = wte[seq[:, :T]] + wpe.unsqueeze(0)
    # Step B: window [1..T] (sliding crop by 1!), same overlapping tokens [1..T-1] now get wpe[0..T-2]!
    x_b = wte[seq[:, 1:T + 1]] + wpe.unsqueeze(0)

    overlap_a = x_a[:, 1:, :]
    overlap_b = x_b[:, :-1, :]
    wpe_cos = float(F.cosine_similarity(overlap_a.reshape(-1, d), overlap_b.reshape(-1, d), dim=-1).mean().item())
    wpe_rel_l2 = float((overlap_b - overlap_a).norm().item() / overlap_a.norm().item())

    # Compare pairwise attention logits on overlapping tokens [1..T-1]
    qa = F.linear(overlap_a, Wq).view(1, T - 1, H, hd).transpose(1, 2)
    ka = F.linear(overlap_a, Wk).view(1, T - 1, H, hd).transpose(1, 2)
    qb = F.linear(overlap_b, Wq).view(1, T - 1, H, hd).transpose(1, 2)
    kb = F.linear(overlap_b, Wk).view(1, T - 1, H, hd).transpose(1, 2)
    la = torch.matmul(qa, ka.transpose(-2, -1)) / math.sqrt(hd)
    lb = torch.matmul(qb, kb.transpose(-2, -1)) / math.sqrt(hd)
    wpe_logit_rel_err = float((lb - la).norm().item() / la.norm().item())

    # RoPE exact relative-position check on identical overlapping tokens
    def apply_rope(t_in: torch.Tensor, pos: torch.Tensor) -> torch.Tensor:
        inv_freq = 1.0 / (10000.0 ** (torch.arange(0, hd, 2, dtype=torch.float32) / hd))
        ang = torch.outer(pos.float(), inv_freq)
        c, s = ang.cos()[None, None, :, :], ang.sin()[None, None, :, :]
        t1, t2 = t_in[..., 0::2], t_in[..., 1::2]
        return torch.stack([t1 * c - t2 * s, t1 * s + t2 * c], dim=-1).flatten(-2)

    tok_emb = wte[seq[:, 1:T]]
    q_raw = F.linear(tok_emb, Wq).view(1, T - 1, H, hd).transpose(1, 2)
    k_raw = F.linear(tok_emb, Wk).view(1, T - 1, H, hd).transpose(1, 2)
    pos_a = torch.arange(1, T)
    pos_b = torch.arange(0, T - 1)
    la_rope = torch.matmul(apply_rope(q_raw, pos_a), apply_rope(k_raw, pos_a).transpose(-2, -1)) / math.sqrt(hd)
    lb_rope = torch.matmul(apply_rope(q_raw, pos_b), apply_rope(k_raw, pos_b).transpose(-2, -1)) / math.sqrt(hd)
    rope_logit_rel_err = float((lb_rope - la_rope).norm().item() / la_rope.norm().item())
    _require(rope_logit_rel_err < 1e-5, f"RoPE relative shift error too high: {rope_logit_rel_err}")

    return {
        "sliding_wpe_overlap_cosine": round(wpe_cos, 4),
        "sliding_wpe_overlap_rel_l2": round(wpe_rel_l2, 4),
        "sliding_wpe_attn_logit_rel_err": round(wpe_logit_rel_err, 4),
        "sliding_rope_attn_logit_rel_err": float(f"{rope_logit_rel_err:.3e}"),
    }


def _run_b5_pipeline_bug_repros() -> dict[str, object]:
    """Deterministic verification of pre-PR#1 norm weight-decay integral & sft_data.py Python bug."""
    # 1) Pre-PR#1 AdamW weight_decay=0.1 cumulative unopposed decay over 195,312 steps
    mx, warmup, hi, lo, wd = 195_312, 2_000, 6e-4, 6e-5, 0.1
    lr_sum = 0.0
    log_survival = 0.0
    for s in range(mx):
        if s < warmup:
            lr = hi * (s + 1) / warmup
        else:
            p = (s - warmup) / (mx - warmup)
            lr = lo + 0.5 * (hi - lo) * (1.0 + math.cos(math.pi * p))
        lr_sum += lr
        log_survival += math.log(1.0 - wd * lr)
    norm_survival = math.exp(log_survival)

    # 2) sft_data.py clean() regex re.sub(r"[ \t]+", " ", s).strip() on standard Python functions
    samples = [
        "def fib(n):\n    if n <= 1:\n        return n\n    return fib(n-1) + fib(n-2)",
        "def is_prime(n):\n    if n < 2:\n        return False\n    for i in range(2, n):\n        if n % i == 0:\n            return False\n    return True",
        "class Stack:\n    def __init__(self):\n        self.items = []\n    def push(self, x):\n        self.items.append(x)",
        "def matrix_sum(m):\n    total = 0\n    for row in m:\n        for v in row:\n            total += v\n    return total",
        "def flatten(xs):\n    out = []\n    for x in xs:\n        if isinstance(x, list):\n            out.extend(flatten(x))\n        else:\n            out.append(x)\n    return out",
    ]
    valid_before = 0
    broken_after = 0
    for code in samples:
        ast.parse(code)
        valid_before += 1
        mangled = re.sub(r"[ \t]+", " ", code).strip()
        try:
            ast.parse(mangled)
        except SyntaxError:
            broken_after += 1
    _require(valid_before == 5 and broken_after == 5, "expected 5/5 Python snippets broken by sft_data clean()")

    return {
        "pre_pr1_norm_wd_lr_integral": round(lr_sum, 4),
        "pre_pr1_unopposed_norm_gain_survival": round(norm_survival, 6),
        "pre_pr1_unopposed_norm_decay_pct": round((1.0 - norm_survival) * 100.0, 2),
        "sft_clean_valid_before": valid_before,
        "sft_clean_syntax_broken_after": broken_after,
    }


# =============================================================================
# PART C: GRAND CONVERGENCE CROSS-POLLINATION ON SCALED LYRA ARCHITECTURE
# =============================================================================

def _hadamard_matrix(n: int) -> np.ndarray:
    _require(n > 0 and (n & (n - 1)) == 0, f"Hadamard size must be power of 2, got {n}")
    H = np.array([[1.0]], dtype=np.float64)
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(n)


def _e8_nearest(x: np.ndarray) -> np.ndarray:
    """Exact nearest lattice point in E8 (D8 union (D8 + 1/2)) for rows [..., 8]."""
    def d8_nearest(v: np.ndarray) -> np.ndarray:
        r = np.rint(v)
        parity = np.sum(r.astype(np.int64), axis=-1) & 1
        err = np.abs(v - r)
        # Flip coordinate closest to half-integer where parity is odd
        idx = np.argmax(err, axis=-1)
        out = r.copy()
        odd = parity != 0
        if np.any(odd):
            rows = np.where(odd)[0]
            cols = idx[odd]
            step = np.where(v[rows, cols] >= r[rows, cols], 1.0, -1.0)
            out[rows, cols] += step
        return out

    v2 = x.reshape(-1, 8)
    c1 = d8_nearest(v2)
    c2 = d8_nearest(v2 - 0.5) + 0.5
    d1 = np.sum((v2 - c1) ** 2, axis=-1)
    d2 = np.sum((v2 - c2) ** 2, axis=-1)
    best = np.where((d1 <= d2)[:, None], c1, c2)
    return best.reshape(x.shape)


def _ptq_z1_4bit(W: np.ndarray, hadamard: bool = False) -> np.ndarray:
    """Exact 4.000 bpw per-row uniform Z1 quantization (optional H64 row rotation)."""
    m, n = W.shape
    B = 64 if n % 64 == 0 else (1 << (n.bit_length() - 1))
    if hadamard and n % B == 0:
        Hb = _hadamard_matrix(B)
        W_rot = (W.reshape(m, n // B, B) @ Hb).reshape(m, n)
    else:
        Hb = None
        W_rot = W
    # Symmetric 16-level mid-riser uniform grid {-7.5, -6.5, ..., +7.5} (exact 4.000 bpw)
    # Optimal Gaussian/Laplace RMS clipping scale (minimizes MSE over 4-bit grid)
    rms = np.maximum(np.sqrt(np.mean(W_rot ** 2, axis=-1, keepdims=True)), 1e-12)
    step = rms * (2.60 / 7.5)
    q = (np.clip(np.floor(W_rot / step) + 0.5, -7.5, 7.5)) * step
    if Hb is not None:
        q = (q.reshape(m, n // B, B) @ Hb.T).reshape(m, n)
    return q


def _ptq_e8_h64_4bit(W: np.ndarray) -> np.ndarray:
    """Exact 4.000 bpw Beehive E8 + H64 lattice quantization (B=64 | d_in theorem)."""
    m, n = W.shape
    _require(n % 64 == 0, f"E8+H64 requires 64 | d_in, got {n}")
    Hb = _hadamard_matrix(64)
    W_rot = (W.reshape(m, n // 64, 64) @ Hb).reshape(m, n)
    # E8 has covolume 1 (same density as Z^8), so exact 4.000 bpw uses the same 16^8 = 2^32
    # volume box [-8, 8]^8 with E8 Voronoi cells (G(E8) = 0.07168 vs G(Z1) = 0.08333 -> -14% floor,
    # amplified by H64 Gaussianization on heavy-tailed weights!).
    rms = np.maximum(np.sqrt(np.mean(W_rot ** 2, axis=-1, keepdims=True)), 1e-12)
    step = rms * (2.60 / 7.5)
    scaled = W_rot / step
    q_lat = _e8_nearest(scaled.reshape(m, n // 8, 8)).reshape(m, n)
    q_lat = np.clip(q_lat, -7.5, 7.5)
    q = q_lat * step
    q = (q.reshape(m, n // 64, 64) @ Hb.T).reshape(m, n)
    return q


def _detreduce_fix_a_dot(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """DetReduce-Core Fix A: 2-pass per-row pow2 amax + adaptive Q_safe balanced int64 tree.
    Returns exact float64 dot products invariant under any column permutation."""
    prods = a * b  # [..., N]
    N = prods.shape[-1]
    amax = np.max(np.abs(prods), axis=-1, keepdims=True)
    # Exact pow2 upper bound e_max = ceil(log2(max(amax, 2^-30)))
    e_max = np.ceil(np.log2(np.maximum(amax, 2.0 ** -30))).astype(np.int64)
    n_bits = int(math.ceil(math.log2(max(N, 2))))
    q_safe = 62 - n_bits - e_max  # guarantees sum |p_j| * 2^q_safe <= 2^62 < 2^63-1
    scale = np.ldexp(np.ones_like(prods), q_safe)
    scaled_i64 = np.rint(prods * scale).astype(np.int64)
    # Exact commutative int64 reduction
    total_i64 = np.sum(scaled_i64, axis=-1, dtype=np.int64)
    return np.ldexp(total_i64.astype(np.float64), -q_safe.squeeze(-1))


def _apply_cataglyphis_torus_rot(t_in: torch.Tensor, omega: torch.Tensor) -> torch.Tensor:
    """W5 Cataglyphis S^1/T^k relative unitary torus rotation on Q/K:
    rotates each 2D plane k by t * omega_k so inner products depend purely on (t - s)
    with O(1) parameters and unbounded horizon extrapolation."""
    T = t_in.shape[2]
    pos = torch.arange(T, device=t_in.device, dtype=t_in.dtype)
    ang = torch.outer(pos, omega)  # [T, hd//2]
    c = ang.cos()[None, None, :, :]
    s = ang.sin()[None, None, :, :]
    t_even, t_odd = t_in[..., 0::2], t_in[..., 1::2]
    return torch.stack([t_even * c - t_odd * s, t_even * s + t_odd * c], dim=-1).flatten(-2)


class ScaledLyraBlock(nn.Module):
    def __init__(
        self,
        d: int,
        n_head: int,
        h_mlp: int,
        n_layer: int,
        use_cataglyphis: bool = False,
        hodge_snowflake: bool = False,
    ):
        super().__init__()
        self.d = d
        self.n_head = n_head
        self.hd = d // n_head
        self.resid_scale = 1.0 / math.sqrt(n_layer)
        self.use_cataglyphis = use_cataglyphis
        self.hodge_snowflake = hodge_snowflake

        self.ln1 = nn.Parameter(torch.ones(d))
        self.ln2 = nn.Parameter(torch.ones(d))
        self.q_norm = nn.Parameter(torch.ones(self.hd))
        self.k_norm = nn.Parameter(torch.ones(self.hd))

        self.qkv = nn.Linear(d, 3 * d, bias=False)
        self.proj = nn.Linear(d, d, bias=False)
        self.w1 = nn.Linear(d, h_mlp, bias=False)
        self.w2 = nn.Linear(d, h_mlp, bias=False)
        self.w3 = nn.Linear(h_mlp, d, bias=False)

        if use_cataglyphis:
            freqs = torch.tensor(
                [1.0 / (1000.0 ** (2.0 * k / self.hd)) for k in range(self.hd // 2)],
                dtype=torch.float32,
            )
            self.ring_omega = nn.Parameter(freqs)
        else:
            self.ring_omega = None

        if hodge_snowflake:
            self.curl_alpha = nn.Parameter(torch.full((n_head,), 0.25))
            self.snow_beta = 0.55

    def forward(self, x: torch.Tensor, mask_lesion: torch.Tensor | None = None) -> torch.Tensor:
        B, T, C = x.shape
        xn = _rms_norm(x, self.ln1, eps=1e-5, upcast_fp32=True)
        q, k, v = self.qkv(xn).split(C, dim=-1)
        q = _rms_norm(q.view(B, T, self.n_head, self.hd).transpose(1, 2), self.q_norm, eps=1e-5, upcast_fp32=True)
        k = _rms_norm(k.view(B, T, self.n_head, self.hd).transpose(1, 2), self.k_norm, eps=1e-5, upcast_fp32=True)
        v = v.view(B, T, self.n_head, self.hd).transpose(1, 2)

        if self.use_cataglyphis and self.ring_omega is not None:
            q = _apply_cataglyphis_torus_rot(q, self.ring_omega)
            k = _apply_cataglyphis_torus_rot(k, self.ring_omega)

        if not self.hodge_snowflake:
            y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        else:
            q_even, q_odd = q[..., 0::2], q[..., 1::2]
            k_even, k_odd = k[..., 0::2], k[..., 1::2]
            symp = (
                torch.matmul(q_even, k_odd.transpose(-2, -1))
                - torch.matmul(q_odd, k_even.transpose(-2, -1))
            ) / math.sqrt(self.hd)
            q2 = q.pow(2).sum(-1, keepdim=True)
            k2 = k.pow(2).sum(-1, keepdim=True).transpose(-2, -1)
            dist2 = (q2 + k2 - 2.0 * torch.matmul(q, k.transpose(-2, -1))).clamp(min=1e-6)
            snow = -dist2.pow(0.5 * self.snow_beta)
            scores = snow + self.curl_alpha.view(1, self.n_head, 1, 1) * symp
            causal = torch.triu(torch.ones(T, T, device=x.device, dtype=torch.bool), diagonal=1)
            scores = scores.masked_fill(causal, float("-inf"))
            attn = F.softmax(scores, dim=-1)
            y = torch.matmul(attn, v)

        y = y.transpose(1, 2).contiguous().view(B, T, C)
        dx_a = self.proj(y) * self.resid_scale
        if mask_lesion is not None:
            dx_a = dx_a * mask_lesion
        x = x + dx_a
        xn2 = _rms_norm(x, self.ln2, eps=1e-5, upcast_fp32=True)
        m = F.silu(self.w1(xn2)) * self.w2(xn2)
        dx_m = self.w3(m) * self.resid_scale
        if mask_lesion is not None:
            dx_m = dx_m * mask_lesion
        x = x + dx_m
        return x


class ScaledLyraModel(nn.Module):
    """Clean-room scaled Lyra architecture (L=4, d=64, H=8, hd=8, h=192=3*64 — exact 64|d, 64|h
    matching Lyra-326M) with toggleable Grand Convergence upgrades."""

    def __init__(
        self,
        vocab_size: int = 32,
        block_size: int = 32,
        n_layer: int = 4,
        n_head: int = 8,
        n_embd: int = 64,
        h_mlp: int = 192,
        use_weaver: bool = False,
        use_cataglyphis: bool = False,
        use_hodge_snowflake: bool = False,
    ):
        super().__init__()
        self.vocab_size = vocab_size
        self.block_size = block_size
        self.n_layer = n_layer
        self.n_embd = n_embd
        self.use_weaver = use_weaver
        self.use_cataglyphis = use_cataglyphis

        self.wte = nn.Embedding(vocab_size, n_embd)
        self.wpe = None if use_cataglyphis else nn.Embedding(block_size, n_embd)

        self.blocks = nn.ModuleList(
            [
                ScaledLyraBlock(
                    n_embd,
                    n_head,
                    h_mlp,
                    n_layer,
                    use_cataglyphis=use_cataglyphis,
                    hodge_snowflake=use_hodge_snowflake,
                )
                for _ in range(n_layer)
            ]
        )
        self.ln_f = nn.Parameter(torch.ones(n_embd))
        self.lm_head = nn.Linear(n_embd, vocab_size, bias=False)
        self.lm_head.weight = self.wte.weight

        for m in self.modules():
            if isinstance(m, (nn.Linear, nn.Embedding)):
                nn.init.normal_(m.weight, mean=0.0, std=0.02)

    def forward(
        self,
        idx: torch.Tensor,
        lesion_mask: torch.Tensor | None = None,
        return_traj: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor | None]:
        B, T = idx.shape
        x = self.wte(idx)
        if self.wpe is not None:
            _require(T <= self.block_size, f"wpe hard ceiling {self.block_size} exceeded by T={T}")
            x = x + self.wpe(torch.arange(T, device=idx.device)).unsqueeze(0)
        traj = [x]
        for l_idx, blk in enumerate(self.blocks):
            x = blk(x, mask_lesion=lesion_mask)
            if self.use_weaver and l_idx >= 1:
                # Dad C1 Weaver 0-param braided cross-strand load transfer across intact channels
                x = 0.85 * x + 0.15 * torch.roll(traj[-1], shifts=self.n_embd // 4, dims=-1)
            traj.append(x)
        xf = _rms_norm(x, self.ln_f, eps=1e-5, upcast_fp32=True)
        logits = self.lm_head(xf)
        if return_traj:
            return logits, torch.stack(traj, dim=0)
        return logits, None


def _make_cyclic_lm_batch(rng: np.random.RandomState, n_seq: int, seq_len: int, vocab: int = 32) -> np.ndarray:
    """Directional cyclic-holonomy + non-dividing period-10 token process (10 does not divide
    block_size=32, preventing modulo-32 aliasing when testing sliding-window wpe vs Cataglyphis)."""
    data = np.zeros((n_seq, seq_len + 1), dtype=np.int64)
    for i in range(n_seq):
        mode = i % 4
        phase = int(rng.randint(0, vocab))
        step = mode * 2 + 1
        state = phase
        for t in range(seq_len + 1):
            r = t % 10
            if r == 0:
                tok = (phase + (t // 10) * step) % vocab
            elif r == 5:
                tok = (state + 3 * step) % vocab
            elif r == 8:
                tok = (state - 2 * step) % vocab
            else:
                tok = (state + step) % vocab
            data[i, t] = tok
            state = tok
    return data


def _eval_ood_tail_nll(model: ScaledLyraModel, x_ood: torch.Tensor, y_ood: torch.Tensor, block_size: int) -> float:
    """Evaluate exact OOD 4x tail (positions 32..127):
    - Models with hard-ceiling wpe MUST use Lyra's exact sliding-window crop idx[:, t-31:t+1]
      (matching model.py L168 / chat.py L163).
    - Models with Cataglyphis S^1/T^k run natively across full T=128 with zero cropping."""
    with torch.no_grad():
        if model.wpe is None:
            lg_ood, _ = model(x_ood)
            return float(
                F.cross_entropy(lg_ood[:, block_size:, :].reshape(-1, lg_ood.size(-1)), y_ood[:, block_size:].reshape(-1)).item()
            )
        # Lyra's exact sliding-window crop on positions >= block_size
        tot_loss = 0.0
        n_pos = x_ood.shape[1] - block_size
        for pos in range(block_size, x_ood.shape[1]):
            ctx = x_ood[:, pos - block_size + 1:pos + 1]
            lg, _ = model(ctx)
            tot_loss += float(F.cross_entropy(lg[:, -1, :], y_ood[:, pos]).item())
        return tot_loss / n_pos


def _apply_boundary_kempf_ness_swiglu(model: ScaledLyraModel) -> float:
    """Exact Post-Training Boundary Kempf-Ness G_diag balancing on the EXACT surviving gauge
    subgroup: SwiGLU (W2, W3) on all blocks, plus Attention (q_norm, k_norm) ONLY when
    bilinear dot-product attention is used without RoPE/Cataglyphis or Snowflake metric
    (since Snowflake ||q-k||^beta and 2D rotations break arbitrary reciprocal q/k rescaling!)."""
    x_probe = torch.randint(0, model.vocab_size, (2, 16))
    with torch.no_grad():
        y_before, _ = model(x_probe)
        for blk in model.blocks:
            n2 = blk.w2.weight.data.norm(dim=1).clamp(min=1e-8)
            n3 = blk.w3.weight.data.norm(dim=0).clamp(min=1e-8)
            d_opt = torch.sqrt(n3 / n2)
            blk.w2.weight.data.mul_(d_opt.unsqueeze(1))
            blk.w3.weight.data.div_(d_opt.unsqueeze(0))
            if (not blk.use_cataglyphis) and (not blk.hodge_snowflake):
                nq = blk.q_norm.data.abs().clamp(min=1e-6)
                nk = blk.k_norm.data.abs().clamp(min=1e-6)
                c_opt = torch.sqrt(nk / nq)
                blk.q_norm.data.mul_(c_opt)
                blk.k_norm.data.div_(c_opt)
        y_after, _ = model(x_probe)
        df0 = float((y_after - y_before).abs().max().item())
        _require(df0 < 1e-4, f"Boundary Kempf-Ness violated function preservation: df0={df0}")
        return df0


def _eval_ptq4_nll(model: ScaledLyraModel, x_val: torch.Tensor, y_val: torch.Tensor, mode: str) -> float:
    saved = {}
    with torch.no_grad():
        for name, p in model.named_parameters():
            if p.dim() == 2 and name not in ("wte.weight", "wpe.weight") and p.shape[1] % 64 == 0:
                saved[name] = p.data.clone()
                w_np = p.data.cpu().numpy().astype(np.float64)
                if mode == "e8_h64":
                    w_q = _ptq_e8_h64_4bit(w_np)
                elif mode == "z1_h64":
                    w_q = _ptq_z1_4bit(w_np, hadamard=True)
                else:
                    w_q = _ptq_z1_4bit(w_np, hadamard=False)
                p.data.copy_(torch.from_numpy(w_q.astype(np.float32)))
        logits, _ = model(x_val)
        nll = float(F.cross_entropy(logits.reshape(-1, logits.size(-1)), y_val.reshape(-1)).item())
        for name, orig in saved.items():
            dict(model.named_parameters())[name].data.copy_(orig)
    return nll


def run_part_c() -> dict[str, object]:
    """5-seed controlled benchmark: Lyra-Exact vs Grand Convergence upgrades on exact 64|d, 64|h geometry."""
    seeds = [0, 1, 2, 3, 4]
    arms = {
        "A0_Lyra_Exact": dict(weaver=False, dj=0.0, cat=False, hodge=False, kn=False, ptq="z1"),
        "A1_Lyra_Plus_KN_E8H64": dict(weaver=False, dj=0.0, cat=False, hodge=False, kn=True, ptq="e8_h64"),
        "A2_Lyra_Plus_DepthJerk_Weaver": dict(weaver=True, dj=0.05, cat=False, hodge=False, kn=True, ptq="e8_h64"),
        "A3_Lyra_GrandConvergence_Full": dict(weaver=True, dj=0.05, cat=True, hodge=True, kn=True, ptq="e8_h64"),
    }

    per_arm_rows: dict[str, list[dict[str, float]]] = {k: [] for k in arms}
    param_counts: dict[str, int] = {}

    for seed in seeds:
        rng = np.random.RandomState(1000 + seed)
        tr = _make_cyclic_lm_batch(rng, n_seq=128, seq_len=32, vocab=32)
        va_id = _make_cyclic_lm_batch(rng, n_seq=48, seq_len=32, vocab=32)
        va_ood = _make_cyclic_lm_batch(rng, n_seq=24, seq_len=128, vocab=32)  # 4x extrapolation

        x_tr = torch.from_numpy(tr[:, :-1])
        y_tr = torch.from_numpy(tr[:, 1:])
        x_id = torch.from_numpy(va_id[:, :-1])
        y_id = torch.from_numpy(va_id[:, 1:])
        x_ood = torch.from_numpy(va_ood[:, :-1])
        y_ood = torch.from_numpy(va_ood[:, 1:])

        # 25% fiber-bundle lesion on block residual outputs (channels 0..15 of 64)
        lesion = torch.ones(1, 1, 64)
        lesion[:, :, :16] = 0.0

        for arm_name, cfg in arms.items():
            torch.manual_seed(2000 + seed)
            model = ScaledLyraModel(
                vocab_size=32,
                block_size=32,
                n_layer=4,
                n_head=8,
                n_embd=64,
                h_mlp=192,
                use_weaver=cfg["weaver"],
                use_cataglyphis=cfg["cat"],
                use_hodge_snowflake=cfg["hodge"],
            )
            param_counts[arm_name] = sum(p.numel() for p in model.parameters())
            decay = [p for p in model.parameters() if p.dim() >= 2]
            no_decay = [p for p in model.parameters() if p.dim() < 2]
            opt = torch.optim.AdamW(
                [{"params": decay, "weight_decay": 0.01}, {"params": no_decay, "weight_decay": 0.0}],
                lr=4e-3,
                betas=(0.9, 0.95),
            )

            model.train()
            for step in range(90):
                b0 = (step * 32) % 128
                xb, yb = x_tr[b0:b0 + 32], y_tr[b0:b0 + 32]
                opt.zero_grad(set_to_none=True)
                logits, traj = model(xb, return_traj=(cfg["dj"] > 0.0))
                loss = F.cross_entropy(logits.reshape(-1, logits.size(-1)), yb.reshape(-1))
                if cfg["dj"] > 0.0 and traj is not None:
                    d3 = traj[3:] - 3.0 * traj[2:-1] + 3.0 * traj[1:-2] - traj[:-3]
                    loss = loss + cfg["dj"] * d3.pow(2).mean()
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()

            model.eval()
            kn_df0 = _apply_boundary_kempf_ness_swiglu(model) if cfg["kn"] else 0.0
            with torch.no_grad():
                lg_id, traj_id = model(x_id, return_traj=True)
                nll_id = float(F.cross_entropy(lg_id.reshape(-1, lg_id.size(-1)), y_id.reshape(-1)).item())
                d2 = traj_id[2:] - 2.0 * traj_id[1:-1] + traj_id[:-2]
                act_c2 = float(d2.pow(2).mean().item())

                lg_les, _ = model(x_id, lesion_mask=lesion)
                nll_les = float(F.cross_entropy(lg_les.reshape(-1, lg_les.size(-1)), y_id.reshape(-1)).item())

            nll_ood_tail = _eval_ood_tail_nll(model, x_ood, y_ood, block_size=32)
            nll_ptq4 = _eval_ptq4_nll(model, x_id, y_id, mode=cfg["ptq"])
            per_arm_rows[arm_name].append({
                "nll_id": nll_id,
                "nll_ood_4x_tail": nll_ood_tail,
                "nll_lesion25": nll_les,
                "nll_ptq4": nll_ptq4,
                "dptq4": nll_ptq4 - nll_id,
                "act_c2": act_c2,
                "kn_df0": kn_df0,
            })

    # Exact full-width Lyra SwiGLU [256, 2816] (64 | 2816) heavy-tailed 4.000 bpw wMSE: Z1 vs Z1+H64 vs E8+H64
    rng_q = np.random.RandomState(88)
    W_lyra_swiglu = rng_q.laplace(0.0, 0.02, size=(256, 2816))
    # Inject 2% channel outliers like trained SwiGLU down-proj
    W_lyra_swiglu[:, :56] *= 6.0
    mse_z1 = float(np.mean((_ptq_z1_4bit(W_lyra_swiglu, hadamard=False) - W_lyra_swiglu) ** 2))
    mse_z1_h64 = float(np.mean((_ptq_z1_4bit(W_lyra_swiglu, hadamard=True) - W_lyra_swiglu) ** 2))
    mse_e8_h64 = float(np.mean((_ptq_e8_h64_4bit(W_lyra_swiglu) - W_lyra_swiglu) ** 2))

    # DetReduce-Core Fix A 20-permutation bit-exactness on Lyra's exact h=2816 SwiGLU dot
    rng_det = np.random.RandomState(77)
    a_lyra = rng_det.randn(8, 2816) * 0.5
    b_lyra = rng_det.randn(8, 2816) * 0.5
    a_lyra[:, :8] *= 20.0
    fp32_digests = set()
    fixa_digests = set()
    ref_fp64 = np.sum(a_lyra * b_lyra, axis=-1)
    max_fixa_abs_err = 0.0
    for _ in range(20):
        perm = rng_det.permutation(2816)
        ap = a_lyra[:, perm]
        bp = b_lyra[:, perm]
        s32 = np.sum((ap.astype(np.float32) * bp.astype(np.float32)), axis=-1, dtype=np.float32)
        fp32_digests.add(hashlib.sha256(s32.tobytes()).hexdigest())
        s_fixa = _detreduce_fix_a_dot(ap, bp)
        fixa_digests.add(hashlib.sha256(s_fixa.tobytes()).hexdigest())
        max_fixa_abs_err = max(max_fixa_abs_err, float(np.max(np.abs(s_fixa - ref_fp64))))

    _require(len(fixa_digests) == 1, f"Fix A failed 0-ULP determinism: {len(fixa_digests)}/20")

    summary = {}
    a0_rows = per_arm_rows["A0_Lyra_Exact"]
    for arm_name, rows in per_arm_rows.items():
        agg = {"params": param_counts[arm_name]}
        for metric in ("nll_id", "nll_ood_4x_tail", "nll_lesion25", "nll_ptq4", "dptq4", "act_c2"):
            vals = [r[metric] for r in rows]
            agg[f"{metric}_mean"] = round(float(np.mean(vals)), 5)
            agg[f"{metric}_wins_vs_A0"] = sum(1 for v, v0 in zip(vals, [r[metric] for r in a0_rows]) if v < v0)
        agg["max_kn_df0"] = float(f"{max(r['kn_df0'] for r in rows):.3e}")
        summary[arm_name] = agg

    return {
        "seeds": seeds,
        "arms_5seed_summary": summary,
        "full_width_swiglu_h2816_ptq4_wmse": {
            "z1_wmse": float(f"{mse_z1:.6e}"),
            "z1_h64_wmse": float(f"{mse_z1_h64:.6e}"),
            "e8_h64_wmse": float(f"{mse_e8_h64:.6e}"),
            "e8_h64_vs_z1_pct": round((mse_e8_h64 / mse_z1 - 1.0) * 100.0, 2),
            "e8_h64_vs_z1_h64_pct": round((mse_e8_h64 / mse_z1_h64 - 1.0) * 100.0, 2),
        },
        "detreduce_fix_a_swiglu_h2816": {
            "fp32_unique_digests_of_20": len(fp32_digests),
            "fix_a_unique_digests_of_20": len(fixa_digests),
            "fix_a_max_abs_err_vs_fp64": float(f"{max_fixa_abs_err:.3e}"),
        },
    }


def main() -> int:
    t0 = time.perf_counter()
    _require(not torch.cuda.is_available(), "CPU-only violation: CUDA must be disabled")
    torch.set_num_threads(4)
    torch.use_deterministic_algorithms(True)

    script_path = Path(__file__).resolve()
    n_asserts = _check_zero_bare_asserts(script_path)

    part_a = run_part_a()
    part_b = {
        "B1_init_residual_dynamics_24L_1024d": _run_b1_init_residual_dynamics(),
        "B2_bf16_rmsnorm_drift": _run_b2_bf16_rmsnorm_drift(),
        "B3_gfree_and_tied_Od_obstruction": _run_b3_gfree_gauge_and_tied_obstruction(),
        "B4_sliding_wpe_teleportation": _run_b4_sliding_wpe_teleportation(),
        "B5_pipeline_bug_repros": _run_b5_pipeline_bug_repros(),
    }
    part_c = run_part_c()

    deterministic_payload = {
        "schema": "aletheia.lyra_p432_verify.v1",
        "cuda_available": False,
        "bare_assert_count": n_asserts,
        "part_a_exact_accounting": part_a,
        "part_b_operator_stress_tests": part_b,
        "part_c_grand_convergence_fusion": part_c,
    }
    det_sha256 = _sha256_obj(deterministic_payload)
    elapsed_s = round(time.perf_counter() - t0, 3)

    out_payload = dict(deterministic_payload)
    out_payload["det_sha256"] = det_sha256
    out_payload["wall_seconds"] = elapsed_s

    out_path = script_path.parent / "lyra_arch_verification_results.json"
    out_path.write_text(json.dumps(out_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"PASS | det_sha256={det_sha256} | bare_asserts={n_asserts} | wall={elapsed_s}s")
    print(f"Part A: Lyra tied={part_a['lyra_326m']['params']['total_tied']:,} "
          f"(HF match={part_a['hf_header_exact_match']}) | "
          f"MFU={part_a['pretrain_schedule']['mfu_3060ti_pct']}% "
          f"HFU={part_a['pretrain_schedule']['hfu_3060ti_pct']}% | "
          f"PR#4 compiled N_eff={part_a['pr4_race_exact_math']['compiled_n_eff_dec']} "
          f"({part_a['pr4_race_exact_math']['compiled_grad_var_inflation_dec']}x var)")
    b1 = part_b["B1_init_residual_dynamics_24L_1024d"]["lyra_exact_1_over_sqrtL"]
    print(f"Part B1: RMS {b1['rms_in']} -> {b1['rms_after_L23']} ({b1['rms_ratio_L23_over_in']}x RMS, "
          f"{b1['var_ratio_L23_over_in']}x var, cos_L0={b1['cos_L0_vs_in']})")
    b3 = part_b["B3_gfree_and_tied_Od_obstruction"]
    print(f"Part B3: G_free tied df0={b3['tied_interior_gfree_max_abs_df0']} | "
          f"O(d) untied df0={b3['untied_global_Od_max_abs_df0']} | "
          f"O(d) tied obstructed={b3['tied_nonuniform_lnf_Od_obstruction_max_abs_df0']}")
    b4 = part_b["B4_sliding_wpe_teleportation"]
    print(f"Part B4: Sliding wpe cos={b4['sliding_wpe_overlap_cosine']} logit_err={b4['sliding_wpe_attn_logit_rel_err']} "
          f"vs RoPE={b4['sliding_rope_attn_logit_rel_err']}")
    c_arms = part_c["arms_5seed_summary"]
    for an, av in c_arms.items():
        print(f"Part C [{an}] (p={av['params']:,}): ID={av['nll_id_mean']:.4f} "
              f"OOD4x={av['nll_ood_4x_tail_mean']:.4f}({av['nll_ood_4x_tail_wins_vs_A0']}/5) "
              f"Les25={av['nll_lesion25_mean']:.4f}({av['nll_lesion25_wins_vs_A0']}/5) "
              f"PTQ4={av['nll_ptq4_mean']:.4f} dPTQ4={av['dptq4_mean']:+.4f}({av['dptq4_wins_vs_A0']}/5) "
              f"C2={av['act_c2_mean']:.5f}")
    c_wmse = part_c["full_width_swiglu_h2816_ptq4_wmse"]
    print(f"Part C SwiGLU [256,2816] 4bpw wMSE: Z1={c_wmse['z1_wmse']:.3e} "
          f"Z1+H64={c_wmse['z1_h64_wmse']:.3e} E8+H64={c_wmse['e8_h64_wmse']:.3e} "
          f"(vs Z1: {c_wmse['e8_h64_vs_z1_pct']:+.2f}%, vs Z1+H64: {c_wmse['e8_h64_vs_z1_h64_pct']:+.2f}%)")
    c_det = part_c["detreduce_fix_a_swiglu_h2816"]
    print(f"Part C DetReduce h=2816: FP32={c_det['fp32_unique_digests_of_20']}/20 vs "
          f"FixA={c_det['fix_a_unique_digests_of_20']}/20 (err={c_det['fix_a_max_abs_err_vs_fp64']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
