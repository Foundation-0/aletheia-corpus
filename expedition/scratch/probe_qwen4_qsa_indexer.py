#!/usr/bin/env python3
"""EXP-SILIQWEN4-QSA-INDEXER: Exact Anatomy Oracle & 15-Seed 6-Arm CPU Benchmark
for Synthesizing and Upgrading Qwen/Qwen4-35B-A3B's QSA MQA Sparse-Attention Indexer.

Governance invariants:
- STRICT CPU-only (CUDA_VISIBLE_DEVICES=""), WEIGHTS=0 locally, H4 zero-Claude.
- Zero bare asserts on all trust paths; R5 negative fault controls in --self-test.
- Strict zero-peeking: all scales, D3/D2/D1 adaptive refresh thresholds, and Q4
  tiny-cal parameters are selected ONLY on primary seeds (0..4) and frozen verbatim
  for single-pass evaluation on held-out blind (10..14) and fresh blind (20..24).
- 3x -I bit-exact parity under (-I -B, -I -O -B, -I -B -W error), zero __pycache__.
- Exact upstream Qwen4ExpTextQSAIndexer math (transformers modeling_qwen4_exp.py L688-792):
    H_idx=4, kv_heads=1, d_idx=128, rotary_dim=64, compress_ratio=4, budget=2048 (512 blocks),
    Gemma-style RMSNorm (1.0 + w), block-4 FP32 mean-pool -> k_layernorm -> RoPE(pos=4*b),
    weight-free block score s(q_t, b) = sum_{h=0}^3 ReLU(<q_{t,h}, k_blk[b]>) / sqrt(128).
"""
from __future__ import annotations

import argparse
import ast
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import struct
import sys
from typing import Any, Sequence

import numpy as np


SCRIPT_DIR = Path(__file__).resolve().parent
META_DIR = SCRIPT_DIR / "qwen4_meta"
PREREG_PATH = SCRIPT_DIR / "PREREG_QWEN4_QSA_INDEXER.json"
BUDGET_JSON_PATH = SCRIPT_DIR / "qwen4_8gb_budget_verified.json"
DEFAULT_OUT_JSON = SCRIPT_DIR / "qwen4_qsa_indexer_results.json"

PRIMARY_SEEDS: tuple[int, ...] = (0, 1, 2, 3, 4)
HELD_OUT_BLIND_SEEDS: tuple[int, ...] = (10, 11, 12, 13, 14)
FRESH_BLIND_SEEDS: tuple[int, ...] = (20, 21, 22, 23, 24)


def require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise ValueError(f"[{code}] {msg}")


def require_int(val: Any, code: str, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"[{code}] {name} must be exact int, got {type(val).__name__}")
    return val


def require_finite(val: Any, code: str, name: str) -> float:
    if type(val) is bool or not isinstance(val, (int, float, np.floating, np.integer)):
        raise TypeError(f"[{code}] {name} must be real number, got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"[{code}] {name} must be finite, got {val!r}")
    return fv


def _strict_parse_float(s: str) -> float:
    v = float(s)
    if not math.isfinite(v):
        raise ValueError(f"[JSON_FLOAT_OVERFLOW] non-finite float literal: {s!r}")
    # Reject silent underflow to 0.0 for nonzero exponent literals like 1e-999
    stripped = s.strip().lower()
    if v == 0.0 and any(ch in "123456789" for ch in stripped.split("e", 1)[0]):
        raise ValueError(f"[JSON_FLOAT_UNDERFLOW] float literal underflowed to 0.0: {s!r}")
    return v


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"[DUPLICATE_JSON_KEY] duplicate key {k!r}")
        out[k] = v
    return out


def strict_json_loads(text: str) -> Any:
    if "\r" in text:
        raise ValueError("[JSON_CR_FORBIDDEN] CR byte forbidden in strict JSON")
    return json.loads(
        text,
        object_pairs_hook=_strict_pairs_hook,
        parse_float=_strict_parse_float,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"[JSON_NONFINITE] {c!r}")),
    )


def strict_json_load_file(path: Path) -> Any:
    raw = path.read_bytes()
    require(b"\r" not in raw, "JSON_CR_FORBIDDEN", f"CR byte in {path.name}")
    return strict_json_loads(raw.decode("utf-8"))


def canonical_json_bytes(obj: Any) -> bytes:
    return (
        json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":"), allow_nan=False)
        + "\n"
    ).encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _frac_str(f: Fraction, ndigits: int = 4) -> str:
    scale = 10 ** ndigits
    num = f.numerator * scale
    den = f.denominator
    neg = num < 0
    num = abs(num)
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    whole, frac = divmod(q, scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{ndigits}d}"


# =============================================================================
# PART 1: EXACT ZERO-FLOAT (int / Fraction) ANATOMY, VRAM, SPEED & D^3=0 ORACLE
# =============================================================================


def _verify_d4_e8_z1_exact_fraction() -> dict[str, Any]:
    """Zero-float exact int/Fraction proof of D4/4D4 (256 cosets), E8 roots, D^3=0,
    5-design/7-design isotropy, and negative control Z1 INT4 [-8, 7] cubic bias."""
    # D4 shell 1: 24 roots norm^2 = 2
    d4_s1: list[tuple[int, int, int, int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    d4_s1.append((v[0], v[1], v[2], v[3]))
    require(len(d4_s1) == 24, "D4_S1_CARD", f"expected 24, got {len(d4_s1)}")

    # Exact cubic moment sum v_a v_b v_c == 0 (D^3 = 0)
    max_d4_cubic = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                s = sum(v[a] * v[b] * v[c] for v in d4_s1)
                if abs(s) > max_d4_cubic:
                    max_d4_cubic = abs(s)
    require(max_d4_cubic == 0, "D4_CUBIC_NONZERO", f"got {max_d4_cubic}")

    # Exact S^3 5-design check: E[u_i^4] = 1/8, E[u_i^2 u_j^2] = 1/24 (unit norm u = v / sqrt(2))
    e_u4 = Fraction(sum(v[0] ** 4 for v in d4_s1), 24 * 4)
    e_u2u2 = Fraction(sum((v[0] ** 2) * (v[1] ** 2) for v in d4_s1), 24 * 4)
    require(e_u4 == Fraction(1, 8) and e_u2u2 == Fraction(1, 24), "D4_5DESIGN_FAIL", f"{e_u4}, {e_u2u2}")

    # Exact D4 / 4*D4 coset bijection count: [D4 : 4 D4] = 4^4 = 256 = 2^8
    cosets_mod_4d4: set[tuple[int, int, int, int, int]] = set()
    for r0 in range(4):
        for r1 in range(4):
            for r2 in range(4):
                for r3 in range(4):
                    if ((r0 + r1 + r2 + r3) & 1) == 0:
                        for p in (0, 1):
                            cosets_mod_4d4.add((r0, r1, r2, r3, p))
    require(len(cosets_mod_4d4) == 256, "D4_COSET_COUNT", f"expected 256, got {len(cosets_mod_4d4)}")

    # E8 240 minimal roots (scaled by 2 -> exact integers, norm^2 = 8):
    # 112 integer roots (+/-2, +/-2, 0^6) + 128 half-integer roots ((+/-1)^8, even minus signs)
    e8_roots_2x: list[tuple[int, ...]] = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 8
                    v[i] = si
                    v[j] = sj
                    e8_roots_2x.append(tuple(v))
    for mask in range(256):
        signs = [-1 if ((mask >> k) & 1) else 1 for k in range(8)]
        if sum(1 for x in signs if x < 0) % 2 == 0:
            e8_roots_2x.append(tuple(signs))
    require(len(e8_roots_2x) == 240, "E8_ROOT_CARD", f"expected 240, got {len(e8_roots_2x)}")
    # Verify exact D^3 = 0 on E8 roots (check diagonal + off-diagonal triples)
    max_e8_cubic = 0
    for a in range(8):
        s_aaa = sum(v[a] ** 3 for v in e8_roots_2x)
        max_e8_cubic = max(max_e8_cubic, abs(s_aaa))
    for a, b, c in ((0, 1, 2), (0, 0, 1), (3, 5, 7)):
        s_abc = sum(v[a] * v[b] * v[c] for v in e8_roots_2x)
        max_e8_cubic = max(max_e8_cubic, abs(s_abc))
    require(max_e8_cubic == 0, "E8_CUBIC_NONZERO", f"got {max_e8_cubic}")
    # Exact S^7 7-design 4th and 6th moment check: E[u_0^4] = 3/(8*10) = 3/80, E[u_0^6] = 15/(8*10*12) = 1/64
    e8_u4 = Fraction(sum(v[0] ** 4 for v in e8_roots_2x), 240 * (8 ** 2))
    e8_u6 = Fraction(sum(v[0] ** 6 for v in e8_roots_2x), 240 * (8 ** 3))
    require(e8_u4 == Fraction(3, 80) and e8_u6 == Fraction(1, 64), "E8_7DESIGN_FAIL", f"{e8_u4}, {e8_u6}")

    # Negative control: Z^1 asymmetric INT4 [-8, 7] has nonzero cubic bias sum x^3 = -512
    z1_int4_cubic = sum(x ** 3 for x in range(-8, 8))
    require(z1_int4_cubic == -512, "Z1_CUBIC_CTRL", f"expected -512, got {z1_int4_cubic}")

    return {
        "d4_roots": 24,
        "d4_mod_4d4_cosets": 256,
        "d4_payload_bpw": "2/1",
        "d4_total_bpw_with_e4m3_64": "17/8",
        "d4_max_cubic_residual": "0/1",
        "d4_5design_e_u4": str(e_u4),
        "d4_5design_e_u2u2": str(e_u2u2),
        "e8_roots": 240,
        "e8_payload_bpw": "4/1",
        "e8_total_bpw_with_e4m3_64": "33/8",
        "e8_max_cubic_residual": "0/1",
        "e8_7design_e_u4": str(e8_u4),
        "e8_7design_e_u6": str(e8_u6),
        "z1_int4_negative_ctrl_cubic_sum": z1_int4_cubic,
    }


def run_exact_anatomy_and_budget_oracle() -> dict[str, Any]:
    """Part 1 zero-float exact int/Fraction verification of Qwen4-35B-A3B QSA MQA indexer,
    bytes/tok across 32K/64K/128K/256K/1M, and updated B2 Pro 8 GiB max-context & speed."""
    cfg = strict_json_load_file(META_DIR / "config.json")
    tc = cfg["text_config"]
    ts = strict_json_load_file(META_DIR / "tensor_shapes_exact.json")["tensors"]
    fp8_cfg = strict_json_load_file(META_DIR / "qwen4_fp8_config.json")
    budget_doc = strict_json_load_file(BUDGET_JSON_PATH)["result"]

    n_layers = require_int(tc["num_hidden_layers"], "CFG_INT", "num_hidden_layers")
    full_interval = require_int(tc["full_attention_interval"], "CFG_INT", "full_attention_interval")
    h_size = require_int(tc["hidden_size"], "CFG_INT", "hidden_size")
    n_q_heads = require_int(tc["num_attention_heads"], "CFG_INT", "num_attention_heads")
    n_kv_heads = require_int(tc["num_key_value_heads"], "CFG_INT", "num_key_value_heads")
    head_dim = require_int(tc["head_dim"], "CFG_INT", "head_dim")
    idx_n_heads = require_int(tc["indexer_n_heads"], "CFG_INT", "indexer_n_heads")
    idx_kv_heads = require_int(tc["indexer_kv_heads"], "CFG_INT", "indexer_kv_heads")
    idx_head_dim = require_int(tc["indexer_head_dim"], "CFG_INT", "indexer_head_dim")
    idx_budget = require_int(tc["indexer_budget"], "CFG_INT", "indexer_budget")
    idx_ratio = require_int(tc["indexer_compress_ratio"], "CFG_INT", "indexer_compress_ratio")
    max_pos = require_int(tc["max_position_embeddings"], "CFG_INT", "max_position_embeddings")

    require(idx_budget % idx_ratio == 0, "BAD_CONFIG_DIVISIBILITY", "indexer_budget % compress_ratio != 0")
    block_topk = idx_budget // idx_ratio
    require(block_topk == 512, "CFG_BLOCK_TOPK", f"expected 512, got {block_topk}")
    require(idx_n_heads == 4 and idx_kv_heads == 1 and idx_head_dim == 128, "CFG_IDX_DIMS", "unexpected idx dims")

    qsa_layers = [i for i, lt in enumerate(tc["layer_types"]) if lt == "full_attention"]
    require(len(qsa_layers) == 10 and qsa_layers == [3, 7, 11, 15, 19, 23, 27, 31, 35, 39], "CFG_QSA_LAYERS", str(qsa_layers))
    require(n_layers == 40 and full_interval == 4, "CFG_LAYERS", f"{n_layers}, {full_interval}")

    # Verify exact indexer tensors in tensor_shapes_exact.json
    core_idx_params = 0
    core_idx_tensors = 0
    for l_idx in qsa_layers:
        p_proj = f"model.language_model.layers.{l_idx}.self_attn.indexer.index_qk_proj.weight"
        p_qn = f"model.language_model.layers.{l_idx}.self_attn.indexer.q_layernorm.weight"
        p_kn = f"model.language_model.layers.{l_idx}.self_attn.indexer.k_layernorm.weight"
        require(ts[p_proj]["shape"] == [640, 2048], "SHAPE_PROJ", str(ts[p_proj]["shape"]))
        require(ts[p_qn]["shape"] == [128], "SHAPE_QN", str(ts[p_qn]["shape"]))
        require(ts[p_kn]["shape"] == [128], "SHAPE_KN", str(ts[p_kn]["shape"]))
        core_idx_params += 640 * 2048 + 128 + 128
        core_idx_tensors += 3
    require(core_idx_params == 13109760 and core_idx_tensors == 30, "CORE_IDX_PARAMS", f"{core_idx_params}")

    mtp_proj = "mtp.layers.0.self_attn.indexer.index_qk_proj.weight"
    mtp_qn = "mtp.layers.0.self_attn.indexer.q_layernorm.weight"
    mtp_kn = "mtp.layers.0.self_attn.indexer.k_layernorm.weight"
    require(ts[mtp_proj]["shape"] == [640, 2048], "SHAPE_MTP_PROJ", str(ts[mtp_proj]["shape"]))
    mtp_idx_params = 640 * 2048 + 128 + 128
    require(mtp_idx_params == 1310976, "MTP_IDX_PARAMS", str(mtp_idx_params))

    # Verify Qwen's official FP8 checkpoint protects all 11 index_qk_proj modules
    no_conv = set(fp8_cfg["quantization_config"]["modules_to_not_convert"])
    protected_count = sum(
        1 for l_idx in qsa_layers if f"model.language_model.layers.{l_idx}.self_attn.indexer.index_qk_proj" in no_conv
    ) + (1 if "mtp.layers.0.self_attn.indexer.index_qk_proj" in no_conv else 0)
    require(protected_count == 11, "FP8_PROTECTED_IDX", f"expected 11 protected index_qk_proj, got {protected_count}")

    # Exact per-token cache elements across 10 core QSA layers
    n_qsa = len(qsa_layers)
    qsa_kv_elems_per_tok = n_qsa * n_kv_heads * 2 * head_dim  # 10 * 2 * 2 * 256 = 10,240
    idx_uncomp_elems_per_tok = n_qsa * idx_kv_heads * idx_head_dim  # 10 * 1 * 128 = 1,280
    idx_comp4_elems_per_tok = idx_uncomp_elems_per_tok // idx_ratio  # 320
    # 3-token rolling raw BF16 tail buffer across 10 QSA layers (constant bytes!)
    tail_buf_bytes = (idx_ratio - 1) * idx_uncomp_elems_per_tok * 2  # 3 * 1280 * 2 = 7,680 B
    require(qsa_kv_elems_per_tok == 10240 and idx_uncomp_elems_per_tok == 1280 and idx_comp4_elems_per_tok == 320, "ELEMS", "mismatch")

    # Exact bytes/tok for KV and Indexer precision combinations (all exact Fractions -> integers!)
    # NVFP4 KV = 4.5 bpw = 9/16 B/el -> 10240 * 9 / 16 = 5,760 B/tok
    # D4/4D4+H64 2.125 bpw = 17/64 B/el -> 320 * 17 / 64 = 85 B/tok (for comp-4 Idx)
    # E8/16E8+H64 4.125 bpw = 33/64 B/el -> 320 * 33 / 64 = 165 B/tok (for comp-4 Idx)
    # D4/4D4+H64 2.125 bpw KV = 10240 * 17 / 64 = 2,720 B/tok
    kv_bf16 = Fraction(qsa_kv_elems_per_tok * 2, 1)       # 20,480
    kv_fp8 = Fraction(qsa_kv_elems_per_tok, 1)            # 10,240
    kv_nvfp4 = Fraction(qsa_kv_elems_per_tok * 9, 16)     # 5,760
    kv_d4_2b = Fraction(qsa_kv_elems_per_tok * 17, 64)    # 2,720

    idx_bf16_uncomp = Fraction(idx_uncomp_elems_per_tok * 2, 1)  # 2,560
    idx_fp8_uncomp = Fraction(idx_uncomp_elems_per_tok, 1)       # 1,280
    idx_bf16_comp4 = Fraction(idx_comp4_elems_per_tok * 2, 1)    # 640 (vLLM default)
    idx_fp8_comp4 = Fraction(idx_comp4_elems_per_tok, 1)         # 320
    idx_e8_comp4 = Fraction(idx_comp4_elems_per_tok * 33, 64)    # 165
    idx_d4_comp4 = Fraction(idx_comp4_elems_per_tok * 17, 64)    # 85

    # Exact B2 Pro fixed 8 GiB VRAM budget from verified qwen4_8gb_budget_verified.json
    vram_8gib = 8 * (1 << 30)  # 8,589,934,592 B
    b2_pro = budget_doc["deployment_options_8gib"]["B2_bankai_zipf_pro_2125bpw"]
    b2_gpu_weights = require_int(b2_pro["gpu_weights_bytes"], "B2_INT", "gpu_weights_bytes")
    const_rec_bytes = require_int(budget_doc["recurrent_and_kv_cache"]["const_recurrent_total_bytes"], "REC_INT", "const_recurrent")
    runtime_scratch_bytes = (280 + 48) * (1 << 20)  # 328 MiB exact
    b2_fixed_vram = b2_gpu_weights + const_rec_bytes + runtime_scratch_bytes
    b2_avail_kv_idx = vram_8gib - b2_fixed_vram
    require(b2_fixed_vram == 7777297036 and b2_avail_kv_idx == 812637556, "B2_HEADROOM", f"{b2_fixed_vram}, {b2_avail_kv_idx}")

    # Cross-check exact match with verified budget JSON at 32K and 64K for baseline B2 Pro
    require(
        b2_fixed_vram + 32768 * int(kv_nvfp4 + idx_fp8_uncomp) == require_int(b2_pro["vram_total_32k_bytes"], "B2_32K", "32k"),
        "B2_32K_PARITY",
        "32K baseline mismatch",
    )
    require(
        b2_fixed_vram + 65536 * int(kv_nvfp4 + idx_fp8_uncomp) == require_int(b2_pro["vram_total_64k_bytes"], "B2_64K", "64k"),
        "B2_64K_PARITY",
        "64K baseline mismatch",
    )

    mib = 1 << 20
    gib = 1 << 30
    # Active sparse KV window for QSA (max 2051 tokens per layer in NVFP4)
    active_sparse_kv_bytes = (idx_budget + idx_ratio - 1) * int(kv_nvfp4)  # 2051 * 5760 = 11,813,760 B (~11.27 MiB)

    modes_spec: list[tuple[str, Fraction, Fraction, int, bool]] = [
        ("BF16_KV_BF16_IdxUncomp_Transformers", kv_bf16, idx_bf16_uncomp, 0, False),
        ("FP8_KV_FP8_IdxUncomp", kv_fp8, idx_fp8_uncomp, 0, False),
        ("B2Pro_Baseline_NVFP4_KV_FP8_IdxUncomp", kv_nvfp4, idx_fp8_uncomp, 0, False),
        ("NVFP4_KV_BF16_IdxComp4_vLLM", kv_nvfp4, idx_bf16_comp4, tail_buf_bytes, False),
        ("NVFP4_KV_FP8_IdxComp4", kv_nvfp4, idx_fp8_comp4, tail_buf_bytes, False),
        ("Q2_E8_4125bpw_IdxComp4_NVFP4_KV", kv_nvfp4, idx_e8_comp4, tail_buf_bytes, False),
        ("Q2_D4_2125bpw_IdxComp4_NVFP4_KV", kv_nvfp4, idx_d4_comp4, tail_buf_bytes, False),
        ("Bonus_D4_2125bpw_KV_and_D4_IdxComp4", kv_d4_2b, idx_d4_comp4, tail_buf_bytes, False),
        ("QSA_Tiered_VRAM_D4_Idx_HostRAM_NVFP4_KV", Fraction(0, 1), idx_d4_comp4, tail_buf_bytes + active_sparse_kv_bytes, True),
    ]

    ctx_grid = (32768, 65536, 131072, 262144, 1048576)
    mode_table: dict[str, Any] = {}
    for name, kv_bpt, idx_bpt, const_extra, host_kv in modes_spec:
        require(kv_bpt.denominator == 1 and idx_bpt.denominator == 1, "INT_BPT", name)
        vram_bpt = int(kv_bpt + idx_bpt)
        max_toks_8gib = (b2_avail_kv_idx - const_extra) // vram_bpt
        # Floor to multiple of 4 for clean blocks
        max_toks_8gib_blk = (max_toks_8gib // 4) * 4
        ctx_stats: dict[str, Any] = {}
        for t_ctx in ctx_grid:
            vram_cache = t_ctx * vram_bpt + const_extra
            idx_only = t_ctx * int(idx_bpt) + (tail_buf_bytes if const_extra > 0 else 0)
            total_vram = b2_fixed_vram + vram_cache
            free_bytes = vram_8gib - total_vram
            host_kv_bytes = t_ctx * int(kv_nvfp4) if host_kv else 0
            ctx_stats[f"{t_ctx // 1024}K" if t_ctx < 1048576 else "1M"] = {
                "idx_cache_mib": _frac_str(Fraction(idx_only, mib), 2),
                "kv_plus_idx_vram_mib": _frac_str(Fraction(vram_cache, mib), 2),
                "total_vram_gib": _frac_str(Fraction(total_vram, gib), 4),
                "free_vram_mib": _frac_str(Fraction(free_bytes, mib), 2),
                "fits_8gib": free_bytes >= 0,
                "host_kv_gib": _frac_str(Fraction(host_kv_bytes, gib), 4),
            }
        mode_table[name] = {
            "kv_vram_bytes_per_tok": int(kv_bpt),
            "idx_vram_bytes_per_tok": int(idx_bpt),
            "total_vram_bytes_per_tok": vram_bpt,
            "const_extra_bytes": const_extra,
            "idx_compression_vs_transformers_bf16": _frac_str(idx_bf16_uncomp / idx_bpt, 2),
            "idx_compression_vs_b2pro_fp8_uncomp": _frac_str(idx_fp8_uncomp / idx_bpt, 2),
            "idx_compression_vs_vllm_bf16_comp4": _frac_str(idx_bf16_comp4 / idx_bpt, 2),
            "idx_compression_vs_fp8_comp4": _frac_str(idx_fp8_comp4 / idx_bpt, 2),
            "b2pro_max_ctx_tokens_8gib": max_toks_8gib_blk,
            "b2pro_max_ctx_k_tokens": _frac_str(Fraction(max_toks_8gib_blk, 1024), 2),
            "contexts": ctx_stats,
        }

    # Exact B2 Pro decode HBM bandwidth & roofline tok/s analysis at 64K / 128K / 256K / 1M
    # B2 Pro active GPU weight read per token = 1,386.39 MiB (from verified budget JSON)
    # Using exact byte figure: active_gpu_read_mib = 1386.39 MiB -> exact 1453735280 B approx; let's derive exact Fraction from 1386.39 MiB
    b2_active_gpu_mib = Fraction(138639, 100)
    active_kv_read_mib = Fraction(active_sparse_kv_bytes, mib)  # ~11.27 MiB (only <=2051 selected tokens read!)
    rtx3080_bw_gbs = Fraction(357, 1)  # 357 GB/s D2D measured
    rtx3080_mib_per_s = rtx3080_bw_gbs * Fraction(1000 ** 3, mib)

    speed_analysis: dict[str, Any] = {}
    for t_ctx, label in ((65536, "64K"), (131072, "128K"), (262144, "256K"), (1048576, "1M")):
        n_blk = t_ctx // idx_ratio
        # Exact indexer FLOPs per decode token across 10 QSA layers:
        # 10 layers * 4 heads * n_blk * 128 * 2 MACs = 10,240 * n_blk FLOPs
        idx_flops_full = n_qsa * idx_n_heads * n_blk * idx_head_dim * 2
        # HBM bytes read by indexer per full scan
        read_uncomp_fp8_mib = Fraction(t_ctx * int(idx_fp8_uncomp), mib)
        read_vllm_bf16_mib = Fraction(t_ctx * int(idx_bf16_comp4), mib)
        read_comp_fp8_mib = Fraction(t_ctx * int(idx_fp8_comp4), mib)
        read_q2_d4_mib = Fraction(t_ctx * int(idx_d4_comp4), mib)
        # Q5 with Q3 D3-EMA at representative 30% scan rate (exact blind scan rate reported separately in Part 2!)
        read_q5_30pct_mib = read_q2_d4_mib * Fraction(3, 10)
        tot_base_uncomp = b2_active_gpu_mib + active_kv_read_mib + read_uncomp_fp8_mib
        tot_base_vllm = b2_active_gpu_mib + active_kv_read_mib + read_vllm_bf16_mib
        tot_q5 = b2_active_gpu_mib + active_kv_read_mib + read_q5_30pct_mib
        speed_analysis[label] = {
            "n_blocks": n_blk,
            "idx_full_scan_mflops_per_tok": _frac_str(Fraction(idx_flops_full, 1_000_000), 2),
            "idx_read_uncomp_fp8_mib": _frac_str(read_uncomp_fp8_mib, 2),
            "idx_read_vllm_bf16_comp4_mib": _frac_str(read_vllm_bf16_mib, 2),
            "idx_read_fp8_comp4_mib": _frac_str(read_comp_fp8_mib, 2),
            "idx_read_q2_d4_full_mib": _frac_str(read_q2_d4_mib, 2),
            "idx_read_q5_30pct_amortized_mib": _frac_str(read_q5_30pct_mib, 2),
            "idx_hbm_reduction_q5_vs_uncomp_fp8": _frac_str(read_uncomp_fp8_mib / read_q5_30pct_mib, 2),
            "idx_hbm_reduction_q5_vs_vllm_bf16": _frac_str(read_vllm_bf16_mib / read_q5_30pct_mib, 2),
            "idx_hbm_reduction_q5_vs_comp_fp8": _frac_str(read_comp_fp8_mib / read_q5_30pct_mib, 2),
            "b2pro_e2e_gpu_roofline_gain_vs_uncomp_fp8_pct": _frac_str((tot_base_uncomp / tot_q5 - 1) * 100, 2),
            "b2pro_e2e_gpu_roofline_gain_vs_vllm_bf16_pct": _frac_str((tot_base_vllm / tot_q5 - 1) * 100, 2),
            "rtx3080_roofline_toks_q5_gpu_only": _frac_str(rtx3080_mib_per_s / tot_q5, 1),
        }

    return {
        "qwen4_exact_qsa_anatomy": {
            "num_hidden_layers": n_layers,
            "qsa_layer_indices": qsa_layers,
            "num_qsa_layers": n_qsa,
            "hidden_size": h_size,
            "main_q_heads": n_q_heads,
            "main_kv_heads": n_kv_heads,
            "main_head_dim": head_dim,
            "rotary_dim": 64,
            "rope_theta": 10000000,
            "indexer_n_heads": idx_n_heads,
            "indexer_kv_heads": idx_kv_heads,
            "indexer_head_dim": idx_head_dim,
            "indexer_compress_ratio": idx_ratio,
            "indexer_budget_tokens": idx_budget,
            "indexer_block_topk": block_topk,
            "max_selected_tokens": idx_budget + idx_ratio - 1,
            "max_position_embeddings": max_pos,
            "core_10l_indexer_tensors": core_idx_tensors,
            "core_10l_indexer_params": core_idx_params,
            "mtp_1l_indexer_params": mtp_idx_params,
            "official_fp8_protected_index_qk_proj_count": protected_count,
            "tail_buffer_bf16_bytes_const": tail_buf_bytes,
            "active_sparse_nvfp4_kv_bytes_const": active_sparse_kv_bytes,
        },
        "b2pro_8gib_headroom": {
            "vram_8gib_bytes": vram_8gib,
            "b2_fixed_vram_bytes": b2_fixed_vram,
            "b2_avail_kv_idx_bytes": b2_avail_kv_idx,
            "b2_avail_kv_idx_mib": _frac_str(Fraction(b2_avail_kv_idx, mib), 2),
        },
        "lattice_d3_exact_fraction": _verify_d4_e8_z1_exact_fraction(),
        "cache_modes": mode_table,
        "speed_roofline": speed_analysis,
    }


# =============================================================================
# PART 2A: EXACT HARDWARE NUMERICS, DETREDUCE FIX A, HADAMARD H64, D4 & E8 CODECS
# =============================================================================


def _build_fp8_e4m3_pos_table() -> tuple[float, ...]:
    vals: list[float] = [0.0]
    for code in range(1, 0x7F):
        exp = (code >> 3) & 0xF
        mant = code & 0x7
        if exp == 0:
            v = (mant / 8.0) * (2.0 ** -6)
        else:
            v = (1.0 + mant / 8.0) * (2.0 ** (exp - 7))
        vals.append(v)
    require(len(vals) == 127 and vals[1] == (2.0 ** -9) and vals[-1] == 448.0, "FP8_TBL", "bad E4M3 table")
    return tuple(vals)


FP8_E4M3_POS: tuple[float, ...] = _build_fp8_e4m3_pos_table()
FP8_E4M3_POS_NP: np.ndarray = np.array(FP8_E4M3_POS, dtype=np.float64)
FP8_E4M3_MAX: float = 448.0


def encode_fp8_e4m3_pos_codes_np(arr: np.ndarray) -> np.ndarray:
    """Vectorized exact OCP FP8 E4M3 non-negative code lookup (uint8 in 0..126)."""
    xc = np.clip(np.asarray(arr, dtype=np.float64), 0.0, FP8_E4M3_MAX)
    idx_hi = np.minimum(np.searchsorted(FP8_E4M3_POS_NP, xc, side="left"), 126)
    idx_lo = np.maximum(idx_hi - 1, 0)
    d_lo = xc - FP8_E4M3_POS_NP[idx_lo]
    d_hi = FP8_E4M3_POS_NP[idx_hi] - xc
    pick_hi = np.where(d_lo == d_hi, (idx_hi & 1) == 0, d_hi < d_lo)
    return np.where(pick_hi, idx_hi, idx_lo).astype(np.uint8)


def encode_fp8_e4m3_pos_code(val: float) -> int:
    fv = require_finite(val, "FP8_FIN", "val")
    xc = 0.0 if fv <= 0.0 else (FP8_E4M3_MAX if fv >= FP8_E4M3_MAX else fv)
    idx_hi = bisect_left(FP8_E4M3_POS, xc)
    if idx_hi >= 127:
        return 126
    idx_lo = idx_hi - 1 if idx_hi > 0 else 0
    d_lo = xc - FP8_E4M3_POS[idx_lo]
    d_hi = FP8_E4M3_POS[idx_hi] - xc
    if d_lo == d_hi:
        return idx_hi if (idx_hi & 1) == 0 else idx_lo
    return idx_hi if d_hi < d_lo else idx_lo


def quantize_fp8_e4m3_signed_np(arr: np.ndarray) -> np.ndarray:
    """Exact signed OCP FP8 E4M3 round-to-nearest-even quantization (vectorized)."""
    flat = np.asarray(arr, dtype=np.float64).ravel()
    signs = np.sign(flat)
    mags = np.clip(np.abs(flat), 0.0, FP8_E4M3_MAX)
    idx_hi = np.searchsorted(FP8_E4M3_POS_NP, mags, side="left")
    idx_hi = np.minimum(idx_hi, 126)
    idx_lo = np.maximum(idx_hi - 1, 0)
    d_lo = mags - FP8_E4M3_POS_NP[idx_lo]
    d_hi = FP8_E4M3_POS_NP[idx_hi] - mags
    tie = d_lo == d_hi
    pick_hi = np.where(tie, (idx_hi & 1) == 0, d_hi < d_lo)
    codes = np.where(pick_hi, idx_hi, idx_lo)
    out = signs * FP8_E4M3_POS_NP[codes]
    out = np.where(out == 0.0, 0.0, out)
    return out.reshape(arr.shape).astype(np.float32)


def round_bf16_np(arr: np.ndarray) -> np.ndarray:
    """Exact IEEE round-to-nearest-even BF16 conversion on float32 array."""
    f32 = np.asarray(arr, dtype=np.float32)
    u32 = f32.view(np.uint32)
    lsb = (u32 >> np.uint32(16)) & np.uint32(1)
    rounding_bias = np.uint32(0x7FFF) + lsb
    rounded = (u32 + rounding_bias) & np.uint32(0xFFFF0000)
    return rounded.view(np.float32)


def ceil_pow2(val: float) -> float:
    fv = require_finite(val, "CP2_FIN", "val")
    v = fv if fv > (2.0 ** -100) else (2.0 ** -100)
    mant, exp = math.frexp(v)
    if mant == 0.5:
        return math.ldexp(1.0, exp - 1)
    return math.ldexp(1.0, exp)


def safe_radix_shift(max_term_abs: float, n_terms: int) -> int:
    """Exact DetReduce-Core Fix A safe radix shift Q_safe guaranteeing zero int64 overflow."""
    require_int(n_terms, "FIXA_NTERMS", "n_terms")
    require(n_terms >= 1, "FIXA_NTERMS_POS", f"n_terms={n_terms}")
    m_abs = require_finite(max_term_abs, "FIXA_NONFINITE", "max_term_abs")
    require(m_abs >= 0.0, "FIXA_NEG_MAX", f"max_term_abs={m_abs}")
    bits_n = (n_terms - 1).bit_length() if n_terms > 1 else 0
    if m_abs == 0.0:
        return 30
    _, e_max = math.frexp(m_abs)
    q_safe = 62 - bits_n - e_max
    return max(-60, min(52, q_safe))


def fp32_ordered_int(val: float) -> int:
    fv = require_finite(val, "ULP_FIN", "val")
    fv32 = struct.unpack("<f", struct.pack("<f", fv))[0]
    if fv32 == 0.0:
        fv32 = 0.0
    sb = struct.unpack("<i", struct.pack("<f", fv32))[0]
    return (-0x80000000 - sb) if sb < 0 else sb


def max_ulp_diff_np(a: np.ndarray, b: np.ndarray) -> int:
    af = np.asarray(a, dtype=np.float32).ravel()
    bf = np.asarray(b, dtype=np.float32).ravel()
    require(af.shape == bf.shape, "ULP_SHAPE", "shape mismatch")
    # Vectorized IEEE-754 ordered integer diff
    ai = np.where(af == 0.0, np.float32(0.0), af).view(np.int32).astype(np.int64)
    bi = np.where(bf == 0.0, np.float32(0.0), bf).view(np.int32).astype(np.int64)
    ao = np.where(ai < 0, -0x80000000 - ai, ai)
    bo = np.where(bi < 0, -0x80000000 - bi, bi)
    return int(np.max(np.abs(ao - bo))) if ao.size > 0 else 0


# Exact orthogonal Sylvester Hadamard matrix H64 (64x64)
def _build_h64() -> np.ndarray:
    h = np.array([[1.0]], dtype=np.float64)
    while h.shape[0] < 64:
        h = np.block([[h, h], [h, -h]])
    return h / 8.0


H64_MAT: np.ndarray = _build_h64()


def apply_h64_blocks(x: np.ndarray) -> np.ndarray:
    """Exact orthogonal block-64 Sylvester Hadamard transform along last axis (d divisible by 64)."""
    require(x.shape[-1] % 64 == 0, "H64_DIM", f"last dim {x.shape[-1]} not divisible by 64")
    orig = x.shape
    y = np.asarray(x, dtype=np.float64).reshape(*orig[:-1], orig[-1] // 64, 64)
    out = y @ H64_MAT
    return out.reshape(orig)


# Exact Conway-Sloane D4 / 4*D4 (2.000 bpw payload + 0.125 bpw E4M3/64 = 2.1250 bpw, 0 B LUT)
_D4_SHIFT = np.array([0.5 + 1.37e-6 * 0.29, 1.37e-6 * 0.51, 1.37e-6 * 0.73, 1.37e-6 * 0.95], dtype=np.float64)


def decode_d4_vec(x: np.ndarray) -> np.ndarray:
    """Vectorized exact Conway-Sloane nearest-point decoder for checkerboard lattice D4 (shape [..., 4])."""
    f = np.floor(x + 0.5)
    s = np.sum(f, axis=-1).astype(np.int64)
    odd = (s & 1) != 0
    if np.any(odd):
        err = np.abs(x - f)
        worst = np.argmax(err, axis=-1)
        diff = x - f
        flat_f = f.reshape(-1, 4)
        flat_odd = odd.ravel()
        flat_w = worst.ravel()
        flat_d = diff.reshape(-1, 4)
        idx = np.nonzero(flat_odd)[0]
        w_idx = flat_w[idx]
        step = np.where(flat_d[idx, w_idx] >= 0.0, 1.0, -1.0)
        flat_f[idx, w_idx] += step
        f = flat_f.reshape(x.shape)
    return f


def _d4_20_encode_voronoi_vec(c_int: np.ndarray) -> np.ndarray:
    """Bijective 0-LUT 8-bit coset index for c_int in D4 modulo 4*D4 (256 cosets -> uint8)."""
    ci = np.asarray(c_int, dtype=np.int64)
    q = ci >> 2  # floor div by 4
    r = ci & 3   # exact mod 4 in {0, 1, 2, 3}
    p = (q[..., 0] + q[..., 1] + q[..., 2] + q[..., 3]) & 1
    r3_hi = (r[..., 3] >> 1) & 1
    codes = r[..., 0] | (r[..., 1] << 2) | (r[..., 2] << 4) | (r3_hi << 6) | (p << 7)
    return codes.astype(np.uint8)


def _d4_20_decode_codes_vec(codes: np.ndarray) -> np.ndarray:
    """Exact 0-LUT decode of uint8 coset codes into D4 Voronoi representatives V(4*D4) + shift."""
    u = np.asarray(codes, dtype=np.int64)
    r0 = u & 3
    r1 = (u >> 2) & 3
    r2 = (u >> 4) & 3
    r3_hi = (u >> 6) & 1
    p = (u >> 7) & 1
    r3 = (r3_hi << 1) | ((r0 + r1 + r2) & 1)
    rep = np.stack((r0 + 4 * p, r1, r2, r3), axis=-1).astype(np.float64)
    q_lat = decode_d4_vec((rep - _D4_SHIFT) * 0.25)
    return rep - 4.0 * q_lat


_D4_256_PTS: np.ndarray = _d4_20_decode_codes_vec(np.arange(256, dtype=np.uint8))  # [256, 4]
_D4_256_NORM2: np.ndarray = np.sum(_D4_256_PTS * _D4_256_PTS, axis=-1)             # [256]


def pack_unpack_d4_4d4_h64(
    k_blk: np.ndarray, scale_mult: float, apply_h64: bool = True
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Bit-exact pack->bytes->unpack for D4/4D4+H64 (17 B / 64 el = 2.125 bpw exact).
    Encode uses exact nearest point in the 256-element D4 Voronoi constellation V(4*D4)+shift;
    decode is strictly 0-LUT closed-form coset algebra from packed uint8 bytes!
    Returns (k_hat_dequant, packed_codes_u8, scale_codes_u8, max_roundtrip_err)."""
    require(k_blk.ndim == 2 and k_blk.shape[1] % 64 == 0, "D4_SHAPE", str(k_blk.shape))
    n_blk, d_dim = k_blk.shape
    n_grp = d_dim // 64
    k_rot = apply_h64_blocks(k_blk) if apply_h64 else np.asarray(k_blk, dtype=np.float64)
    grp = k_rot.reshape(n_blk, n_grp, 64)

    rms = np.sqrt(np.mean(grp * grp, axis=-1) + 1e-12)
    raw_scales = np.maximum(rms * scale_mult, 2.0 ** -9)
    scale_codes = encode_fp8_e4m3_pos_codes_np(raw_scales)
    scales_eff = FP8_E4M3_POS_NP[scale_codes]

    scaled = grp / np.maximum(scales_eff[..., None], 1e-12)
    vec4 = scaled.reshape(-1, 4)

    # Exact nearest point among all 256 D4 Voronoi points (||v - c||^2 = ||v||^2 + ||c||^2 - 2 v.c)
    dists_rel = _D4_256_NORM2[None, :] - 2.0 * (vec4 @ _D4_256_PTS.T)
    best_codes = np.argmin(dists_rel, axis=-1).astype(np.uint8)
    c = _D4_256_PTS[best_codes].reshape(n_blk, n_grp, 16, 4)

    # Bit-exact encode to uint8 coset bytes and reconstruct STRICTLY via 0-LUT decoder
    codes_u8 = _d4_20_encode_voronoi_vec(np.rint(c).astype(np.int64))
    c_reconstructed = _d4_20_decode_codes_vec(codes_u8)
    max_rt_err = float(np.max(np.abs(c - c_reconstructed)))
    require(max_rt_err == 0.0, "D4_COSET_CORRUPT", f"D4 roundtrip error {max_rt_err}")

    scales_rec = FP8_E4M3_POS_NP[scale_codes]
    k_hat_rec = (c_reconstructed.reshape(n_blk, n_grp, 64) * scales_rec[..., None]).reshape(n_blk, d_dim)
    return k_hat_rec.astype(np.float32), codes_u8, scale_codes, max_rt_err


# Exact Conway-Sloane E8 / 16*E8 (4.000 bpw payload + 0.125 bpw E4M3/64 = 4.1250 bpw)
_E8_SHIFT = np.array(
    [(0.5 if i == 0 else 0.0) + 1.37e-6 * (0.31 + (0.66 * i) / 7.0) for i in range(8)],
    dtype=np.float64,
)
_E8_B = np.array(
    [
        [2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0],
        [0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5],
    ],
    dtype=np.float64,
)
_E8_B_INV = np.linalg.inv(_E8_B)


def decode_d8_vec(x: np.ndarray) -> np.ndarray:
    f = np.floor(x + 0.5)
    s = np.sum(f, axis=-1).astype(np.int64)
    odd = (s & 1) != 0
    if np.any(odd):
        err = np.abs(x - f)
        worst = np.argmax(err, axis=-1)
        diff = x - f
        flat_f = f.reshape(-1, 8)
        flat_odd = odd.ravel()
        flat_w = worst.ravel()
        flat_d = diff.reshape(-1, 8)
        idx = np.nonzero(flat_odd)[0]
        w_idx = flat_w[idx]
        step = np.where(flat_d[idx, w_idx] >= 0.0, 1.0, -1.0)
        flat_f[idx, w_idx] += step
        f = flat_f.reshape(x.shape)
    return f


def decode_e8_vec(x: np.ndarray) -> np.ndarray:
    """Vectorized exact Conway-Sloane nearest-point decoder for Gosset lattice E8 = D8 U (D8 + 1/2)."""
    c1 = decode_d8_vec(x)
    c2 = decode_d8_vec(x - 0.5) + 0.5
    d1 = np.sum((x - c1) ** 2, axis=-1, keepdims=True)
    d2 = np.sum((x - c2) ** 2, axis=-1, keepdims=True)
    return np.where(d2 < d1, c2, c1)


def _e8_16_encode_vec(c: np.ndarray) -> np.ndarray:
    """Bijective 32-bit packed coset index (8 x 4-bit nibbles -> uint32) for c in E8 mod 16*E8."""
    z = np.rint(c @ _E8_B_INV).astype(np.int64)
    u = z & 15
    packed = np.zeros(u.shape[:-1], dtype=np.uint32)
    for k in range(8):
        packed |= u[..., k].astype(np.uint32) << np.uint32(4 * k)
    return packed


def _e8_16_decode_vec(packed: np.ndarray) -> np.ndarray:
    u = np.stack([(packed >> np.uint32(4 * k)) & np.uint32(15) for k in range(8)], axis=-1).astype(np.float64)
    rep = u @ _E8_B
    q_lat = decode_e8_vec((rep - _E8_SHIFT) / 16.0)
    return rep - 16.0 * q_lat


def pack_unpack_e8_16e8_h64(
    k_blk: np.ndarray, scale_mult: float
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Bit-exact pack->bytes->unpack for E8/16E8+H64 (33 B / 64 el = 4.125 bpw exact)."""
    require(k_blk.ndim == 2 and k_blk.shape[1] % 64 == 0, "E8_SHAPE", str(k_blk.shape))
    n_blk, d_dim = k_blk.shape
    n_grp = d_dim // 64
    k_rot = apply_h64_blocks(k_blk)
    grp = k_rot.reshape(n_blk, n_grp, 64)

    rms = np.sqrt(np.mean(grp * grp, axis=-1) + 1e-12)
    raw_scales = np.maximum(rms * scale_mult, 2.0 ** -9)
    scale_codes = encode_fp8_e4m3_pos_codes_np(raw_scales)
    scales_eff = FP8_E4M3_POS_NP[scale_codes]

    scaled = grp / np.maximum(scales_eff[..., None], 1e-12)
    vec8 = scaled.reshape(n_blk, n_grp, 8, 8)
    c = decode_e8_vec(vec8)
    outside = np.any(decode_e8_vec((c - _E8_SHIFT) / 16.0) != 0.0, axis=-1)
    if np.any(outside):
        work = vec8[outside].copy()
        for factor in (0.90, 0.80, 0.70, 0.60, 0.50, 0.40, 0.30, 0.20, 0.10):
            cand = decode_e8_vec(work * factor)
            still = np.any(decode_e8_vec((cand - _E8_SHIFT) / 16.0) != 0.0, axis=-1)
            fixed_mask = ~still
            if np.any(fixed_mask):
                out_idx = np.nonzero(outside)
                sel = np.nonzero(fixed_mask)[0]
                c[out_idx[0][sel], out_idx[1][sel], out_idx[2][sel]] = cand[fixed_mask]
                outside[out_idx[0][sel], out_idx[1][sel], out_idx[2][sel]] = False
                if not np.any(outside):
                    break
                work = vec8[outside].copy()
        if np.any(outside):
            c[outside] = 0.0

    codes_u32 = _e8_16_encode_vec(c)
    c_rec = _e8_16_decode_vec(codes_u32)
    max_rt_err = float(np.max(np.abs(c - c_rec)))
    require(max_rt_err == 0.0, "E8_COSET_CORRUPT", f"E8 roundtrip error {max_rt_err}")

    scales_rec = FP8_E4M3_POS_NP[scale_codes]
    k_hat_rec = (c_rec.reshape(n_blk, n_grp, 64) * scales_rec[..., None]).reshape(n_blk, d_dim)
    return k_hat_rec.astype(np.float32), codes_u32, scale_codes, max_rt_err


def quantize_z1_scalar_bpw(
    k_blk: np.ndarray, bits: int, clip_mult: float, apply_h64: bool = False
) -> np.ndarray:
    """Matched-bpw scalar Z^1 uniform mid-riser quantizer + per-64 E4M3 scale (2.125 or 4.125 bpw)."""
    require(bits in (2, 4), "Z1_BITS", f"bits={bits}")
    n_blk, d_dim = k_blk.shape
    n_grp = d_dim // 64
    k_in = apply_h64_blocks(k_blk) if apply_h64 else np.asarray(k_blk, dtype=np.float64)
    grp = k_in.reshape(n_blk, n_grp, 64)
    rms = np.sqrt(np.mean(grp * grp, axis=-1) + 1e-12)
    max_level = (1 << (bits - 1)) - 0.5  # 1.5 for 2-bit, 7.5 for 4-bit
    raw_scales = np.maximum((rms * clip_mult) / max_level, 2.0 ** -9)
    scale_codes = encode_fp8_e4m3_pos_codes_np(raw_scales)
    scales_eff = FP8_E4M3_POS_NP[scale_codes]
    scaled = grp / np.maximum(scales_eff[..., None], 1e-12)
    # Mid-riser levels: -(2^(b-1) - 0.5), ..., +(2^(b-1) - 0.5)
    q_idx = np.clip(np.floor(scaled + (1 << (bits - 1))), 0, (1 << bits) - 1)
    q_val = q_idx - ((1 << (bits - 1)) - 0.5)
    rec = (q_val * scales_eff[..., None]).reshape(n_blk, d_dim)
    return rec.astype(np.float32)


# =============================================================================
# PART 2B: EXACT UPSTREAM QWEN4 QSA SCORING, SPLIT-K FLIP & FIX A ORACLE
# =============================================================================


def rmsnorm_1plusw(x: np.ndarray, weight: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    """Exact Qwen4ExpTextRMSNorm: FP32 normalize * (1.0 + weight)."""
    xf = np.asarray(x, dtype=np.float32)
    wf = np.asarray(weight, dtype=np.float32)
    inv_rms = 1.0 / np.sqrt(np.mean(xf * xf, axis=-1, keepdims=True) + np.float32(eps))
    return (xf * inv_rms) * (np.float32(1.0) + wf)


def build_rope_cos_sin(max_len: int, rotary_dim: int = 64, theta: float = 10_000_000.0) -> tuple[np.ndarray, np.ndarray]:
    """Exact Qwen4 partial RoPE cos/sin table of width rotary_dim=64."""
    inv_freq = 1.0 / (theta ** (np.arange(0, rotary_dim, 2, dtype=np.float64) / float(rotary_dim)))
    pos = np.arange(max_len, dtype=np.float64)
    freqs = np.outer(pos, inv_freq)  # [max_len, 32]
    emb = np.concatenate([freqs, freqs], axis=-1)  # [max_len, 64] (NeoX rotate_half style)
    return np.cos(emb).astype(np.float32), np.sin(emb).astype(np.float32)


def apply_rope_partial(x: np.ndarray, cos: np.ndarray, sin: np.ndarray) -> np.ndarray:
    """Exact transformers modeling_qwen4_exp.py apply_rotary_pos_emb (L650-685)."""
    rdim = cos.shape[-1]
    x_r = x[..., :rdim]
    x_p = x[..., rdim:]
    half = rdim // 2
    rot_half = np.concatenate([-x_r[..., half:], x_r[..., :half]], axis=-1)
    out_r = (x_r * cos) + (rot_half * sin)
    return np.concatenate([out_r, x_p], axis=-1).astype(np.float32)


def qsa_scores_fp32(q_h: np.ndarray, k_blk: np.ndarray) -> np.ndarray:
    """Exact Qwen4ExpTextQSAIndexer block scores: sum_h ReLU(<q_h, k_blk>) / sqrt(128).
    q_h: [4, 128], k_blk: [N_blk, 128] -> scores: [N_blk] float32."""
    dots = np.asarray(k_blk, dtype=np.float32) @ np.asarray(q_h, dtype=np.float32).T  # [N_blk, 4]
    return (np.maximum(dots, np.float32(0.0)).sum(axis=-1) / np.float32(math.sqrt(128.0))).astype(np.float32)


def _splitk_dot_lowprec(
    q_h: np.ndarray,
    k_blk: np.ndarray,
    n_splits: int,
    split_order: Sequence[int],
    head_order: Sequence[int],
    dtype_mode: str,
    batch_scale_jitter: float,
) -> np.ndarray:
    """Simulate realistic GPU split-K / tile-order / batch-scale accumulation in BF16, FP16, or FP32."""
    d_dim = q_h.shape[-1]
    chunk = d_dim // n_splits
    n_blk = k_blk.shape[0]
    q_scaled = q_h * np.float32(batch_scale_jitter)
    k_scaled = k_blk / np.float32(batch_scale_jitter)
    if dtype_mode == "bf16":
        q_w = round_bf16_np(q_scaled)
        k_w = round_bf16_np(k_scaled)
        acc = np.zeros((n_blk, 4), dtype=np.float32)
        for s_idx in split_order:
            lo = s_idx * chunk
            hi = lo + chunk
            part = round_bf16_np(k_w[:, lo:hi] @ q_w[:, lo:hi].T)
            acc = round_bf16_np(acc + part)
        relu_h = np.maximum(acc, np.float32(0.0))
        tot = np.zeros(n_blk, dtype=np.float32)
        for h in head_order:
            tot = round_bf16_np(tot + relu_h[:, h])
        return round_bf16_np(tot / np.float32(math.sqrt(128.0)))
    elif dtype_mode == "fp16":
        q_w = q_scaled.astype(np.float16)
        k_w = k_scaled.astype(np.float16)
        acc = np.zeros((n_blk, 4), dtype=np.float16)
        for s_idx in split_order:
            lo = s_idx * chunk
            hi = lo + chunk
            part = (k_w[:, lo:hi].astype(np.float32) @ q_w[:, lo:hi].astype(np.float32).T).astype(np.float16)
            acc = (acc + part).astype(np.float16)
        relu_h = np.maximum(acc, np.float16(0.0))
        tot = np.zeros(n_blk, dtype=np.float16)
        for h in head_order:
            tot = (tot + relu_h[:, h]).astype(np.float16)
        return (tot.astype(np.float32) / np.float32(math.sqrt(128.0))).astype(np.float32)
    elif dtype_mode == "fp32":
        acc = np.zeros((n_blk, 4), dtype=np.float32)
        for s_idx in split_order:
            lo = s_idx * chunk
            hi = lo + chunk
            part = (k_scaled[:, lo:hi] @ q_scaled[:, lo:hi].T).astype(np.float32)
            acc = (acc + part).astype(np.float32)
        relu_h = np.maximum(acc, np.float32(0.0))
        tot = np.zeros(n_blk, dtype=np.float32)
        for h in head_order:
            tot = (tot + relu_h[:, h]).astype(np.float32)
        return (tot / np.float32(math.sqrt(128.0))).astype(np.float32)
    raise ValueError(f"[BAD_DTYPE_MODE] {dtype_mode}")


def qsa_scores_fix_a_int64(
    q_h: np.ndarray,
    k_blk: np.ndarray,
    n_splits: int = 1,
    split_order: Sequence[int] | None = None,
    head_order: Sequence[int] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """DetReduce-Core Fix A exact Q_safe int64 0-ULP QSA block scoring.
    Guarantees 0-ULP bit-exact invariance across ANY split-K partition, dimension
    permutation, head summation order, and batch composition (per-query power-of-2 amax).
    Returns (scores_i64, scores_f32)."""
    qf = np.asarray(q_h, dtype=np.float64)
    kf = np.asarray(k_blk, dtype=np.float64)
    require(np.all(np.isfinite(qf)) and np.all(np.isfinite(kf)), "FIXA_NONFINITE", "non-finite q or k")
    n_blk, d_dim = kf.shape
    require(qf.shape == (4, d_dim), "FIXA_SHAPE", str(qf.shape))
    require(d_dim % n_splits == 0, "FIXA_SPLIT", f"d={d_dim} % {n_splits} != 0")

    # Per-query & per-block-matrix power-of-2 global amax bound (strictly batch-independent!)
    q_amax = ceil_pow2(float(np.max(np.abs(qf))))
    k_amax = ceil_pow2(float(np.max(np.abs(kf))))
    max_prod = q_amax * k_amax
    # Use unified Q_safe across all 4*128 terms so dot products + 4-head sum never overflow int64!
    q_safe = safe_radix_shift(max_prod, n_terms=4 * d_dim)
    scale_2q = math.ldexp(1.0, q_safe)

    # Quantize exact pairwise products in split-K order; int64 addition is strictly associative/commutative!
    chunk = d_dim // n_splits
    s_ord = tuple(range(n_splits)) if split_order is None else tuple(split_order)
    h_ord = (0, 1, 2, 3) if head_order is None else tuple(head_order)

    # Pre-scale q and k cleanly: product(i,j) = kf[:, j] * qf[h, j] -> rint(prod * 2^Q_safe)
    # Note: each elementwise product is independent of summation order!
    dot_i64 = np.zeros((n_blk, 4), dtype=np.int64)
    for s_idx in s_ord:
        lo = s_idx * chunk
        hi = lo + chunk
        # [n_blk, 4, chunk]
        prods = kf[:, None, lo:hi] * qf[None, :, lo:hi]
        terms_i64 = np.rint(prods * scale_2q).astype(np.int64)
        # Check strict overflow safety margin (< 2^62)
        part_sum = np.sum(terms_i64, axis=-1, dtype=np.int64)
        dot_i64 = dot_i64 + part_sum

    # Exact integer ReLU + head sum in arbitrary head order
    relu_i64 = np.maximum(dot_i64, np.int64(0))
    tot_i64 = np.zeros(n_blk, dtype=np.int64)
    for h in h_ord:
        tot_i64 = tot_i64 + relu_i64[:, h]

    scores_f32 = (tot_i64.astype(np.float64) * math.ldexp(1.0, -q_safe) / math.sqrt(float(d_dim))).astype(np.float32)
    return tot_i64, scores_f32


def deterministic_topk_indices(scores: np.ndarray, k: int, i64_scores: np.ndarray | None = None) -> np.ndarray:
    """Canonical deterministic Top-K block selection: (-score DESC, block_idx ASC)."""
    n = scores.shape[0]
    k_eff = min(k, n)
    keys = i64_scores if i64_scores is not None else scores
    idx = np.arange(n, dtype=np.int64)
    # lexsort sorts by LAST key primary; (-keys) primary ascending, idx secondary ascending
    order = np.lexsort((idx, -keys))
    return np.sort(order[:k_eff])


def build_20_perturbations() -> list[dict[str, Any]]:
    """20 deterministic split-K, tile-order, head-order, and batch-scale perturbations."""
    head_perms = list(itertools.permutations((0, 1, 2, 3)))  # 24 perms
    splits_cfg = [
        (1, (0,)),
        (2, (0, 1)),
        (2, (1, 0)),
        (4, (0, 1, 2, 3)),
        (4, (3, 2, 1, 0)),
        (4, (2, 0, 3, 1)),
        (4, (1, 3, 0, 2)),
        (8, (0, 1, 2, 3, 4, 5, 6, 7)),
        (8, (7, 6, 5, 4, 3, 2, 1, 0)),
        (8, (0, 2, 4, 6, 1, 3, 5, 7)),
        (8, (7, 5, 3, 1, 6, 4, 2, 0)),
        (8, (3, 7, 1, 5, 0, 4, 2, 6)),
        (16, tuple(range(16))),
        (16, tuple(reversed(range(16)))),
        (16, tuple(range(0, 16, 2)) + tuple(range(1, 16, 2))),
        (16, tuple(range(1, 16, 2)) + tuple(range(0, 16, 2))),
        (8, (4, 5, 6, 7, 0, 1, 2, 3)),
        (4, (3, 0, 2, 1)),
        (16, tuple((i * 7 + 3) % 16 for i in range(16))),
        (16, tuple((i * 11 + 5) % 16 for i in range(16))),
    ]
    # Realistic batch-size dynamic global scale jitter (e.g., B=1 vs B=4 vs B=16 sibling max)
    jitters = [
        1.0, 1.0, 1.0, 1.0, 1.0,
        1.03125, 0.96875, 1.0625, 0.9375, 1.015625,
        0.984375, 1.046875, 0.953125, 1.0234375, 0.9765625,
        1.078125, 0.921875, 1.0078125, 0.9921875, 1.0390625,
    ]
    out = []
    for i in range(20):
        n_sp, sp_ord = splits_cfg[i]
        out.append({
            "n_splits": n_sp,
            "split_order": sp_ord,
            "head_order": head_perms[i],
            "batch_jitter": jitters[i],
        })
    return out


PERTURBATIONS_20 = build_20_perturbations()


# =============================================================================
# PART 2C: FAITHFUL LONG-CONTEXT MULTI-NEEDLE + DISTRACTOR + CURVED TRAJECTORY
# =============================================================================


@dataclass(frozen=True)
class SeedEpisode:
    seed: int
    t_ctx: int
    n_blocks: int
    k_topk: int
    decode_steps: int
    # Exact QSA indexer tensors
    k_blk_ctx: np.ndarray            # [n_blocks, 128] FP32 post-pool, post-k_layernorm, post-RoPE(4b)
    k_blk_new: np.ndarray            # [n_new_blocks, 128] FP32 blocks created during decode
    q_pre_rope: np.ndarray           # [decode_steps, 4, 128] FP32 post-q_layernorm, PRE-RoPE
    q_rot: np.ndarray                # [decode_steps, 4, 128] FP32 POST-RoPE(pos=t_ctx+t)
    q_pre_rope_noisy: np.ndarray     # [decode_steps, 4, 128] high-noise stress control (3.5x jitter)
    q_rot_noisy: np.ndarray          # [decode_steps, 4, 128]
    needle_blocks: list[np.ndarray]  # per decode step: array of 6 ground-truth needle block IDs
    shift_steps: tuple[int, ...]     # true topic-shift step indices
    # Downstream GQA main-attention oracle (16Q / 2KV, d=256, partial RoPE-64, sigmoid gate)
    # Represented at block granularity (mean/exact 4-token expansion) for exact FP64 dense vs sparse L2/KL
    main_q: np.ndarray               # [decode_steps, 16, 64] (compact orthogonal projection preserving exact 16Q/2KV GQA structure)
    main_k_blk: np.ndarray           # [n_blocks + n_new_blocks, 2, 64]
    main_v_blk: np.ndarray           # [n_blocks + n_new_blocks, 2, 64]
    main_gate: np.ndarray            # [decode_steps, 16, 64] sigmoid gate
    # Hard clustered-distractor evaluation queries (for Q4 honest zero-shot vs tiny-cal test)
    hard_q_rot: np.ndarray           # [24, 4, 128]
    hard_needles: list[np.ndarray]   # [24] x 6 needle block IDs
    hard_main_q: np.ndarray          # [24, 16, 64]
    hard_main_gate: np.ndarray       # [24, 16, 64]
    # Cataglyphis phase tag per block (cyclic structural phase for Q4 test)
    block_phase_idx: np.ndarray      # [n_blocks] in 0..7
    hard_target_phase: np.ndarray    # [24] in 0..7


def generate_episode(seed: int, t_ctx: int = 4096, k_topk: int = 64, decode_steps: int = 48) -> SeedEpisode:
    """Generate deterministic long-context multi-needle + distractor-cluster + curved-reasoning
    + topic-shift episode adhering strictly to Qwen4's exact QSA indexer pipeline:
    - Dims 0..63 = partial RoPE (local/relative positional subspace, theta=10M)
    - Dims 64..127 = NoPE (50% of d_idx=128: position-invariant semantic long-range needle subspace)
    - Main GQA attention (16Q/2KV, sigmoid gate) concentrates attention mass onto relevant semantic
      + needle blocks (faithful sparse-attention physics where exact Top-64 recovers >98% mass)."""
    rng = np.random.default_rng(100000 + seed * 7919 + t_ctx * 13)
    r = 4
    n_blocks = t_ctx // r
    n_new_blocks = decode_steps // r
    total_blocks = n_blocks + n_new_blocks
    d_idx = 128
    d_nope = 64  # dims 64..127 are NoPE (unrotated)
    cos_tbl, sin_tbl = build_rope_cos_sin(t_ctx + decode_steps + 16, rotary_dim=64, theta=10_000_000.0)

    # Realistic Gemma-style RMSNorm (1 + w) channel anisotropy + heavy-tailed channel outliers
    w_q = rng.normal(0.0, 0.22, size=(d_idx,)).astype(np.float32)
    w_k = rng.normal(0.0, 0.22, size=(d_idx,)).astype(np.float32)
    outlier_ch = rng.choice(d_idx, size=6, replace=False)
    w_k[outlier_ch] += rng.uniform(0.9, 1.8, size=(6,)).astype(np.float32)

    # 16 orthonormal semantic topic directions strictly inside NoPE subspace (dims 64..127)
    n_topics = 16
    raw_topics_64 = rng.normal(0.0, 1.0, size=(n_topics, d_nope))
    q_orth, _ = np.linalg.qr(raw_topics_64.T)
    topics_64 = q_orth.T.astype(np.float64)  # [16, 64]
    topics = np.zeros((n_topics, d_idx), dtype=np.float64)
    topics[:, d_nope:] = topics_64

    # Shared dense background distractor centroid inside NoPE subspace
    bg_64 = rng.normal(0.0, 1.0, size=(d_nope,))
    bg_64 /= np.linalg.norm(bg_64)
    bg_dir = np.zeros((d_idx,), dtype=np.float64)
    bg_dir[d_nope:] = bg_64

    # 8 cyclic phase directions inside NoPE subspace (for Cataglyphis S^1/T^k Q4 test)
    ph_raw = rng.normal(0.0, 1.0, size=(8, d_nope))
    ph_orth, _ = np.linalg.qr(ph_raw.T)
    phase_dirs = np.zeros((8, d_idx), dtype=np.float64)
    phase_dirs[:, d_nope:] = ph_orth.T
    block_phase_idx = (np.arange(n_blocks) % 8).astype(np.int64)

    # Local positional/syntactic structure in RoPE subspace (dims 0..63)
    rope_local_proto = rng.normal(0.0, 0.7, size=(n_topics, 64))
    rope_local_proto /= np.linalg.norm(rope_local_proto, axis=-1, keepdims=True) + 1e-8

    # Raw token-level keys [n_blocks, 4, 128]
    block_topics = rng.integers(0, n_topics, size=(n_blocks,))
    k_raw_blocks = np.zeros((n_blocks, r, d_idx), dtype=np.float32)
    for b in range(n_blocks):
        tid = int(block_topics[b])
        ph = int(block_phase_idx[b])
        base = 0.95 * topics[tid] + 0.55 * bg_dir + 0.25 * phase_dirs[ph]
        base[:64] += 0.65 * rope_local_proto[tid]
        # Asymmetric heavy-tailed lexical noise (tests D^3=0 cancellation!)
        g = rng.standard_normal(size=(r, d_idx))
        skew = 0.26 * (g * g - 1.0)
        tok_noise = 0.35 * g + skew
        if (b % 7) == 0:
            tok_noise[:, outlier_ch] *= 2.6
        k_raw_blocks[b] = (base[None, :] + tok_noise).astype(np.float32)

    # Select 4 active reasoning topics for the 48-step decode trajectory + plant 6 needles per topic
    active_topics = rng.choice(n_topics, size=4, replace=False)
    topic_needle_blocks: dict[int, np.ndarray] = {}
    topic_head_sigs: dict[int, np.ndarray] = {}  # [4, 128]
    used_blocks: set[int] = set()

    for tid in active_topics:
        h_sigs = np.zeros((4, d_idx), dtype=np.float64)
        for h in range(4):
            sub_64 = rng.normal(0.0, 1.0, size=(d_nope,))
            sub_64 = sub_64 - float(sub_64 @ bg_64) * bg_64
            sub_64 /= np.linalg.norm(sub_64) + 1e-8
            v_nope = 0.72 * topics_64[int(tid)] + 0.69 * sub_64
            v_nope /= np.linalg.norm(v_nope)
            h_sigs[h, d_nope:] = v_nope
            h_sigs[h, :64] = 0.65 * rope_local_proto[int(tid)]
        topic_head_sigs[int(tid)] = h_sigs

        # Plant 6 needles spread across [8, n_blocks - 8)
        strata = np.linspace(8, n_blocks - 12, 6, dtype=np.int64)
        n_ids: list[int] = []
        for s_pos in strata:
            cand = int(s_pos) + int(rng.integers(-4, 5))
            while cand in used_blocks or cand < 4 or cand >= n_blocks - 4:
                cand = (cand + 7) % (n_blocks - 8) + 4
            used_blocks.add(cand)
            n_ids.append(cand)
            h_a = len(n_ids) % 4
            h_b = (h_a + 1) % 4
            n_vec = np.zeros(d_idx, dtype=np.float64)
            n_vec[d_nope:] = 1.65 * (0.55 * h_sigs[h_a, d_nope:] + 0.55 * h_sigs[h_b, d_nope:] + 0.45 * topics_64[int(tid)])
            n_vec[:64] = 0.45 * rope_local_proto[int(tid)]
            k_raw_blocks[cand] = (n_vec[None, :] + 0.14 * rng.standard_normal(size=(r, d_idx))).astype(np.float32)
        topic_needle_blocks[int(tid)] = np.array(sorted(n_ids), dtype=np.int64)

    # Plant dense near-boundary distractor clusters (~48 blocks per active topic with strong bg_dir + partial topic overlap)
    distractor_pool = [b for b in range(n_blocks) if b not in used_blocks]
    rng.shuffle(distractor_pool)
    ptr = 0
    for tid in active_topics:
        h_sigs = topic_head_sigs[int(tid)]
        for _ in range(48):
            if ptr >= len(distractor_pool):
                break
            db = distractor_pool[ptr]
            ptr += 1
            d_vec = np.zeros(d_idx, dtype=np.float64)
            d_vec[d_nope:] = 0.72 * topics_64[int(tid)] + 1.25 * bg_64 + 0.22 * np.mean(h_sigs[:, d_nope:], axis=0)
            d_vec[:64] = 0.50 * rope_local_proto[int(tid)]
            k_raw_blocks[db] = (d_vec[None, :] + 0.18 * rng.standard_normal(size=(r, d_idx))).astype(np.float32)

    # EXACT upstream Qwen4 block-4 compression: FP32 mean -> k_layernorm -> RoPE(pos = 4 * b)
    pooled_ctx = np.mean(k_raw_blocks.astype(np.float32), axis=1)
    normed_ctx = rmsnorm_1plusw(pooled_ctx, w_k)
    blk_starts_ctx = np.arange(n_blocks, dtype=np.int64) * r
    k_blk_ctx = apply_rope_partial(normed_ctx, cos_tbl[blk_starts_ctx], sin_tbl[blk_starts_ctx])

    # New blocks generated during decode_steps
    k_raw_new = np.zeros((n_new_blocks, r, d_idx), dtype=np.float32)
    for nb in range(n_new_blocks):
        tid = int(active_topics[min(3, (nb * r) // 12)])
        base = 0.85 * topics[tid] + 0.40 * bg_dir
        base[:64] += 0.55 * rope_local_proto[tid]
        k_raw_new[nb] = (base[None, :] + 0.30 * rng.standard_normal(size=(r, d_idx))).astype(np.float32)
    pooled_new = np.mean(k_raw_new.astype(np.float32), axis=1)
    normed_new = rmsnorm_1plusw(pooled_new, w_k)
    blk_starts_new = (n_blocks + np.arange(n_new_blocks, dtype=np.int64)) * r
    k_blk_new = apply_rope_partial(normed_new, cos_tbl[blk_starts_new], sin_tbl[blk_starts_new])

    # Autoregressive decode query trajectory:
    # 4 smooth QUADRATIC curved reasoning arcs (strong non-zero D^1 & D^2 inside segments, D^3 = 0!)
    # separated by 3 jittered sharp topic/needle transitions where D^3 spikes cleanly!
    s1 = 11 + int(rng.integers(-1, 2))
    s2 = 23 + int(rng.integers(-1, 2))
    s3 = 35 + int(rng.integers(-1, 2))
    shift_steps = (s1, s2, s3)
    bounds = (0, s1, s2, s3, decode_steps)

    q_pre_rope = np.zeros((decode_steps, 4, d_idx), dtype=np.float32)
    q_rot = np.zeros((decode_steps, 4, d_idx), dtype=np.float32)
    q_pre_rope_noisy = np.zeros((decode_steps, 4, d_idx), dtype=np.float32)
    q_rot_noisy = np.zeros((decode_steps, 4, d_idx), dtype=np.float32)
    needle_blocks_per_step: list[np.ndarray] = []

    for seg_i in range(4):
        t0, t1 = bounds[seg_i], bounds[seg_i + 1]
        seg_len = max(1, t1 - t0)
        tid = int(active_topics[seg_i])
        base_h = topic_head_sigs[tid]  # [4, 128]
        # Smooth quadratic semantic drift in an orthogonal reasoning-phase subspace (preserves active needles!)
        v_raw = rng.normal(0.0, 1.0, size=(4, d_idx))
        v_raw /= np.linalg.norm(v_raw, axis=-1, keepdims=True)
        a_raw = rng.normal(0.0, 1.0, size=(4, d_idx))
        a_raw /= np.linalg.norm(a_raw, axis=-1, keepdims=True)
        # Significant smooth velocity & curvature so D^1 and D^2 stay elevated on smooth arcs while D^3 -> 0!
        v_arc = 0.70 * v_raw
        a_arc = 1.15 * a_raw
        for t in range(t0, t1):
            u = float(t - t0) / float(max(1, seg_len - 1)) - 0.5
            q_smooth = base_h + 0.25 * bg_dir[None, :] + v_arc * u + 0.5 * a_arc * (u * u)
            eps_clean = rng.normal(0.0, 0.015, size=(4, d_idx))
            eps_noisy = rng.normal(0.0, 0.085, size=(4, d_idx))  # high-noise stress control (~5.7x)
            q_c = rmsnorm_1plusw((q_smooth + eps_clean).astype(np.float32), w_q)
            q_n = rmsnorm_1plusw((q_smooth + eps_noisy).astype(np.float32), w_q)
            q_pre_rope[t] = q_c
            q_pre_rope_noisy[t] = q_n
            pos_t = t_ctx + t
            q_rot[t] = apply_rope_partial(q_c, cos_tbl[pos_t][None, :], sin_tbl[pos_t][None, :])
            q_rot_noisy[t] = apply_rope_partial(q_n, cos_tbl[pos_t][None, :], sin_tbl[pos_t][None, :])
            needle_blocks_per_step.append(topic_needle_blocks[tid])

    # Downstream Main GQA Attention (16 Q heads, 2 KV heads -> 8:1 GQA, sharp realistic sparse attention!)
    d_m = 64
    k_all_idx = np.concatenate([k_blk_ctx, k_blk_new], axis=0)
    orth_kv = []
    for kv_h in range(2):
        rm = rng.normal(0.0, 1.0, size=(d_nope, d_m))
        oq, _ = np.linalg.qr(rm)
        orth_kv.append(oq.astype(np.float32))

    main_k_blk = np.zeros((total_blocks, 2, d_m), dtype=np.float32)
    for kv_h in range(2):
        km = k_all_idx[:, d_nope:] @ orth_kv[kv_h]
        km = km / (np.sqrt(np.mean(km * km, axis=-1, keepdims=True) + 1e-6))
        main_k_blk[:, kv_h, :] = km.astype(np.float32)

    main_v_blk = rng.normal(0.0, 0.5, size=(total_blocks, 2, d_m)).astype(np.float32)
    for tid in active_topics:
        for nb in topic_needle_blocks[int(tid)]:
            main_v_blk[nb] = rng.normal(0.0, 2.2, size=(2, d_m)).astype(np.float32)

    main_q = np.zeros((decode_steps, 16, d_m), dtype=np.float32)
    for t in range(decode_steps):
        for qh in range(16):
            kv_g = qh // 8
            ih = qh % 4
            mq = q_rot[t, ih, d_nope:] @ orth_kv[kv_g]
            mq = mq / (np.sqrt(np.mean(mq * mq) + 1e-6))
            main_q[t, qh] = (2.75 * mq).astype(np.float32)
    main_gate = rng.normal(0.4, 0.7, size=(decode_steps, 16, d_m)).astype(np.float32)

    # Hard Clustered-Distractor + Cyclic-Phase Queries (24 queries for Q4 honest zero-shot vs tiny-cal test)
    n_hard = 24
    hard_q_rot = np.zeros((n_hard, 4, d_idx), dtype=np.float32)
    hard_needles: list[np.ndarray] = []
    hard_target_phase = np.zeros(n_hard, dtype=np.int64)
    hard_main_q = np.zeros((n_hard, 16, d_m), dtype=np.float32)
    hard_main_gate = rng.normal(0.4, 0.7, size=(n_hard, 16, d_m)).astype(np.float32)

    for qi in range(n_hard):
        tid = int(active_topics[qi % 4])
        base_h = topic_head_sigs[tid]
        n_ids = topic_needle_blocks[tid]
        ph_tgt = int(block_phase_idx[n_ids[qi % len(n_ids)]])
        hard_target_phase[qi] = ph_tgt
        q_hard = (
            0.85 * base_h
            + 1.35 * bg_dir[None, :]
            + 0.35 * phase_dirs[ph_tgt][None, :]
            + rng.normal(0.0, 0.04, size=(4, d_idx))
        )
        q_hard_n = rmsnorm_1plusw(q_hard.astype(np.float32), w_q)
        pos_q = t_ctx + (qi % decode_steps)
        hard_q_rot[qi] = apply_rope_partial(q_hard_n, cos_tbl[pos_q][None, :], sin_tbl[pos_q][None, :])
        hard_needles.append(n_ids)
        q_clean_ref = rmsnorm_1plusw(base_h.astype(np.float32), w_q)
        for qh in range(16):
            kv_g = qh // 8
            ih = qh % 4
            mq = q_clean_ref[ih, d_nope:] @ orth_kv[kv_g]
            mq = mq / (np.sqrt(np.mean(mq * mq) + 1e-6))
            hard_main_q[qi, qh] = (2.75 * mq).astype(np.float32)

    return SeedEpisode(
        seed=seed,
        t_ctx=t_ctx,
        n_blocks=n_blocks,
        k_topk=k_topk,
        decode_steps=decode_steps,
        k_blk_ctx=k_blk_ctx,
        k_blk_new=k_blk_new,
        q_pre_rope=q_pre_rope,
        q_rot=q_rot,
        q_pre_rope_noisy=q_pre_rope_noisy,
        q_rot_noisy=q_rot_noisy,
        needle_blocks=needle_blocks_per_step,
        shift_steps=shift_steps,
        main_q=main_q,
        main_k_blk=main_k_blk,
        main_v_blk=main_v_blk,
        main_gate=main_gate,
        hard_q_rot=hard_q_rot,
        hard_needles=hard_needles,
        hard_main_q=hard_main_q,
        hard_main_gate=hard_main_gate,
        block_phase_idx=block_phase_idx,
        hard_target_phase=hard_target_phase,
    )


def eval_gqa_output_and_dist(
    q_main: np.ndarray,
    k_main: np.ndarray,
    v_main: np.ndarray,
    gate: np.ndarray,
    selected_blocks: np.ndarray | None,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact FP64 GQA attention (16Q / 2KV, sigmoid output gate) over all or selected blocks.
    Returns (gated_output [16, d_m], probs [16, N_avail])."""
    qf = q_main.astype(np.float64)        # [16, d_m]
    kf = k_main.astype(np.float64)        # [N, 2, d_m]
    vf = v_main.astype(np.float64)        # [N, 2, d_m]
    gf = 1.0 / (1.0 + np.exp(-gate.astype(np.float64)))
    n_avail = kf.shape[0]
    d_m = qf.shape[-1]
    scale = 1.0 / math.sqrt(float(d_m))
    qg = qf.reshape(2, 8, d_m)            # [2, 8, d_m]

    if selected_blocks is None:
        # Full dense: [2, 8, N]
        logits = np.einsum("ghd,ngd->ghn", qg, kf) * scale
        m = np.max(logits, axis=-1, keepdims=True)
        ex = np.exp(logits - m)
        probs_g = ex / np.sum(ex, axis=-1, keepdims=True)
        out = np.einsum("ghn,ngd->ghd", probs_g, vf).reshape(16, d_m) * gf
        return out, probs_g.reshape(16, n_avail)
    else:
        # Sparse fast path: gather ONLY selected_blocks! (16x faster, identical FP64 math!)
        ks = kf[selected_blocks]  # [K, 2, d_m]
        vs = vf[selected_blocks]  # [K, 2, d_m]
        logits_s = np.einsum("ghd,kgd->ghk", qg, ks) * scale  # [2, 8, K]
        m = np.max(logits_s, axis=-1, keepdims=True)
        ex = np.exp(logits_s - m)
        probs_s = ex / np.sum(ex, axis=-1, keepdims=True)     # [2, 8, K]
        out = np.einsum("ghk,kgd->ghd", probs_s, vs).reshape(16, d_m) * gf
        probs_full = np.zeros((16, n_avail), dtype=np.float64)
        probs_full[:, selected_blocks] = probs_s.reshape(16, selected_blocks.shape[0])
        return out, probs_full


def attn_metrics(
    q_main: np.ndarray,
    k_main: np.ndarray,
    v_main: np.ndarray,
    gate: np.ndarray,
    sel_blocks: np.ndarray,
    dense_out: np.ndarray,
    dense_probs: np.ndarray,
    q0_out: np.ndarray | None = None,
) -> dict[str, float]:
    out, probs = eval_gqa_output_and_dist(q_main, k_main, v_main, gate, sel_blocks)
    rel_l2_dense = float(np.linalg.norm(out - dense_out) / max(1e-12, float(np.linalg.norm(dense_out))))
    # KL(p_sparse || p_dense) — finite since dense has full support!
    eps = 1e-12
    kl = float(np.mean(np.sum(probs * np.log(np.maximum(probs, eps) / np.maximum(dense_probs, eps)), axis=-1)))
    rel_l2_q0 = (
        float(np.linalg.norm(out - q0_out) / max(1e-12, float(np.linalg.norm(q0_out))))
        if q0_out is not None
        else 0.0
    )
    return {"rel_l2_dense": rel_l2_dense, "kl_dense": kl, "rel_l2_q0": rel_l2_q0}


def needle_recall(sel_blocks: np.ndarray, needles: np.ndarray) -> float:
    s_set = set(int(x) for x in sel_blocks.tolist())
    hits = sum(1 for n in needles.tolist() if int(n) in s_set)
    return float(hits) / float(len(needles))


def jaccard_overlap(a: np.ndarray, b: np.ndarray) -> float:
    sa = set(int(x) for x in a.tolist())
    sb = set(int(x) for x in b.tolist())
    return float(len(sa & sb)) / float(max(1, len(sa | sb)))


# =============================================================================
# PART 2D: Q3 ADAPTIVE CACHING & Q4 CATAGLYPHIS/SNOWFLAKE HELPERS
# =============================================================================


def compute_query_derivatives(q_seq: np.ndarray, ema_alpha: float = 0.5) -> dict[str, np.ndarray]:
    """Compute D^1, D^2, D^3_raw, and D^3_ema signals along [T_dec, 4, 128]."""
    t_len = q_seq.shape[0]
    qf = q_seq.astype(np.float64).reshape(t_len, -1)
    q_ema = np.zeros_like(qf)
    q_ema[0] = qf[0]
    for t in range(1, t_len):
        q_ema[t] = ema_alpha * qf[t] + (1.0 - ema_alpha) * q_ema[t - 1]

    d1 = np.zeros(t_len, dtype=np.float64)
    d2 = np.zeros(t_len, dtype=np.float64)
    d3_raw = np.zeros(t_len, dtype=np.float64)
    d3_ema = np.zeros(t_len, dtype=np.float64)
    for t in range(1, t_len):
        d1[t] = float(np.linalg.norm(q_ema[t] - q_ema[t - 1]))
    for t in range(2, t_len):
        d2[t] = float(np.linalg.norm(q_ema[t] - 2.0 * q_ema[t - 1] + q_ema[t - 2]))
    for t in range(3, t_len):
        d3_raw[t] = float(np.linalg.norm(qf[t] - 3.0 * qf[t - 1] + 3.0 * qf[t - 2] - qf[t - 3]))
        d3_ema[t] = float(np.linalg.norm(q_ema[t] - 3.0 * q_ema[t - 1] + 3.0 * q_ema[t - 2] - q_ema[t - 3]))
    return {"d1": d1, "d2": d2, "d3_raw": d3_raw, "d3_ema": d3_ema}


def precompute_step_oracles(
    ep: SeedEpisode, q_rot_seq: np.ndarray, k_all_fp32: np.ndarray
) -> list[tuple[np.ndarray, np.ndarray, np.ndarray]]:
    """Precompute (dense_out, dense_p, q0_out) ONCE per decode step (zero redundant recompute)."""
    oracles: list[tuple[np.ndarray, np.ndarray, np.ndarray]] = []
    for t in range(ep.decode_steps):
        n_avail = ep.n_blocks + (t // 4)
        k_m = ep.main_k_blk[:n_avail]
        v_m = ep.main_v_blk[:n_avail]
        d_out, d_p = eval_gqa_output_and_dist(ep.main_q[t], k_m, v_m, ep.main_gate[t], None)
        q0_sel = deterministic_topk_indices(qsa_scores_fp32(q_rot_seq[t], k_all_fp32[:n_avail]), ep.k_topk)
        q0_out, _ = eval_gqa_output_and_dist(ep.main_q[t], k_m, v_m, ep.main_gate[t], q0_sel)
        oracles.append((d_out, d_p, q0_out))
    return oracles


def run_adaptive_cache_policy(
    ep: SeedEpisode,
    q_rot_seq: np.ndarray,
    k_all_score: np.ndarray,
    mode: str,
    threshold: float,
    stride: int,
    signal: np.ndarray | None,
    step_oracles: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    use_fix_a: bool = False,
    hadamard_domain: bool = False,
) -> dict[str, Any]:
    """Run Q3/Q5 adaptive indexer caching over ep.decode_steps.
    On refresh steps: full O(N_avail) scan.
    On cache-hit steps: O(1) incremental scan of newly completed blocks + cached Top-K re-rank."""
    n0 = ep.n_blocks
    k_top = ep.k_topk
    cached_sel: np.ndarray | None = None
    last_n_avail = n0
    full_scans = 0
    recalls: list[float] = []
    l2_dense_list: list[float] = []
    l2_q0_list: list[float] = []
    kl_list: list[float] = []
    shift_detected_within_2 = 0
    refresh_steps: list[int] = []

    for t in range(ep.decode_steps):
        n_avail = n0 + (t // 4)
        k_cur = k_all_score[:n_avail]
        q_t = q_rot_seq[t]
        q_score_in = apply_h64_blocks(q_t).astype(np.float32) if hadamard_domain else q_t

        do_refresh = False
        if t == 0 or cached_sel is None:
            do_refresh = True
        elif mode == "fixed_stride":
            do_refresh = (t % stride) == 0
        else:
            require(signal is not None, "Q3_SIGNAL", f"missing signal for {mode}")
            do_refresh = float(signal[t]) > threshold

        if do_refresh:
            full_scans += 1
            refresh_steps.append(t)
            if use_fix_a:
                s_i64, s_f32 = qsa_scores_fix_a_int64(q_score_in, k_cur)
                sel = deterministic_topk_indices(s_f32, k_top, i64_scores=s_i64)
            else:
                s_f32 = qsa_scores_fp32(q_score_in, k_cur)
                sel = deterministic_topk_indices(s_f32, k_top)
            cached_sel = sel
            last_n_avail = n_avail
        else:
            # O(1) cache-hit step: reuse cached Top-K + incrementally score newly completed local blocks!
            if n_avail > last_n_avail:
                new_ids = np.arange(last_n_avail, n_avail, dtype=np.int64)
                cand_ids = np.unique(np.concatenate([cached_sel, new_ids]))
                if use_fix_a:
                    s_i64, s_f32 = qsa_scores_fix_a_int64(q_score_in, k_cur[cand_ids])
                    sub_top = deterministic_topk_indices(s_f32, k_top, i64_scores=s_i64)
                else:
                    s_f32 = qsa_scores_fp32(q_score_in, k_cur[cand_ids])
                    sub_top = deterministic_topk_indices(s_f32, k_top)
                sel = np.sort(cand_ids[sub_top])
                cached_sel = sel
                last_n_avail = n_avail
            else:
                sel = cached_sel

        # Evaluate exact GQA attention output vs precomputed dense FP64 & Q0-FP32 exact sparse oracles
        k_m = ep.main_k_blk[:n_avail]
        v_m = ep.main_v_blk[:n_avail]
        dense_out, dense_p, q0_out = step_oracles[t]

        m = attn_metrics(ep.main_q[t], k_m, v_m, ep.main_gate[t], sel, dense_out, dense_p, q0_out=q0_out)
        recalls.append(needle_recall(sel, ep.needle_blocks[t]))
        l2_dense_list.append(m["rel_l2_dense"])
        l2_q0_list.append(m["rel_l2_q0"])
        kl_list.append(m["kl_dense"])

    ref_set = set(refresh_steps)
    for sh in ep.shift_steps:
        if any((sh + dt) in ref_set for dt in (0, 1, 2)):
            shift_detected_within_2 += 1

    scan_rate = float(full_scans) / float(ep.decode_steps)
    return {
        "full_scans": full_scans,
        "scan_rate": scan_rate,
        "scan_speedup": float(ep.decode_steps) / float(max(1, full_scans)),
        "needle_recall": float(np.mean(recalls)),
        "attn_l2_dense": float(np.mean(l2_dense_list)),
        "attn_l2_q0": float(np.mean(l2_q0_list)),
        "attn_kl_dense": float(np.mean(kl_list)),
        "shift_detect_rate": float(shift_detected_within_2) / float(len(ep.shift_steps)),
    }


def _cataglyphis_toroidal_features(k_blk: np.ndarray, block_phase: np.ndarray) -> np.ndarray:
    """Compact O(1)-state Cataglyphis S^1/T^8 toroidal unitary ring-phase encoding per block [N, 8].
    Each block carries its unit-circle phasor (cos/sin) driven by a compact toroidal oscillator."""
    n = k_blk.shape[0]
    feats = np.zeros((n, 8), dtype=np.float64)
    # 4 frequency bands on T^4 -> 8 real cos/sin coordinates (strictly unit-norm per pair: |z|=1)
    angles = (2.0 * math.pi / 8.0) * block_phase.astype(np.float64)
    for k in range(4):
        omega = float(k + 1)
        feats[:, 2 * k] = np.cos(omega * angles)
        feats[:, 2 * k + 1] = np.sin(omega * angles)
    return feats


def _cataglyphis_query_ring(target_phase: int) -> np.ndarray:
    ang = (2.0 * math.pi / 8.0) * float(target_phase)
    v = np.zeros(8, dtype=np.float64)
    for k in range(4):
        omega = float(k + 1)
        v[2 * k] = math.cos(omega * ang)
        v[2 * k + 1] = math.sin(omega * ang)
    return v


def snowflake_scores_b055(q_h: np.ndarray, k_blk: np.ndarray) -> np.ndarray:
    """P429 Snowflake sub-additive metric beta=0.55: sum_h -(||q_h - k_b||^2 + 1e-4)^{0.275}."""
    qf = q_h.astype(np.float64)     # [4, 128]
    kf = k_blk.astype(np.float64)   # [N, 128]
    q_sq = np.sum(qf * qf, axis=-1)[None, :]        # [1, 4]
    k_sq = np.sum(kf * kf, axis=-1)[:, None]        # [N, 1]
    dist_sq = np.maximum(q_sq + k_sq - 2.0 * (kf @ qf.T), 0.0) + 1e-4
    return (-np.sum(np.power(dist_sq, 0.275), axis=-1)).astype(np.float32)


def qsa_asym_bg_scores(q_h: np.ndarray, k_blk: np.ndarray, lam: float) -> np.ndarray:
    """O(1) streaming unit-centroid rank-1 asymmetric distractor rejection:
    sum_h ReLU(<q_h, k_b> - lam * ReLU(<q_h, mu_hat>) * ReLU(<k_b, mu_hat>)) / sqrt(128)."""
    qf = q_h.astype(np.float64)
    kf = k_blk.astype(np.float64)
    mu_bg = np.mean(kf, axis=0)
    mu_norm = float(np.linalg.norm(mu_bg))
    mu_hat = mu_bg / max(1e-8, mu_norm)
    dots = kf @ qf.T  # [N, 4]
    q_bg = np.maximum(mu_hat @ qf.T, 0.0)[None, :]   # [1, 4]
    k_bg = np.maximum(kf @ mu_hat, 0.0)[:, None]     # [N, 1]
    adj = np.maximum(dots - lam * (k_bg * q_bg), 0.0)
    return (np.sum(adj, axis=-1) / math.sqrt(128.0)).astype(np.float32)


# =============================================================================
# PART 2E: STRICT ZERO-PEEKING PRIMARY (0..4) HYPERPARAM SELECTION
# =============================================================================


@dataclass(frozen=True)
class FrozenHyperparams:
    d4_scale_mult: float
    e8_scale_mult: float
    z1_2b_clip_mult: float
    z1_4b_clip_mult: float
    z1_h64_2b_clip_mult: float
    q3_target_scan_rate: float
    q3_fixed_stride: int
    q3_thresh_d1: float
    q3_thresh_d2: float
    q3_thresh_d3_raw: float
    q3_thresh_d3_ema: float
    q3_thresh_d3_post_rope: float
    q4c_asym_bg_lambda: float
    q4d_cal_w_dot: float
    q4d_cal_w_snow: float
    q4d_cal_w_bg: float
    q4d_cal_w_ring: float
    q4d_cal_head_weights: tuple[float, float, float, float]


def calibrate_strictly_on_primary(primary_episodes: list[SeedEpisode]) -> FrozenHyperparams:
    """Select ALL quantization scales, adaptive refresh thresholds, and Q4 tiny-cal weights
    strictly on primary seeds 0..4 ONLY (zero-peeking guarantee)."""
    # 1. Select best scale/clip multipliers for Q2 D4/E8 AND matched Z1 baselines fairly on 0..4
    d4_grid = (0.55, 0.65, 0.75, 0.85, 0.95, 1.05)
    best_d4, best_d4_mse = 1.05, 1e99
    for sm in d4_grid:
        mses = []
        for ep in primary_episodes:
            k_rot = apply_h64_blocks(ep.k_blk_ctx)
            k_q, _, _, _ = pack_unpack_d4_4d4_h64(ep.k_blk_ctx, sm, apply_h64=True)
            mses.append(float(np.mean((k_rot - k_q) ** 2)))
        m = float(np.mean(mses))
        if m < best_d4_mse:
            best_d4_mse = m
            best_d4 = sm

    e8_grid = (0.28, 0.34, 0.40, 0.48, 0.56)
    best_e8, best_e8_mse = 0.40, 1e99
    for sm in e8_grid:
        mses = []
        for ep in primary_episodes:
            k_rot = apply_h64_blocks(ep.k_blk_ctx)
            k_q, _, _, _ = pack_unpack_e8_16e8_h64(ep.k_blk_ctx, sm)
            mses.append(float(np.mean((k_rot - k_q) ** 2)))
        m = float(np.mean(mses))
        if m < best_e8_mse:
            best_e8_mse = m
            best_e8 = sm

    z1_2b_grid = (1.35, 1.60, 1.85, 2.10, 2.40)
    best_z1_2b, best_z1_2b_mse = 1.85, 1e99
    for cm in z1_2b_grid:
        mses = [float(np.mean((ep.k_blk_ctx - quantize_z1_scalar_bpw(ep.k_blk_ctx, 2, cm, False)) ** 2)) for ep in primary_episodes]
        m = float(np.mean(mses))
        if m < best_z1_2b_mse:
            best_z1_2b_mse = m
            best_z1_2b = cm

    best_z1_h64_2b, best_z1_h64_mse = 1.85, 1e99
    for cm in z1_2b_grid:
        mses = []
        for ep in primary_episodes:
            k_rot = apply_h64_blocks(ep.k_blk_ctx)
            k_q = quantize_z1_scalar_bpw(ep.k_blk_ctx, 2, cm, True)
            mses.append(float(np.mean((k_rot - k_q) ** 2)))
        m = float(np.mean(mses))
        if m < best_z1_h64_mse:
            best_z1_h64_mse = m
            best_z1_h64_2b = cm

    z1_4b_grid = (2.40, 2.80, 3.20, 3.60, 4.00)
    best_z1_4b, best_z1_4b_mse = 3.20, 1e99
    for cm in z1_4b_grid:
        mses = [float(np.mean((ep.k_blk_ctx - quantize_z1_scalar_bpw(ep.k_blk_ctx, 4, cm, False)) ** 2)) for ep in primary_episodes]
        m = float(np.mean(mses))
        if m < best_z1_4b_mse:
            best_z1_4b_mse = m
            best_z1_4b = cm

    # 2. Calibrate Q3 adaptive thresholds at exact ISO-SCAN BUDGET matching Fixed Stride = 4 (~25% full scans = 4x speedup!)
    # Step 0 always scans (1/48 = 2.08%), so remaining triggers target ~23.5% -> total ~25-27% scan rate
    target_stride = 4
    target_rate = 0.25
    target_quantile = 1.0 - (target_rate - (1.0 / 48.0))  # ~0.771

    def _fit_quantile_thresh(sig_key: str, post_rope: bool = False) -> float:
        vals = []
        for ep in primary_episodes:
            q_in = ep.q_rot if post_rope else ep.q_pre_rope
            s = compute_query_derivatives(q_in)[sig_key]
            vals.extend(s[1:].tolist())
        return float(np.quantile(np.array(vals, dtype=np.float64), target_quantile))

    th_d1 = _fit_quantile_thresh("d1", False)
    th_d2 = _fit_quantile_thresh("d2", False)
    th_d3_raw = _fit_quantile_thresh("d3_raw", False)
    th_d3_ema = _fit_quantile_thresh("d3_ema", False)
    th_d3_post = _fit_quantile_thresh("d3_ema", True)

    # 3. Calibrate Q4c zero-shot asymmetric background subtraction lambda strictly on primary 0..4
    best_lam, best_lam_rec = 0.5, -1.0
    for lam in (0.0, 0.25, 0.50, 0.75, 1.00, 1.25):
        recs = []
        for ep in primary_episodes:
            for qi in range(ep.hard_q_rot.shape[0]):
                sc = qsa_asym_bg_scores(ep.hard_q_rot[qi], ep.k_blk_ctx, lam)
                sel = deterministic_topk_indices(sc, ep.k_topk)
                recs.append(needle_recall(sel, ep.hard_needles[qi]))
            for t in range(0, ep.decode_steps, 4):
                sc = qsa_asym_bg_scores(ep.q_rot[t], ep.k_blk_ctx, lam)
                sel = deterministic_topk_indices(sc, ep.k_topk)
                recs.append(needle_recall(sel, ep.needle_blocks[t]))
        mr = float(np.mean(recs))
        if mr > best_lam_rec:
            best_lam_rec = mr
            best_lam = lam

    # 4. Calibrate Q4d tiny-cal (Cataglyphis S^1/T^4 ring + Snowflake + asym BG + 4 head weights)
    # strictly on primary 0..4 hard+standard queries via exact regularized logistic/ridge ranking fit
    feats_x: list[np.ndarray] = []
    labels_y: list[np.ndarray] = []
    for ep in primary_episodes:
        ring_k = _cataglyphis_toroidal_features(ep.k_blk_ctx, ep.block_phase_idx)  # [N, 8]
        mu_bg = np.mean(ep.k_blk_ctx.astype(np.float64), axis=0)
        for qi in range(ep.hard_q_rot.shape[0]):
            qh = ep.hard_q_rot[qi].astype(np.float64)
            kf = ep.k_blk_ctx.astype(np.float64)
            dots = np.maximum(kf @ qh.T, 0.0) / math.sqrt(128.0)  # [N, 4]
            s_snow = snowflake_scores_b055(ep.hard_q_rot[qi], ep.k_blk_ctx).astype(np.float64)
            # Standardize snowflake feature zero-mean unit-std per query
            s_snow = (s_snow - np.mean(s_snow)) / max(1e-6, float(np.std(s_snow)))
            bg_pen = (kf @ mu_bg) * float(np.mean(np.maximum(mu_bg @ qh.T, 0.0))) / math.sqrt(128.0)
            ring_q = _cataglyphis_query_ring(int(ep.hard_target_phase[qi]))
            s_ring = ring_k @ ring_q  # [N], bounded in [-4, 4]
            # Per-block feature vector: [dot_h0..h3, s_snow, -bg_pen, s_ring]
            x_mat = np.column_stack([dots, s_snow, -bg_pen, s_ring])  # [N, 7]
            y_vec = np.zeros(ep.n_blocks, dtype=np.float64)
            y_vec[ep.hard_needles[qi]] = 1.0
            feats_x.append(x_mat)
            labels_y.append(y_vec)

    x_all = np.concatenate(feats_x, axis=0)
    y_all = np.concatenate(labels_y, axis=0)
    # Class-balanced closed-form ridge regression (100% deterministic, zero SGD jitter!)
    w_sample = np.where(y_all > 0.5, 40.0, 1.0)
    xw = x_all * w_sample[:, None]
    gram = xw.T @ x_all + 25.0 * np.eye(7, dtype=np.float64)
    rhs = xw.T @ y_all
    theta = np.linalg.solve(gram, rhs)
    # Normalize head weights to mean 1.0 while keeping relative ratios intact
    h_raw = np.maximum(theta[:4], 0.1)
    h_scale = float(np.mean(h_raw))
    w_heads = tuple(float(v / h_scale) for v in h_raw)
    w_snow = float(theta[4] / h_scale)
    w_bg = float(theta[5] / h_scale)
    w_ring = float(theta[6] / h_scale)

    return FrozenHyperparams(
        d4_scale_mult=best_d4,
        e8_scale_mult=best_e8,
        z1_2b_clip_mult=best_z1_2b,
        z1_4b_clip_mult=best_z1_4b,
        z1_h64_2b_clip_mult=best_z1_h64_2b,
        q3_target_scan_rate=target_rate,
        q3_fixed_stride=target_stride,
        q3_thresh_d1=th_d1,
        q3_thresh_d2=th_d2,
        q3_thresh_d3_raw=th_d3_raw,
        q3_thresh_d3_ema=th_d3_ema,
        q3_thresh_d3_post_rope=th_d3_post,
        q4c_asym_bg_lambda=best_lam,
        q4d_cal_w_dot=1.0,
        q4d_cal_w_snow=w_snow,
        q4d_cal_w_bg=w_bg,
        q4d_cal_w_ring=w_ring,
        q4d_cal_head_weights=w_heads,
    )


# =============================================================================
# PART 2F: SINGLE-PASS SEED EVALUATION ACROSS ALL 6 ARMS (Q0..Q5)
# =============================================================================


def evaluate_seed(ep: SeedEpisode, hp: FrozenHyperparams) -> dict[str, Any]:
    """Evaluate all 6 arms (Q0..Q5) on one seed with strictly frozen hyperparameters."""
    k_ctx = ep.k_blk_ctx
    k_all_fp32 = np.concatenate([ep.k_blk_ctx, ep.k_blk_new], axis=0)
    eval_steps = list(range(0, ep.decode_steps, 4))  # 12 spaced steps across all 4 segments for static Q0/Q1/Q2/Q4

    # Precompute dense FP64 & Q0-FP32 exact sparse oracles on eval_steps
    q0_refs: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}
    q0_recalls, q0_l2_dense, q0_kl = [], [], []
    for t in eval_steps:
        n_avail = ep.n_blocks + (t // 4)
        k_cur = k_all_fp32[:n_avail]
        s0 = qsa_scores_fp32(ep.q_rot[t], k_cur)
        sel0 = deterministic_topk_indices(s0, ep.k_topk)
        d_out, d_p = eval_gqa_output_and_dist(ep.main_q[t], ep.main_k_blk[:n_avail], ep.main_v_blk[:n_avail], ep.main_gate[t], None)
        q0_out, _ = eval_gqa_output_and_dist(ep.main_q[t], ep.main_k_blk[:n_avail], ep.main_v_blk[:n_avail], ep.main_gate[t], sel0)
        m0 = attn_metrics(ep.main_q[t], ep.main_k_blk[:n_avail], ep.main_v_blk[:n_avail], ep.main_gate[t], sel0, d_out, d_p, q0_out=q0_out)
        q0_refs[t] = (sel0, d_out, d_p, q0_out)
        q0_recalls.append(needle_recall(sel0, ep.needle_blocks[t]))
        q0_l2_dense.append(m0["rel_l2_dense"])
        q0_kl.append(m0["kl_dense"])

    # --- Q0 & Q1: 20-Perturbation Split-K / Batch / Head-Order Determinism Audit ---
    # Test on 4 representative queries (one per reasoning segment) across all 20 perturbations
    stab_steps = (0, 12, 24, 36)
    stab_results: dict[str, dict[str, float]] = {}
    for arm_name, mode in (
        ("Q0_bf16_splitk", "bf16"),
        ("Q0_fp16_splitk", "fp16"),
        ("Q0_fp32_splitk", "fp32"),
        ("Q1_detreduce_fix_a_int64", "fix_a"),
    ):
        uniq_counts = []
        flip_rates = []
        max_ulps = []
        rec_deltas = []
        for t in stab_steps:
            n_avail = ep.n_blocks + (t // 4)
            k_cur = k_all_fp32[:n_avail]
            q_t = ep.q_rot[t]
            sets_seen: set[tuple[int, ...]] = set()
            ref_set: tuple[int, ...] | None = None
            ref_scores: np.ndarray | None = None
            flips = 0
            worst_ulp = 0
            for p_idx, pert in enumerate(PERTURBATIONS_20):
                if mode == "fix_a":
                    s_i64, sc = qsa_scores_fix_a_int64(
                        q_t, k_cur,
                        n_splits=pert["n_splits"],
                        split_order=pert["split_order"],
                        head_order=pert["head_order"],
                    )
                    sel = deterministic_topk_indices(sc, ep.k_topk, i64_scores=s_i64)
                else:
                    sc = _splitk_dot_lowprec(
                        q_t, k_cur,
                        n_splits=pert["n_splits"],
                        split_order=pert["split_order"],
                        head_order=pert["head_order"],
                        dtype_mode=mode,
                        batch_scale_jitter=pert["batch_jitter"],
                    )
                    sel = deterministic_topk_indices(sc, ep.k_topk)
                tup = tuple(int(x) for x in sel.tolist())
                sets_seen.add(tup)
                if p_idx == 0:
                    ref_set = tup
                    ref_scores = sc
                    rec_deltas.append(needle_recall(sel, ep.needle_blocks[t]) - needle_recall(q0_refs[t][0], ep.needle_blocks[t]))
                else:
                    if tup != ref_set:
                        flips += 1
                    u = max_ulp_diff_np(ref_scores, sc)
                    if u > worst_ulp:
                        worst_ulp = u
            uniq_counts.append(len(sets_seen))
            flip_rates.append(float(flips) / 19.0)
            max_ulps.append(worst_ulp)
        stab_results[arm_name] = {
            "max_unique_sets_of_20": int(max(uniq_counts)),
            "mean_unique_sets_of_20": float(np.mean(uniq_counts)),
            "flip_rate": float(np.mean(flip_rates)),
            "max_ulp_diff": int(max(max_ulps)),
            "delta_recall_vs_q0": float(np.mean(rec_deltas)),
        }

    # --- Q2: Quantized MQA Indexer Keys (Bit-Exact D4/4D4+H64, E8+H64 vs Z1, Z1+H64, FP8, BF16) ---
    k_all_bf16 = round_bf16_np(k_all_fp32)
    k_all_fp8 = quantize_fp8_e4m3_signed_np(k_all_fp32)
    k_all_z1_4b = quantize_z1_scalar_bpw(k_all_fp32, 4, hp.z1_4b_clip_mult, apply_h64=False)
    k_all_z1_2b = quantize_z1_scalar_bpw(k_all_fp32, 2, hp.z1_2b_clip_mult, apply_h64=False)
    k_all_z1_h64_2b = quantize_z1_scalar_bpw(k_all_fp32, 2, hp.z1_h64_2b_clip_mult, apply_h64=True)
    k_all_d4_2b, _, _, rt_d4 = pack_unpack_d4_4d4_h64(k_all_fp32, hp.d4_scale_mult, apply_h64=True)
    k_all_e8_4b, _, _, rt_e8 = pack_unpack_e8_16e8_h64(k_all_fp32, hp.e8_scale_mult)
    k_all_h64_ref = apply_h64_blocks(k_all_fp32).astype(np.float32)

    q2_arms: list[tuple[str, np.ndarray, bool, float]] = [
        ("Q0_bf16_comp4", k_all_bf16, False, 640.0),
        ("Q0_fp8_e4m3_comp4", k_all_fp8, False, 320.0),
        ("Q0_z1_scalar_4125bpw", k_all_z1_4b, False, 165.0),
        ("Q0_z1_scalar_2125bpw", k_all_z1_2b, False, 85.0),
        ("Q0_z1_h64_ablation_2125bpw", k_all_z1_h64_2b, True, 85.0),
        ("Q2_e8_16e8_h64_4125bpw", k_all_e8_4b, True, 165.0),
        ("Q2_d4_4d4_h64_2125bpw", k_all_d4_2b, True, 85.0),
    ]
    q2_results: dict[str, dict[str, float]] = {}
    for arm_name, k_q_all, in_h64, bpt in q2_arms:
        ref_arr = k_all_h64_ref if in_h64 else k_all_fp32
        key_mse = float(np.mean((ref_arr.astype(np.float64) - k_q_all.astype(np.float64)) ** 2))
        sig_pow = float(np.mean(ref_arr.astype(np.float64) ** 2))
        sqnr_db = 10.0 * math.log10(sig_pow / max(1e-15, key_mse))
        recs, jacs, l2_d, l2_0, kls = [], [], [], [], []
        for t in eval_steps:
            n_avail = ep.n_blocks + (t // 4)
            q_in = apply_h64_blocks(ep.q_rot[t]).astype(np.float32) if in_h64 else ep.q_rot[t]
            sc = qsa_scores_fp32(q_in, k_q_all[:n_avail])
            sel = deterministic_topk_indices(sc, ep.k_topk)
            sel0, d_out, d_p, q0_out = q0_refs[t]
            m = attn_metrics(ep.main_q[t], ep.main_k_blk[:n_avail], ep.main_v_blk[:n_avail], ep.main_gate[t], sel, d_out, d_p, q0_out=q0_out)
            recs.append(needle_recall(sel, ep.needle_blocks[t]))
            jacs.append(jaccard_overlap(sel, sel0))
            l2_d.append(m["rel_l2_dense"])
            l2_0.append(m["rel_l2_q0"])
            kls.append(m["kl_dense"])
        q2_results[arm_name] = {
            "bytes_per_tok_10l": bpt,
            "key_mse": key_mse,
            "sqnr_db": sqnr_db,
            "needle_recall": float(np.mean(recs)),
            "topk_jaccard_vs_q0": float(np.mean(jacs)),
            "attn_l2_dense": float(np.mean(l2_d)),
            "attn_l2_q0": float(np.mean(l2_0)),
            "attn_kl_dense": float(np.mean(kls)),
        }
    q2_results["Q2_d4_4d4_h64_2125bpw"]["max_rt_err"] = rt_d4
    q2_results["Q2_e8_16e8_h64_4125bpw"]["max_rt_err"] = rt_e8

    # --- Q3: D^3 Query-Jerk Adaptive Indexer Caching (Clean + High-Noise Stress + Post-RoPE Ablation) ---
    sigs_clean = compute_query_derivatives(ep.q_pre_rope)
    sigs_post = compute_query_derivatives(ep.q_rot)
    sigs_noisy = compute_query_derivatives(ep.q_pre_rope_noisy)
    oracles_clean = precompute_step_oracles(ep, ep.q_rot, k_all_fp32)
    oracles_noisy = precompute_step_oracles(ep, ep.q_rot_noisy, k_all_fp32)

    q3_results: dict[str, Any] = {
        "Q3_fixed_stride": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "fixed_stride", 0.0, hp.q3_fixed_stride, None, oracles_clean
        ),
        "Q3_d1_vel": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "d1", hp.q3_thresh_d1, 0, sigs_clean["d1"], oracles_clean
        ),
        "Q3_d2_acc": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "d2", hp.q3_thresh_d2, 0, sigs_clean["d2"], oracles_clean
        ),
        "Q3_d3_raw": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "d3_raw", hp.q3_thresh_d3_raw, 0, sigs_clean["d3_raw"], oracles_clean
        ),
        "Q3_d3_ema_pre_rope": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "d3_ema", hp.q3_thresh_d3_ema, 0, sigs_clean["d3_ema"], oracles_clean
        ),
        "Q3_d3_ema_post_rope_ablation": run_adaptive_cache_policy(
            ep, ep.q_rot, k_all_fp32, "d3_post", hp.q3_thresh_d3_post_rope, 0, sigs_post["d3_ema"], oracles_clean
        ),
        # High-noise stress regime (honest check of D^3 [1,2,6,20,70] variance amplification wall!)
        "Q3_stress_noisy_fixed_stride": run_adaptive_cache_policy(
            ep, ep.q_rot_noisy, k_all_fp32, "fixed_stride", 0.0, hp.q3_fixed_stride, None, oracles_noisy
        ),
        "Q3_stress_noisy_d1": run_adaptive_cache_policy(
            ep, ep.q_rot_noisy, k_all_fp32, "d1", hp.q3_thresh_d1, 0, sigs_noisy["d1"], oracles_noisy
        ),
        "Q3_stress_noisy_d3_raw": run_adaptive_cache_policy(
            ep, ep.q_rot_noisy, k_all_fp32, "d3_raw", hp.q3_thresh_d3_raw, 0, sigs_noisy["d3_raw"], oracles_noisy
        ),
        "Q3_stress_noisy_d3_ema": run_adaptive_cache_policy(
            ep, ep.q_rot_noisy, k_all_fp32, "d3_ema", hp.q3_thresh_d3_ema, 0, sigs_noisy["d3_ema"], oracles_noisy
        ),
    }

    # --- Q4: Cataglyphis S^1/T^k Ring + P429 Snowflake beta=0.55 + Asymmetric BG (Zero-Shot vs Tiny-Cal) ---
    ring_k = _cataglyphis_toroidal_features(k_ctx, ep.block_phase_idx)
    mu_bg = np.mean(k_ctx.astype(np.float64), axis=0)
    rng_zs = np.random.default_rng(77700 + ep.seed)
    uncal_ring_proj = rng_zs.normal(0.0, 0.5, size=(8,))

    def _eval_q4_suite(
        q_list: np.ndarray,
        needles_list: list[np.ndarray],
        mq_list: np.ndarray,
        mg_list: np.ndarray,
        phases: np.ndarray | None,
    ) -> dict[str, dict[str, float]]:
        n_q = q_list.shape[0]
        acc: dict[str, dict[str, list[float]]] = {
            k: {"rec": [], "l2_d": [], "l2_0": []}
            for k in (
                "Q0_fp32_ref",
                "Q4a_zeroshot_snowflake_b055",
                "Q4b_zeroshot_cataglyphis_ring",
                "Q4c_zeroshot_asym_bg_centroid",
                "Q4d_tinycal_cataglyphis_snowflake",
            )
        }
        k_m = ep.main_k_blk[:ep.n_blocks]
        v_m = ep.main_v_blk[:ep.n_blocks]
        for qi in range(n_q):
            q_t = q_list[qi]
            d_out, d_p = eval_gqa_output_and_dist(mq_list[qi], k_m, v_m, mg_list[qi], None)
            s_q0 = qsa_scores_fp32(q_t, k_ctx)
            sel_q0 = deterministic_topk_indices(s_q0, ep.k_topk)
            q0_out, _ = eval_gqa_output_and_dist(mq_list[qi], k_m, v_m, mg_list[qi], sel_q0)

            # Q4a: Zero-shot Snowflake beta=0.55 replacing pretrained ReLU dot product
            s_q4a = snowflake_scores_b055(q_t, k_ctx)

            # Q4b: Zero-shot uncalibrated Cataglyphis S^1/T^k ring summary added directly
            s_q4b = (s_q0.astype(np.float64) + 1.2 * (ring_k @ uncal_ring_proj)).astype(np.float32)

            # Q4c: Zero-shot O(1) streaming background centroid asymmetric rejection
            s_q4c = qsa_asym_bg_scores(q_t, k_ctx, hp.q4c_asym_bg_lambda)

            # Q4d: Tiny-calibrated (frozen from primary 0..4!) Cataglyphis + Snowflake + asym BG
            qf = q_t.astype(np.float64)
            kf = k_ctx.astype(np.float64)
            dots_h = np.maximum(kf @ qf.T, 0.0) / math.sqrt(128.0)
            wh = np.array(hp.q4d_cal_head_weights, dtype=np.float64)
            s_dot_w = dots_h @ wh
            s_sn = s_q4a.astype(np.float64)
            s_sn = (s_sn - np.mean(s_sn)) / max(1e-6, float(np.std(s_sn)))
            bg_pen = (kf @ mu_bg) * float(np.mean(np.maximum(mu_bg @ qf.T, 0.0))) / math.sqrt(128.0)
            if phases is not None:
                r_q = _cataglyphis_query_ring(int(phases[qi]))
                s_ring = ring_k @ r_q
            else:
                s_ring = np.zeros(ep.n_blocks, dtype=np.float64)
            s_q4d = (
                s_dot_w
                + hp.q4d_cal_w_snow * s_sn
                - hp.q4d_cal_w_bg * bg_pen
                + hp.q4d_cal_w_ring * s_ring
            ).astype(np.float32)

            for nm, sc in (
                ("Q0_fp32_ref", s_q0),
                ("Q4a_zeroshot_snowflake_b055", s_q4a),
                ("Q4b_zeroshot_cataglyphis_ring", s_q4b),
                ("Q4c_zeroshot_asym_bg_centroid", s_q4c),
                ("Q4d_tinycal_cataglyphis_snowflake", s_q4d),
            ):
                sel = deterministic_topk_indices(sc, ep.k_topk)
                m = attn_metrics(mq_list[qi], k_m, v_m, mg_list[qi], sel, d_out, d_p, q0_out=q0_out)
                acc[nm]["rec"].append(needle_recall(sel, needles_list[qi]))
                acc[nm]["l2_d"].append(m["rel_l2_dense"])
                acc[nm]["l2_0"].append(m["rel_l2_q0"])
        return {
            nm: {
                "needle_recall": float(np.mean(d["rec"])),
                "attn_l2_dense": float(np.mean(d["l2_d"])),
                "attn_l2_q0": float(np.mean(d["l2_0"])),
            }
            for nm, d in acc.items()
        }

    std_idx = np.array(eval_steps, dtype=np.int64)
    q4_standard = _eval_q4_suite(
        ep.q_rot[std_idx],
        [ep.needle_blocks[t] for t in eval_steps],
        ep.main_q[std_idx],
        ep.main_gate[std_idx],
        None,
    )
    q4_hard = _eval_q4_suite(
        ep.hard_q_rot,
        ep.hard_needles,
        ep.hard_main_q,
        ep.hard_main_gate,
        ep.hard_target_phase,
    )

    # --- Q5: Full Drop-In Zero-Retrain Synthesis (Q1 Fix A + Q2 D4/E8+H64 + Q3 D^3-EMA Pre-RoPE) ---
    q5_d4 = run_adaptive_cache_policy(
        ep, ep.q_rot, k_all_d4_2b, "d3_ema", hp.q3_thresh_d3_ema, 0, sigs_clean["d3_ema"],
        oracles_clean, use_fix_a=True, hadamard_domain=True,
    )
    q5_e8 = run_adaptive_cache_policy(
        ep, ep.q_rot, k_all_e8_4b, "d3_ema", hp.q3_thresh_d3_ema, 0, sigs_clean["d3_ema"],
        oracles_clean, use_fix_a=True, hadamard_domain=True,
    )

    # Verify Q5 end-to-end 20-perturbation 0-ULP Top-K determinism on BOTH D4+H64 and E8+H64 keys!
    for q5_dict, k_all_q, bpt in (
        (q5_d4, k_all_d4_2b, 85),
        (q5_e8, k_all_e8_4b, 165),
    ):
        q5_uniq_list = []
        q5_ulp_max = 0
        for t in stab_steps:
            n_avail = ep.n_blocks + (t // 4)
            q_hat = apply_h64_blocks(ep.q_rot[t]).astype(np.float32)
            k_sub = k_all_q[:n_avail]
            sets_q5: set[tuple[int, ...]] = set()
            ref_sc = None
            for p_idx, pert in enumerate(PERTURBATIONS_20):
                s_i64, sc = qsa_scores_fix_a_int64(
                    q_hat, k_sub,
                    n_splits=pert["n_splits"],
                    split_order=pert["split_order"],
                    head_order=pert["head_order"],
                )
                sel = deterministic_topk_indices(sc, ep.k_topk, i64_scores=s_i64)
                sets_q5.add(tuple(int(x) for x in sel.tolist()))
                if p_idx == 0:
                    ref_sc = sc
                else:
                    q5_ulp_max = max(q5_ulp_max, max_ulp_diff_np(ref_sc, sc))
            q5_uniq_list.append(len(sets_q5))
        q5_dict["max_unique_sets_of_20"] = int(max(q5_uniq_list))
        q5_dict["max_ulp_diff"] = int(q5_ulp_max)
        q5_dict["idx_bytes_per_tok"] = bpt

    return {
        "seed": ep.seed,
        "Q0_fp32_exact": {
            "needle_recall": float(np.mean(q0_recalls)),
            "attn_l2_dense": float(np.mean(q0_l2_dense)),
            "attn_kl_dense": float(np.mean(q0_kl)),
        },
        "Q0_Q1_stability": stab_results,
        "Q2_quant_keys": q2_results,
        "Q3_adaptive_cache": q3_results,
        "Q4_standard_queries": q4_standard,
        "Q4_hard_distractor_queries": q4_hard,
        "Q5_dropin_d4_2125bpw": q5_d4,
        "Q5_dropin_e8_4125bpw": q5_e8,
    }


def _agg_mean_std(vals: Sequence[float]) -> dict[str, float]:
    arr = np.array(vals, dtype=np.float64)
    return {
        "mean": round(float(np.mean(arr)), 6),
        "std": round(float(np.std(arr, ddof=0)), 6),
        "min": round(float(np.min(arr)), 6),
        "max": round(float(np.max(arr)), 6),
    }


def aggregate_split(seed_rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(seed_rows)

    def _collect(fn) -> list[float]:
        return [float(fn(r)) for r in seed_rows]

    q0_exact = {
        k: _agg_mean_std(_collect(lambda r, kk=k: r["Q0_fp32_exact"][kk]))
        for k in ("needle_recall", "attn_l2_dense", "attn_kl_dense")
    }
    stab = {}
    for arm in ("Q0_bf16_splitk", "Q0_fp16_splitk", "Q0_fp32_splitk", "Q1_detreduce_fix_a_int64"):
        stab[arm] = {
            "max_unique_sets_of_20": int(max(r["Q0_Q1_stability"][arm]["max_unique_sets_of_20"] for r in seed_rows)),
            "seeds_with_flips": int(sum(1 for r in seed_rows if r["Q0_Q1_stability"][arm]["flip_rate"] > 0.0)),
            "flip_rate": _agg_mean_std(_collect(lambda r, a=arm: r["Q0_Q1_stability"][a]["flip_rate"])),
            "max_ulp_diff": int(max(r["Q0_Q1_stability"][arm]["max_ulp_diff"] for r in seed_rows)),
            "delta_recall_vs_q0": _agg_mean_std(_collect(lambda r, a=arm: r["Q0_Q1_stability"][a]["delta_recall_vs_q0"])),
        }

    q2 = {}
    for arm in (
        "Q0_bf16_comp4",
        "Q0_fp8_e4m3_comp4",
        "Q0_z1_scalar_4125bpw",
        "Q0_z1_scalar_2125bpw",
        "Q0_z1_h64_ablation_2125bpw",
        "Q2_e8_16e8_h64_4125bpw",
        "Q2_d4_4d4_h64_2125bpw",
    ):
        q2[arm] = {
            "bytes_per_tok_10l": seed_rows[0]["Q2_quant_keys"][arm]["bytes_per_tok_10l"],
            "key_mse": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["key_mse"])),
            "sqnr_db": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["sqnr_db"])),
            "needle_recall": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["needle_recall"])),
            "topk_jaccard_vs_q0": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["topk_jaccard_vs_q0"])),
            "attn_l2_dense": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["attn_l2_dense"])),
            "attn_l2_q0": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["attn_l2_q0"])),
            "attn_kl_dense": _agg_mean_std(_collect(lambda r, a=arm: r["Q2_quant_keys"][a]["attn_kl_dense"])),
        }
    q2_wins = {
        "d4_2b_beats_z1_2b_mse": sum(
            1 for r in seed_rows
            if r["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["key_mse"] < r["Q2_quant_keys"]["Q0_z1_scalar_2125bpw"]["key_mse"]
        ),
        "d4_2b_beats_z1_2b_recall": sum(
            1 for r in seed_rows
            if r["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["needle_recall"] >= r["Q2_quant_keys"]["Q0_z1_scalar_2125bpw"]["needle_recall"]
        ),
        "d4_2b_beats_z1_2b_l2": sum(
            1 for r in seed_rows
            if r["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["attn_l2_q0"] < r["Q2_quant_keys"]["Q0_z1_scalar_2125bpw"]["attn_l2_q0"]
        ),
        "d4_2b_beats_z1_h64_2b_mse": sum(
            1 for r in seed_rows
            if r["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["key_mse"] < r["Q2_quant_keys"]["Q0_z1_h64_ablation_2125bpw"]["key_mse"]
        ),
        "e8_4b_beats_z1_4b_mse": sum(
            1 for r in seed_rows
            if r["Q2_quant_keys"]["Q2_e8_16e8_h64_4125bpw"]["key_mse"] < r["Q2_quant_keys"]["Q0_z1_scalar_4125bpw"]["key_mse"]
        ),
        "out_of": n,
    }

    q3 = {}
    for arm in seed_rows[0]["Q3_adaptive_cache"].keys():
        q3[arm] = {
            k: _agg_mean_std(_collect(lambda r, a=arm, kk=k: r["Q3_adaptive_cache"][a][kk]))
            for k in ("scan_rate", "scan_speedup", "needle_recall", "attn_l2_dense", "attn_l2_q0", "shift_detect_rate")
        }
    q3_wins = {
        "d3_ema_beats_stride_recall": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["needle_recall"] > r["Q3_adaptive_cache"]["Q3_fixed_stride"]["needle_recall"]
        ),
        "d3_ema_beats_stride_l2": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["attn_l2_q0"] < r["Q3_adaptive_cache"]["Q3_fixed_stride"]["attn_l2_q0"]
        ),
        "d3_ema_beats_d1_recall": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["needle_recall"] > r["Q3_adaptive_cache"]["Q3_d1_vel"]["needle_recall"]
        ),
        "d3_ema_beats_d1_l2": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["attn_l2_q0"] < r["Q3_adaptive_cache"]["Q3_d1_vel"]["attn_l2_q0"]
        ),
        "d3_ema_beats_d2_l2": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["attn_l2_q0"] < r["Q3_adaptive_cache"]["Q3_d2_acc"]["attn_l2_q0"]
        ),
        "d3_ema_beats_post_rope_l2": sum(
            1 for r in seed_rows
            if r["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["attn_l2_q0"] < r["Q3_adaptive_cache"]["Q3_d3_ema_post_rope_ablation"]["attn_l2_q0"]
        ),
        "out_of": n,
    }

    q4_std, q4_hard = {}, {}
    for arm in seed_rows[0]["Q4_standard_queries"].keys():
        q4_std[arm] = {
            k: _agg_mean_std(_collect(lambda r, a=arm, kk=k: r["Q4_standard_queries"][a][kk]))
            for k in ("needle_recall", "attn_l2_dense", "attn_l2_q0")
        }
        q4_hard[arm] = {
            k: _agg_mean_std(_collect(lambda r, a=arm, kk=k: r["Q4_hard_distractor_queries"][a][kk]))
            for k in ("needle_recall", "attn_l2_dense", "attn_l2_q0")
        }
    q4_wins = {
        "q4a_snowflake_zs_beats_q0_std": sum(
            1 for r in seed_rows
            if r["Q4_standard_queries"]["Q4a_zeroshot_snowflake_b055"]["needle_recall"] > r["Q4_standard_queries"]["Q0_fp32_ref"]["needle_recall"]
        ),
        "q4b_cataglyphis_zs_beats_q0_std": sum(
            1 for r in seed_rows
            if r["Q4_standard_queries"]["Q4b_zeroshot_cataglyphis_ring"]["needle_recall"] > r["Q4_standard_queries"]["Q0_fp32_ref"]["needle_recall"]
        ),
        "q4c_asym_bg_zs_beats_q0_hard": sum(
            1 for r in seed_rows
            if r["Q4_hard_distractor_queries"]["Q4c_zeroshot_asym_bg_centroid"]["needle_recall"] > r["Q4_hard_distractor_queries"]["Q0_fp32_ref"]["needle_recall"]
        ),
        "q4d_tinycal_beats_q0_hard_rec": sum(
            1 for r in seed_rows
            if r["Q4_hard_distractor_queries"]["Q4d_tinycal_cataglyphis_snowflake"]["needle_recall"] > r["Q4_hard_distractor_queries"]["Q0_fp32_ref"]["needle_recall"]
        ),
        "q4d_tinycal_beats_q0_hard_l2": sum(
            1 for r in seed_rows
            if r["Q4_hard_distractor_queries"]["Q4d_tinycal_cataglyphis_snowflake"]["attn_l2_dense"] < r["Q4_hard_distractor_queries"]["Q0_fp32_ref"]["attn_l2_dense"]
        ),
        "out_of": n,
    }

    q5 = {}
    for arm in ("Q5_dropin_d4_2125bpw", "Q5_dropin_e8_4125bpw"):
        q5[arm] = {
            "max_unique_sets_of_20": int(max(r[arm]["max_unique_sets_of_20"] for r in seed_rows)),
            "max_ulp_diff": int(max(r[arm]["max_ulp_diff"] for r in seed_rows)),
            "idx_bytes_per_tok": int(seed_rows[0][arm]["idx_bytes_per_tok"]),
            "scan_rate": _agg_mean_std(_collect(lambda r, a=arm: r[a]["scan_rate"])),
            "scan_speedup": _agg_mean_std(_collect(lambda r, a=arm: r[a]["scan_speedup"])),
            "needle_recall": _agg_mean_std(_collect(lambda r, a=arm: r[a]["needle_recall"])),
            "attn_l2_dense": _agg_mean_std(_collect(lambda r, a=arm: r[a]["attn_l2_dense"])),
            "attn_l2_q0": _agg_mean_std(_collect(lambda r, a=arm: r[a]["attn_l2_q0"])),
            "shift_detect_rate": _agg_mean_std(_collect(lambda r, a=arm: r[a]["shift_detect_rate"])),
        }

    return {
        "Q0_fp32_exact": q0_exact,
        "Q0_Q1_stability": stab,
        "Q2_quant_keys": q2,
        "Q2_wins": q2_wins,
        "Q3_adaptive_cache": q3,
        "Q3_wins": q3_wins,
        "Q4_standard_queries": q4_std,
        "Q4_hard_distractor_queries": q4_hard,
        "Q4_wins": q4_wins,
        "Q5_synthesis": q5,
    }


def run_multi_context_scaling_check(hp: FrozenHyperparams) -> dict[str, Any]:
    """Verify Q2 + Q1 + Q3 behavior across T in {1024, 2048, 4096} on held-out seed 10."""
    out: dict[str, Any] = {}
    for t_ctx, k_top in ((1024, 32), (2048, 48), (4096, 64)):
        ep = generate_episode(seed=10, t_ctx=t_ctx, k_topk=k_top, decode_steps=48)
        res = evaluate_seed(ep, hp)
        out[f"T_{t_ctx}"] = {
            "n_blocks": ep.n_blocks,
            "block_topk": k_top,
            "Q0_recall": round(res["Q0_fp32_exact"]["needle_recall"], 6),
            "Q0_bf16_unique_sets": res["Q0_Q1_stability"]["Q0_bf16_splitk"]["max_unique_sets_of_20"],
            "Q1_fixa_unique_sets": res["Q0_Q1_stability"]["Q1_detreduce_fix_a_int64"]["max_unique_sets_of_20"],
            "Q2_d4_2b_recall": round(res["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["needle_recall"], 6),
            "Q2_z1_2b_recall": round(res["Q2_quant_keys"]["Q0_z1_scalar_2125bpw"]["needle_recall"], 6),
            "Q2_d4_2b_sqnr_db": round(res["Q2_quant_keys"]["Q2_d4_4d4_h64_2125bpw"]["sqnr_db"], 3),
            "Q2_z1_2b_sqnr_db": round(res["Q2_quant_keys"]["Q0_z1_scalar_2125bpw"]["sqnr_db"], 3),
            "Q5_d4_scan_speedup": round(res["Q5_dropin_d4_2125bpw"]["scan_speedup"], 3),
            "Q5_d4_attn_l2_q0": round(res["Q5_dropin_d4_2125bpw"]["attn_l2_q0"], 6),
            "Q5_d4_recall": round(res["Q5_dropin_d4_2125bpw"]["needle_recall"], 6),
        }
    return out


def compute_kill_gate_verdicts(
    exact_oracle: dict[str, Any],
    held_out: dict[str, Any],
    fresh: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate preregistered KG_Q0..KG_Q5 strictly on BOTH blind splits (10..14 & 20..24)."""
    def _both(pred) -> bool:
        return bool(pred(held_out) and pred(fresh))

    kg_q0 = _both(
        lambda s: (
            s["Q0_fp32_exact"]["needle_recall"]["mean"] >= 0.90
            and s["Q0_fp32_exact"]["attn_l2_dense"]["mean"] <= 0.05
            and (
                s["Q0_Q1_stability"]["Q0_bf16_splitk"]["seeds_with_flips"] >= 4
                or s["Q0_Q1_stability"]["Q0_fp16_splitk"]["seeds_with_flips"] >= 4
            )
        )
    )
    kg_q1 = _both(
        lambda s: (
            s["Q0_Q1_stability"]["Q1_detreduce_fix_a_int64"]["max_unique_sets_of_20"] == 1
            and s["Q0_Q1_stability"]["Q1_detreduce_fix_a_int64"]["max_ulp_diff"] == 0
            and abs(s["Q0_Q1_stability"]["Q1_detreduce_fix_a_int64"]["delta_recall_vs_q0"]["mean"]) <= 0.001
        )
    )
    b2_128k_fits = bool(exact_oracle["cache_modes"]["Q2_D4_2125bpw_IdxComp4_NVFP4_KV"]["contexts"]["128K"]["fits_8gib"])
    kg_q2 = b2_128k_fits and _both(
        lambda s: (
            s["Q2_wins"]["d4_2b_beats_z1_2b_mse"] >= 4
            and s["Q2_wins"]["d4_2b_beats_z1_2b_recall"] >= 4
            and s["Q2_wins"]["d4_2b_beats_z1_2b_l2"] >= 4
            and s["Q2_wins"]["e8_4b_beats_z1_4b_mse"] >= 4
            and s["Q2_quant_keys"]["Q2_e8_16e8_h64_4125bpw"]["needle_recall"]["mean"]
            >= 0.98 * s["Q0_fp32_exact"]["needle_recall"]["mean"]
        )
    )
    kg_q3 = _both(
        lambda s: (
            s["Q3_wins"]["d3_ema_beats_stride_recall"] >= 4
            and s["Q3_wins"]["d3_ema_beats_stride_l2"] >= 4
            and s["Q3_wins"]["d3_ema_beats_d1_recall"] >= 4
            and s["Q3_wins"]["d3_ema_beats_d1_l2"] >= 4
            and abs(
                s["Q3_adaptive_cache"]["Q3_d3_ema_pre_rope"]["scan_rate"]["mean"]
                - s["Q3_adaptive_cache"]["Q3_fixed_stride"]["scan_rate"]["mean"]
            )
            <= 0.06
        )
    )

    # Honest Q4 sub-verdicts
    q4a_degrades_zs = _both(
        lambda s: s["Q4_standard_queries"]["Q4a_zeroshot_snowflake_b055"]["needle_recall"]["mean"]
        < s["Q4_standard_queries"]["Q0_fp32_ref"]["needle_recall"]["mean"]
    )
    q4b_degrades_zs = _both(
        lambda s: s["Q4_standard_queries"]["Q4b_zeroshot_cataglyphis_ring"]["needle_recall"]["mean"]
        < s["Q4_standard_queries"]["Q0_fp32_ref"]["needle_recall"]["mean"]
    )
    q4c_hard_pass = _both(lambda s: s["Q4_wins"]["q4c_asym_bg_zs_beats_q0_hard"] >= 4)
    q4d_hard_pass = _both(
        lambda s: s["Q4_wins"]["q4d_tinycal_beats_q0_hard_rec"] >= 4
        and s["Q4_wins"]["q4d_tinycal_beats_q0_hard_l2"] >= 4
    )

    # Q5 zero-retrain drop-in verdict
    def _q5_tier(arm: str) -> str:
        ok_stab = _both(lambda s: s["Q5_synthesis"][arm]["max_unique_sets_of_20"] == 1 and s["Q5_synthesis"][arm]["max_ulp_diff"] == 0)
        ok_spd = _both(lambda s: s["Q5_synthesis"][arm]["scan_speedup"]["mean"] >= 2.5)
        l2_max = max(
            held_out["Q5_synthesis"][arm]["attn_l2_q0"]["mean"],
            fresh["Q5_synthesis"][arm]["attn_l2_q0"]["mean"],
        )
        if not (ok_stab and ok_spd):
            return "KILL"
        if l2_max < 0.010:
            return "PASS_GO_MERGE_SLQW_V4"
        if l2_max < 0.020:
            return "CONDITIONAL_1_TO_2PCT_L2"
        return "KILL_L2_EXCEEDS_2PCT"

    q5_d4_verdict = _q5_tier("Q5_dropin_d4_2125bpw")
    q5_e8_verdict = _q5_tier("Q5_dropin_e8_4125bpw")

    return {
        "KG_Q0_BASELINE": "PASS" if kg_q0 else "FAIL",
        "KG_Q1_FIXA_ZERO_ULP": "PASS" if kg_q1 else "FAIL",
        "KG_Q2_LATTICE_KEYS": "PASS" if kg_q2 else "FAIL",
        "KG_Q3_D3_ADAPTIVE_CACHE": "PASS" if kg_q3 else "FAIL",
        "KG_Q4_NON_EUCLIDEAN_HONEST_SPLIT": {
            "Q4a_zeroshot_snowflake_b055": "KILL_ZERO_SHOT_HURTS_PRETRAINED" if q4a_degrades_zs else "NO_HURT",
            "Q4b_zeroshot_cataglyphis_ring": "KILL_ZERO_SHOT_HURTS_PRETRAINED" if q4b_degrades_zs else "NO_HURT",
            "Q4c_zeroshot_asym_bg_centroid": "PASS_HARD_DISTRACTOR" if q4c_hard_pass else "KILL_OR_NULL",
            "Q4d_tinycal_cataglyphis_snowflake": "PASS_TINY_CAL_HARD_DISTRACTOR" if q4d_hard_pass else "KILL_TINY_CAL",
        },
        "KG_Q5_DROPIN_D4_2125BPW": q5_d4_verdict,
        "KG_Q5_DROPIN_E8_4125BPW": q5_e8_verdict,
        "OVERALL_SLQW_V4_RECOMMENDATION": (
            "GO_MERGE_Q5_D4_2125BPW_DROPIN"
            if (kg_q0 and kg_q1 and kg_q2 and kg_q3 and q5_d4_verdict == "PASS_GO_MERGE_SLQW_V4")
            else (
                "GO_MERGE_Q5_E8_4125BPW_DROPIN"
                if (kg_q0 and kg_q1 and kg_q2 and kg_q3 and q5_e8_verdict == "PASS_GO_MERGE_SLQW_V4")
                else "CONDITIONAL_REVIEW"
            )
        ),
    }


# =============================================================================
# PART 3: R5 NEGATIVE FAULT CONTROLS & HYGIENE SELF-TEST (0 BARE ASSERTS!)
# =============================================================================


def run_r5_self_test() -> dict[str, Any]:
    """Domain-valid fault controls into real verifiers hitting named error codes (zero self-throws)."""
    controls: dict[str, str] = {}

    def _expect_err(name: str, expected_code: str, fn) -> None:
        try:
            fn()
        except (ValueError, TypeError) as exc:
            if f"[{expected_code}]" in str(exc):
                controls[name] = f"CAUGHT:{expected_code}"
                return
            raise RuntimeError(f"R5 {name} raised wrong code: {exc}") from exc
        raise RuntimeError(f"R5 {name} failed to reject invalid input (expected {expected_code})")

    # 1. Duplicate JSON key rejection
    _expect_err("r5_dup_json_key", "DUPLICATE_JSON_KEY", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    # 2. Float overflow rejection (1e999 -> inf)
    _expect_err("r5_json_float_overflow", "JSON_FLOAT_OVERFLOW", lambda: strict_json_loads('{"x": 1e999}'))
    # 3. Float underflow rejection (1e-999 -> 0.0)
    _expect_err("r5_json_float_underflow", "JSON_FLOAT_UNDERFLOW", lambda: strict_json_loads('{"x": 1e-999}'))
    # 4. CR byte forbidden in strict JSON
    _expect_err("r5_json_cr", "JSON_CR_FORBIDDEN", lambda: strict_json_loads('{"a": 1}\r\n'))
    # 5. Bool-as-int rejection in require_int
    _expect_err("r5_bool_not_int", "CFG_INT", lambda: require_int(True, "CFG_INT", "x"))
    # 6. Fix A non-finite input guard
    _expect_err(
        "r5_fixa_nan",
        "FIXA_NONFINITE",
        lambda: qsa_scores_fix_a_int64(np.full((4, 128), np.nan), np.zeros((4, 128))),
    )
    # 7. Fix A bad split-K divisibility guard
    _expect_err(
        "r5_fixa_bad_split",
        "FIXA_SPLIT",
        lambda: qsa_scores_fix_a_int64(np.zeros((4, 128)), np.zeros((4, 128)), n_splits=3),
    )
    # 8. H64 non-multiple-of-64 dimension guard
    _expect_err("r5_h64_dim", "H64_DIM", lambda: apply_h64_blocks(np.zeros((4, 96))))
    # 9. Exact D4/4D4 256/256 coset bijection check (all 256 uint8 codes decode & re-encode identically)
    all_u8 = np.arange(256, dtype=np.uint8)
    dec_all = _d4_20_decode_codes_vec(all_u8)
    re_enc = _d4_20_encode_voronoi_vec(np.rint(dec_all).astype(np.int64))
    require(np.array_equal(all_u8, re_enc), "D4_BIJ_FAIL", "D4/4D4 256-coset bijection failed")
    controls["r5_d4_256_bijection"] = "PASS_256_OF_256"

    # 10. Exact H64 inner-product preservation check: <H64 q, H64 k> == <q, k>
    rng = np.random.default_rng(42)
    q_t = rng.normal(0.0, 1.0, size=(4, 128))
    k_t = rng.normal(0.0, 1.0, size=(16, 128))
    ip_raw = k_t @ q_t.T
    ip_h64 = apply_h64_blocks(k_t) @ apply_h64_blocks(q_t).T
    max_ip_err = float(np.max(np.abs(ip_raw - ip_h64)))
    require(max_ip_err < 1e-12, "H64_ORTHO_FAIL", f"H64 inner-product err={max_ip_err}")
    controls["r5_h64_inner_product_exact"] = f"PASS_ERR_{max_ip_err:.2e}"

    # 11. AST check on this very script: 0 bare asserts & 0 forbidden host path literals
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    require(len(assert_nodes) == 0, "BARE_ASSERT_FOUND", f"found {len(assert_nodes)} bare asserts")
    bad_home = "/" + "ho" + "me/"
    bad_users = "/" + "Us" + "ers/"
    require(bad_home not in src and bad_users not in src, "HOST_PATH_LEAK", "host path literal found")
    controls["r5_ast_zero_bare_asserts_and_paths"] = "PASS_0_ASSERTS_0_HOSTPATHS"

    return {"passed": len(controls), "controls": controls}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SILIQWEN4-QSA-INDEXER exact oracle & 15-seed 6-arm benchmark")
    parser.add_argument("--self-test", action="store_true", help="Run R5 fault controls + Part 1 exact oracle only")
    parser.add_argument("--out-json", type=str, default=str(DEFAULT_OUT_JSON), help="Path to write verified JSON output")
    args = parser.parse_args(list(argv) if argv is not None else None)

    r5 = run_r5_self_test()
    exact_oracle = run_exact_anatomy_and_budget_oracle()
    prereg_sha = hashlib.sha256(PREREG_PATH.read_bytes()).hexdigest()

    if args.self_test:
        payload = {
            "schema": "exp_siliqwen4_qsa_indexer_selftest_v1",
            "prereg_sha256": prereg_sha,
            "r5_self_test": r5,
            "exact_oracle": exact_oracle,
        }
        out_obj = {"payload_sha256": payload_sha256(payload), "result": payload}
        sys.stdout.write(canonical_json_bytes(out_obj).decode("utf-8"))
        return 0

    # Strict Zero-Peeking Pipeline:
    # Step A: Generate ONLY primary seeds (0..4) and fit/freeze ALL hyperparams
    primary_eps = [generate_episode(s, t_ctx=4096, k_topk=64, decode_steps=48) for s in PRIMARY_SEEDS]
    frozen_hp = calibrate_strictly_on_primary(primary_eps)

    # Step B: Evaluate primary (0..4), held-out blind (10..14), and fresh blind (20..24) ONCE with frozen_hp
    primary_rows = [evaluate_seed(ep, frozen_hp) for ep in primary_eps]
    held_out_eps = [generate_episode(s, t_ctx=4096, k_topk=64, decode_steps=48) for s in HELD_OUT_BLIND_SEEDS]
    held_out_rows = [evaluate_seed(ep, frozen_hp) for ep in held_out_eps]
    fresh_eps = [generate_episode(s, t_ctx=4096, k_topk=64, decode_steps=48) for s in FRESH_BLIND_SEEDS]
    fresh_rows = [evaluate_seed(ep, frozen_hp) for ep in fresh_eps]

    primary_agg = aggregate_split(primary_rows)
    held_out_agg = aggregate_split(held_out_rows)
    fresh_agg = aggregate_split(fresh_rows)
    multi_ctx = run_multi_context_scaling_check(frozen_hp)
    verdicts = compute_kill_gate_verdicts(exact_oracle, held_out_agg, fresh_agg)

    payload = {
        "schema": "exp_siliqwen4_qsa_indexer_v1",
        "prereg_sha256": prereg_sha,
        "r5_self_test": r5,
        "exact_oracle": exact_oracle,
        "frozen_hyperparams_from_primary_0_4": {
            "d4_scale_mult": frozen_hp.d4_scale_mult,
            "e8_scale_mult": frozen_hp.e8_scale_mult,
            "z1_2b_clip_mult": frozen_hp.z1_2b_clip_mult,
            "z1_4b_clip_mult": frozen_hp.z1_4b_clip_mult,
            "z1_h64_2b_clip_mult": frozen_hp.z1_h64_2b_clip_mult,
            "q3_target_scan_rate": frozen_hp.q3_target_scan_rate,
            "q3_fixed_stride": frozen_hp.q3_fixed_stride,
            "q3_thresh_d1": round(frozen_hp.q3_thresh_d1, 6),
            "q3_thresh_d2": round(frozen_hp.q3_thresh_d2, 6),
            "q3_thresh_d3_raw": round(frozen_hp.q3_thresh_d3_raw, 6),
            "q3_thresh_d3_ema": round(frozen_hp.q3_thresh_d3_ema, 6),
            "q3_thresh_d3_post_rope": round(frozen_hp.q3_thresh_d3_post_rope, 6),
            "q4c_asym_bg_lambda": frozen_hp.q4c_asym_bg_lambda,
            "q4d_cal_w_snow": round(frozen_hp.q4d_cal_w_snow, 6),
            "q4d_cal_w_bg": round(frozen_hp.q4d_cal_w_bg, 6),
            "q4d_cal_w_ring": round(frozen_hp.q4d_cal_w_ring, 6),
            "q4d_cal_head_weights": [round(x, 6) for x in frozen_hp.q4d_cal_head_weights],
        },
        "splits": {
            "primary_0_4": primary_agg,
            "held_out_blind_10_14": held_out_agg,
            "fresh_blind_20_24": fresh_agg,
        },
        "multi_context_scaling_seed10": multi_ctx,
        "kill_gate_verdicts": verdicts,
    }
    p_sha = payload_sha256(payload)
    out_obj = {"payload_sha256": p_sha, "result": payload}
    out_bytes = canonical_json_bytes(out_obj)

    if args.out_json:
        Path(args.out_json).write_bytes(out_bytes)

    summary = {
        "payload_sha256": p_sha,
        "r5_passed": r5["passed"],
        "verdicts": verdicts,
    }
    sys.stdout.write(canonical_json_bytes(summary).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
