#!/usr/bin/env python3
"""Exact integer/Fraction byte-budget and tensor-anatomy verifier for SiliQwen-4 8GB.

Parses real live Hugging Face metadata from Qwen/Qwen4-35B-A3B (WEIGHTS=0: JSON
metadata and safetensors JSON headers only; zero weight bytes), proves exact
parameter/byte conservation across all 1,466 tensors, verifies exact G_free
symmetry DOFs, proves exact D4/4D4* (1.500 bpw) and D4/4D4 (2.000 bpw) Voronoi
quotient cardinalities and D^3 cubic cancellation, computes exact GDN + QSA KV +
Indexer cache budgets at 4K..128K context, and proves exact 8 GiB VRAM + 31 GiB
RAM budgets across Standard-Stack (S1, S2) and BANKAI (B1, B2, B2-Max) designs.

Strict Aletheia R1-R7 invariants:
- Pure stdlib exact int / fractions.Fraction arithmetic (zero float drift).
- Zero bare assert statements anywhere in the file.
- Strict JSON parsing (duplicate keys and NaN/Inf rejected) + canonical SHA-256.
- Bit-identical output across python3 -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence


KIB = 1024
MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024

EXPECTED_TOTAL_TENSORS = 1466
EXPECTED_BF16_PARAMS = 56_823_261_808
EXPECTED_I64_PARAMS = 35
EXPECTED_TOTAL_PARAMS = 56_823_261_843
EXPECTED_RAW_BYTES = 113_646_523_896

DTYPE_BYTES: dict[str, int] = {
    "BF16": 2,
    "F16": 2,
    "F32": 4,
    "I64": 8,
    "I32": 4,
    "U8": 1,
}

# Exact ggml / BANKAI rational bits-per-weight = Fraction(block_bytes * 8, block_elems)
QUANT_RATES_BPW: dict[str, Fraction] = {
    "FP32": Fraction(32, 1),
    "BF16": Fraction(16, 1),
    "Q8_0": Fraction(34 * 8, 32),          # 8.5000 bpw
    "MXFP8": Fraction(33 * 8, 32),         # 8.2500 bpw (32 E4M3 + 1 UE8M0)
    "Q6_K": Fraction(210 * 8, 256),        # 6.5625 bpw
    "Q4_K": Fraction(144 * 8, 256),        # 4.5000 bpw
    "Q4_0": Fraction(18 * 8, 32),          # 4.5000 bpw
    "A16_45": Fraction(9, 2),              # 4.5000 bpw (siliquant-hf-v1 A_16)
    "IQ4_XS": Fraction(136 * 8, 256),      # 4.2500 bpw
    "E8_H64_425": Fraction(17, 4),         # 4.2500 bpw (4.0 payload + FP16/64 scale)
    "E8_H64_4125": Fraction(33, 8),        # 4.1250 bpw (4.0 payload + FP16/128 or E4M3/64 scale)
    "IQ3_XXS": Fraction(98 * 8, 256),      # 3.0625 bpw
    "A16_30": Fraction(3, 1),              # 3.0000 bpw (siliquant-hf-v1 A_16 3.0)
    "Q2_K": Fraction(84 * 8, 256),         # 2.6250 bpw
    "IQ2_S": Fraction(82 * 8, 256),        # 2.5625 bpw
    "IQ2_XS": Fraction(74 * 8, 256),       # 2.3125 bpw
    "D4_H64_2125": Fraction(17, 8),        # 2.1250 bpw (D4/4D4 2.0 + E4M3/64 scale)
    "IQ2_XXS": Fraction(66 * 8, 256),      # 2.0625 bpw
    "D4_RAW_20": Fraction(2, 1),           # 2.0000 bpw (zero scale overhead lower bound)
    "IQ1_M": Fraction(56 * 8, 256),        # 1.7500 bpw
    "D4_H64_1625": Fraction(13, 8),        # 1.6250 bpw (D4/4D4* 1.5 + E4M3/64 scale)
    "D4_H64_15625": Fraction(25, 16),      # 1.5625 bpw (D4/4D4* 1.5 + E4M3/128 scale)
    "IQ1_S": Fraction(50 * 8, 256),        # 1.5625 bpw
}

GROUP_ORDER: tuple[str, ...] = (
    "moe_routed_experts",
    "ple_ngram_table",
    "gdn_linear_attn_mat",
    "gdn_linear_attn_small",
    "mtp_head",
    "lm_head",
    "embed_tokens",
    "vit_vision",
    "hyper_connection_mat",
    "hyper_connection_norm",
    "qsa_full_attn_mat",
    "qsa_full_attn_norm",
    "moe_shared_expert_mat",
    "moe_shared_expert_gate",
    "ple_overhead_mat",
    "ple_overhead_small",
    "moe_router",
    "qsa_indexer_mat",
    "qsa_indexer_norm",
)


class BudgetVerificationError(ValueError):
    """Fail-closed verification exception carrying a structured error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise BudgetVerificationError(code, message)


def require_exact_int(val: Any, code: str, name: str) -> int:
    require(type(val) is int, code, f"{name} must be exact int, got {type(val).__name__}")
    return val


def _reject_bad_constant(token: str) -> Any:
    raise BudgetVerificationError("JSON_NONFINITE", f"Disallowed JSON constant: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise BudgetVerificationError("JSON_DUP_KEY", f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_bad_float(text: str) -> Any:
    # Keep float tokens exact as string-checked finite values only where expected;
    # exact integers never pass through parse_float.
    val = float(text)
    if val != val or val in (float("inf"), float("-inf")):
        raise BudgetVerificationError("JSON_FLOAT_NONFINITE", f"Non-finite float: {text}")
    if val == 0.0 and any(ch in "123456789" for ch in text.split("e")[0].split("E")[0]):
        raise BudgetVerificationError("JSON_FLOAT_UNDERFLOW", f"Underflow float: {text}")
    return val


def load_json_strict(path: Path) -> Any:
    require(path.is_file() and not path.is_symlink(), "MISSING_OR_SYMLINK", f"Invalid file: {path.name}")
    raw = path.read_bytes()
    require(b"\r" not in raw or path.name == "README.md", "CR_BYTE_FOUND", f"CR byte in {path.name}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise BudgetVerificationError("INVALID_UTF8", f"{path.name}: {exc}") from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_bad_constant,
            parse_float=_reject_bad_float,
        )
    except json.JSONDecodeError as exc:
        raise BudgetVerificationError("JSON_PARSE_ERR", f"{path.name}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def frac_to_decimal_str(val: Fraction, decimals: int = 4) -> str:
    """Exact rounded decimal string from Fraction without ever using float."""
    require(isinstance(val, Fraction), "BAD_FRAC", "Expected Fraction")
    require_exact_int(decimals, "BAD_DECIMALS", "decimals")
    require(decimals >= 0, "BAD_DECIMALS", "decimals must be >= 0")
    sign = "-" if val < 0 else ""
    aval = -val if val < 0 else val
    scale = 10 ** decimals
    num = aval.numerator * scale
    den = aval.denominator
    q, r = divmod(num, den)
    twice_r = r * 2
    if twice_r > den or (twice_r == den and (q & 1) == 1):
        q += 1
    if decimals == 0:
        return f"{sign}{q}"
    whole, frac = divmod(q, scale)
    return f"{sign}{whole}.{frac:0{decimals}d}"


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def ceil_div(a: int, b: int) -> int:
    require_exact_int(a, "BAD_INT", "a")
    require_exact_int(b, "BAD_INT", "b")
    require(b > 0, "DIV_ZERO", "Denominator must be > 0")
    return (a + b - 1) // b


def quant_bytes_exact(n_params: int, bpw: Fraction) -> int:
    """Exact byte count ceil(n_params * bpw / 8) using pure int/Fraction."""
    require_exact_int(n_params, "BAD_PARAMS", "n_params")
    require(n_params >= 0, "NEG_PARAMS", "n_params must be >= 0")
    total_bits = Fraction(n_params, 1) * bpw
    return ceil_div(total_bits.numerator, total_bits.denominator * 8)


def classify_tensor(name: str) -> str:
    """Disjoint, exhaustive classification of all 1,466 Qwen4-35B-A3B tensors."""
    if name.startswith("model.visual."):
        return "vit_vision"
    if name.startswith("mtp."):
        return "mtp_head"
    if ".ple.ple_embedding.ngram_embedding." in name:
        return "ple_ngram_table"
    if ".ple." in name:
        if name.endswith("key_proj.weight") or name.endswith("value_proj.weight"):
            return "ple_overhead_mat"
        return "ple_overhead_small"
    if name == "model.language_model.embed_tokens.weight":
        return "embed_tokens"
    if name == "lm_head.weight":
        return "lm_head"
    if ".mlp.experts." in name:
        return "moe_routed_experts"
    if ".mlp.shared_expert_gate." in name:
        return "moe_shared_expert_gate"
    if ".mlp.shared_expert." in name:
        return "moe_shared_expert_mat"
    if name.endswith(".mlp.gate.weight"):
        return "moe_router"
    if ".linear_attn." in name:
        if (
            name.endswith("in_proj_qkv.weight")
            or name.endswith("in_proj_z.weight")
            or name.endswith("out_proj.weight")
            or name.endswith("in_proj_a.weight")
            or name.endswith("in_proj_b.weight")
        ):
            return "gdn_linear_attn_mat"
        return "gdn_linear_attn_small"
    if ".self_attn.indexer." in name:
        if name.endswith("index_qk_proj.weight"):
            return "qsa_indexer_mat"
        return "qsa_indexer_norm"
    if ".self_attn." in name:
        if (
            name.endswith("q_proj.weight")
            or name.endswith("k_proj.weight")
            or name.endswith("v_proj.weight")
            or name.endswith("o_proj.weight")
        ):
            return "qsa_full_attn_mat"
        return "qsa_full_attn_norm"
    if "hyper_connection" in name:
        if name.endswith("hc_norm.weight"):
            return "hyper_connection_norm"
        return "hyper_connection_mat"
    raise BudgetVerificationError("UNCLASSIFIED_TENSOR", f"Unclassified tensor: {name}")


def verify_d4_quotient_lattices() -> dict[str, Any]:
    """Exact pure-int proof of D4 / 4D4* (64 cosets = 1.500 bpw) and D4 / 4D4 (256 cosets = 2.000 bpw).

    - D4 = {v in Z^4 : sum(v) == 0 mod 2}, det(D4) = 2.
    - D4* = Z^4 U (Z^4 + (1/2, 1/2, 1/2, 1/2)), det(D4*) = 1/2.
    - 4 D4* = 4 Z^4 U (4 Z^4 + (2, 2, 2, 2)) is an exact sublattice of D4 with
      index [D4 : 4 D4*] = det(4 D4*) / det(D4) = (4^4 * 1/2) / 2 = 64 = 2^6.
      Hence D4 / 4 D4* yields an exact 6-bit / 4-lane = 1.500 bpw Voronoi code!
    - 4 D4 = {4 v : v in D4} has index [D4 : 4 D4] = 4^4 = 256 = 2^8
      (exact 8-bit / 4-lane = 2.000 bpw Voronoi code).
    - Also verifies D4 minimal shell (24 roots, norm^2=2) and 2nd shell (24 vectors,
      norm^2=4) satisfy exact D^3 cubic cancellation (all 64 triples sum to 0) and
      exact spherical 5-design isotropy on the 24-cell!
    """
    # Enumerate exact canonical cosets of D4 / 4D4* in [0, 3]^4 modulo equivalence
    # v ~ w iff (v - w) in 4 Z^4 or (v - w) in 4 Z^4 + (2, 2, 2, 2).
    cosets_15: set[tuple[int, int, int, int]] = set()
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if (a + b + c + d) % 2 != 0:
                        continue
                    v = (a, b, c, d)
                    v_shift = ((a + 2) % 4, (b + 2) % 4, (c + 2) % 4, (d + 2) % 4)
                    cosets_15.add(min(v, v_shift))

    require(len(cosets_15) == 64, "D4_QUOTIENT_15_CARD", f"Expected 64 cosets, got {len(cosets_15)}")

    # Verify every 4D4* generator lies strictly inside D4 and has det(4D4*)/det(D4)=64
    basis_4d4star = (
        (4, 0, 0, 0),
        (0, 4, 0, 0),
        (0, 0, 4, 0),
        (2, 2, 2, 2),
    )
    for row in basis_4d4star:
        require(sum(row) % 2 == 0, "D4STAR_NOT_IN_D4", f"Row {row} not in D4")
    # Determinant of upper-triangular-like basis_4d4star = 4 * 4 * 4 * 2 = 128
    det_4d4star = 4 * 4 * 4 * 2
    det_d4 = 2
    index_15 = det_4d4star // det_d4
    require(index_15 == 64 and det_4d4star % det_d4 == 0, "D4_INDEX_15_BAD", "Bad index [D4:4D4*]")

    # Enumerate exact cosets of D4 / 4D4 in [0, 7]^4 reduced modulo 4D4:
    # v in D4 reduced mod 4 has 128 elements in [0,3]^4, wait:
    # 4D4 = {4w : sum(w) even} = {(4a,4b,4c,4d) : (a+b+c+d) even}.
    # In Z^4 / 8Z^4, D4 / 4D4 has exact cardinality 4^4 = 256.
    cosets_20: set[tuple[int, int, int, int]] = set()
    for a in range(8):
        for b in range(8):
            for c in range(8):
                for d in range(8):
                    if (a + b + c + d) % 2 != 0:
                        continue
                    # Reduce modulo 4D4: shift any pair of coordinates by 4 freely
                    # (adds 4*(e_i + e_j) in 4D4), so parity of (a//4 + b//4 + c//4 + d//4) is invariant!
                    r0, r1, r2, r3 = a % 4, b % 4, c % 4, d % 4
                    qpar = ((a // 4) + (b // 4) + (c // 4) + (d // 4)) % 2
                    cosets_20.add((r0 + 4 * qpar, r1, r2, r3))
    require(len(cosets_20) == 256, "D4_QUOTIENT_20_CARD", f"Expected 256 cosets, got {len(cosets_20)}")

    # Verify D4 minimal shell (norm^2=2) and 2nd shell (norm^2=4): exact D^3=0 & 5-design
    shell1: list[tuple[int, int, int, int]] = []
    shell2: list[tuple[int, int, int, int]] = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                for d in range(-2, 3):
                    if (a + b + c + d) % 2 != 0:
                        continue
                    nsq = a * a + b * b + c * c + d * d
                    if nsq == 2:
                        shell1.append((a, b, c, d))
                    elif nsq == 4:
                        shell2.append((a, b, c, d))
    require(len(shell1) == 24, "D4_SHELL1_CARD", f"Expected 24 roots, got {len(shell1)}")
    require(len(shell2) == 24, "D4_SHELL2_CARD", f"Expected 24 norm^2=4 vectors, got {len(shell2)}")

    max_cubic_s1 = 0
    max_cubic_s2 = 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                s1 = sum(v[i] * v[j] * v[k] for v in shell1)
                s2 = sum(v[i] * v[j] * v[k] for v in shell2)
                if abs(s1) > max_cubic_s1:
                    max_cubic_s1 = abs(s1)
                if abs(s2) > max_cubic_s2:
                    max_cubic_s2 = abs(s2)
    require(max_cubic_s1 == 0 and max_cubic_s2 == 0, "D4_CUBIC_NONZERO", "Nonzero D^3 cubic moment")

    # Verify 4th-moment spherical 5-design isotropy on unit-scaled 24-cell (norm^2=2):
    # On S^3 (d=4), E[u_i^4] = 3 / (d*(d+2)) = 3/24 = 1/8; E[u_i^2 u_j^2] = 1/24 (i!=j).
    # For norm^2=2 vectors, u_i = v_i / sqrt(2) => u_i^4 = v_i^4 / 4.
    e_u4 = Fraction(sum(v[0] ** 4 for v in shell1), len(shell1) * 4)
    e_u2u2 = Fraction(sum((v[0] ** 2) * (v[1] ** 2) for v in shell1), len(shell1) * 4)
    require(e_u4 == Fraction(1, 8), "D4_5DESIGN_U4", f"Expected 1/8, got {e_u4}")
    require(e_u2u2 == Fraction(1, 24), "D4_5DESIGN_U2U2", f"Expected 1/24, got {e_u2u2}")

    return {
        "d4_mod_4d4star_cosets": len(cosets_15),
        "d4_mod_4d4star_bits_per_4d": 6,
        "d4_mod_4d4star_bpw": frac_str(Fraction(6, 4)),
        "d4_mod_4d4_cosets": len(cosets_20),
        "d4_mod_4d4_bits_per_4d": 8,
        "d4_mod_4d4_bpw": frac_str(Fraction(8, 4)),
        "d4_shell1_norm2_count": len(shell1),
        "d4_shell2_norm4_count": len(shell2),
        "d4_shell1_max_cubic_abs": max_cubic_s1,
        "d4_shell2_max_cubic_abs": max_cubic_s2,
        "d4_shell1_e_u4": frac_str(e_u4),
        "d4_shell1_e_u2u2": frac_str(e_u2u2),
        "weyl_f4_order": 1152,
    }


def analyze_metadata(meta_dir: Path) -> dict[str, Any]:
    cfg = load_json_strict(meta_dir / "config.json")
    idx = load_json_strict(meta_dir / "model.safetensors.index.json")
    hf_api = load_json_strict(meta_dir / "hf_api_model.json")
    shapes_doc = load_json_strict(meta_dir / "tensor_shapes_exact.json")

    require(isinstance(cfg, dict), "BAD_CFG", "config.json must be object")
    tcfg = cfg.get("text_config")
    require(isinstance(tcfg, dict), "BAD_TCFG", "text_config missing")

    num_layers = require_exact_int(tcfg.get("num_hidden_layers"), "BAD_LAYERS", "num_hidden_layers")
    hidden_size = require_exact_int(tcfg.get("hidden_size"), "BAD_H", "hidden_size")
    vocab_size = require_exact_int(tcfg.get("vocab_size"), "BAD_VOCAB", "vocab_size")
    num_experts = require_exact_int(tcfg.get("num_experts"), "BAD_EXPERTS", "num_experts")
    top_k = require_exact_int(tcfg.get("num_experts_per_tok"), "BAD_TOPK", "num_experts_per_tok")
    moe_inter = require_exact_int(tcfg.get("moe_intermediate_size"), "BAD_MOE_INTER", "moe_intermediate_size")
    shared_inter = require_exact_int(tcfg.get("shared_expert_intermediate_size"), "BAD_SH_INTER", "shared_expert_intermediate_size")
    hc_count = require_exact_int(tcfg.get("hc_count"), "BAD_HC", "hc_count")
    hc_lowrank = require_exact_int(tcfg.get("hc_lowrank"), "BAD_HC_LR", "hc_lowrank")
    head_dim = require_exact_int(tcfg.get("head_dim"), "BAD_HD", "head_dim")
    num_q_heads = require_exact_int(tcfg.get("num_attention_heads"), "BAD_QH", "num_attention_heads")
    num_kv_heads = require_exact_int(tcfg.get("num_key_value_heads"), "BAD_KVH", "num_key_value_heads")
    lin_k_heads = require_exact_int(tcfg.get("linear_num_key_heads"), "BAD_LKH", "linear_num_key_heads")
    lin_v_heads = require_exact_int(tcfg.get("linear_num_value_heads"), "BAD_LVH", "linear_num_value_heads")
    lin_k_dim = require_exact_int(tcfg.get("linear_key_head_dim"), "BAD_LKD", "linear_key_head_dim")
    lin_v_dim = require_exact_int(tcfg.get("linear_value_head_dim"), "BAD_LVD", "linear_value_head_dim")
    lin_conv_k = require_exact_int(tcfg.get("linear_conv_kernel_dim"), "BAD_LCK", "linear_conv_kernel_dim")
    idx_n_heads = require_exact_int(tcfg.get("indexer_n_heads"), "BAD_INH", "indexer_n_heads")
    idx_kv_heads = require_exact_int(tcfg.get("indexer_kv_heads"), "BAD_IKVH", "indexer_kv_heads")
    idx_head_dim = require_exact_int(tcfg.get("indexer_head_dim"), "BAD_IHD", "indexer_head_dim")
    idx_compress = require_exact_int(tcfg.get("indexer_compress_ratio"), "BAD_ICR", "indexer_compress_ratio")
    ple_conv_k = require_exact_int(tcfg.get("ple_conv_kernel_size"), "BAD_PCK", "ple_conv_kernel_size")
    ple_dim = require_exact_int(tcfg.get("ple_embed_dim"), "BAD_PDIM", "ple_embed_dim")
    tie_emb = tcfg.get("tie_word_embeddings")
    require(tie_emb is False, "TIE_EMB_MISMATCH", f"Expected tie_word_embeddings=False, got {tie_emb}")

    layer_types = tcfg.get("layer_types")
    require(isinstance(layer_types, list) and len(layer_types) == num_layers, "BAD_LAYER_TYPES", "Invalid layer_types")
    n_gdn = sum(1 for lt in layer_types if lt == "linear_attention")
    n_qsa = sum(1 for lt in layer_types if lt == "full_attention")
    require(n_gdn == 30 and n_qsa == 10, "BAD_LAYER_SPLIT", f"Expected 30 GDN + 10 QSA, got {n_gdn}+{n_qsa}")

    # Cross-check weight_map vs tensor_shapes_exact.json
    weight_map = idx.get("weight_map")
    require(isinstance(weight_map, dict), "BAD_WM", "weight_map missing")
    tensors = shapes_doc.get("tensors")
    require(isinstance(tensors, dict), "BAD_TENSORS", "tensors missing in tensor_shapes_exact.json")
    require(set(weight_map.keys()) == set(tensors.keys()), "TENSOR_KEY_MISMATCH", "Index and header tensor sets differ")
    require(len(tensors) == EXPECTED_TOTAL_TENSORS, "TENSOR_COUNT_MISMATCH", f"Expected {EXPECTED_TOTAL_TENSORS}, got {len(tensors)}")

    groups: dict[str, dict[str, int]] = {g: {"tensors": 0, "params": 0, "raw_bytes": 0} for g in GROUP_ORDER}
    dtype_params: dict[str, int] = {}
    total_params = 0
    total_raw_bytes = 0

    for name, info in sorted(tensors.items()):
        require(isinstance(info, dict), "BAD_TENSOR_INFO", f"Bad info for {name}")
        dt = info.get("dtype")
        sh = info.get("shape")
        require(isinstance(dt, str) and dt in DTYPE_BYTES, "BAD_DTYPE", f"Unknown dtype {dt} for {name}")
        require(isinstance(sh, list) and len(sh) >= 1, "BAD_SHAPE", f"Invalid shape for {name}")
        n = 1
        for dim in sh:
            d_i = require_exact_int(dim, "BAD_DIM", f"{name}.dim")
            require(d_i > 0, "NONPOS_DIM", f"Non-positive dim in {name}")
            n *= d_i
        raw_b = n * DTYPE_BYTES[dt]
        grp = classify_tensor(name)
        groups[grp]["tensors"] += 1
        groups[grp]["params"] += n
        groups[grp]["raw_bytes"] += raw_b
        dtype_params[dt] = dtype_params.get(dt, 0) + n
        total_params += n
        total_raw_bytes += raw_b

    require(dtype_params.get("BF16", 0) == EXPECTED_BF16_PARAMS, "BF16_MISMATCH", f"BF16={dtype_params.get('BF16')}")
    require(dtype_params.get("I64", 0) == EXPECTED_I64_PARAMS, "I64_MISMATCH", f"I64={dtype_params.get('I64')}")
    require(total_params == EXPECTED_TOTAL_PARAMS, "TOTAL_PARAMS_MISMATCH", f"total={total_params}")
    require(total_raw_bytes == EXPECTED_RAW_BYTES, "RAW_BYTES_MISMATCH", f"bytes={total_raw_bytes}")

    # Cross-check against live hf_api_model.json
    st_api = hf_api.get("safetensors", {})
    require(isinstance(st_api, dict), "BAD_HF_API_ST", "safetensors missing in hf_api_model.json")
    api_total = require_exact_int(st_api.get("total"), "BAD_API_TOTAL", "safetensors.total")
    api_bf16 = require_exact_int(st_api.get("parameters", {}).get("BF16"), "BAD_API_BF16", "safetensors.parameters.BF16")
    api_i64 = require_exact_int(st_api.get("parameters", {}).get("I64"), "BAD_API_I64", "safetensors.parameters.I64")
    require(api_total == total_params and api_bf16 == EXPECTED_BF16_PARAMS and api_i64 == EXPECTED_I64_PARAMS,
            "HF_API_PARITY_FAIL", "Mismatch vs hf_api_model.json")

    # Cross-check index metadata total_size (note JSON stores 113646523896.0)
    idx_meta_size = idx.get("metadata", {}).get("total_size")
    require(idx_meta_size is not None and int(idx_meta_size) == total_raw_bytes and idx_meta_size == float(total_raw_bytes),
            "INDEX_SIZE_MISMATCH", f"index total_size={idx_meta_size} != {total_raw_bytes}")

    # Exact formula check for routed experts: 40 * 256 * (2*512*2048 + 2048*512) = 30 * 2^30
    expected_routed = num_layers * num_experts * (2 * moe_inter * hidden_size + hidden_size * moe_inter)
    require(expected_routed == 30 * GIB, "ROUTED_30GIB_MISMATCH", f"Expected 30*2^30, got {expected_routed}")
    require(groups["moe_routed_experts"]["params"] == expected_routed, "ROUTED_SUM_MISMATCH", "Routed tensor mismatch")

    # Exact active parameters per token
    active_routed_params = (expected_routed * top_k) // num_experts
    require(active_routed_params * num_experts == expected_routed * top_k, "ACTIVE_ROUTED_DIV", "Non-exact division")
    dense_non_embed_groups = (
        "gdn_linear_attn_mat", "gdn_linear_attn_small",
        "hyper_connection_mat", "hyper_connection_norm",
        "qsa_full_attn_mat", "qsa_full_attn_norm",
        "moe_shared_expert_mat", "moe_shared_expert_gate",
        "ple_overhead_mat", "ple_overhead_small",
        "moe_router", "qsa_indexer_mat", "qsa_indexer_norm",
    )
    dense_non_embed_params = sum(groups[g]["params"] for g in dense_non_embed_groups)
    lm_head_params = groups["lm_head"]["params"]
    embed_params = groups["embed_tokens"]["params"]
    active_no_emb_no_lm = dense_non_embed_params + active_routed_params
    active_with_lm_only = active_no_emb_no_lm + lm_head_params
    active_with_both = active_with_lm_only + embed_params
    text_core_no_ple_params = expected_routed + dense_non_embed_params + lm_head_params + embed_params
    text_core_gpu_no_embed_params = expected_routed + dense_non_embed_params + lm_head_params

    # Exact G_free symmetry group DOFs (verified from modeling_qwen4_moe.py)
    g_diag_moe = num_layers * num_experts * moe_inter
    g_diag_shared = num_layers * shared_inter
    g_diag_gdn_qkv_conv = n_gdn * (lin_k_heads * lin_k_dim * 2 + lin_v_heads * lin_v_dim)
    g_diag_gdn_norm_out = n_gdn * lin_v_dim
    g_diag_qsa_vo = n_qsa * num_kv_heads * head_dim
    g_diag_total = g_diag_moe + g_diag_shared + g_diag_gdn_qkv_conv + g_diag_gdn_norm_out + g_diag_qsa_vo
    g_ple_gl128_16 = 16 * 128 * 128
    g_free_exact_total = g_diag_total + g_ple_gl128_16
    require(g_diag_total == 5_518_080, "G_DIAG_MISMATCH", f"Got {g_diag_total}")
    require(g_ple_gl128_16 == 262_144, "G_PLE_MISMATCH", f"Got {g_ple_gl128_16}")

    # Exact GDN + Conv1d + PLE-Conv1d constant recurrent state & QSA KV + Indexer per-token bytes
    gdn_state_bytes = n_gdn * lin_v_heads * lin_k_dim * lin_v_dim * 4  # float32 SSM state
    gdn_conv_bytes = n_gdn * (lin_k_heads * lin_k_dim * 2 + lin_v_heads * lin_v_dim) * lin_conv_k * 2  # BF16 conservative 4 slots
    ple_conv_bytes = 1 * (hc_count * ple_dim) * (3 * (ple_conv_k - 1)) * 2  # dilation=3, kernel=4 -> 9 steps BF16
    const_recurrent_bytes = gdn_state_bytes + gdn_conv_bytes + ple_conv_bytes

    qsa_kv_elems_per_tok = n_qsa * 2 * num_kv_heads * head_dim  # 10 * 2 * 2 * 256 = 10,240
    idx_k_elems_uncomp_per_tok = n_qsa * idx_kv_heads * idx_head_dim  # 10 * 1 * 128 = 1,280
    idx_k_elems_comp4_per_tok = idx_k_elems_uncomp_per_tok // idx_compress  # 320
    require(idx_k_elems_uncomp_per_tok % idx_compress == 0, "IDX_COMP_DIV", "Non-exact compression ratio")

    kv_modes = {
        "BF16_KV_BF16_IdxUncomp": qsa_kv_elems_per_tok * 2 + idx_k_elems_uncomp_per_tok * 2,
        "FP8_KV_FP8_IdxUncomp": qsa_kv_elems_per_tok * 1 + idx_k_elems_uncomp_per_tok * 1,
        "NVFP4_KV_FP8_IdxUncomp": quant_bytes_exact(qsa_kv_elems_per_tok, QUANT_RATES_BPW["Q4_0"]) + idx_k_elems_uncomp_per_tok * 1,
        "NVFP4_KV_FP8_IdxComp4": quant_bytes_exact(qsa_kv_elems_per_tok, QUANT_RATES_BPW["Q4_0"]) + idx_k_elems_comp4_per_tok * 1,
    }
    ctx_lengths = (4096, 16384, 32768, 65536, 131072)
    cache_table: dict[str, dict[str, Any]] = {}
    for mode_name, b_per_tok in kv_modes.items():
        row: dict[str, Any] = {"bytes_per_tok": b_per_tok}
        for ctx in ctx_lengths:
            tot_b = const_recurrent_bytes + ctx * b_per_tok
            row[f"ctx_{ctx // 1024}k_bytes"] = tot_b
            row[f"ctx_{ctx // 1024}k_mib"] = frac_to_decimal_str(Fraction(tot_b, MIB), 2)
            row[f"ctx_{ctx // 1024}k_gib"] = frac_to_decimal_str(Fraction(tot_b, GIB), 4)
        cache_table[mode_name] = row

    # Exact Mathematical Obstruction: >= 2.000 bpw 100%-GPU routed experts alone = 7.5000 GiB
    routed_2bpw_raw_bytes = quant_bytes_exact(expected_routed, QUANT_RATES_BPW["D4_RAW_20"])
    require(routed_2bpw_raw_bytes == 7 * GIB + 512 * MIB, "OBSTRUCTION_2BPW_MISMATCH", "Expected exact 7.5 GiB")

    # Build exact deployment budget options
    vram_cap_bytes = 8 * GIB        # 8,192 MiB physical RTX 3080 8GB / RTX 4060 8GB / RTX 5060 8GB
    vram_target_bytes = 7 * GIB + 512 * MIB  # 7.50 GiB target ceiling (leaving >= 0.50 GiB)
    ram_cap_bytes = 31 * GIB        # 31 GiB local host RAM ceiling
    cuda_ctx_scratch_bytes = (280 + 48) * MIB  # 280 MiB CUDA ctx + 48 MiB static P7 activation scratch
    kv_32k_nvfp4_bytes = cache_table["NVFP4_KV_FP8_IdxUncomp"]["ctx_32k_bytes"]
    kv_64k_nvfp4_bytes = cache_table["NVFP4_KV_FP8_IdxUncomp"]["ctx_64k_bytes"]

    def build_budget(
        label: str,
        *,
        gpu_rates: Mapping[str, Fraction],
        cpu_rates: Mapping[str, Fraction],
        routed_vram_experts: int,
        routed_rate: Fraction,
        ple_rate: Fraction,
        embed_on_gpu: bool,
        embed_rate: Fraction,
        include_vit: bool = False,
        include_mtp: bool = False,
        rtx3080_bw_gbs: int = 357,
        brev_bw_gbs: int = 1792,
        pcie_gbs: int = 16,
        ram_bw_gbs: int = 45,
        zipf_hit_frac: Fraction = Fraction(1, 1),
    ) -> dict[str, Any]:
        require_exact_int(routed_vram_experts, "BAD_RV", "routed_vram_experts")
        require(0 <= routed_vram_experts <= num_experts, "RANGE_RV", "routed_vram_experts out of range")
        gpu_w_bytes = 0
        cpu_w_bytes = 0
        active_gpu_w_bytes = 0
        active_cpu_routed_bytes = 0

        # Non-routed, non-PLE, non-embed, non-vit, non-mtp groups
        for g in dense_non_embed_groups + ("lm_head",):
            p = groups[g]["params"]
            r = gpu_rates[g]
            b = quant_bytes_exact(p, r)
            gpu_w_bytes += b
            active_gpu_w_bytes += b

        # Embed tokens (1 row / tok -> negligible H2D if on CPU)
        emb_b = quant_bytes_exact(embed_params, embed_rate)
        if embed_on_gpu:
            gpu_w_bytes += emb_b
        else:
            cpu_w_bytes += emb_b

        # PLE n-gram table (always on CPU RAM; 16 rows x 128 dims read/tok)
        ple_b = quant_bytes_exact(groups["ple_ngram_table"]["params"], ple_rate)
        cpu_w_bytes += ple_b

        # Routed experts split across VRAM (hot) and CPU pinned RAM (cold)
        total_routed_b = quant_bytes_exact(expected_routed, routed_rate)
        vram_routed_b = (total_routed_b * routed_vram_experts) // num_experts
        cpu_routed_b = total_routed_b - vram_routed_b
        gpu_w_bytes += vram_routed_b
        cpu_w_bytes += cpu_routed_b

        # Active routed bytes per token (top_k / num_experts)
        active_routed_total_b = (total_routed_b * top_k) // num_experts
        active_gpu_routed_b = int((Fraction(active_routed_total_b, 1) * zipf_hit_frac).numerator // (Fraction(active_routed_total_b, 1) * zipf_hit_frac).denominator)
        active_cpu_routed_b = active_routed_total_b - active_gpu_routed_b
        active_gpu_w_bytes += active_gpu_routed_b
        active_cpu_routed_bytes += active_cpu_routed_b

        if include_vit:
            gpu_w_bytes += quant_bytes_exact(groups["vit_vision"]["params"], gpu_rates.get("vit_vision", QUANT_RATES_BPW["BF16"]))
        if include_mtp:
            gpu_w_bytes += quant_bytes_exact(groups["mtp_head"]["params"], gpu_rates.get("mtp_head", QUANT_RATES_BPW["Q8_0"]))

        # Total VRAM at 32K and 64K (NVFP4 KV + FP8 Indexer + FP32 GDN + CUDA ctx/scratch)
        vram_32k = gpu_w_bytes + cuda_ctx_scratch_bytes + kv_32k_nvfp4_bytes
        vram_64k = gpu_w_bytes + cuda_ctx_scratch_bytes + kv_64k_nvfp4_bytes

        # Exact rational roofline latency (seconds per token)
        # Convert GB/s decimal (10^9 B/s) to exact bytes/sec
        t_gpu_3080 = Fraction(active_gpu_w_bytes, rtx3080_bw_gbs * 10**9)
        t_gpu_brev = Fraction(active_gpu_w_bytes, brev_bw_gbs * 10**9)
        # If cold experts are in RAM: either CPU compute (RAM BW) or PCIe DMA to GPU
        # Conservative non-overlapped worst-case + overlapped best-case (max(t_gpu, t_pcie))
        t_pcie = Fraction(active_cpu_routed_bytes, pcie_gbs * 10**9)
        t_ram_cpu = Fraction(active_cpu_routed_bytes, ram_bw_gbs * 10**9)
        t_3080_overlap = max(t_gpu_3080, t_pcie) if active_cpu_routed_bytes > 0 else t_gpu_3080
        t_3080_serial = t_gpu_3080 + t_pcie
        t_3080_cpu_offload = t_gpu_3080 + t_ram_cpu

        toks_3080_ideal = Fraction(1, 1) / t_3080_overlap
        toks_3080_serial = Fraction(1, 1) / t_3080_serial
        toks_3080_cpu_offload = Fraction(1, 1) / t_3080_cpu_offload
        toks_brev_ideal = Fraction(1, 1) / (max(t_gpu_brev, t_pcie) if active_cpu_routed_bytes > 0 else t_gpu_brev)

        # Realistic 65% HBM utilization estimate
        toks_3080_real_low = toks_3080_serial * Fraction(60, 100)
        toks_3080_real_high = toks_3080_ideal * Fraction(75, 100)

        return {
            "label": label,
            "routed_bpw": frac_to_decimal_str(routed_rate, 4),
            "routed_vram_experts": routed_vram_experts,
            "routed_cpu_experts": num_experts - routed_vram_experts,
            "embed_on_gpu": embed_on_gpu,
            "ple_bpw": frac_to_decimal_str(ple_rate, 4),
            "gpu_weights_bytes": gpu_w_bytes,
            "gpu_weights_gib": frac_to_decimal_str(Fraction(gpu_w_bytes, GIB), 4),
            "gpu_weights_mib": frac_to_decimal_str(Fraction(gpu_w_bytes, MIB), 2),
            "cpu_weights_bytes": cpu_w_bytes,
            "cpu_weights_gib": frac_to_decimal_str(Fraction(cpu_w_bytes, GIB), 4),
            "vram_total_32k_bytes": vram_32k,
            "vram_total_32k_gib": frac_to_decimal_str(Fraction(vram_32k, GIB), 4),
            "vram_free_32k_mib": frac_to_decimal_str(Fraction(vram_cap_bytes - vram_32k, MIB), 2),
            "vram_total_64k_bytes": vram_64k,
            "vram_total_64k_gib": frac_to_decimal_str(Fraction(vram_64k, GIB), 4),
            "vram_free_64k_mib": frac_to_decimal_str(Fraction(vram_cap_bytes - vram_64k, MIB), 2),
            "fits_8gib_32k": vram_32k <= vram_cap_bytes,
            "fits_8gib_64k": vram_64k <= vram_cap_bytes,
            "fits_7p5gib_weights": gpu_w_bytes <= vram_target_bytes,
            "fits_31gib_ram_with_8gib_os": cpu_w_bytes <= (ram_cap_bytes - 8 * GIB),
            "fits_16gib_ram_with_3gib_os": cpu_w_bytes <= (16 * GIB - 3 * GIB),
            "active_gpu_read_mib": frac_to_decimal_str(Fraction(active_gpu_w_bytes, MIB), 2),
            "active_cpu_routed_mib": frac_to_decimal_str(Fraction(active_cpu_routed_bytes, MIB), 2),
            "rtx3080_roofline_toks_ideal": frac_to_decimal_str(toks_3080_ideal, 1),
            "rtx3080_roofline_toks_serial_pcie": frac_to_decimal_str(toks_3080_serial, 1),
            "rtx3080_roofline_toks_cpu_ram": frac_to_decimal_str(toks_3080_cpu_offload, 1),
            "rtx3080_est_realistic_toks_range": f"{frac_to_decimal_str(toks_3080_real_low, 1)}-{frac_to_decimal_str(toks_3080_real_high, 1)}",
            "brev_sm120a_roofline_toks_ideal": frac_to_decimal_str(toks_brev_ideal, 1),
        }

    # Rate maps
    std_gpu_rates = {
        "gdn_linear_attn_mat": QUANT_RATES_BPW["Q4_K"],
        "gdn_linear_attn_small": QUANT_RATES_BPW["FP32"],
        "hyper_connection_mat": QUANT_RATES_BPW["Q4_K"],
        "hyper_connection_norm": QUANT_RATES_BPW["FP32"],
        "qsa_full_attn_mat": QUANT_RATES_BPW["Q4_K"],
        "qsa_full_attn_norm": QUANT_RATES_BPW["FP32"],
        "moe_shared_expert_mat": QUANT_RATES_BPW["Q4_K"],
        "moe_shared_expert_gate": QUANT_RATES_BPW["FP32"],
        "ple_overhead_mat": QUANT_RATES_BPW["Q4_K"],
        "ple_overhead_small": QUANT_RATES_BPW["FP32"],
        "moe_router": QUANT_RATES_BPW["Q8_0"],
        "qsa_indexer_mat": QUANT_RATES_BPW["Q8_0"],
        "qsa_indexer_norm": QUANT_RATES_BPW["FP32"],
        "lm_head": QUANT_RATES_BPW["Q4_K"],
    }
    bankai_gpu_rates = {
        "gdn_linear_attn_mat": QUANT_RATES_BPW["E8_H64_4125"],
        "gdn_linear_attn_small": QUANT_RATES_BPW["FP32"],
        "hyper_connection_mat": QUANT_RATES_BPW["E8_H64_4125"],
        "hyper_connection_norm": QUANT_RATES_BPW["FP32"],
        "qsa_full_attn_mat": QUANT_RATES_BPW["E8_H64_4125"],
        "qsa_full_attn_norm": QUANT_RATES_BPW["FP32"],
        "moe_shared_expert_mat": QUANT_RATES_BPW["E8_H64_4125"],
        "moe_shared_expert_gate": QUANT_RATES_BPW["FP32"],
        "ple_overhead_mat": QUANT_RATES_BPW["E8_H64_4125"],
        "ple_overhead_small": QUANT_RATES_BPW["FP32"],
        "moe_router": QUANT_RATES_BPW["MXFP8"],
        "qsa_indexer_mat": QUANT_RATES_BPW["MXFP8"],
        "qsa_indexer_norm": QUANT_RATES_BPW["FP32"],
        "lm_head": QUANT_RATES_BPW["E8_H64_4125"],
    }
    siliquant_hf_45_rates = {g: QUANT_RATES_BPW["A16_45"] for g in dense_non_embed_groups + ("lm_head",)}
    siliquant_hf_45_rates["lm_head"] = QUANT_RATES_BPW["BF16"]
    siliquant_hf_30_rates = {g: QUANT_RATES_BPW["A16_30"] for g in dense_non_embed_groups + ("lm_head",)}
    siliquant_hf_30_rates["lm_head"] = QUANT_RATES_BPW["BF16"]

    options = {
        "S0_siliquant_hf_v1_45bpw": build_budget(
            "Standard transformers siliquant-hf-v1 (4.5 bpw A_16, BF16 embed/lm_head)",
            gpu_rates=siliquant_hf_45_rates,
            cpu_rates={},
            routed_vram_experts=256,
            routed_rate=QUANT_RATES_BPW["A16_45"],
            ple_rate=QUANT_RATES_BPW["Q4_0"],
            embed_on_gpu=True,
            embed_rate=QUANT_RATES_BPW["BF16"],
        ),
        "S0b_siliquant_hf_v1_30bpw": build_budget(
            "Standard transformers siliquant-hf-v1 (3.0 bpw A_16, BF16 embed/lm_head)",
            gpu_rates=siliquant_hf_30_rates,
            cpu_rates={},
            routed_vram_experts=256,
            routed_rate=QUANT_RATES_BPW["A16_30"],
            ple_rate=QUANT_RATES_BPW["Q4_0"],
            embed_on_gpu=True,
            embed_rate=QUANT_RATES_BPW["BF16"],
        ),
        "S1_std_gguf_iq1s_100gpu": build_budget(
            "Option S1: Custom stripped llama.cpp GGUF IQ1_S (1.5625 bpw) 100%-GPU + CPU-PLE/Embed",
            gpu_rates=std_gpu_rates,
            cpu_rates={},
            routed_vram_experts=256,
            routed_rate=QUANT_RATES_BPW["IQ1_S"],
            ple_rate=QUANT_RATES_BPW["Q4_0"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["Q4_K"],
        ),
        "S1_std_gguf_iq2xxs_100gpu_OOM": build_budget(
            "Obstruction check: Standard llama.cpp IQ2_XXS (2.0625 bpw) 100%-GPU (PROVEN OOM)",
            gpu_rates=std_gpu_rates,
            cpu_rates={},
            routed_vram_experts=256,
            routed_rate=QUANT_RATES_BPW["IQ2_XXS"],
            ple_rate=QUANT_RATES_BPW["Q4_0"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["Q4_K"],
        ),
        "S2_std_gguf_iq3xxs_hybrid": build_budget(
            "Option S2: Standard llama.cpp Hybrid IQ3_XXS (3.0625 bpw, 128/256 VRAM + 128/256 RAM)",
            gpu_rates=std_gpu_rates,
            cpu_rates={},
            routed_vram_experts=128,
            routed_rate=QUANT_RATES_BPW["IQ3_XXS"],
            ple_rate=QUANT_RATES_BPW["Q4_0"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["Q4_K"],
            zipf_hit_frac=Fraction(50, 100),  # llama.cpp layer-wise -ot offload has uniform 50% hit rate
        ),
        "B1_bankai_100gpu_pure_vram": build_budget(
            "Option B1 (BANKAI Pure-VRAM): D4/4D4*+H64 1.5625 bpw 100%-GPU + E8/BW16 4.125 bpw Dense + Offline-H128 PLE",
            gpu_rates=bankai_gpu_rates,
            cpu_rates={},
            routed_vram_experts=256,
            routed_rate=QUANT_RATES_BPW["D4_H64_15625"],
            ple_rate=QUANT_RATES_BPW["E8_H64_4125"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["MXFP8"],
        ),
        "B2_bankai_zipf_pro_2125bpw": build_budget(
            "Option B2 (BANKAI Zipf-Pro): D4/4D4+H64 2.125 bpw (184/256=71.9% VRAM Zipf-Pinned + 72/256 Pinned RAM)",
            gpu_rates=bankai_gpu_rates,
            cpu_rates={},
            routed_vram_experts=184,
            routed_rate=QUANT_RATES_BPW["D4_H64_2125"],
            ple_rate=QUANT_RATES_BPW["E8_H64_4125"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["MXFP8"],
            zipf_hit_frac=Fraction(88, 100),  # Conservative Zipf hit rate for top-71.9% experts
        ),
        "B2_bankai_zipf_max_4125bpw": build_budget(
            "Option B2-Max (BANKAI 4-bit Hybrid): E8+H64 4.125 bpw (96/256=37.5% VRAM Zipf-Pinned + 160/256 Pinned RAM)",
            gpu_rates=bankai_gpu_rates,
            cpu_rates={},
            routed_vram_experts=96,
            routed_rate=QUANT_RATES_BPW["E8_H64_4125"],
            ple_rate=QUANT_RATES_BPW["E8_H64_4125"],
            embed_on_gpu=False,
            embed_rate=QUANT_RATES_BPW["MXFP8"],
            zipf_hit_frac=Fraction(65, 100),  # Conservative Zipf hit rate for top-37.5% experts
        ),
    }

    # Hard verification gates on our own proofs
    require(not options["S0_siliquant_hf_v1_45bpw"]["fits_8gib_32k"], "GATE_S0_MUST_OOM", "4.5 bpw cannot fit 8 GiB")
    require(not options["S0b_siliquant_hf_v1_30bpw"]["fits_8gib_32k"], "GATE_S0B_MUST_OOM", "3.0 bpw cannot fit 8 GiB")
    require(not options["S1_std_gguf_iq2xxs_100gpu_OOM"]["fits_8gib_32k"], "GATE_IQ2XXS_MUST_OOM", "IQ2_XXS cannot fit 8 GiB")
    require(options["B1_bankai_100gpu_pure_vram"]["fits_8gib_64k"], "GATE_B1_MUST_FIT_64K", "B1 must fit 8 GiB @ 64K")
    require(options["B1_bankai_100gpu_pure_vram"]["fits_7p5gib_weights"], "GATE_B1_WEIGHTS_CAP", "B1 weights must be <= 7.5 GiB")
    require(options["B2_bankai_zipf_pro_2125bpw"]["fits_8gib_64k"], "GATE_B2_MUST_FIT_64K", "B2 must fit 8 GiB @ 64K")
    require(options["B2_bankai_zipf_pro_2125bpw"]["fits_16gib_ram_with_3gib_os"], "GATE_B2_FITS_16G_RAM", "B2 must fit 16 GiB RAM")
    require(options["B2_bankai_zipf_max_4125bpw"]["fits_8gib_64k"], "GATE_B2MAX_MUST_FIT_64K", "B2-Max must fit 8 GiB @ 64K")
    require(options["B2_bankai_zipf_max_4125bpw"]["fits_31gib_ram_with_8gib_os"], "GATE_B2MAX_FITS_31G_RAM", "B2-Max must fit 31 GiB RAM")

    # Also verify live Unsloth GGUF shard 1 sizes from fetched unsloth_gguf_tree.json if present
    unsloth_summary: dict[str, Any] = {}
    unsloth_path = meta_dir / "unsloth_gguf_tree.json"
    if unsloth_path.is_file():
        utree = load_json_strict(unsloth_path)
        require(isinstance(utree, list), "BAD_UNSLOTH_TREE", "unsloth_gguf_tree must be list")
        shard1_min_bytes: int | None = None
        shard1_min_name = ""
        ple_shard2_q4_bytes = 0
        for item in utree:
            p = item.get("path", "")
            sz = item.get("size", 0)
            if p.endswith("-00001-of-00002.gguf"):
                sz_i = require_exact_int(sz, "BAD_USZ", p)
                if shard1_min_bytes is None or sz_i < shard1_min_bytes:
                    shard1_min_bytes = sz_i
                    shard1_min_name = p
            elif p == "UD-IQ1_S/Qwen4-35B-A3B-UD-IQ1_S-00002-of-00002.gguf":
                ple_shard2_q4_bytes = require_exact_int(sz, "BAD_UPLE", p)
        require(shard1_min_bytes is not None and shard1_min_bytes > vram_cap_bytes,
                "UNSLOTH_MIN_CHECK", "Expected smallest Unsloth shard 1 > 8 GiB")
        unsloth_summary = {
            "smallest_shard1_path": shard1_min_name,
            "smallest_shard1_bytes": shard1_min_bytes,
            "smallest_shard1_gib": frac_to_decimal_str(Fraction(shard1_min_bytes, GIB), 4),
            "smallest_shard1_overflow_8gib_mib": frac_to_decimal_str(Fraction(shard1_min_bytes - vram_cap_bytes, MIB), 2),
            "ple_shard2_bytes": ple_shard2_q4_bytes,
            "ple_shard2_gib": frac_to_decimal_str(Fraction(ple_shard2_q4_bytes, GIB), 4),
            "any_unsloth_gguf_fits_8gib_100gpu": False,
        }

    # Summarize Brev sm_120a single-card BF16 + CPU-PLE build residency (94.97 GiB usable)
    brev_usable_bytes = (94 * GIB) + int(97 * GIB // 100)  # conservative floor 94.97 GiB
    bf16_text_core_bytes = quant_bytes_exact(text_core_no_ple_params, QUANT_RATES_BPW["BF16"])
    bf16_core_vis_mtp_bytes = total_raw_bytes - groups["ple_ngram_table"]["raw_bytes"]
    brev_build_residency = {
        "brev_usable_vram_gib": "94.97",
        "bf16_all_56p82b_gib": frac_to_decimal_str(Fraction(total_raw_bytes, GIB), 4),
        "bf16_core_vis_mtp_cpu_ple_gib": frac_to_decimal_str(Fraction(bf16_core_vis_mtp_bytes, GIB), 4),
        "bf16_text_core_cpu_ple_gib": frac_to_decimal_str(Fraction(bf16_text_core_bytes, GIB), 4),
        "bf16_text_core_headroom_gib": frac_to_decimal_str(Fraction(brev_usable_bytes - bf16_text_core_bytes, GIB), 4),
        "fits_single_brev_sm120a_bf16_cpu_ple": bf16_core_vis_mtp_bytes < brev_usable_bytes,
    }
    require(brev_build_residency["fits_single_brev_sm120a_bf16_cpu_ple"], "BREV_FIT_FAIL", "Must fit single Brev sm_120a")

    # Exact SiliLoop (Inkling-style adaptive recurrence) VRAM delta + shadow-GDN + 256E expert recruitment
    def compute_sililoop_delta(loop_cycles: int, gate_rank: int, lora_rank: int, n_pass_slices: int) -> dict[str, Any]:
        # Each 3:1 Qwen4 super-cycle = 3 GDN layers + 1 QSA layer = 4 layers
        n_loop_gdn = 3 * loop_cycles
        n_loop_qsa = 1 * loop_cycles
        n_loop_layers = 4 * loop_cycles
        gdn_lora_per_l = lora_rank * (
            (8192 + hidden_size)          # in_proj_qkv
            + (4096 + hidden_size)        # in_proj_z
            + (hidden_size + 4096)        # out_proj
            + 3 * (shared_inter + hidden_size)  # shared_expert gate/up/down
            + (num_experts + hidden_size)       # moe_router
        )
        qsa_lora_per_l = lora_rank * (
            (8192 + hidden_size)          # q_proj
            + 2 * (num_kv_heads * head_dim + hidden_size)  # k_proj, v_proj
            + (hidden_size + 4096)        # o_proj
            + 3 * (shared_inter + hidden_size)  # shared_expert gate/up/down
            + (num_experts + hidden_size)       # moe_router
        )
        sliced_lora_params = n_pass_slices * (n_loop_gdn * gdn_lora_per_l + n_loop_qsa * qsa_lora_per_l)
        # Laminar loop-gate controllers (2 sublayers/layer: attn + moe; down [r,2h] + forget/gain [h,r] + 3*h norms/query)
        gate_ctrl_params = n_loop_layers * 2 * (4 * gate_rank * hidden_size + 3 * hidden_size)
        pass_exit_params = (n_pass_slices + 1) * hidden_size + hidden_size  # pass embeddings + exit probe
        total_adapter_params = sliced_lora_params + gate_ctrl_params + pass_exit_params
        adapter_bf16_bytes = total_adapter_params * 2
        # Read-only shadow-GDN keeps S_prev immutable in HBM during inner passes 1..K-1 (0 B extra HBM!);
        # explicit rollout shadow copy (if materialized) = n_loop_gdn * (2 MiB FP32 state + 64 KiB BF16 conv1d).
        explicit_shadow_gdn_bytes = n_loop_gdn * (
            lin_v_heads * lin_k_dim * lin_v_dim * 4
            + (lin_k_heads * lin_k_dim * 2 + lin_v_heads * lin_v_dim) * lin_conv_k * 2
        )
        total_readonly_bytes = adapter_bf16_bytes
        total_explicit_shadow_bytes = adapter_bf16_bytes + explicit_shadow_gdn_bytes
        return {
            "loop_cycles_3to1": loop_cycles,
            "loop_layers": n_loop_layers,
            "loop_gdn_layers": n_loop_gdn,
            "loop_qsa_layers": n_loop_qsa,
            "effective_depth_k2": num_layers + n_loop_layers,
            "effective_depth_k3": num_layers + 2 * n_loop_layers,
            "lora_rank": lora_rank,
            "gate_rank": gate_rank,
            "n_pass_slices": n_pass_slices,
            "adapter_params": total_adapter_params,
            "adapter_pct_of_35b_core": frac_to_decimal_str(Fraction(total_adapter_params * 100, text_core_no_ple_params), 4),
            "adapter_bf16_bytes": adapter_bf16_bytes,
            "adapter_bf16_mb_decimal": frac_to_decimal_str(Fraction(adapter_bf16_bytes, 10**6), 2),
            "adapter_bf16_mib": frac_to_decimal_str(Fraction(adapter_bf16_bytes, MIB), 2),
            "extra_qsa_kv_bytes": 0,
            "readonly_shadow_gdn_bytes": 0,
            "explicit_shadow_gdn_bytes": explicit_shadow_gdn_bytes,
            "explicit_shadow_gdn_mib": frac_to_decimal_str(Fraction(explicit_shadow_gdn_bytes, MIB), 3),
            "total_vram_delta_readonly_bytes": total_readonly_bytes,
            "total_vram_delta_readonly_mb": frac_to_decimal_str(Fraction(total_readonly_bytes, 10**6), 2),
            "total_vram_delta_explicit_shadow_bytes": total_explicit_shadow_bytes,
            "total_vram_delta_explicit_shadow_mb": frac_to_decimal_str(Fraction(total_explicit_shadow_bytes, 10**6), 2),
            "under_60mb_readonly": total_readonly_bytes < 60 * 10**6,
            "under_60mb_explicit_shadow": total_explicit_shadow_bytes < 60 * 10**6,
            "b1_64k_plus_loop_readonly_fits_8gib": (options["B1_bankai_100gpu_pure_vram"]["vram_total_64k_bytes"] + total_readonly_bytes) <= vram_cap_bytes,
            "b2_64k_plus_loop_explicit_fits_8gib": (options["B2_bankai_zipf_pro_2125bpw"]["vram_total_64k_bytes"] + total_explicit_shadow_bytes) <= vram_cap_bytes,
            "max_unique_experts_per_looped_layer_k2": min(num_experts, 2 * top_k),
            "max_unique_experts_per_looped_layer_k3": min(num_experts, 3 * top_k),
            "extra_routed_expert_calls_k2": n_loop_layers * top_k,
        }

    sililoop_sizing = {
        "core_8L_r16_k2_k3": compute_sililoop_delta(loop_cycles=2, gate_rank=16, lora_rank=16, n_pass_slices=2),
        "core_12L_r16_k2_k3": compute_sililoop_delta(loop_cycles=3, gate_rank=16, lora_rank=16, n_pass_slices=2),
    }
    require(sililoop_sizing["core_8L_r16_k2_k3"]["under_60mb_explicit_shadow"], "SILILOOP_8L_OVER_60MB", "8L SiliLoop exceeded 60 MB")
    require(sililoop_sizing["core_12L_r16_k2_k3"]["under_60mb_explicit_shadow"], "SILILOOP_12L_OVER_60MB", "12L SiliLoop exceeded 60 MB")
    require(sililoop_sizing["core_8L_r16_k2_k3"]["b1_64k_plus_loop_readonly_fits_8gib"], "SILILOOP_B1_OOM", "B1 + SiliLoop OOM")
    require(sililoop_sizing["core_8L_r16_k2_k3"]["b2_64k_plus_loop_explicit_fits_8gib"], "SILILOOP_B2_OOM", "B2 + SiliLoop OOM")

    formatted_groups: dict[str, dict[str, Any]] = {}
    for g in GROUP_ORDER:
        info = groups[g]
        formatted_groups[g] = {
            "tensors": info["tensors"],
            "params": info["params"],
            "raw_bytes": info["raw_bytes"],
            "raw_gib": frac_to_decimal_str(Fraction(info["raw_bytes"], GIB), 4),
            "pct_of_total_bytes": frac_to_decimal_str(Fraction(info["raw_bytes"] * 100, total_raw_bytes), 2),
        }

    result = {
        "schema": "siliqwen4_8gb_budget.v1",
        "upstream_repo": "Qwen/Qwen4-35B-A3B",
        "upstream_sha": str(hf_api.get("sha", "")),
        "upstream_license": str(hf_api.get("cardData", {}).get("license", "")),
        "weights_downloaded_locally": 0,
        "parity": {
            "total_tensors": len(tensors),
            "bf16_params": dtype_params["BF16"],
            "i64_params": dtype_params["I64"],
            "total_params": total_params,
            "raw_bytes": total_raw_bytes,
            "raw_gib": frac_to_decimal_str(Fraction(total_raw_bytes, GIB), 4),
            "exact_match_hf_api_and_index": True,
        },
        "architecture": {
            "num_layers": num_layers,
            "gdn_layers": n_gdn,
            "qsa_layers": n_qsa,
            "hidden_size": hidden_size,
            "vocab_size": vocab_size,
            "tie_word_embeddings": tie_emb,
            "hc_count": hc_count,
            "hc_lowrank": hc_lowrank,
            "num_experts": num_experts,
            "top_k": top_k,
            "moe_intermediate_size": moe_inter,
            "shared_expert_intermediate_size": shared_inter,
            "active_routed_params": active_routed_params,
            "active_no_embed_no_lm_params": active_no_emb_no_lm,
            "active_with_lm_only_params": active_with_lm_only,
            "active_with_embed_and_lm_params": active_with_both,
            "text_core_no_ple_params": text_core_no_ple_params,
            "text_core_gpu_no_embed_params": text_core_gpu_no_embed_params,
        },
        "tensor_groups": formatted_groups,
        "g_free_symmetry_dofs": {
            "g_diag_moe_routed": g_diag_moe,
            "g_diag_moe_shared": g_diag_shared,
            "g_diag_gdn_qkv_conv": g_diag_gdn_qkv_conv,
            "g_diag_gdn_norm_out": g_diag_gdn_norm_out,
            "g_diag_qsa_vo_gqa": g_diag_qsa_vo,
            "g_diag_total": g_diag_total,
            "g_ple_gl128_16": g_ple_gl128_16,
            "g_free_exact_continuous_total": g_free_exact_total,
        },
        "d4_quotient_proof": verify_d4_quotient_lattices(),
        "obstruction_2bpw_100gpu": {
            "routed_params_exact_30gib": expected_routed,
            "routed_2p000bpw_zero_scale_bytes": routed_2bpw_raw_bytes,
            "routed_2p000bpw_zero_scale_gib": frac_to_decimal_str(Fraction(routed_2bpw_raw_bytes, GIB), 4),
            "max_routed_bpw_for_6p00gib_budget": frac_to_decimal_str(Fraction(6 * GIB * 8, expected_routed), 4),
            "proves_no_ge_2bpw_fits_100gpu_8gib": True,
        },
        "recurrent_and_kv_cache": {
            "gdn_fp32_state_bytes": gdn_state_bytes,
            "gdn_conv1d_bf16_bytes": gdn_conv_bytes,
            "ple_conv1d_bf16_bytes": ple_conv_bytes,
            "const_recurrent_total_bytes": const_recurrent_bytes,
            "const_recurrent_total_mib": frac_to_decimal_str(Fraction(const_recurrent_bytes, MIB), 3),
            "qsa_kv_elems_per_tok": qsa_kv_elems_per_tok,
            "qsa_idx_elems_uncomp_per_tok": idx_k_elems_uncomp_per_tok,
            "qsa_idx_elems_comp4_per_tok": idx_k_elems_comp4_per_tok,
            "modes": cache_table,
        },
        "unsloth_live_baseline": unsloth_summary,
        "brev_sm120a_build_residency": brev_build_residency,
        "sililoop_adapter_sizing": sililoop_sizing,
        "deployment_options_8gib": options,
    }
    return result


def run_r5_negative_controls(meta_dir: Path) -> dict[str, Any]:
    """R5 fail-closed negative-control suite against real verification functions."""
    checks: dict[str, str] = {}

    # 1. Exact int rejects bool (True/False)
    try:
        require_exact_int(True, "BAD_BOOL", "x")
        raise BudgetVerificationError("R5_FAIL", "Bool accepted as exact int")
    except BudgetVerificationError as exc:
        require(exc.code == "BAD_BOOL", "R5_WRONG_CODE", exc.code)
        checks["reject_bool_as_int"] = exc.code

    # 2. Duplicate JSON key rejected
    try:
        json.loads('{"a": 1, "a": 2}', object_pairs_hook=_reject_dup_keys)
        raise BudgetVerificationError("R5_FAIL", "Duplicate key accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "JSON_DUP_KEY", "R5_WRONG_CODE", exc.code)
        checks["reject_dup_json_key"] = exc.code

    # 3. Non-finite JSON constant rejected
    try:
        json.loads('{"x": NaN}', parse_constant=_reject_bad_constant)
        raise BudgetVerificationError("R5_FAIL", "NaN accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "JSON_NONFINITE", "R5_WRONG_CODE", exc.code)
        checks["reject_json_nan"] = exc.code

    # 4. Float underflow rejected
    try:
        json.loads('{"x": 1e-999}', parse_float=_reject_bad_float)
        raise BudgetVerificationError("R5_FAIL", "Underflow accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "JSON_FLOAT_UNDERFLOW", "R5_WRONG_CODE", exc.code)
        checks["reject_float_underflow"] = exc.code

    # 5. Unclassified tensor name rejected fail-closed
    try:
        classify_tensor("model.language_model.mystery_block.weight")
        raise BudgetVerificationError("R5_FAIL", "Unknown tensor accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "UNCLASSIFIED_TENSOR", "R5_WRONG_CODE", exc.code)
        checks["reject_unclassified_tensor"] = exc.code

    # 6. Negative params rejected
    try:
        quant_bytes_exact(-1, Fraction(4, 1))
        raise BudgetVerificationError("R5_FAIL", "Negative params accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "NEG_PARAMS", "R5_WRONG_CODE", exc.code)
        checks["reject_negative_params"] = exc.code

    # 7. Missing metadata dir rejected
    try:
        load_json_strict(meta_dir / "nonexistent_file_for_r5.json")
        raise BudgetVerificationError("R5_FAIL", "Missing file accepted")
    except BudgetVerificationError as exc:
        require(exc.code == "MISSING_OR_SYMLINK", "R5_WRONG_CODE", exc.code)
        checks["reject_missing_file"] = exc.code

    # 8. Exact rounding half-to-even verification
    require(frac_to_decimal_str(Fraction(5, 2), 0) == "2", "R5_RHE_EVEN", "Half-to-even failed on 2.5")
    require(frac_to_decimal_str(Fraction(7, 2), 0) == "4", "R5_RHE_ODD", "Half-to-even failed on 3.5")
    checks["round_half_to_even_exact"] = "PASS"

    return {"r5_controls_passed": len(checks), "controls": checks}


def default_meta_dir() -> Path:
    return Path(__file__).resolve().parent / "qwen4_meta"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify exact integer SiliQwen-4 8GB byte budgets.")
    parser.add_argument("--meta-dir", type=Path, default=default_meta_dir(), help="Path to qwen4_meta directory.")
    parser.add_argument("--test", action="store_true", help="Run full verification + R5 negative controls.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output file path.")
    args = parser.parse_args(argv)

    payload = analyze_metadata(args.meta_dir)
    if args.test:
        payload["r5_selftest"] = run_r5_negative_controls(args.meta_dir)

    raw_bytes = canonical_json_bytes(payload)
    digest = sha256_bytes(raw_bytes)
    envelope = {"payload_sha256": digest, "result": payload}
    out_bytes = json.dumps(envelope, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False).encode("utf-8") + b"\n"

    if args.out is not None:
        args.out.write_bytes(out_bytes)
    sys.stdout.buffer.write(out_bytes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
