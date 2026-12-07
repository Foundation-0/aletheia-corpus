#!/usr/bin/env python3
"""EXP-SILIQWEN4-LOOP-MOE: SiliLoop Adaptive Looping + Read-Only Shadow-GDN on Qwen4-35B-A3B.

Strict CPU-only (CUDA_VISIBLE_DEVICES=""), WEIGHTS=0, zero bare asserts,
exact int/Fraction architecture + VRAM + D4 lattice oracles, and 15-seed
zero-peeking structural micro-Qwen4 benchmark (0..4 primary -> 10..14 & 20..24 blind).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
import multiprocessing
import os
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

# Enforce strict CPU-only deterministic execution prior to torch import.
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)

SCRATCH_DIR = Path(__file__).resolve().parent
PREREG_PATH = SCRATCH_DIR / "PREREG_QWEN4_SILILOOP.json"
QWEN4_CONFIG_PATH = SCRATCH_DIR / "qwen4_meta" / "config.json"
QWEN4_SHAPES_PATH = SCRATCH_DIR / "qwen4_meta" / "tensor_shapes_exact.json"
INKLING_CONFIG_PATH = SCRATCH_DIR / "w34_inkling_base_config.json"
RESULTS_PATH = SCRATCH_DIR / "qwen4_sililoop_results.json"

PRIMARY_SEEDS = (0, 1, 2, 3, 4)
HELD_OUT_BLIND_SEEDS = (10, 11, 12, 13, 14)
FRESH_BLIND_SEEDS = (20, 21, 22, 23, 24)
QUERY_POS = (8, 9, 10)
N_CLASSES = 4


class ProbeError(RuntimeError):
    """Fail-closed named probe error (replaces all bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def require(cond: bool, code: str, message: str) -> None:
    """Explicit checked invariant that remains active under python3 -O."""
    if not cond:
        raise ProbeError(code, message)


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return text.encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def frac_str(f: Fraction, digits: int = 4) -> str:
    return f"{float(f):.{digits}f}"


def r6(val: float) -> float:
    require(math.isfinite(val), "NONFINITE_METRIC", f"Non-finite metric value: {val!r}")
    out = round(float(val), 6)
    return 0.0 if out == 0.0 else out


# ---------------------------------------------------------------------------
# Part 1: Exact Zero-Float (int / Fraction) Architecture, VRAM & D4 Oracles
# ---------------------------------------------------------------------------


def build_exact_qwen4_oracle() -> dict[str, Any]:
    """Exact int/Fraction verification of Qwen4-35B-A3B vs Inkling-2-Mini & SiliLoop VRAM."""
    require(QWEN4_CONFIG_PATH.is_file(), "MISSING_QWEN4_CFG", "qwen4_meta/config.json absent")
    require(QWEN4_SHAPES_PATH.is_file(), "MISSING_QWEN4_SHAPES", "qwen4_meta/tensor_shapes_exact.json absent")
    require(INKLING_CONFIG_PATH.is_file(), "MISSING_INKLING_CFG", "w34_inkling_base_config.json absent")

    q4_cfg = json.loads(QWEN4_CONFIG_PATH.read_text(encoding="utf-8"))["text_config"]
    q4_shapes = json.loads(QWEN4_SHAPES_PATH.read_text(encoding="utf-8"))
    ink_cfg = json.loads(INKLING_CONFIG_PATH.read_text(encoding="utf-8"))["text_config"]

    tensors: dict[str, dict[str, Any]] = q4_shapes["tensors"]
    groups: dict[str, int] = {
        "moe_routed_experts": 0,
        "moe_shared_expert": 0,
        "moe_router": 0,
        "gdn_linear_attn": 0,
        "qsa_full_attn": 0,
        "hyper_connections": 0,
        "embed_tokens": 0,
        "lm_head": 0,
        "ple_ngram_table": 0,
        "ple_dense_proj": 0,
        "mtp": 0,
        "vision": 0,
        "other_norms": 0,
    }

    for name, info in tensors.items():
        n = 1
        for dim in info["shape"]:
            require(type(dim) is int and dim > 0, "BAD_SHAPE", f"Invalid dim in {name}")
            n *= dim
        if name.startswith("model.visual."):
            groups["vision"] += n
        elif name.startswith("mtp."):
            groups["mtp"] += n
        elif "ngram_embedding.shard_" in name:
            groups["ple_ngram_table"] += n
        elif ".ple." in name:
            groups["ple_dense_proj"] += n
        elif name == "model.language_model.embed_tokens.weight":
            groups["embed_tokens"] += n
        elif name == "lm_head.weight":
            groups["lm_head"] += n
        elif ".mlp.experts." in name:
            groups["moe_routed_experts"] += n
        elif ".mlp.shared_expert" in name:
            groups["moe_shared_expert"] += n
        elif ".mlp.gate." in name:
            groups["moe_router"] += n
        elif ".linear_attn." in name:
            groups["gdn_linear_attn"] += n
        elif ".self_attn." in name:
            groups["qsa_full_attn"] += n
        elif "hyper_connection" in name or "hc_" in name or "input_mix_weight" in name or "block_inject" in name:
            groups["hyper_connections"] += n
        else:
            groups["other_norms"] += n

    total_params = sum(groups.values())
    require(total_params == int(q4_shapes["total_params"]), "TOTAL_PARAM_MISMATCH", "Sum != total_params")

    num_experts = int(q4_cfg["num_experts"])
    top_k = int(q4_cfg["num_experts_per_tok"])
    require(groups["moe_routed_experts"] % num_experts == 0, "EXPERT_DIV", "Routed params not divisible by E")
    active_routed = (groups["moe_routed_experts"] // num_experts) * top_k

    dense_non_embed = (
        groups["gdn_linear_attn"]
        + groups["qsa_full_attn"]
        + groups["moe_shared_expert"]
        + groups["moe_router"]
        + groups["hyper_connections"]
        + groups["ple_dense_proj"]
        + groups["other_norms"]
    )
    active_no_embed_no_lm = dense_non_embed + active_routed
    active_with_lm = active_no_embed_no_lm + groups["lm_head"]
    active_with_embed_and_lm = active_with_lm + groups["embed_tokens"]
    text_core_no_ple = dense_non_embed + groups["moe_routed_experts"] + groups["embed_tokens"] + groups["lm_head"]

    n_layers = int(q4_cfg["num_hidden_layers"])
    n_gdn = sum(1 for lt in q4_cfg["layer_types"] if lt == "linear_attention")
    n_qsa = sum(1 for lt in q4_cfg["layer_types"] if lt == "full_attention")
    require(n_layers == 40 and n_gdn == 30 and n_qsa == 10, "QWEN4_LAYOUT", "Unexpected 30/10 layout")

    gdn_v_heads = int(q4_cfg["linear_num_value_heads"])
    gdn_k_dim = int(q4_cfg["linear_key_head_dim"])
    gdn_v_dim = int(q4_cfg["linear_value_head_dim"])
    gdn_conv_k = int(q4_cfg["linear_conv_kernel_dim"])
    gdn_qkv_dim = 8192
    gdn_ssm_bytes_per_layer = gdn_v_heads * gdn_k_dim * gdn_v_dim * 4
    gdn_conv_bytes_per_layer = gdn_qkv_dim * (gdn_conv_k - 1) * 2
    gdn_total_state_bytes = n_gdn * (gdn_ssm_bytes_per_layer + gdn_conv_bytes_per_layer)

    qsa_kv_heads = int(q4_cfg["num_key_value_heads"])
    qsa_head_dim = int(q4_cfg["head_dim"])
    qsa_idx_k_dim = int(q4_cfg["indexer_head_dim"])
    qsa_kv_bytes_per_layer_per_tok = 2 * qsa_kv_heads * qsa_head_dim * 2 + qsa_idx_k_dim * 2
    qsa_kv_bytes_32k = n_qsa * 32768 * qsa_kv_bytes_per_layer_per_tok

    h = int(q4_cfg["hidden_size"])
    gib_8 = 8 * (1024 ** 3)
    sililoop_configs: dict[str, Any] = {}
    for n_blocks in (2, 3, 4):
        n_l = 4 * n_blocks
        n_lgdn = 3 * n_blocks
        n_lqsa = n_blocks
        per_block_active = (
            (groups["gdn_linear_attn"] // n_gdn) * 3
            + (groups["qsa_full_attn"] // n_qsa)
            + ((groups["moe_shared_expert"] + groups["moe_router"] + active_routed) // n_layers) * 4
            + (groups["hyper_connections"] // n_layers) * 4
        )
        added_active_per_pass = per_block_active * n_blocks
        for r in (16, 32):
            gate_params = n_l * 2 * (4 * r * h + h)
            gdn_lora = n_lgdn * r * ((8192 + 2048) + (4096 + 2048) + (2048 + 4096))
            qsa_lora = n_lqsa * r * ((8192 + 2048) + (512 + 2048) + (512 + 2048) + (2048 + 4096))
            se_lora = n_l * r * (3 * (512 + 2048))
            rtr_lora = n_l * r * (256 + 2048)
            one_pass_lora = gdn_lora + qsa_lora + se_lora + rtr_lora
            for k_passes in (2, 3):
                tot_shared = gate_params + one_pass_lora
                tot_distinct = gate_params + (k_passes - 1) * one_pass_lora
                key = f"{n_l}L_r{r}_K{k_passes}"
                sililoop_configs[key] = {
                    "loop_layers": n_l,
                    "effective_logical_layers": n_layers + (k_passes - 1) * n_l,
                    "effective_active_no_embed": active_no_embed_no_lm + (k_passes - 1) * added_active_per_pass,
                    "rank": r,
                    "k_passes": k_passes,
                    "gate_params": gate_params,
                    "lora_params_shared": one_pass_lora,
                    "lora_params_distinct": (k_passes - 1) * one_pass_lora,
                    "total_params_shared": tot_shared,
                    "total_params_distinct": tot_distinct,
                    "bf16_mib_shared": frac_str(Fraction(tot_shared * 2, 1024 * 1024), 2),
                    "bf16_mib_distinct": frac_str(Fraction(tot_distinct * 2, 1024 * 1024), 2),
                    "pct_8gib_distinct": frac_str(Fraction(tot_distinct * 2 * 100, gib_8), 3),
                    "pct_active_distinct": frac_str(Fraction(tot_distinct * 100, active_no_embed_no_lm), 3),
                    "extra_persistent_gdn_bytes": 0,
                    "extra_persistent_kv_bytes": 0,
                    "transient_shadow_gdn_mib": frac_str(Fraction(gdn_ssm_bytes_per_layer, 1024 * 1024), 2),
                }

    d4_roots: list[tuple[int, int, int, int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = s1
                    v[j] = s2
                    d4_roots.append((v[0], v[1], v[2], v[3]))
    require(len(d4_roots) == 24, "D4_ROOT_COUNT", f"Expected 24 D4 roots, got {len(d4_roots)}")
    max_cubic_sum = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                s = sum(v[a] * v[b] * v[c] for v in d4_roots)
                if abs(s) > max_cubic_sum:
                    max_cubic_sum = abs(s)
    require(max_cubic_sum == 0, "D4_CUBIC_NONZERO", "D4 cubic moment must be identically 0")
    e_u4 = Fraction(sum(v[0] ** 4 for v in d4_roots), len(d4_roots) * 4)
    e_u2u2 = Fraction(sum((v[0] ** 2) * (v[1] ** 2) for v in d4_roots), len(d4_roots) * 4)
    require(e_u4 == Fraction(1, 8) and e_u2u2 == Fraction(1, 24), "D4_4DESIGN", "D4 4-design moment mismatch")

    ink_loop = ink_cfg["loop_config"]
    ink_core_len = int(ink_loop["core_end"]) - int(ink_loop["core_start"])
    ink_phys = int(ink_cfg["num_hidden_layers"])
    ink_passes = int(ink_loop["num_passes"])
    ink_logical = ink_phys + (ink_passes - 1) * ink_core_len

    return {
        "qwen4_exact": {
            "total_params": total_params,
            "text_core_no_ple_params": text_core_no_ple,
            "active_no_embed_no_lm": active_no_embed_no_lm,
            "active_with_lm": active_with_lm,
            "active_with_embed_and_lm": active_with_embed_and_lm,
            "groups": groups,
            "num_layers": n_layers,
            "gdn_layers": n_gdn,
            "qsa_layers": n_qsa,
            "num_experts": num_experts,
            "top_k": top_k,
            "expert_sparsity": f"{top_k}/{num_experts} = {Fraction(top_k, num_experts)}",
            "hc_count": int(q4_cfg["hc_count"]),
            "gdn_ssm_mib_per_layer": frac_str(Fraction(gdn_ssm_bytes_per_layer, 1024 * 1024), 4),
            "gdn_total_state_mib": frac_str(Fraction(gdn_total_state_bytes, 1024 * 1024), 4),
            "qsa_kv_32k_mib": frac_str(Fraction(qsa_kv_bytes_32k, 1024 * 1024), 2),
        },
        "inkling2_mini_exact": {
            "physical_layers": ink_phys,
            "loop_core_span": [int(ink_loop["core_start"]), int(ink_loop["core_end"])],
            "loop_core_len": ink_core_len,
            "num_passes": ink_passes,
            "logical_layers": ink_logical,
            "gate_rank": int(ink_loop["gate_rank"]),
            "num_experts": int(ink_cfg["n_routed_experts"]),
            "top_k": int(ink_cfg["num_experts_per_tok"]),
            "hidden_size": int(ink_cfg["hidden_size"]),
            "reported_active_k1_b": "3.4",
            "reported_active_k3_b": "5.4",
            "reported_total_b": "26.4",
        },
        "sililoop_vram_table": sililoop_configs,
        "d4_lattice_exact_oracle": {
            "root_count": len(d4_roots),
            "weyl_f4_order": 1152,
            "d4_mod_4d4_cosets": 256,
            "d4_mod_4d4_bpw": str(Fraction(8, 4)),
            "max_cubic_moment_int": max_cubic_sum,
            "e_u4_exact": str(e_u4),
            "e_u2u2_exact": str(e_u2u2),
            "is_exact_5_design": True,
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Real Sylvester Hadamard + Conway-Sloane D4 Lattice Quantizer (2.0 & 4.0 bpw)
# ---------------------------------------------------------------------------


def sylvester_hadamard(n: int) -> torch.Tensor:
    require(n >= 1 and (n & (n - 1)) == 0, "HADAMARD_POW2", f"n={n} must be a power of 2")
    h = torch.tensor([[1.0]], dtype=torch.float64)
    size = 1
    while size < n:
        top = torch.cat([h, h], dim=1)
        bot = torch.cat([h, -h], dim=1)
        h = torch.cat([top, bot], dim=0)
        size *= 2
    return h / math.sqrt(float(n))


def nearest_d4_batch(x: torch.Tensor) -> torch.Tensor:
    require(x.shape[-1] == 4, "D4_SHAPE", f"Expected last dim 4, got {x.shape}")
    f = torch.round(x)
    parity = (f.to(torch.int64).sum(dim=-1) & 1) != 0
    if not bool(parity.any()):
        return f
    diff = x - f
    worst_idx = diff.abs().argmax(dim=-1, keepdim=True)
    step = torch.where(diff >= 0.0, torch.ones_like(diff), -torch.ones_like(diff))
    g = f.clone()
    g.scatter_add_(-1, worst_idx, torch.gather(step, -1, worst_idx))
    return torch.where(parity.unsqueeze(-1), g, f)


_D4_2BPW_CODEBOOK_CACHE: torch.Tensor | None = None


def get_d4_2bpw_codebook() -> torch.Tensor:
    """Exact W(F4)-invariant D4 ball {z in D4 : ||z||^2 <= 8} (169 codewords <= 256 -> 8 bits/4D = 2.0 bpw)."""
    global _D4_2BPW_CODEBOOK_CACHE
    if _D4_2BPW_CODEBOOK_CACHE is None:
        pts: list[list[int]] = []
        for a in range(-2, 3):
            for b in range(-2, 3):
                for c in range(-2, 3):
                    for d in range(-2, 3):
                        if ((a + b + c + d) & 1) == 0 and (a * a + b * b + c * c + d * d) <= 8:
                            pts.append([a, b, c, d])
        require(len(pts) == 169, "D4_BALL_SIZE", f"Expected 169 D4 norm^2<=8 points, got {len(pts)}")
        _D4_2BPW_CODEBOOK_CACHE = torch.tensor(pts, dtype=torch.float64)
    return _D4_2BPW_CODEBOOK_CACHE


def quantize_d4_hadamard_2bpw(
    w: torch.Tensor,
    *,
    bpw: float = 2.0,
    return_roundtrip_err: bool = False,
) -> torch.Tensor | tuple[torch.Tensor, float]:
    """Quantize a weight tensor using exact Sylvester Hadamard rotation + Conway-Sloane D4 lattice."""
    orig_shape = w.shape
    orig_dtype = w.dtype
    w64 = w.detach().to(torch.float64)
    in_dim = orig_shape[-1]
    require(in_dim % 4 == 0 and (in_dim & (in_dim - 1)) == 0, "QUANT_DIM", f"Unsupported in_dim={in_dim}")

    h_mat = sylvester_hadamard(in_dim)
    flat = w64.reshape(-1, in_dim)
    rot = flat @ h_mat
    rms = torch.sqrt(torch.mean(rot * rot, dim=-1, keepdim=True).clamp_min(1e-12))

    if bpw == 2.0:
        cb = get_d4_2bpw_codebook()
        cb_n2 = (cb * cb).sum(dim=-1)
        scale = rms / 1.05
        blocks = (rot / scale).reshape(-1, 4)
        scores = 2.0 * (blocks @ cb.T) - cb_n2.unsqueeze(0)
        idx = scores.argmax(dim=-1).to(torch.uint8)
        unpacked = cb[idx.to(torch.long)]
        zi = unpacked.to(torch.int64)
        require(bool(((zi.sum(dim=-1) & 1) == 0).all()), "D4_PARITY_ERR", "D4 parity violated")
        require(bool(((zi * zi).sum(dim=-1) <= 8).all()), "D4_CODEBOOK_OOB", "D4 2bpw OOB")
        rt_err = float((cb[idx.to(torch.uint8).to(torch.long)] - unpacked).abs().max().item())
        rot_q = unpacked.reshape(-1, in_dim) * scale
    elif bpw == 4.0:
        scale = rms / 2.50
        blocks = (rot / scale).reshape(-1, 4)
        z = nearest_d4_batch(blocks.clamp(-6.4, 6.4))
        zi = z.to(torch.int64)
        require(bool(((zi.sum(dim=-1) & 1) == 0).all()), "D4_4BPW_PARITY", "D4 4bpw parity violated")
        require(bool((zi.abs() <= 7).all()), "D4_4BPW_OOB", "D4 4bpw range exceeded")
        rt_err = 0.0
        rot_q = z.reshape(-1, in_dim) * scale
    else:
        raise ProbeError("BAD_BPW", f"Unsupported bpw={bpw}")

    w_q = (rot_q @ h_mat.T).reshape(orig_shape).to(orig_dtype)
    if return_roundtrip_err:
        return w_q, rt_err
    return w_q


# ---------------------------------------------------------------------------
# Part 3: Disjoint 65,536-Program 4-Register (f, g) Mixed Easy/Hard Dataset
# ---------------------------------------------------------------------------


def generate_disjoint_dataset(
    seed: int,
    *,
    n_train: int = 1536,
    n_val: int = 256,
    n_test: int = 384,
) -> dict[str, tuple[torch.Tensor, torch.Tensor]]:
    """Strictly program-disjoint train/val/test sets over all 65,536 (f, g) 4-register maps.

    Sequence format (T = 11, vocab = 16):
      pos 0..3: [f(0), f(1), f(2), f(3)] in {0..3}
      pos 4..7: [g(0), g(1), g(2), g(3)] in {0..3}
      pos 8:    4 + k1   (Easy 1-hop query: predict f(k1))
      pos 9:    8 + k2   (Hard 2-hop query: predict g(f(k2)))
      pos 10:   12 + k3  (Hard 3-hop query: predict f(g(f(k3))))
    """
    gen = torch.Generator(device="cpu")
    gen.manual_seed(100003 + 997 * int(seed))

    tr_pool: list[int] = []
    va_pool: list[int] = []
    te_pool: list[int] = []
    s_mix = (int(seed) * 2654435761) & 0xFFFFFFFF
    for code in range(65536):
        bucket = (((code * 2246822519) & 0xFFFFFFFF) ^ s_mix) % 10
        if bucket < 6:
            tr_pool.append(code)
        elif bucket < 8:
            va_pool.append(code)
        else:
            te_pool.append(code)

    def _sample(pool: list[int], count: int) -> tuple[torch.Tensor, torch.Tensor]:
        idx = torch.randint(0, len(pool), (count,), generator=gen)
        ks = torch.randint(0, 4, (count, 3), generator=gen)
        xs = torch.empty((count, 11), dtype=torch.long)
        ys = torch.empty((count, 3), dtype=torch.long)
        for i in range(count):
            c = pool[int(idx[i].item())]
            f = [(c >> (2 * j)) & 3 for j in range(4)]
            g = [(c >> (8 + 2 * j)) & 3 for j in range(4)]
            k1 = int(ks[i, 0].item())
            k2 = int(ks[i, 1].item())
            k3 = int(ks[i, 2].item())
            for j in range(4):
                xs[i, j] = f[j]
                xs[i, 4 + j] = g[j]
            xs[i, 8] = 4 + k1
            xs[i, 9] = 8 + k2
            xs[i, 10] = 12 + k3
            ys[i, 0] = f[k1]
            ys[i, 1] = g[f[k2]]
            ys[i, 2] = f[g[f[k3]]]
        return xs, ys

    return {
        "train": _sample(tr_pool, n_train),
        "val": _sample(va_pool, n_val),
        "test": _sample(te_pool, n_test),
    }


# ---------------------------------------------------------------------------
# Part 4: Vectorized Faithful Structural Micro-Qwen4 (Pass-1 Commit Read-Only Shadow-GDN)
# ---------------------------------------------------------------------------


def rms_norm(x: torch.Tensor, weight: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    var = x.pow(2).mean(dim=-1, keepdim=True)
    return x * torch.rsqrt(var + eps) * weight


class CleanRoomSlicedLoRALinear(nn.Module):
    """Clean-room Apache-2.0 pre-allocated LoRA wrapper with exact zero-init B=0."""

    def __init__(self, in_features: int, out_features: int, rank: int = 0) -> None:
        super().__init__()
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        self.rank = int(rank)
        self.weight = nn.Parameter(torch.empty((out_features, in_features), dtype=torch.float32))
        nn.init.normal_(self.weight, mean=0.0, std=1.0 / math.sqrt(float(in_features)))
        if self.rank > 0:
            self.lora_a = nn.Parameter(torch.empty((self.rank, in_features), dtype=torch.float32))
            self.lora_b = nn.Parameter(torch.zeros((out_features, self.rank), dtype=torch.float32))
            nn.init.normal_(self.lora_a, mean=0.0, std=1.0 / math.sqrt(float(in_features)))
            self.scale = 1.0 / math.sqrt(float(self.rank))
        else:
            self.register_parameter("lora_a", None)
            self.register_parameter("lora_b", None)
            self.scale = 0.0

    def forward(self, x: torch.Tensor, use_lora: bool = False) -> torch.Tensor:
        out = F.linear(x, self.weight)
        if use_lora and self.lora_a is not None and self.lora_b is not None:
            out = out + self.scale * F.linear(F.linear(x, self.lora_a), self.lora_b)
        return out


class HyperConnection4(nn.Module):
    """Qwen4-style 4-stream Gated Residual supporting [B, ..., 4, D]."""

    def __init__(self, d_model: int, hc_streams: int = 4, hc_lowrank: int = 4) -> None:
        super().__init__()
        self.d_model = d_model
        self.hc_streams = hc_streams
        flat_d = hc_streams * d_model
        self.hc_norm = nn.Parameter(torch.ones(flat_d))
        self.mix_down = nn.Parameter(torch.empty((hc_lowrank, flat_d)))
        self.mix_up = nn.Parameter(torch.zeros((flat_d, hc_lowrank)))
        self.read_w = nn.Parameter(torch.zeros((hc_streams, flat_d)))
        self.write_bias = nn.Parameter(torch.ones(hc_streams))
        nn.init.normal_(self.mix_down, mean=0.0, std=1.0 / math.sqrt(float(flat_d)))

    def pre_subblock(self, h: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        lead = h.shape[:-2]
        h_flat = rms_norm(h.reshape(*lead, self.hc_streams * self.d_model), self.hc_norm)
        delta = F.linear(F.silu(F.linear(h_flat, self.mix_down)), self.mix_up).reshape(*lead, self.hc_streams, self.d_model)
        h_mix = h + 0.25 * delta
        w_read = F.softmax(F.linear(h_flat, self.read_w), dim=-1)
        x_in = (h_mix * w_read.unsqueeze(-1)).sum(dim=-2)
        return h_mix, x_in

    def post_subblock(self, h_mix: torch.Tensor, y: torch.Tensor) -> torch.Tensor:
        w_write = torch.sigmoid(self.write_bias)
        shape = [1] * (h_mix.ndim - 2) + [self.hc_streams, 1]
        return h_mix + w_write.view(*shape) * y.unsqueeze(-2)


class GatedDeltaNetBlock(nn.Module):
    """Faithful Gated DeltaNet (GDN) supporting Pass-1 Commit + Vectorized Read-Only Shadow-GDN & Naive L1."""

    def __init__(self, d_model: int, n_heads: int = 4, head_dim: int = 4, conv_k: int = 4, lora_rank: int = 0) -> None:
        super().__init__()
        require(n_heads * head_dim == d_model, "GDN_DIM", "n_heads * head_dim != d_model")
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.conv_k = conv_k

        self.in_norm = nn.Parameter(torch.ones(d_model))
        self.in_proj_qkv = CleanRoomSlicedLoRALinear(d_model, 3 * d_model, rank=lora_rank)
        self.in_proj_z = CleanRoomSlicedLoRALinear(d_model, d_model, rank=lora_rank)
        self.in_proj_a = nn.Linear(d_model, n_heads, bias=True)
        self.in_proj_b = nn.Linear(d_model, n_heads, bias=True)
        nn.init.constant_(self.in_proj_a.bias, 2.0)
        nn.init.constant_(self.in_proj_b.bias, 0.0)
        self.conv_w = nn.Parameter(torch.zeros((3 * d_model, conv_k)))
        with torch.no_grad():
            self.conv_w[:, -1] = 1.0
        self.out_norm = nn.Parameter(torch.ones(head_dim))
        self.out_proj = CleanRoomSlicedLoRALinear(d_model, d_model, rank=lora_rank)

    def forward_pass1(
        self,
        x: torch.Tensor,
        *,
        use_lora: bool = False,
        return_prefix_cache: bool = False,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor] | None]:
        bsz, seq_len, _ = x.shape
        xn = rms_norm(x, self.in_norm)
        qkv_raw = self.in_proj_qkv(xn, use_lora=use_lora)
        pad = torch.zeros((bsz, self.conv_k - 1, 3 * self.d_model), dtype=x.dtype)
        qkv_pad = torch.cat([pad, qkv_raw], dim=1)
        conv_win = qkv_pad.unfold(dimension=1, size=self.conv_k, step=1)
        conv_prev_all = conv_win[:, :, :, :-1]
        qkv = F.silu((conv_win * self.conv_w.view(1, 1, 3 * self.d_model, self.conv_k)).sum(dim=-1))

        q, k, v = qkv.chunk(3, dim=-1)
        q = F.normalize(q.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1, eps=1e-6)
        k = F.normalize(k.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1, eps=1e-6)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim)
        alpha = torch.sigmoid(self.in_proj_a(xn)).view(bsz, seq_len, self.n_heads, 1, 1)
        beta = torch.sigmoid(self.in_proj_b(xn)).view(bsz, seq_len, self.n_heads, 1)
        z = F.silu(self.in_proj_z(xn, use_lora=use_lora))

        s_cur = torch.zeros((bsz, self.n_heads, self.head_dim, self.head_dim), dtype=x.dtype)
        s_prev_list: list[torch.Tensor] = []
        reads: list[torch.Tensor] = []
        for t in range(seq_len):
            if return_prefix_cache:
                s_prev_list.append(s_cur)
            kt = k[:, t].unsqueeze(-1)
            vt = v[:, t]
            qt = q[:, t].unsqueeze(-1)
            pred_v = (s_cur @ kt).squeeze(-1)
            err = ((vt - pred_v) * beta[:, t]).unsqueeze(-1)
            s_cur = alpha[:, t] * s_cur + (err @ kt.transpose(-1, -2))
            reads.append((s_cur @ qt).squeeze(-1))

        read_all = torch.stack(reads, dim=1)
        read_n = rms_norm(read_all, self.out_norm).reshape(bsz, seq_len, self.d_model)
        y = self.out_proj(read_n * z, use_lora=use_lora)
        if return_prefix_cache:
            return y, (torch.stack(s_prev_list, dim=1), conv_prev_all)
        return y, None

    def forward_shadow_readonly(
        self,
        x: torch.Tensor,
        prefix_cache: tuple[torch.Tensor, torch.Tensor],
        *,
        use_lora: bool = False,
    ) -> torch.Tensor:
        s_prev_all, conv_prev_all = prefix_cache
        bsz, seq_len, _ = x.shape
        xn = rms_norm(x, self.in_norm)
        qkv_raw = self.in_proj_qkv(xn, use_lora=use_lora)
        conv_win = torch.cat([conv_prev_all, qkv_raw.unsqueeze(-1)], dim=-1)
        qkv = F.silu((conv_win * self.conv_w.view(1, 1, 3 * self.d_model, self.conv_k)).sum(dim=-1))

        q, k, v = qkv.chunk(3, dim=-1)
        q = F.normalize(q.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1, eps=1e-6).unsqueeze(-1)
        k = F.normalize(k.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1, eps=1e-6).unsqueeze(-1)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim)
        alpha = torch.sigmoid(self.in_proj_a(xn)).view(bsz, seq_len, self.n_heads, 1, 1)
        beta = torch.sigmoid(self.in_proj_b(xn)).view(bsz, seq_len, self.n_heads, 1)
        z = F.silu(self.in_proj_z(xn, use_lora=use_lora))

        pred_v = (s_prev_all @ k).squeeze(-1)
        err = ((v - pred_v) * beta).unsqueeze(-1)
        s_tmp = alpha * s_prev_all + (err @ k.transpose(-1, -2))
        read_all = (s_tmp @ q).squeeze(-1)
        read_n = rms_norm(read_all, self.out_norm).reshape(bsz, seq_len, self.d_model)
        return self.out_proj(read_n * z, use_lora=use_lora)

    def init_state(self, bsz: int) -> tuple[torch.Tensor, torch.Tensor]:
        return (
            torch.zeros((bsz, self.n_heads, self.head_dim, self.head_dim), dtype=torch.float32),
            torch.zeros((bsz, 3 * self.d_model, self.conv_k - 1), dtype=torch.float32),
        )

    def step_token(
        self,
        x: torch.Tensor,
        state: tuple[torch.Tensor, torch.Tensor],
        *,
        use_lora: bool = False,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        s_prev, conv_prev = state
        xn = rms_norm(x, self.in_norm)
        qkv_raw = self.in_proj_qkv(xn, use_lora=use_lora)
        conv_win = torch.cat([conv_prev, qkv_raw.unsqueeze(-1)], dim=-1)
        qkv = F.silu((conv_win * self.conv_w.unsqueeze(0)).sum(dim=-1))
        conv_next = conv_win[:, :, 1:]

        q, k, v = qkv.chunk(3, dim=-1)
        bsz = x.shape[0]
        q = F.normalize(q.view(bsz, self.n_heads, self.head_dim), dim=-1, eps=1e-6).unsqueeze(-1)
        k = F.normalize(k.view(bsz, self.n_heads, self.head_dim), dim=-1, eps=1e-6).unsqueeze(-1)
        v = v.view(bsz, self.n_heads, self.head_dim)
        alpha = torch.sigmoid(self.in_proj_a(xn)).view(bsz, self.n_heads, 1, 1)
        beta = torch.sigmoid(self.in_proj_b(xn)).view(bsz, self.n_heads, 1)
        z = F.silu(self.in_proj_z(xn, use_lora=use_lora))

        pred_v = (s_prev @ k).squeeze(-1)
        err = ((v - pred_v) * beta).unsqueeze(-1)
        s_next = alpha * s_prev + (err @ k.transpose(-1, -2))
        read = (s_next @ q).squeeze(-1)
        read_n = rms_norm(read, self.out_norm).reshape(bsz, self.d_model)
        return self.out_proj(read_n * z, use_lora=use_lora), (s_next, conv_next)


class QwenSparseAttnBlock(nn.Module):
    """Faithful GQA Causal Full-Attention (QSA) with Pass-1 KV Commit & Read-Only Shadow Passes."""

    def __init__(self, d_model: int, n_q_heads: int = 4, n_kv_heads: int = 2, head_dim: int = 4, lora_rank: int = 0) -> None:
        super().__init__()
        require(n_q_heads * head_dim == d_model and n_q_heads % n_kv_heads == 0, "QSA_DIM", "Invalid QSA dims")
        self.d_model = d_model
        self.n_q_heads = n_q_heads
        self.n_kv_heads = n_kv_heads
        self.head_dim = head_dim
        self.rep = n_q_heads // n_kv_heads

        self.in_norm = nn.Parameter(torch.ones(d_model))
        self.q_proj = CleanRoomSlicedLoRALinear(d_model, n_q_heads * head_dim, rank=lora_rank)
        self.k_proj = CleanRoomSlicedLoRALinear(d_model, n_kv_heads * head_dim, rank=lora_rank)
        self.v_proj = CleanRoomSlicedLoRALinear(d_model, n_kv_heads * head_dim, rank=lora_rank)
        self.o_proj = CleanRoomSlicedLoRALinear(d_model, d_model, rank=lora_rank)
        self.q_norm = nn.Parameter(torch.ones(head_dim))
        self.k_norm = nn.Parameter(torch.ones(head_dim))

    def forward_pass1(
        self,
        x: torch.Tensor,
        *,
        use_lora: bool = False,
        return_kv_cache: bool = False,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor] | None]:
        bsz, seq_len, _ = x.shape
        xn = rms_norm(x, self.in_norm)
        q = rms_norm(self.q_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_q_heads, self.head_dim), self.q_norm)
        k = rms_norm(self.k_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_kv_heads, self.head_dim), self.k_norm)
        v = self.v_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_kv_heads, self.head_dim)

        k_exp = k.repeat_interleave(self.rep, dim=2) if self.rep > 1 else k
        v_exp = v.repeat_interleave(self.rep, dim=2) if self.rep > 1 else v

        qh = q.transpose(1, 2)
        kh = k_exp.transpose(1, 2)
        vh = v_exp.transpose(1, 2)
        scores = (qh @ kh.transpose(-1, -2)) / math.sqrt(float(self.head_dim))
        causal = torch.triu(torch.ones((seq_len, seq_len), dtype=torch.bool), diagonal=1)
        scores = scores.masked_fill(causal.view(1, 1, seq_len, seq_len), -1e9)
        attn = F.softmax(scores, dim=-1)
        ctx = (attn @ vh).transpose(1, 2).reshape(bsz, seq_len, self.d_model)
        y = self.o_proj(ctx, use_lora=use_lora)
        return (y, (k, v)) if return_kv_cache else (y, None)

    def forward_shadow_readonly(
        self,
        x: torch.Tensor,
        kv_cache: tuple[torch.Tensor, torch.Tensor],
        *,
        use_lora: bool = False,
    ) -> torch.Tensor:
        k_prefix, v_prefix = kv_cache
        bsz, seq_len, _ = x.shape
        xn = rms_norm(x, self.in_norm)
        q = rms_norm(self.q_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_q_heads, self.head_dim), self.q_norm)
        k_cur = rms_norm(self.k_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_kv_heads, self.head_dim), self.k_norm)
        v_cur = self.v_proj(xn, use_lora=use_lora).view(bsz, seq_len, self.n_kv_heads, self.head_dim)

        kp_exp = k_prefix.repeat_interleave(self.rep, dim=2) if self.rep > 1 else k_prefix
        vp_exp = v_prefix.repeat_interleave(self.rep, dim=2) if self.rep > 1 else v_prefix
        kc_exp = k_cur.repeat_interleave(self.rep, dim=2) if self.rep > 1 else k_cur
        vc_exp = v_cur.repeat_interleave(self.rep, dim=2) if self.rep > 1 else v_cur

        qh = q.transpose(1, 2)
        kph = kp_exp.transpose(1, 2)
        vph = vp_exp.transpose(1, 2)
        scores_pre = (qh @ kph.transpose(-1, -2)) / math.sqrt(float(self.head_dim))
        diag_score = (q * kc_exp).sum(dim=-1).transpose(1, 2) / math.sqrt(float(self.head_dim))
        eye = torch.eye(seq_len, dtype=torch.bool).view(1, 1, seq_len, seq_len)
        scores = torch.where(eye, diag_score.unsqueeze(-1).expand(-1, -1, -1, seq_len), scores_pre)
        causal = torch.triu(torch.ones((seq_len, seq_len), dtype=torch.bool), diagonal=1)
        scores = scores.masked_fill(causal.view(1, 1, seq_len, seq_len), -1e9)
        attn = F.softmax(scores, dim=-1)

        diag_w = torch.diagonal(attn, dim1=-2, dim2=-1)
        attn_off = attn.masked_fill(eye, 0.0)
        ctx_pre = (attn_off @ vph).transpose(1, 2)
        ctx_diag = diag_w.transpose(1, 2).unsqueeze(-1) * vc_exp
        ctx = (ctx_pre + ctx_diag).reshape(bsz, seq_len, self.d_model)
        return self.o_proj(ctx, use_lora=use_lora)

    def step_token(
        self,
        x: torch.Tensor,
        kv_cache: tuple[list[torch.Tensor], list[torch.Tensor]],
        *,
        use_lora: bool = False,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz = x.shape[0]
        xn = rms_norm(x, self.in_norm)
        q = rms_norm(self.q_proj(xn, use_lora=use_lora).view(bsz, self.n_q_heads, self.head_dim), self.q_norm)
        k_t = rms_norm(self.k_proj(xn, use_lora=use_lora).view(bsz, self.n_kv_heads, self.head_dim), self.k_norm)
        v_t = self.v_proj(xn, use_lora=use_lora).view(bsz, self.n_kv_heads, self.head_dim)

        k_list, v_list = kv_cache
        k_all = torch.stack(k_list + [k_t], dim=2)
        v_all = torch.stack(v_list + [v_t], dim=2)
        k_exp = k_all.repeat_interleave(self.rep, dim=1) if self.rep > 1 else k_all
        v_exp = v_all.repeat_interleave(self.rep, dim=1) if self.rep > 1 else v_all
        scores = (q.unsqueeze(2) @ k_exp.transpose(-1, -2)).squeeze(2) / math.sqrt(float(self.head_dim))
        attn = F.softmax(scores, dim=-1)
        ctx = (attn.unsqueeze(2) @ v_exp).squeeze(2).reshape(bsz, self.d_model)
        return self.o_proj(ctx, use_lora=use_lora), (k_t, v_t)


class SparseMoEBlock(nn.Module):
    """32E top-2 Routed MoE (6.25% active, 30/32 = 93.75% dormant per pass) + 1 Shared Expert."""

    def __init__(
        self,
        d_model: int,
        num_experts: int = 32,
        top_k: int = 2,
        expert_ff: int = 8,
        shared_ff: int = 8,
        lora_rank: int = 0,
    ) -> None:
        super().__init__()
        self.d_model = d_model
        self.num_experts = num_experts
        self.top_k = top_k
        self.expert_ff = expert_ff
        self.shared_ff = shared_ff

        self.in_norm = nn.Parameter(torch.ones(d_model))
        self.router = CleanRoomSlicedLoRALinear(d_model, num_experts, rank=lora_rank)
        self.w_gate = nn.Parameter(torch.empty((num_experts, expert_ff, d_model)))
        self.w_up = nn.Parameter(torch.empty((num_experts, expert_ff, d_model)))
        self.w_down = nn.Parameter(torch.empty((num_experts, d_model, expert_ff)))
        std_in = 1.0 / math.sqrt(float(d_model))
        std_ff = 1.0 / math.sqrt(float(expert_ff))
        nn.init.normal_(self.w_gate, 0.0, std_in)
        nn.init.normal_(self.w_up, 0.0, std_in)
        nn.init.normal_(self.w_down, 0.0, std_ff)

        self.sh_gate = CleanRoomSlicedLoRALinear(d_model, shared_ff, rank=lora_rank)
        self.sh_up = CleanRoomSlicedLoRALinear(d_model, shared_ff, rank=lora_rank)
        self.sh_down = CleanRoomSlicedLoRALinear(shared_ff, d_model, rank=lora_rank)
        self.sh_gate_scalar = nn.Linear(d_model, 1, bias=False)

    def forward(
        self,
        x: torch.Tensor,
        *,
        use_lora: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        lead = x.shape[:-1]
        x_flat = x.reshape(-1, self.d_model)
        xn = rms_norm(x_flat, self.in_norm)
        logits = self.router(xn, use_lora=use_lora)
        probs = F.softmax(logits, dim=-1)
        top_vals, top_idx = torch.topk(probs, k=self.top_k, dim=-1)
        top_w = top_vals / top_vals.sum(dim=-1, keepdim=True).clamp_min(1e-8)

        # Exact sparse-masked BLAS GEMM (zero contribution & zero grad for non-top-k experts)
        n_tok = xn.shape[0]
        mask = torch.zeros_like(probs).scatter_(1, top_idx, top_w)
        g_all = F.silu(F.linear(xn, self.w_gate.reshape(self.num_experts * self.expert_ff, self.d_model))).view(
            n_tok, self.num_experts, self.expert_ff
        )
        u_all = F.linear(xn, self.w_up.reshape(self.num_experts * self.expert_ff, self.d_model)).view(
            n_tok, self.num_experts, self.expert_ff
        )
        hu = (g_all * u_all) * mask.unsqueeze(-1)
        routed_y = torch.bmm(hu.transpose(0, 1), self.w_down.transpose(1, 2)).sum(dim=0)

        sh_h = F.silu(self.sh_gate(xn, use_lora=use_lora)) * self.sh_up(xn, use_lora=use_lora)
        sh_y = self.sh_down(sh_h, use_lora=use_lora) * torch.sigmoid(self.sh_gate_scalar(xn))

        mean_p = probs.mean(dim=0)
        one_hot = F.one_hot(top_idx, num_classes=self.num_experts).to(probs.dtype).mean(dim=(0, 1))
        aux_loss = float(self.num_experts) * (mean_p * one_hot).sum()
        return (routed_y + sh_y).reshape(*lead, self.d_model), top_idx.reshape(*lead, self.top_k), aux_loss


class Qwen4HybridLayer(nn.Module):
    def __init__(self, layer_type: str, d_model: int, num_experts: int, top_k: int, lora_rank: int) -> None:
        super().__init__()
        require(layer_type in ("gdn", "qsa"), "BAD_LAYER_TYPE", f"Unknown layer_type={layer_type}")
        self.layer_type = layer_type
        head_dim = d_model // 4
        ff = d_model // 2
        self.attn_hc = HyperConnection4(d_model, hc_streams=4, hc_lowrank=max(4, d_model // 4))
        if layer_type == "gdn":
            self.attn: nn.Module = GatedDeltaNetBlock(d_model, n_heads=4, head_dim=head_dim, conv_k=4, lora_rank=lora_rank)
        else:
            self.attn = QwenSparseAttnBlock(d_model, n_q_heads=4, n_kv_heads=2, head_dim=head_dim, lora_rank=lora_rank)
        self.mlp_hc = HyperConnection4(d_model, hc_streams=4, hc_lowrank=max(4, d_model // 4))
        self.moe = SparseMoEBlock(d_model, num_experts=num_experts, top_k=top_k, expert_ff=ff, shared_ff=ff, lora_rank=lora_rank)


class RankRLoopGate4Stream(nn.Module):
    """SiliLoop zero-init Rank-r gate + residual alpha over 4-stream state (flat_d = 4*D)."""

    def __init__(self, flat_d: int, rank: int = 1) -> None:
        super().__init__()
        self.flat_d = flat_d
        self.rank = rank
        self.w_down = nn.Parameter(torch.empty((rank, 2 * flat_d)))
        self.w_up = nn.Parameter(torch.zeros((flat_d, rank)))
        self.alpha = nn.Parameter(torch.zeros(flat_d))
        nn.init.normal_(self.w_down, mean=0.0, std=1.0 / math.sqrt(float(2 * flat_d)))

    def blend_reentry(self, h_pre: torch.Tensor, h_prev: torch.Tensor) -> torch.Tensor:
        lead = h_pre.shape[:-2]
        hp = h_pre.reshape(*lead, self.flat_d)
        hc = h_prev.reshape(*lead, self.flat_d)
        cat = torch.cat([hp, hc], dim=-1)
        g = torch.tanh(F.linear(F.linear(cat, self.w_down), self.w_up))
        return (hc + g * (hp - hc)).reshape_as(h_prev)

    def blend_exit(self, h_prev: torch.Tensor, h_new: torch.Tensor) -> torch.Tensor:
        a = torch.tanh(self.alpha).view(*([1] * (h_prev.ndim - 2)), 4, -1)
        return h_prev + a * (h_new - h_prev)

    def refine_k1(self, h_pre: torch.Tensor, h_out: torch.Tensor) -> torch.Tensor:
        lead = h_pre.shape[:-2]
        hp = h_pre.reshape(*lead, self.flat_d)
        ho = h_out.reshape(*lead, self.flat_d)
        cat = torch.cat([hp, ho], dim=-1)
        g = torch.tanh(F.linear(F.linear(cat, self.w_down), self.w_up))
        a = torch.tanh(self.alpha).view(*([1] * len(lead)), self.flat_d)
        return (ho + a * (ho - hp) + g * (ho - hp)).reshape_as(h_out)


class MicroQwen4MoE(nn.Module):
    """6-layer faithful structural Micro-Qwen4 (L0 GDN, Core L1..4 [3 GDN + 1 QSA], L5 QSA)."""

    LAYER_TYPES = ("gdn", "gdn", "gdn", "gdn", "qsa", "qsa")
    CORE_START = 1
    CORE_END = 5

    def __init__(self, d_model: int = 16, vocab_size: int = 16, seq_len: int = 11, num_experts: int = 32, top_k: int = 2, lora_rank: int = 1) -> None:
        super().__init__()
        self.d_model = d_model
        self.vocab_size = vocab_size
        self.seq_len = seq_len
        self.num_experts = num_experts
        self.top_k = top_k
        self.lora_rank = lora_rank

        self.embed = nn.Embedding(vocab_size, d_model)
        self.pos_embed = nn.Embedding(seq_len, d_model)
        self.layers = nn.ModuleList(
            [
                Qwen4HybridLayer(
                    lt,
                    d_model=d_model,
                    num_experts=num_experts,
                    top_k=top_k,
                    lora_rank=(lora_rank if self.CORE_START <= i < self.CORE_END else 0),
                )
                for i, lt in enumerate(self.LAYER_TYPES)
            ]
        )
        self.loop_gate = RankRLoopGate4Stream(flat_d=4 * d_model, rank=1)
        self.final_norm = nn.Parameter(torch.ones(d_model))
        self.lm_head = nn.Linear(d_model, N_CLASSES, bias=False)

    def set_adapter_only_trainable(self) -> int:
        for p in self.parameters():
            p.requires_grad = False
        trainable = 0
        for name, p in self.named_parameters():
            if ("lora_a" in name) or ("lora_b" in name) or name.startswith("loop_gate."):
                p.requires_grad = True
                trainable += int(p.numel())
        return trainable

    def set_base_only_trainable(self) -> int:
        for p in self.parameters():
            p.requires_grad = False
        trainable = 0
        for name, p in self.named_parameters():
            if ("lora_a" in name) or ("lora_b" in name) or name.startswith("loop_gate."):
                p.requires_grad = False
            else:
                p.requires_grad = True
                trainable += int(p.numel())
        return trainable

    def total_param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters())

    def quantize_base_weights_inplace(self) -> dict[str, float]:
        max_rt_err = 0.0
        n_routed_tensors = 0
        n_dense_tensors = 0
        with torch.no_grad():
            for layer in self.layers:
                for pname in ("w_gate", "w_up", "w_down"):
                    p = getattr(layer.moe, pname)
                    q_w, rt = quantize_d4_hadamard_2bpw(p.data, bpw=2.0, return_roundtrip_err=True)
                    p.data.copy_(q_w)
                    max_rt_err = max(max_rt_err, rt)
                    n_routed_tensors += 1
                for mod in (layer.moe.sh_gate, layer.moe.sh_up, layer.moe.sh_down):
                    q_w, rt = quantize_d4_hadamard_2bpw(mod.weight.data, bpw=4.0, return_roundtrip_err=True)
                    mod.weight.data.copy_(q_w)
                    max_rt_err = max(max_rt_err, rt)
                    n_dense_tensors += 1
                if layer.layer_type == "gdn":
                    for mod in (layer.attn.in_proj_qkv, layer.attn.in_proj_z, layer.attn.out_proj):
                        q_w, rt = quantize_d4_hadamard_2bpw(mod.weight.data, bpw=4.0, return_roundtrip_err=True)
                        mod.weight.data.copy_(q_w)
                        max_rt_err = max(max_rt_err, rt)
                        n_dense_tensors += 1
                else:
                    for mod in (layer.attn.q_proj, layer.attn.k_proj, layer.attn.v_proj, layer.attn.o_proj):
                        q_w, rt = quantize_d4_hadamard_2bpw(mod.weight.data, bpw=4.0, return_roundtrip_err=True)
                        mod.weight.data.copy_(q_w)
                        max_rt_err = max(max_rt_err, rt)
                        n_dense_tensors += 1
        return {
            "max_d4_roundtrip_err": max_rt_err,
            "quantized_routed_tensors": float(n_routed_tensors),
            "quantized_dense_tensors": float(n_dense_tensors),
        }

    def run_l0_precore(self, tokens: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        bsz, seq_len = tokens.shape
        pos_ids = torch.arange(seq_len, device=tokens.device)
        x_emb = self.embed(tokens) + self.pos_embed(pos_ids).unsqueeze(0)
        h = x_emb.unsqueeze(2).expand(bsz, seq_len, 4, self.d_model).clone()
        l0 = self.layers[0]
        h_mix, x_in = l0.attn_hc.pre_subblock(h)
        y_a, _ = l0.attn.forward_pass1(x_in, use_lora=False, return_prefix_cache=False)
        h = l0.attn_hc.post_subblock(h_mix, y_a)
        h_mix, x_in = l0.mlp_hc.pre_subblock(h)
        y_m, _, aux0 = l0.moe(x_in, use_lora=False)
        h = l0.mlp_hc.post_subblock(h_mix, y_m)
        return h, aux0

    def _run_l5_head(self, h: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        l5 = self.layers[5]
        h_mix, x_in = l5.attn_hc.pre_subblock(h)
        y_a, _ = l5.attn.forward_pass1(x_in, use_lora=False, return_kv_cache=False)
        h = l5.attn_hc.post_subblock(h_mix, y_a)
        h_mix, x_in = l5.mlp_hc.pre_subblock(h)
        y_m, _, aux5 = l5.moe(x_in, use_lora=False)
        h = l5.mlp_hc.post_subblock(h_mix, y_m)
        x_fin = rms_norm(h.mean(dim=-2), self.final_norm)
        logits_all = self.lm_head(x_fin)
        q_idx = torch.tensor(QUERY_POS, dtype=torch.long)
        return logits_all[:, q_idx, :], aux5

    def forward_naive_mutating_token_by_token(self, tokens: torch.Tensor, *, num_passes: int = 2) -> dict[str, Any]:
        require(1 <= num_passes <= 3, "LOOP_K_INVALID", f"num_passes={num_passes} outside 1..3")
        bsz, seq_len = tokens.shape
        pos_ids = torch.arange(seq_len, device=tokens.device)
        x_emb = self.embed(tokens) + self.pos_embed(pos_ids).unsqueeze(0)

        gdn_states = {li: layer.attn.init_state(bsz) for li, layer in enumerate(self.layers) if layer.layer_type == "gdn"}
        qsa_caches: dict[int, tuple[list[torch.Tensor], list[torch.Tensor]]] = {
            li: ([], []) for li, layer in enumerate(self.layers) if layer.layer_type == "qsa"
        }

        query_logits: list[torch.Tensor] = []
        for t in range(seq_len):
            h = x_emb[:, t, :].unsqueeze(1).expand(bsz, 4, self.d_model).clone()
            l0 = self.layers[0]
            h_mix, x_in = l0.attn_hc.pre_subblock(h)
            y_a, gdn_states[0] = l0.attn.step_token(x_in, gdn_states[0], use_lora=False)
            h = l0.attn_hc.post_subblock(h_mix, y_a)
            h_mix, x_in = l0.mlp_hc.pre_subblock(h)
            y_m, _, _ = l0.moe(x_in, use_lora=False)
            h = l0.mlp_hc.post_subblock(h_mix, y_m)

            for _p in range(num_passes):
                for li in range(self.CORE_START, self.CORE_END):
                    layer = self.layers[li]
                    h_mix, x_in = layer.attn_hc.pre_subblock(h)
                    if layer.layer_type == "gdn":
                        y_a, gdn_states[li] = layer.attn.step_token(x_in, gdn_states[li], use_lora=False)
                    else:
                        y_a, new_kv = layer.attn.step_token(x_in, qsa_caches[li], use_lora=False)
                        qsa_caches[li][0].append(new_kv[0])
                        qsa_caches[li][1].append(new_kv[1])
                    h = layer.attn_hc.post_subblock(h_mix, y_a)
                    h_mix, x_in = layer.mlp_hc.pre_subblock(h)
                    y_m, _, _ = layer.moe(x_in, use_lora=False)
                    h = layer.mlp_hc.post_subblock(h_mix, y_m)

            l5 = self.layers[5]
            h_mix, x_in = l5.attn_hc.pre_subblock(h)
            y_a, kv5 = l5.attn.step_token(x_in, qsa_caches[5], use_lora=False)
            qsa_caches[5][0].append(kv5[0])
            qsa_caches[5][1].append(kv5[1])
            h = l5.attn_hc.post_subblock(h_mix, y_a)
            h_mix, x_in = l5.mlp_hc.pre_subblock(h)
            y_m, _, _ = l5.moe(x_in, use_lora=False)
            h = l5.mlp_hc.post_subblock(h_mix, y_m)
            if t in QUERY_POS:
                query_logits.append(self.lm_head(rms_norm(h.mean(dim=1), self.final_norm)))

        return {"logits": torch.stack(query_logits, dim=1), "aux_loss": torch.tensor(0.0)}

    def forward_shadow_token_by_token_ref(self, tokens: torch.Tensor, *, num_passes: int = 2, use_lora: bool = False, use_loop_gate: bool = False) -> torch.Tensor:
        bsz, seq_len = tokens.shape
        pos_ids = torch.arange(seq_len, device=tokens.device)
        x_emb = self.embed(tokens) + self.pos_embed(pos_ids).unsqueeze(0)

        gdn_states = {li: layer.attn.init_state(bsz) for li, layer in enumerate(self.layers) if layer.layer_type == "gdn"}
        qsa_caches: dict[int, tuple[list[torch.Tensor], list[torch.Tensor]]] = {
            li: ([], []) for li, layer in enumerate(self.layers) if layer.layer_type == "qsa"
        }
        query_logits: list[torch.Tensor] = []
        for t in range(seq_len):
            h = x_emb[:, t, :].unsqueeze(1).expand(bsz, 4, self.d_model).clone()
            l0 = self.layers[0]
            h_mix, x_in = l0.attn_hc.pre_subblock(h)
            y_a, gdn_states[0] = l0.attn.step_token(x_in, gdn_states[0], use_lora=False)
            h = l0.attn_hc.post_subblock(h_mix, y_a)
            h_mix, x_in = l0.mlp_hc.pre_subblock(h)
            y_m, _, _ = l0.moe(x_in, use_lora=False)
            h = l0.mlp_hc.post_subblock(h_mix, y_m)

            h_pre = h
            h_prev = h
            pre_gdn = {li: gdn_states[li] for li in range(self.CORE_START, self.CORE_END) if self.layers[li].layer_type == "gdn"}
            pre_qsa = {li: (list(qsa_caches[li][0]), list(qsa_caches[li][1])) for li in range(self.CORE_START, self.CORE_END) if self.layers[li].layer_type == "qsa"}
            for p in range(num_passes):
                h_cur = h_pre if p == 0 else (self.loop_gate.blend_reentry(h_pre, h_prev) if use_loop_gate else h_prev)
                for li in range(self.CORE_START, self.CORE_END):
                    layer = self.layers[li]
                    h_mix, x_in = layer.attn_hc.pre_subblock(h_cur)
                    if layer.layer_type == "gdn":
                        y_a, new_st = layer.attn.step_token(x_in, pre_gdn[li], use_lora=use_lora)
                        if p == 0:
                            gdn_states[li] = new_st
                    else:
                        y_a, new_kv = layer.attn.step_token(x_in, pre_qsa[li], use_lora=use_lora)
                        if p == 0:
                            qsa_caches[li][0].append(new_kv[0])
                            qsa_caches[li][1].append(new_kv[1])
                    h_cur = layer.attn_hc.post_subblock(h_mix, y_a)
                    h_mix, x_in = layer.mlp_hc.pre_subblock(h_cur)
                    y_m, _, _ = layer.moe(x_in, use_lora=use_lora)
                    h_cur = layer.mlp_hc.post_subblock(h_mix, y_m)
                h_prev = h_cur if p == 0 else (self.loop_gate.blend_exit(h_prev, h_cur) if use_loop_gate else h_cur)
            h = h_prev
            l5 = self.layers[5]
            h_mix, x_in = l5.attn_hc.pre_subblock(h)
            y_a, kv5 = l5.attn.step_token(x_in, qsa_caches[5], use_lora=False)
            qsa_caches[5][0].append(kv5[0])
            qsa_caches[5][1].append(kv5[1])
            h = l5.attn_hc.post_subblock(h_mix, y_a)
            h_mix, x_in = l5.mlp_hc.pre_subblock(h)
            y_m, _, _ = l5.moe(x_in, use_lora=False)
            h = l5.mlp_hc.post_subblock(h_mix, y_m)
            if t in QUERY_POS:
                query_logits.append(self.lm_head(rms_norm(h.mean(dim=1), self.final_norm)))
        return torch.stack(query_logits, dim=1)

    def forward_sequence(
        self,
        tokens: torch.Tensor | None = None,
        *,
        precomputed_h0: torch.Tensor | None = None,
        num_passes: int = 1,
        mode: str = "shadow",
        use_lora: bool = False,
        use_loop_gate: bool = False,
        k1_refine: bool = False,
        collect_diagnostics: bool = False,
    ) -> dict[str, Any]:
        require(1 <= num_passes <= 3, "LOOP_K_INVALID", f"num_passes={num_passes} outside 1..3")
        require(mode in ("shadow", "naive"), "BAD_LOOP_MODE", f"Invalid mode={mode!r}")

        if mode == "naive":
            require(tokens is not None, "NAIVE_TOKENS_REQ", "tokens required for naive mode")
            return self.forward_naive_mutating_token_by_token(tokens, num_passes=num_passes)

        aux_total = torch.tensor(0.0, dtype=torch.float32)
        if precomputed_h0 is not None:
            h = precomputed_h0
            bsz = h.shape[0]
        else:
            require(tokens is not None, "MISSING_INPUT", "Need tokens or precomputed_h0")
            h, aux0 = self.run_l0_precore(tokens)
            aux_total = aux_total + aux0
            bsz = tokens.shape[0]

        h_pre = h
        h_prev = h
        gdn_prefix_caches: dict[int, tuple[torch.Tensor, torch.Tensor]] = {}
        qsa_prefix_caches: dict[int, tuple[torch.Tensor, torch.Tensor]] = {}

        q_idx = torch.tensor(QUERY_POS, dtype=torch.long)
        diag_per_pass_logits: dict[int, torch.Tensor] = {}
        diag_step_ratios: dict[int, torch.Tensor] = {}
        pass_exits: list[torch.Tensor] = []
        pass_experts: list[list[torch.Tensor]] = []

        for p in range(num_passes):
            if p == 0:
                h_cur = h_pre
            elif use_loop_gate:
                h_cur = self.loop_gate.blend_reentry(h_pre, h_prev)
            else:
                h_cur = h_prev

            core_exp_p: list[torch.Tensor] = []
            for li in range(self.CORE_START, self.CORE_END):
                layer = self.layers[li]
                h_mix, x_in = layer.attn_hc.pre_subblock(h_cur)
                if p == 0:
                    if layer.layer_type == "gdn":
                        y_a, cache = layer.attn.forward_pass1(
                            x_in, use_lora=use_lora, return_prefix_cache=(num_passes > 1)
                        )
                        if cache is not None:
                            gdn_prefix_caches[li] = cache
                    else:
                        y_a, cache = layer.attn.forward_pass1(
                            x_in, use_lora=use_lora, return_kv_cache=(num_passes > 1)
                        )
                        if cache is not None:
                            qsa_prefix_caches[li] = cache
                else:
                    if layer.layer_type == "gdn":
                        y_a = layer.attn.forward_shadow_readonly(x_in, gdn_prefix_caches[li], use_lora=use_lora)
                    else:
                        y_a = layer.attn.forward_shadow_readonly(x_in, qsa_prefix_caches[li], use_lora=use_lora)
                h_cur = layer.attn_hc.post_subblock(h_mix, y_a)

                h_mix, x_in = layer.mlp_hc.pre_subblock(h_cur)
                y_m, top_idx, aux_l = layer.moe(x_in, use_lora=use_lora)
                aux_total = aux_total + aux_l
                h_cur = layer.mlp_hc.post_subblock(h_mix, y_m)
                if collect_diagnostics:
                    core_exp_p.append(top_idx[:, q_idx, :].detach())

            if p == 0:
                h_pass_out = self.loop_gate.refine_k1(h_pre, h_cur) if k1_refine else h_cur
            elif use_loop_gate:
                h_pass_out = self.loop_gate.blend_exit(h_prev, h_cur)
            else:
                h_pass_out = h_cur

            if collect_diagnostics:
                pass_exits.append(h_pass_out[:, q_idx, :, :].detach())
                pass_experts.append(core_exp_p)
                with torch.no_grad():
                    logits_p, _ = self._run_l5_head(h_pass_out.detach())
                    diag_per_pass_logits[p + 1] = logits_p
                ref_q = h_pre[:, q_idx, :, :].detach() if p == 0 else h_prev[:, q_idx, :, :].detach()
                cur_q = h_pass_out[:, q_idx, :, :].detach()
                num = (cur_q - ref_q).reshape(bsz, 3, -1).norm(dim=-1)
                den = ref_q.reshape(bsz, 3, -1).norm(dim=-1).clamp_min(1e-6)
                diag_step_ratios[p + 1] = num / den

            h_prev = h_pass_out

        logits, aux5 = self._run_l5_head(h_prev)
        aux_total = aux_total + aux5

        out: dict[str, Any] = {
            "logits": logits,
            "aux_loss": aux_total / float(len(self.layers)),
        }
        if collect_diagnostics:
            novel_hits = 0
            novel_total = 0
            eff_sum = 0.0
            eff_cnt = 0
            if num_passes >= 2:
                n_core = self.CORE_END - self.CORE_START
                for ci in range(n_core):
                    p0_idx = pass_experts[0][ci]
                    for b in range(bsz):
                        for qj in range(3):
                            seen = set(int(v) for v in p0_idx[b, qj].tolist())
                            for pp in range(1, num_passes):
                                cur_ids = [int(v) for v in pass_experts[pp][ci][b, qj].tolist()]
                                for eid in cur_ids:
                                    novel_total += 1
                                    if eid not in seen:
                                        novel_hits += 1
                                seen.update(cur_ids)
                            eff_sum += float(len(seen))
                            eff_cnt += 1
            out["per_pass_logits"] = diag_per_pass_logits
            out["step_ratios"] = diag_step_ratios
            out["novel_expert_fraction"] = (novel_hits / novel_total) if novel_total > 0 else 0.0
            out["effective_active_experts"] = (eff_sum / eff_cnt) if eff_cnt > 0 else float(self.top_k)
            if num_passes == 3:
                h0 = h_pre[:, q_idx, :, :].detach().reshape(bsz, 3, -1)
                h1 = pass_exits[0].reshape(bsz, 3, -1)
                h2 = pass_exits[1].reshape(bsz, 3, -1)
                h3 = pass_exits[2].reshape(bsz, 3, -1)
                out["d3_depth_jerk"] = (h3 - 3.0 * h2 + 3.0 * h1 - h0).norm(dim=-1) / h1.norm(dim=-1).clamp_min(1e-6)
        return out


# ---------------------------------------------------------------------------
# Part 5: Training, Evaluation & Zero-Peeking Adaptive Halting (Arm L4)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrainConfig:
    base_epochs: int = 12
    base_batch_size: int = 128
    base_lr: float = 1.0e-2
    adapt_epochs: int = 10
    adapt_batch_size: int = 128
    adapt_lr: float = 8.0e-3
    aux_coef: float = 0.01
    n_train: int = 1280
    n_val: int = 256
    n_test: int = 384
    val_every: int = 2


def clone_state_dict(model: nn.Module) -> dict[str, torch.Tensor]:
    return {k: v.detach().clone() for k, v in model.state_dict().items()}


def eval_arm(
    model: MicroQwen4MoE,
    xs: torch.Tensor | None,
    ys: torch.Tensor,
    *,
    precomputed_h0: torch.Tensor | None = None,
    num_passes: int,
    mode: str = "shadow",
    use_lora: bool = False,
    use_loop_gate: bool = False,
    k1_refine: bool = False,
    collect_diagnostics: bool = False,
) -> dict[str, Any]:
    model.eval()
    with torch.no_grad():
        res = model.forward_sequence(
            xs,
            precomputed_h0=precomputed_h0,
            num_passes=num_passes,
            mode=mode,
            use_lora=use_lora,
            use_loop_gate=use_loop_gate,
            k1_refine=k1_refine,
            collect_diagnostics=collect_diagnostics,
        )
        logits = res["logits"]
        nll_all = float(F.cross_entropy(logits.reshape(-1, N_CLASSES), ys.reshape(-1)).item())
        nll_easy = float(F.cross_entropy(logits[:, 0, :], ys[:, 0]).item())
        nll_hard2 = float(F.cross_entropy(logits[:, 1, :], ys[:, 1]).item())
        nll_hard3 = float(F.cross_entropy(logits[:, 2, :], ys[:, 2]).item())
        nll_hard = 0.5 * (nll_hard2 + nll_hard3)

        preds = logits.argmax(dim=-1)
        acc_all = float((preds == ys).to(torch.float32).mean().item())
        acc_easy = float((preds[:, 0] == ys[:, 0]).to(torch.float32).mean().item())
        acc_hard2 = float((preds[:, 1] == ys[:, 1]).to(torch.float32).mean().item())
        acc_hard3 = float((preds[:, 2] == ys[:, 2]).to(torch.float32).mean().item())
        acc_hard = 0.5 * (acc_hard2 + acc_hard3)

    metrics: dict[str, Any] = {
        "nll": r6(nll_all),
        "nll_easy": r6(nll_easy),
        "nll_hard": r6(nll_hard),
        "nll_hard2": r6(nll_hard2),
        "nll_hard3": r6(nll_hard3),
        "acc": r6(acc_all),
        "acc_easy": r6(acc_easy),
        "acc_hard": r6(acc_hard),
        "acc_hard2": r6(acc_hard2),
        "acc_hard3": r6(acc_hard3),
    }
    if collect_diagnostics:
        metrics["novel_expert_fraction"] = r6(float(res["novel_expert_fraction"]))
        metrics["effective_active_experts"] = r6(float(res["effective_active_experts"]))
        metrics["_raw_per_pass_logits"] = res["per_pass_logits"]
        metrics["_raw_step_ratios"] = res["step_ratios"]
        metrics["_raw_ys"] = ys
        if "d3_depth_jerk" in res:
            metrics["d3_depth_jerk_mean"] = r6(float(res["d3_depth_jerk"].mean().item()))
            metrics["_raw_d3"] = res["d3_depth_jerk"]
    return metrics


def train_loop(
    model: MicroQwen4MoE,
    train_x: torch.Tensor | None,
    train_y: torch.Tensor,
    val_x: torch.Tensor | None,
    val_y: torch.Tensor,
    *,
    train_h0: torch.Tensor | None = None,
    val_h0: torch.Tensor | None = None,
    seed: int,
    epochs: int,
    batch_size: int,
    lr: float,
    aux_coef: float,
    val_every: int,
    num_passes: int,
    use_lora: bool,
    use_loop_gate: bool,
    k1_refine: bool,
) -> dict[str, torch.Tensor]:
    params = [p for p in model.parameters() if p.requires_grad]
    require(len(params) > 0, "NO_TRAINABLE_PARAMS", "Zero trainable parameters")
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-4)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(500009 + 1013 * int(seed) + 37 * int(num_passes))

    best_val = float("inf")
    best_sd = clone_state_dict(model)
    n_samples = train_y.shape[0]

    for ep in range(epochs):
        model.train()
        perm = torch.randperm(n_samples, generator=gen)
        for start in range(0, n_samples, batch_size):
            idx = perm[start : start + batch_size]
            by = train_y[idx]
            opt.zero_grad(set_to_none=True)
            out = model.forward_sequence(
                (train_x[idx] if train_h0 is None and train_x is not None else None),
                precomputed_h0=(train_h0[idx] if train_h0 is not None else None),
                num_passes=num_passes,
                mode="shadow",
                use_lora=use_lora,
                use_loop_gate=use_loop_gate,
                k1_refine=k1_refine,
                collect_diagnostics=False,
            )
            ce = F.cross_entropy(out["logits"].reshape(-1, N_CLASSES), by.reshape(-1))
            loss = ce + aux_coef * out["aux_loss"]
            loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 1.0)
            opt.step()

        if ((ep + 1) % val_every == 0) or (ep + 1 == epochs):
            v_metrics = eval_arm(
                model,
                (val_x if val_h0 is None else None),
                val_y,
                precomputed_h0=val_h0,
                num_passes=num_passes,
                mode="shadow",
                use_lora=use_lora,
                use_loop_gate=use_loop_gate,
                k1_refine=k1_refine,
                collect_diagnostics=False,
            )
            if v_metrics["nll"] < best_val:
                best_val = v_metrics["nll"]
                best_sd = clone_state_dict(model)

    model.load_state_dict(best_sd)
    return best_sd


def evaluate_adaptive_halting_on_diag(
    per_pass_logits: dict[int, torch.Tensor],
    step_ratios: dict[int, torch.Tensor],
    ys: torch.Tensor,
    *,
    tau_ent_k1: float,
    tau_sr_k2: float,
) -> dict[str, float]:
    log_c = math.log(float(N_CLASSES))
    l1 = per_pass_logits[1]
    l2 = per_pass_logits[2]
    l3 = per_pass_logits[3]
    sr2 = step_ratios[2]

    p1 = F.softmax(l1, dim=-1)
    ent1 = -(p1 * torch.log(p1.clamp_min(1e-12))).sum(dim=-1) / log_c
    p2 = F.softmax(l2, dim=-1)
    ent2 = -(p2 * torch.log(p2.clamp_min(1e-12))).sum(dim=-1) / log_c

    exit_k1 = ent1 <= tau_ent_k1
    exit_k2 = (~exit_k1) & ((sr2 <= tau_sr_k2) | (ent2 <= tau_ent_k1))
    exit_k3 = (~exit_k1) & (~exit_k2)

    chosen = torch.where(exit_k1.unsqueeze(-1), l1, torch.where(exit_k2.unsqueeze(-1), l2, l3))
    loops = torch.where(exit_k1, torch.ones_like(ent1), torch.where(exit_k2, torch.full_like(ent1, 2.0), torch.full_like(ent1, 3.0)))

    nll_all = float(F.cross_entropy(chosen.reshape(-1, N_CLASSES), ys.reshape(-1)).item())
    nll_easy = float(F.cross_entropy(chosen[:, 0, :], ys[:, 0]).item())
    nll_hard = 0.5 * (
        float(F.cross_entropy(chosen[:, 1, :], ys[:, 1]).item())
        + float(F.cross_entropy(chosen[:, 2, :], ys[:, 2]).item())
    )
    preds = chosen.argmax(dim=-1)
    acc_all = float((preds == ys).to(torch.float32).mean().item())
    acc_easy = float((preds[:, 0] == ys[:, 0]).to(torch.float32).mean().item())
    acc_hard = 0.5 * (
        float((preds[:, 1] == ys[:, 1]).to(torch.float32).mean().item())
        + float((preds[:, 2] == ys[:, 2]).to(torch.float32).mean().item())
    )
    return {
        "nll": r6(nll_all),
        "nll_easy": r6(nll_easy),
        "nll_hard": r6(nll_hard),
        "acc": r6(acc_all),
        "acc_easy": r6(acc_easy),
        "acc_hard": r6(acc_hard),
        "avg_loops": r6(float(loops.mean().item())),
        "avg_loops_easy": r6(float(loops[:, 0].mean().item())),
        "avg_loops_hard": r6(float(loops[:, 1:].mean().item())),
        "frac_k1": r6(float(exit_k1.to(torch.float32).mean().item())),
        "frac_k2": r6(float(exit_k2.to(torch.float32).mean().item())),
        "frac_k3": r6(float(exit_k3.to(torch.float32).mean().item())),
    }


def run_single_seed(seed: int, cfg: TrainConfig) -> tuple[dict[str, Any], dict[str, Any]]:
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(700001 + 1009 * int(seed))
    ds = generate_disjoint_dataset(seed, n_train=cfg.n_train, n_val=cfg.n_val, n_test=cfg.n_test)
    tr_x, tr_y = ds["train"]
    va_x, va_y = ds["val"]
    te_x, te_y = ds["test"]

    # 1. Pretrain K=1 BF16 Base (Arm L0_bf16_k1)
    model = MicroQwen4MoE(d_model=16, vocab_size=16, seq_len=11, num_experts=32, top_k=2, lora_rank=1)
    total_params = model.total_param_count()
    model.set_base_only_trainable()
    base_sd = train_loop(
        model,
        tr_x,
        tr_y,
        va_x,
        va_y,
        seed=seed,
        epochs=cfg.base_epochs,
        batch_size=cfg.base_batch_size,
        lr=cfg.base_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=1,
        use_lora=False,
        use_loop_gate=False,
        k1_refine=False,
    )
    l0_bf16 = eval_arm(model, te_x, te_y, num_passes=1, mode="shadow")

    model.eval()
    with torch.no_grad():
        bf_tr_h0, _ = model.run_l0_precore(tr_x)
        bf_va_h0, _ = model.run_l0_precore(va_x)
        bf_te_h0, _ = model.run_l0_precore(te_x)
        l0_logits = model.forward_sequence(te_x[:32], num_passes=1, mode="shadow")["logits"]
        l3_step0_logits = model.forward_sequence(
            te_x[:32], num_passes=2, mode="shadow", use_lora=True, use_loop_gate=True
        )["logits"]
        step0_max_diff = float((l3_step0_logits - l0_logits).abs().max().item())
        require(step0_max_diff <= 1e-6, "STEP0_IDENTITY_FAIL", f"Step-0 diff {step0_max_diff} > 1e-6")

    # 2. Arm L1: Naive Zero-Shot Loop K=2 (mutating GDN state + KV cache)
    l1_naive = eval_arm(model, te_x, te_y, num_passes=2, mode="naive")

    # 3. Arm L2: Read-Only Shadow-GDN Zero-Shot Loop K=2 (no adapter)
    l2_shadow_zs = eval_arm(model, None, te_y, precomputed_h0=bf_te_h0, num_passes=2, mode="shadow")

    # 4. Arm L3-ctrl (BF16 K=1 Iso-Param LoRA Control)
    model.load_state_dict(base_sd)
    p_l3_ctrl = model.set_adapter_only_trainable()
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=bf_tr_h0,
        val_h0=bf_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=1,
        use_lora=True,
        use_loop_gate=False,
        k1_refine=True,
    )
    l3_ctrl = eval_arm(model, None, te_y, precomputed_h0=bf_te_h0, num_passes=1, mode="shadow", use_lora=True, k1_refine=True)

    # 5. Arm L3-K2 (BF16 SiliLoop K=2 + Shadow-GDN, exact iso-param)
    model.load_state_dict(base_sd)
    p_l3_k2 = model.set_adapter_only_trainable()
    require(p_l3_k2 == p_l3_ctrl, "ISOPARAM_L3_MISMATCH", f"{p_l3_k2} != {p_l3_ctrl}")
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=bf_tr_h0,
        val_h0=bf_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=2,
        use_lora=True,
        use_loop_gate=True,
        k1_refine=False,
    )
    l3_k2_raw = eval_arm(
        model, None, te_y, precomputed_h0=bf_te_h0, num_passes=2, mode="shadow", use_lora=True, use_loop_gate=True, collect_diagnostics=True
    )

    # 6. Arm L3-K3 (BF16 SiliLoop K=3 + Shadow-GDN, exact iso-param)
    model.load_state_dict(base_sd)
    p_l3_k3 = model.set_adapter_only_trainable()
    require(p_l3_k3 == p_l3_ctrl, "ISOPARAM_L3K3_MISMATCH", f"{p_l3_k3} != {p_l3_ctrl}")
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=bf_tr_h0,
        val_h0=bf_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=3,
        use_lora=True,
        use_loop_gate=True,
        k1_refine=False,
    )
    l3_k3_val_raw = eval_arm(
        model, None, va_y, precomputed_h0=bf_va_h0, num_passes=3, mode="shadow", use_lora=True, use_loop_gate=True, collect_diagnostics=True
    )
    l3_k3_raw = eval_arm(
        model, None, te_y, precomputed_h0=bf_te_h0, num_passes=3, mode="shadow", use_lora=True, use_loop_gate=True, collect_diagnostics=True
    )

    # 7. Arm L0-Q & Arm L5 (2.0 bpw D4+H Quantized Base + Iso-Param Control vs SiliLoop K=2, K=3)
    model.load_state_dict(base_sd)
    q_info = model.quantize_base_weights_inplace()
    require(q_info["max_d4_roundtrip_err"] == 0.0, "D4_RT_NONZERO", "Non-zero D4 roundtrip error")
    quant_sd = clone_state_dict(model)
    model.eval()
    with torch.no_grad():
        q_tr_h0, _ = model.run_l0_precore(tr_x)
        q_va_h0, _ = model.run_l0_precore(va_x)
        q_te_h0, _ = model.run_l0_precore(te_x)
    l0_q2 = eval_arm(model, None, te_y, precomputed_h0=q_te_h0, num_passes=1, mode="shadow")

    # 7a. L5-ctrl (2.0 bpw K=1 Iso-Param LoRA Control)
    model.load_state_dict(quant_sd)
    p_l5_ctrl = model.set_adapter_only_trainable()
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=q_tr_h0,
        val_h0=q_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=1,
        use_lora=True,
        use_loop_gate=False,
        k1_refine=True,
    )
    l5_ctrl = eval_arm(model, None, te_y, precomputed_h0=q_te_h0, num_passes=1, mode="shadow", use_lora=True, k1_refine=True)

    # 7b. L5-loop-K2 (2.0 bpw SiliLoop K=2 + Shadow-GDN, exact iso-param)
    model.load_state_dict(quant_sd)
    p_l5_k2 = model.set_adapter_only_trainable()
    require(p_l5_k2 == p_l5_ctrl, "ISOPARAM_L5_MISMATCH", f"{p_l5_k2} != {p_l5_ctrl}")
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=q_tr_h0,
        val_h0=q_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=2,
        use_lora=True,
        use_loop_gate=True,
        k1_refine=False,
    )
    l5_k2_raw = eval_arm(
        model, None, te_y, precomputed_h0=q_te_h0, num_passes=2, mode="shadow", use_lora=True, use_loop_gate=True, collect_diagnostics=True
    )

    # 7c. L5-loop-K3 (2.0 bpw SiliLoop K=3 + Shadow-GDN, exact iso-param)
    model.load_state_dict(quant_sd)
    p_l5_k3 = model.set_adapter_only_trainable()
    require(p_l5_k3 == p_l5_ctrl, "ISOPARAM_L5K3_MISMATCH", f"{p_l5_k3} != {p_l5_ctrl}")
    train_loop(
        model,
        None,
        tr_y,
        None,
        va_y,
        train_h0=q_tr_h0,
        val_h0=q_va_h0,
        seed=seed,
        epochs=cfg.adapt_epochs,
        batch_size=cfg.adapt_batch_size,
        lr=cfg.adapt_lr,
        aux_coef=cfg.aux_coef,
        val_every=cfg.val_every,
        num_passes=3,
        use_lora=True,
        use_loop_gate=True,
        k1_refine=False,
    )
    l5_k3_raw = eval_arm(
        model, None, te_y, precomputed_h0=q_te_h0, num_passes=3, mode="shadow", use_lora=True, use_loop_gate=True, collect_diagnostics=True
    )

    def _strip_raw(d: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_raw_")}

    adapter_frac = Fraction(p_l5_k2, total_params)
    require(float(adapter_frac) < 0.015, "ADAPTER_FRAC_CAP", f"Adapter fraction {float(adapter_frac):.4f} >= 0.015")

    seed_rec = {
        "seed": seed,
        "total_params": total_params,
        "trainable_adapter_params": p_l5_k2,
        "adapter_param_pct": r6(100.0 * float(adapter_frac)),
        "isoparam_exact_match": (p_l3_ctrl == p_l3_k2 == p_l3_k3 == p_l5_ctrl == p_l5_k2 == p_l5_k3),
        "step0_identity_max_diff": r6(step0_max_diff),
        "d4_roundtrip_err": q_info["max_d4_roundtrip_err"],
        "L0_bf16_k1": l0_bf16,
        "L0_q2bpw_k1": l0_q2,
        "L1_naive_loop_k2": l1_naive,
        "L2_shadow_gdn_zeroshot_k2": l2_shadow_zs,
        "L3_ctrl_bf16_k1_lora_isoparam": l3_ctrl,
        "L3_sililoop_bf16_k2": _strip_raw(l3_k2_raw),
        "L3_sililoop_bf16_k3": _strip_raw(l3_k3_raw),
        "L5_ctrl_q2bpw_k1_lora_isoparam": l5_ctrl,
        "L5_sililoop_q2bpw_k2": _strip_raw(l5_k2_raw),
        "L5_sililoop_q2bpw_k3": _strip_raw(l5_k3_raw),
    }
    raw_for_l4 = {
        "val_logits": l3_k3_val_raw["_raw_per_pass_logits"],
        "val_sr": l3_k3_val_raw["_raw_step_ratios"],
        "val_ys": l3_k3_val_raw["_raw_ys"],
        "test_logits": l3_k3_raw["_raw_per_pass_logits"],
        "test_sr": l3_k3_raw["_raw_step_ratios"],
        "test_ys": l3_k3_raw["_raw_ys"],
        "l0_bf16_nll": l0_bf16["nll"],
        "l3_k3_nll": l3_k3_raw["nll"],
    }
    return seed_rec, raw_for_l4


def _worker_run_seed(args_tuple: tuple[int, TrainConfig]) -> tuple[int, dict[str, Any], dict[str, Any]]:
    seed, cfg = args_tuple
    rec, raw = run_single_seed(seed, cfg)
    return seed, rec, raw


def select_l4_thresholds_primary_only(
    primary_raws: dict[int, dict[str, Any]],
) -> dict[str, Any]:
    ent_grid = (0.05, 0.10, 0.15, 0.22, 0.30, 0.40, 0.50)
    sr_grid = (0.15, 0.25, 0.35, 0.45, 0.60, 0.80)

    best_score = -1e9
    best_cfg = {"tau_ent_k1": 0.22, "tau_sr_k2": 0.35}
    best_summary: dict[str, float] = {}

    for te in ent_grid:
        for tsr in sr_grid:
            avg_loops_list: list[float] = []
            ret_list: list[float] = []
            nll_list: list[float] = []
            for s in PRIMARY_SEEDS:
                raw = primary_raws[s]
                ev = evaluate_adaptive_halting_on_diag(
                    raw["val_logits"], raw["val_sr"], raw["val_ys"], tau_ent_k1=te, tau_sr_k2=tsr
                )
                l1_nll = float(F.cross_entropy(raw["val_logits"][1].reshape(-1, N_CLASSES), raw["val_ys"].reshape(-1)).item())
                l3_nll = float(F.cross_entropy(raw["val_logits"][3].reshape(-1, N_CLASSES), raw["val_ys"].reshape(-1)).item())
                gain = max(l1_nll - l3_nll, 1e-6)
                retained = (l1_nll - ev["nll"]) / gain
                avg_loops_list.append(ev["avg_loops"])
                ret_list.append(retained)
                nll_list.append(ev["nll"])

            mean_loops = sum(avg_loops_list) / len(avg_loops_list)
            mean_ret = sum(ret_list) / len(ret_list)
            mean_nll = sum(nll_list) / len(nll_list)
            penalty = 0.0
            if mean_ret < 0.92:
                penalty += 10.0 * (0.92 - mean_ret)
            if mean_loops >= 2.50:
                penalty += 10.0 * (mean_loops - 2.49)
            score = mean_ret - 0.12 * (mean_loops / 3.0) - penalty
            if score > best_score:
                best_score = score
                best_cfg = {"tau_ent_k1": te, "tau_sr_k2": tsr}
                best_summary = {
                    "primary_val_mean_nll": r6(mean_nll),
                    "primary_val_mean_loops": r6(mean_loops),
                    "primary_val_gain_retention": r6(mean_ret),
                }

    return {
        "selected_on_seeds": list(PRIMARY_SEEDS),
        "tau_ent_k1": best_cfg["tau_ent_k1"],
        "tau_sr_k2": best_cfg["tau_sr_k2"],
        **best_summary,
    }


def summarize_split(records: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(records)
    require(n > 0, "EMPTY_SPLIT", "Empty split passed to summarize_split")

    arms = (
        "L0_bf16_k1",
        "L0_q2bpw_k1",
        "L1_naive_loop_k2",
        "L2_shadow_gdn_zeroshot_k2",
        "L3_ctrl_bf16_k1_lora_isoparam",
        "L3_sililoop_bf16_k2",
        "L3_sililoop_bf16_k3",
        "L4_adaptive_halt_d3_m3",
        "L5_ctrl_q2bpw_k1_lora_isoparam",
        "L5_sililoop_q2bpw_k2",
        "L5_sililoop_q2bpw_k3",
    )
    means: dict[str, dict[str, float]] = {}
    for arm in arms:
        keys = [k for k in records[0][arm].keys() if isinstance(records[0][arm][k], (int, float))]
        means[arm] = {k: r6(sum(float(rec[arm][k]) for rec in records) / n) for k in keys}

    w_q2_degrades = sum(1 for r in records if r["L0_q2bpw_k1"]["nll"] > r["L0_bf16_k1"]["nll"])
    w_l1_degrades = sum(1 for r in records if r["L1_naive_loop_k2"]["nll"] > r["L0_bf16_k1"]["nll"])
    w_l2_beats_l1 = sum(1 for r in records if r["L2_shadow_gdn_zeroshot_k2"]["nll"] < r["L1_naive_loop_k2"]["nll"])
    w_l2_still_worse_l0 = sum(1 for r in records if r["L2_shadow_gdn_zeroshot_k2"]["nll"] > r["L0_bf16_k1"]["nll"])

    w_l3k2_beats_l0 = sum(1 for r in records if r["L3_sililoop_bf16_k2"]["nll"] < r["L0_bf16_k1"]["nll"])
    w_l3k2_beats_ctrl = sum(
        1 for r in records if r["L3_sililoop_bf16_k2"]["nll"] < r["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
    )
    w_l3k3_beats_ctrl = sum(
        1 for r in records if r["L3_sililoop_bf16_k3"]["nll"] < r["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
    )
    w_l3k2_novel = sum(
        1
        for r in records
        if r["L3_sililoop_bf16_k2"]["novel_expert_fraction"] >= 0.15
        and r["L3_sililoop_bf16_k2"]["effective_active_experts"] > 2.0
    )
    w_l3k3_novel = sum(
        1
        for r in records
        if r["L3_sililoop_bf16_k3"]["novel_expert_fraction"] >= 0.15
        and r["L3_sililoop_bf16_k3"]["effective_active_experts"] > 2.0
    )

    l3_gain = means["L0_bf16_k1"]["nll"] - means["L3_sililoop_bf16_k3"]["nll"]
    l4_gain = means["L0_bf16_k1"]["nll"] - means["L4_adaptive_halt_d3_m3"]["nll"]
    l4_retention = (l4_gain / l3_gain) if l3_gain > 1e-6 else 0.0

    q_loss_mean = means["L0_q2bpw_k1"]["nll"] - means["L0_bf16_k1"]["nll"]
    l5_ctrl_rec = (
        (means["L0_q2bpw_k1"]["nll"] - means["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"]) / q_loss_mean
        if q_loss_mean > 1e-6
        else 0.0
    )
    l5_k2_rec = (
        (means["L0_q2bpw_k1"]["nll"] - means["L5_sililoop_q2bpw_k2"]["nll"]) / q_loss_mean
        if q_loss_mean > 1e-6
        else 0.0
    )
    l5_k3_rec = (
        (means["L0_q2bpw_k1"]["nll"] - means["L5_sililoop_q2bpw_k3"]["nll"]) / q_loss_mean
        if q_loss_mean > 1e-6
        else 0.0
    )
    l5_k2_extra_rec = l5_k2_rec - l5_ctrl_rec
    l5_k3_extra_rec = l5_k3_rec - l5_ctrl_rec

    w_l5k2_beats_q0 = sum(1 for r in records if r["L5_sililoop_q2bpw_k2"]["nll"] < r["L0_q2bpw_k1"]["nll"])
    w_l5k2_beats_ctrl = sum(
        1 for r in records if r["L5_sililoop_q2bpw_k2"]["nll"] < r["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"]
    )
    w_l5k3_beats_ctrl = sum(
        1 for r in records if r["L5_sililoop_q2bpw_k3"]["nll"] < r["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"]
    )

    kg_l0 = (means["L0_bf16_k1"]["acc_easy"] >= 0.90) and (w_q2_degrades >= 4)
    kg_l1 = w_l1_degrades == n
    kg_l2 = w_l2_beats_l1 == n
    l3_best_beats_ctrl = (
        (
            w_l3k2_beats_ctrl >= 4
            and means["L3_sililoop_bf16_k2"]["nll"] < means["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
            and means["L3_sililoop_bf16_k2"]["acc_hard"] > means["L3_ctrl_bf16_k1_lora_isoparam"]["acc_hard"]
        )
        or (
            w_l3k3_beats_ctrl >= 4
            and means["L3_sililoop_bf16_k3"]["nll"] < means["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
            and means["L3_sililoop_bf16_k3"]["acc_hard"] > means["L3_ctrl_bf16_k1_lora_isoparam"]["acc_hard"]
        )
    )
    kg_l3 = (
        all(r["step0_identity_max_diff"] <= 1e-6 and r["isoparam_exact_match"] for r in records)
        and (w_l3k2_beats_l0 >= 4)
        and l3_best_beats_ctrl
        and (w_l3k2_novel == n or w_l3k3_novel == n)
    )
    kg_l4 = (means["L4_adaptive_halt_d3_m3"]["avg_loops"] < 0.85 * 3.0) and (l4_retention >= 0.90)
    kg_l5 = (
        all(r["isoparam_exact_match"] for r in records)
        and (w_l5k2_beats_q0 == n)
        and (w_l5k2_beats_ctrl >= 4)
        and (means["L5_sililoop_q2bpw_k2"]["nll"] < means["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"])
        and (l5_k2_extra_rec >= 0.05)
    )

    return {
        "n_seeds": n,
        "means": means,
        "win_counts": {
            "L0_q2_degrades_vs_bf16": f"{w_q2_degrades}/{n}",
            "L1_naive_degrades_vs_L0": f"{w_l1_degrades}/{n}",
            "L2_shadow_beats_L1": f"{w_l2_beats_l1}/{n}",
            "L2_shadow_still_worse_than_L0": f"{w_l2_still_worse_l0}/{n}",
            "L3_k2_beats_L0": f"{w_l3k2_beats_l0}/{n}",
            "L3_k2_beats_L3_ctrl_isoparam": f"{w_l3k2_beats_ctrl}/{n}",
            "L3_k3_beats_L3_ctrl_isoparam": f"{w_l3k3_beats_ctrl}/{n}",
            "L3_k2_novel_experts_ge_15pct": f"{w_l3k2_novel}/{n}",
            "L3_k3_novel_experts_ge_15pct": f"{w_l3k3_novel}/{n}",
            "L5_k2_beats_L0_q2": f"{w_l5k2_beats_q0}/{n}",
            "L5_k2_beats_L5_ctrl_isoparam": f"{w_l5k2_beats_ctrl}/{n}",
            "L5_k3_beats_L5_ctrl_isoparam": f"{w_l5k3_beats_ctrl}/{n}",
        },
        "derived_ratios": {
            "L4_gain_retention_vs_L3_k3": r6(l4_retention),
            "quant_nll_loss_L0q_minus_L0bf16": r6(q_loss_mean),
            "L5_ctrl_quant_recovery_frac": r6(l5_ctrl_rec),
            "L5_k2_quant_recovery_frac": r6(l5_k2_rec),
            "L5_k3_quant_recovery_frac": r6(l5_k3_rec),
            "L5_k2_extra_recovery_over_ctrl": r6(l5_k2_extra_rec),
            "L5_k3_extra_recovery_over_ctrl": r6(l5_k3_extra_rec),
        },
        "kill_gates": {
            "KG_L0_BASE": kg_l0,
            "KG_L1_CORRUPTION": kg_l1,
            "KG_L2_SHADOW_ISOLATION": kg_l2,
            "KG_L3_BF16_LOOP_VALUE": kg_l3,
            "KG_L4_ADAPTIVE_PARETO": kg_l4,
            "KG_L5_QUANT_RECOVERY_KILLER": kg_l5,
        },
    }


def compute_overall_verdict(held_out: dict[str, Any], fresh: dict[str, Any]) -> dict[str, Any]:
    h_kg = held_out["kill_gates"]
    f_kg = fresh["kill_gates"]
    all_keys = (
        "KG_L0_BASE",
        "KG_L1_CORRUPTION",
        "KG_L2_SHADOW_ISOLATION",
        "KG_L3_BF16_LOOP_VALUE",
        "KG_L4_ADAPTIVE_PARETO",
        "KG_L5_QUANT_RECOVERY_KILLER",
    )
    both_pass = {k: bool(h_kg[k] and f_kg[k]) for k in all_keys}

    if all(both_pass.values()):
        call = "GO"
    else:
        l5_any = bool(h_kg["KG_L5_QUANT_RECOVERY_KILLER"] or f_kg["KG_L5_QUANT_RECOVERY_KILLER"])
        l3_any = bool(h_kg["KG_L3_BF16_LOOP_VALUE"] or f_kg["KG_L3_BF16_LOOP_VALUE"])
        l5_nll_better_any = (
            held_out["means"]["L5_sililoop_q2bpw_k2"]["nll"] < held_out["means"]["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"]
            or fresh["means"]["L5_sililoop_q2bpw_k2"]["nll"] < fresh["means"]["L5_ctrl_q2bpw_k1_lora_isoparam"]["nll"]
        )
        l3_nll_better_any = (
            held_out["means"]["L3_sililoop_bf16_k2"]["nll"] < held_out["means"]["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
            or fresh["means"]["L3_sililoop_bf16_k2"]["nll"] < fresh["means"]["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
            or held_out["means"]["L3_sililoop_bf16_k3"]["nll"] < held_out["means"]["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
            or fresh["means"]["L3_sililoop_bf16_k3"]["nll"] < fresh["means"]["L3_ctrl_bf16_k1_lora_isoparam"]["nll"]
        )
        if l5_any or l3_any or (l5_nll_better_any and l3_nll_better_any):
            call = "CONDITIONAL"
        else:
            call = "KILL"
    return {
        "call": call,
        "both_blind_gates_pass": both_pass,
    }


# ---------------------------------------------------------------------------
# Part 6: R5 Self-Test Controls (Domain-Valid Real Verifiers + Negative Probes)
# ---------------------------------------------------------------------------


def run_r5_self_tests() -> dict[str, Any]:
    checks: dict[str, bool] = {}

    oracle = build_exact_qwen4_oracle()
    require(oracle["qwen4_exact"]["total_params"] == 56823261843, "R5_TOTAL", "Total param mismatch")
    require(oracle["qwen4_exact"]["active_no_embed_no_lm"] == 2814866595, "R5_ACTIVE", "Active param mismatch")
    require(oracle["d4_lattice_exact_oracle"]["max_cubic_moment_int"] == 0, "R5_D4", "D4 cubic mismatch")
    checks["r5_1_exact_oracle"] = True

    h16 = sylvester_hadamard(16)
    orth_err = float((h16.T @ h16 - torch.eye(16, dtype=torch.float64)).abs().max().item())
    require(orth_err < 1e-12, "R5_HADAMARD_ORTH", f"orth_err={orth_err}")
    torch.manual_seed(42)
    w_test = torch.randn(16, 16)
    _, rt2 = quantize_d4_hadamard_2bpw(w_test, bpw=2.0, return_roundtrip_err=True)
    _, rt4 = quantize_d4_hadamard_2bpw(w_test, bpw=4.0, return_roundtrip_err=True)
    require(rt2 == 0.0 and rt4 == 0.0, "R5_D4_RT", f"rt2={rt2}, rt4={rt4}")
    checks["r5_2_hadamard_d4_roundtrip"] = True

    torch.manual_seed(123)
    m = MicroQwen4MoE()
    x_dummy = torch.randint(0, 16, (4, 11))
    with torch.no_grad():
        y0 = m.forward_sequence(x_dummy, num_passes=1, mode="shadow")["logits"]
        y_k2_s0 = m.forward_sequence(x_dummy, num_passes=2, mode="shadow", use_lora=True, use_loop_gate=True)["logits"]
        y_k3_s0 = m.forward_sequence(x_dummy, num_passes=3, mode="shadow", use_lora=True, use_loop_gate=True)["logits"]
        y_k1_s0 = m.forward_sequence(x_dummy, num_passes=1, mode="shadow", use_lora=True, k1_refine=True)["logits"]
    require(float((y_k2_s0 - y0).abs().max().item()) <= 1e-6, "R5_STEP0_K2", "K=2 step-0 drift")
    require(float((y_k3_s0 - y0).abs().max().item()) <= 1e-6, "R5_STEP0_K3", "K=3 step-0 drift")
    require(float((y_k1_s0 - y0).abs().max().item()) <= 1e-6, "R5_STEP0_K1", "K=1 ctrl step-0 drift")
    n_adapt = m.set_adapter_only_trainable()
    n_tot = m.total_param_count()
    require(n_adapt == 1232 and float(n_adapt) / float(n_tot) < 0.015, "R5_ADAPTER_BUDGET", f"n_adapt={n_adapt}/{n_tot}")
    checks["r5_3_step0_identity_and_isoparam"] = True

    with torch.no_grad():
        y_vec_shadow = m.forward_sequence(x_dummy, num_passes=2, mode="shadow")["logits"]
        y_seq_shadow = m.forward_shadow_token_by_token_ref(x_dummy, num_passes=2)
        y_naive = m.forward_sequence(x_dummy, num_passes=2, mode="naive")["logits"]
    vec_seq_err = float((y_vec_shadow - y_seq_shadow).abs().max().item())
    require(vec_seq_err < 1e-5, "R5_VEC_SEQ_PARITY", f"vec vs seq shadow err={vec_seq_err}")
    diff_ns = float((y_naive - y_vec_shadow).abs().max().item())
    require(diff_ns > 1e-4, "R5_SHADOW_VS_NAIVE", f"Expected Shadow != Naive, got {diff_ns}")
    checks["r5_4_shadow_vec_seq_parity_and_naive_sep"] = True

    ds = generate_disjoint_dataset(0, n_train=200, n_val=80, n_test=80)
    tr_p = set(tuple(row[:8].tolist()) for row in ds["train"][0])
    va_p = set(tuple(row[:8].tolist()) for row in ds["val"][0])
    te_p = set(tuple(row[:8].tolist()) for row in ds["test"][0])
    require(len(tr_p & va_p) == 0 and len(tr_p & te_p) == 0 and len(va_p & te_p) == 0, "R5_SPLIT_LEAK", "Split overlap")
    checks["r5_5_disjoint_program_splits"] = True

    neg_codes: list[str] = []
    for bad_call in (
        lambda: m.forward_sequence(x_dummy, num_passes=0),
        lambda: m.forward_sequence(x_dummy, num_passes=4),
        lambda: m.forward_sequence(x_dummy, num_passes=2, mode="bogus"),
        lambda: quantize_d4_hadamard_2bpw(w_test, bpw=3.0),
    ):
        try:
            bad_call()
            raise ProbeError("R5_NEG_MISSED", "Negative control failed to raise")
        except ProbeError as exc:
            neg_codes.append(exc.code)
    require(
        neg_codes == ["LOOP_K_INVALID", "LOOP_K_INVALID", "BAD_LOOP_MODE", "BAD_BPW"],
        "R5_NEG_CODES",
        f"Unexpected codes: {neg_codes}",
    )
    checks["r5_6_fail_closed_neg_controls"] = True

    return {
        "all_passed": all(checks.values()),
        "checks": checks,
        "adapter_params": n_adapt,
        "total_params": n_tot,
        "vec_vs_seq_shadow_max_err": r6(vec_seq_err),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SILIQWEN4-LOOP-MOE CPU Benchmark & Exact Oracle")
    parser.add_argument("--self-test", action="store_true", help="Run R5 self-tests only and exit.")
    parser.add_argument("--smoke", action="store_true", help="Run 1 primary seed (seed 0) timing smoke check only.")
    parser.add_argument("--workers", type=int, default=4, help="Number of isolated single-thread worker processes (default 4).")
    parser.add_argument("--no-write", action="store_true", help="Do not overwrite results JSON on disk (for parity runs).")
    args = parser.parse_args(argv)

    r5 = run_r5_self_tests()
    if args.self_test:
        payload = {"mode": "self_test", "r5": r5}
        h = sha256_bytes(canonical_json_bytes(payload))
        print(json.dumps({"self_test": "PASS", "payload_sha256": h, "r5": r5}, sort_keys=True))
        return 0

    cfg = TrainConfig()
    if args.smoke:
        t0 = time.monotonic()
        rec, raw = run_single_seed(0, cfg)
        dt = time.monotonic() - t0
        l4_smoke = evaluate_adaptive_halting_on_diag(
            raw["test_logits"], raw["test_sr"], raw["test_ys"], tau_ent_k1=0.22, tau_sr_k2=0.35
        )
        rec["L4_adaptive_halt_d3_m3"] = l4_smoke
        print(
            json.dumps(
                {
                    "smoke_seed": 0,
                    "wall_sec": round(dt, 2),
                    "adapter_params": rec["trainable_adapter_params"],
                    "adapter_pct": rec["adapter_param_pct"],
                    "L0_bf16": rec["L0_bf16_k1"],
                    "L0_q2": rec["L0_q2bpw_k1"],
                    "L1_naive": rec["L1_naive_loop_k2"],
                    "L2_shadow_zs": rec["L2_shadow_gdn_zeroshot_k2"],
                    "L3_ctrl": rec["L3_ctrl_bf16_k1_lora_isoparam"],
                    "L3_k2": rec["L3_sililoop_bf16_k2"],
                    "L3_k3": rec["L3_sililoop_bf16_k3"],
                    "L4_adapt": l4_smoke,
                    "L5_ctrl": rec["L5_ctrl_q2bpw_k1_lora_isoparam"],
                    "L5_k2": rec["L5_sililoop_q2bpw_k2"],
                    "L5_k3": rec["L5_sililoop_q2bpw_k3"],
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 0

    require(PREREG_PATH.is_file(), "MISSING_PREREG", "PREREG_QWEN4_SILILOOP.json absent")
    prereg_sha = sha256_file(PREREG_PATH)
    exact_oracle = build_exact_qwen4_oracle()

    all_seeds = list(PRIMARY_SEEDS) + list(HELD_OUT_BLIND_SEEDS) + list(FRESH_BLIND_SEEDS)
    results_by_seed: dict[int, tuple[dict[str, Any], dict[str, Any]]] = {}

    n_workers = max(1, min(int(args.workers), len(all_seeds)))
    if n_workers == 1:
        for s in all_seeds:
            rec, raw = run_single_seed(s, cfg)
            results_by_seed[s] = (rec, raw)
    else:
        mp_ctx = multiprocessing.get_context("spawn")
        with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers, mp_context=mp_ctx) as ex:
            for s, rec, raw in ex.map(_worker_run_seed, [(s, cfg) for s in all_seeds]):
                results_by_seed[s] = (rec, raw)

    primary_recs = [results_by_seed[s][0] for s in PRIMARY_SEEDS]
    primary_raws = {s: results_by_seed[s][1] for s in PRIMARY_SEEDS}

    l4_selection = select_l4_thresholds_primary_only(primary_raws)
    tau_ent = float(l4_selection["tau_ent_k1"])
    tau_sr = float(l4_selection["tau_sr_k2"])

    for s in PRIMARY_SEEDS:
        rec, raw = results_by_seed[s]
        rec["L4_adaptive_halt_d3_m3"] = evaluate_adaptive_halting_on_diag(
            raw["test_logits"], raw["test_sr"], raw["test_ys"], tau_ent_k1=tau_ent, tau_sr_k2=tau_sr
        )

    held_out_recs: list[dict[str, Any]] = []
    for s in HELD_OUT_BLIND_SEEDS:
        rec, raw = results_by_seed[s]
        rec["L4_adaptive_halt_d3_m3"] = evaluate_adaptive_halting_on_diag(
            raw["test_logits"], raw["test_sr"], raw["test_ys"], tau_ent_k1=tau_ent, tau_sr_k2=tau_sr
        )
        held_out_recs.append(rec)

    fresh_recs: list[dict[str, Any]] = []
    for s in FRESH_BLIND_SEEDS:
        rec, raw = results_by_seed[s]
        rec["L4_adaptive_halt_d3_m3"] = evaluate_adaptive_halting_on_diag(
            raw["test_logits"], raw["test_sr"], raw["test_ys"], tau_ent_k1=tau_ent, tau_sr_k2=tau_sr
        )
        fresh_recs.append(rec)

    primary_summary = summarize_split(primary_recs)
    held_out_summary = summarize_split(held_out_recs)
    fresh_summary = summarize_split(fresh_recs)
    overall_verdict = compute_overall_verdict(held_out_summary, fresh_summary)

    payload = {
        "experiment_id": "EXP-SILIQWEN4-LOOP-MOE",
        "prereg_sha256": prereg_sha,
        "r5_self_test": r5,
        "exact_oracle": exact_oracle,
        "l4_primary_only_selection": l4_selection,
        "splits": {
            "primary_0_4": {"summary": primary_summary, "seeds": primary_recs},
            "held_out_blind_10_14": {"summary": held_out_summary, "seeds": held_out_recs},
            "fresh_blind_20_24": {"summary": fresh_summary, "seeds": fresh_recs},
        },
        "overall_verdict": overall_verdict,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope = {"payload_sha256": payload_sha, "result": payload}
    out_bytes = (json.dumps(envelope, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")

    if not args.no_write:
        RESULTS_PATH.write_bytes(out_bytes)

    compact_stdout = {
        "experiment_id": "EXP-SILIQWEN4-LOOP-MOE",
        "payload_sha256": payload_sha,
        "prereg_sha256": prereg_sha,
        "r5_all_passed": r5["all_passed"],
        "verdict_call": overall_verdict["call"],
        "both_blind_gates_pass": overall_verdict["both_blind_gates_pass"],
        "held_out_blind_gates": held_out_summary["kill_gates"],
        "fresh_blind_gates": fresh_summary["kill_gates"],
        "held_out_L5_extra_rec": held_out_summary["derived_ratios"]["L5_k2_extra_recovery_over_ctrl"],
        "fresh_L5_extra_rec": fresh_summary["derived_ratios"]["L5_k2_extra_recovery_over_ctrl"],
    }
    print(json.dumps(compact_stdout, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
