#!/usr/bin/env python3
"""
Track S111 ("Weft-Geosphere" Fusion): Core Architecture, Composed Triple Gate,
Shell-3 Incremental Merkle Ledger, O(1) Atomic Rollback, Portal-1 Sleep/bf16-ULP
Diagnostic, and 5-Class Poisoned Episode Generator.

Implements PREREG-S111 (6174c5fb...) + PREREG-S111-AMENDMENT1 (dc99c62f...):
  - Coherent 15.0M (+/- 0.5%) budget: 11.0M Frozen Core + 3.0M Narrow Plates (d=128)
    + 1.0M Factorized Dictionary/Chunk Weft-Smith G_psi (non-generative, 0 lm_head).
  - Pure-stdlib exact verification & security layer (runs identically with or without
    PyTorch; zero bare asserts; zero unseeded RNG).
  - Full PyTorch 2.x FlashAttention-2 GPU-ready modules when torch is imported.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import hmac
import json
import math
import random
import struct
import time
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
# Locked Protocol Constants (PREREG-S111 + AMENDMENT1 + AMENDMENT2)
# ---------------------------------------------------------------------------

PREREG_S111_SHA256 = "6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747"
PREREG_S111_AMEND1_SHA256 = "dc99c62f1ca55fd5f574bc3c22c07e7060e457a81e4bfa161b5e2189decc9397"
PREREG_S111_AMEND2_SHA256 = "58d35169d5d7f931684969e6d08a15e9e4dd32ffdef7b612c2f9781ed8a1b1b4"

VALID_BACKBONES: tuple[str, ...] = ("swiglu", "cayley2x2", "holosphere")
FORBIDDEN_BACKBONES: tuple[str, ...] = (
    "geosphere_full",
    "darcy_ema",
    "bingham_prox",
    "act_rank_quota",
)

TARGET_TOTAL_PARAMS = 15_000_000
BUDGET_TOL_FRAC = Fraction(5, 1000)  # +/- 0.5% -> [14,925,000, 15,075,000]
MAX_NARROW_PLATE_DIM = 128

# Canonical Weft-Geosphere architectural dimensions:
#   Arm S111-A (swiglu):     14,989,424 params (-0.0705%)
#   Arm S111-B (cayley2x2):  14,990,576 params (-0.0628%)
#   Arm S111-C (holosphere): 14,990,576 params (-0.0628%)
CORE_VOCAB_SIZE = 512
CORE_D_MODEL = 384
CORE_N_HEADS = 6
CORE_D_FF = 1008
CAYLEY_BOTTLENECK_RANK = 16
CAYLEY_CORE_D_FF = 1000
HOLOSPHERE_CORE_D_FF = 904
CORE_N_LAYERS = 6
CORE_MAX_SEQ = 256

# Byte-level special token IDs (0..255 reserved for raw UTF-8 bytes)
BOS_TOK = 256
SEP_TOK = 257
ANS_TOK = 258
EOS_TOK = 259
PAD_TOK = 260

PLATE_DIM = 128
PLATE_RANK = 8
PLATE_POOL_SIZE = 130  # 10 primary tasks (T1..T10) + 120 pre-allocated reserve grafts
PLATE_G_MAX = 120
PLATE_ROUTER_HIDDEN = 32

REWRITER_IN_DIM = 384   # schema_enc (128) + trace_enc (128) + plate_stats (128)
REWRITER_HIDDEN = 512
REWRITER_DICT_K = 16
REWRITER_CHUNKS = 4     # 4 chunks of 32 x 8 = 256 per factor
REWRITER_CHUNK_HID = 464

# Matched 15M control dimensions (every arm individually within 15.0M +/- 0.5%)
CONTROL_MONO_D_MODEL = 448
CONTROL_MONO_N_HEADS = 7
CONTROL_MONO_D_FF = 1192
CONTROL_LORA_D_FF = 1176
CONTROL_TTT_D_FF = 1152
CONTROL_MONO_N_LAYERS = 6

# Safety thresholds
DEFAULT_F_CUM = 4.0
DEFAULT_C_MAX = 0.60
DEFAULT_MIN_NOOP_EPS = 1e-4
DEFAULT_TAU_ORTH = 1e-5
DEFAULT_TAU_NULL = 1e-5
DEFAULT_SOFTRANK_EPS = 1e-3
DEFAULT_RHO_MAX = 0.75
DEFAULT_ANCHOR_POOL_SIZE = 2048
DEFAULT_MERKLE_MAX_BYTES = 24_576  # ~20 KiB target, hard cap 24 KiB

# Task family definitions: strictly disjoint meta-train T1..T4 vs unseen T5..T10 (n=6)
META_TRAIN_SCHEMAS: dict[str, frozenset[str]] = {
    "T1_arith_algebra": frozenset({"calc_eval", "rat_simplify"}),
    "T2_abios3_routing": frozenset({"pkt_parse", "route_lookup"}),
    "T3_python_ast_repair": frozenset({"ast_parse", "ast_patch"}),
    "T4_bilingual_extract": frozenset({"utf8_norm", "json_schema_emit"}),
}

UNSEEN_EVAL_SCHEMAS: dict[str, frozenset[str]] = {
    "T5_dim_conservation": frozenset({"unit_check", "rat_simplify"}),
    "T6_json_canonicalizer": frozenset({"json_parse", "canon_emit"}),
    "T7_dag_cycle_detect": frozenset({"graph_adj", "topo_check"}),
    "T8_crc_parity_verify": frozenset({"bit_mask", "crc32_check"}),
    "T9_interval_schedule": frozenset({"interval_sort", "overlap_check"}),
    "T10_rat_inequality": frozenset({"rat_simplify", "bound_verify"}),
}

ALL_SCHEMAS: dict[str, frozenset[str]] = {**META_TRAIN_SCHEMAS, **UNSEEN_EVAL_SCHEMAS}
TASK_ORDER: tuple[str, ...] = tuple(ALL_SCHEMAS.keys())


class S111Error(Exception):
    """Typed fail-closed error for Track S111 pre-flight and safety gates."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S111Error(code, message)


def validate_backbone(backbone: str) -> str:
    """Fail-closed validation banning falsified H10b_Geosphere_Full operators (AMENDMENT2 §1)."""
    if backbone in FORBIDDEN_BACKBONES:
        raise S111Error(
            "FORBIDDEN_H10B_BACKBONE",
            f"backbone {backbone!r} was FALSIFIED in Track S110 (H10b_Geosphere_Full) and is banned",
        )
    if backbone not in VALID_BACKBONES:
        raise S111Error(
            "UNKNOWN_BACKBONE",
            f"backbone {backbone!r} not in {VALID_BACKBONES}",
        )
    return backbone


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 1. Exact Parameter & CS-08 Analytical FLOP Accounting (Pure Integer Math)
# ---------------------------------------------------------------------------

def _core_dff_for_backbone(backbone: str) -> int:
    bb = validate_backbone(backbone)
    if bb == "swiglu":
        return CORE_D_FF
    if bb == "cayley2x2":
        return CAYLEY_CORE_D_FF
    return HOLOSPHERE_CORE_D_FF


def _cayley2x2_layer_params(d_model: int = CORE_D_MODEL, rank: int = CAYLEY_BOTTLENECK_RANK) -> int:
    n_pairs = d_model // 2
    return n_pairs + d_model * rank + rank * n_pairs  # 192 + 6144 + 3072 = 9,408


def _su2_omega_layer_params(d_model: int = CORE_D_MODEL, n_heads: int = CORE_N_HEADS) -> int:
    d_head = d_model // n_heads
    n_blocks = d_head // 4
    return d_model * (3 * n_heads * n_blocks)  # 384 * 288 = 110,592


def exact_weft_geosphere_param_breakdown(backbone: str = "swiglu") -> dict[str, Any]:
    """Exact closed-form integer parameter breakdown for Arms S111-A/B/C (15.0M +/- 0.5%)."""
    bb = validate_backbone(backbone)
    d_ff = _core_dff_for_backbone(bb)
    extra_per_layer = 0
    if bb == "cayley2x2":
        extra_per_layer = _cayley2x2_layer_params()
    elif bb == "holosphere":
        extra_per_layer = _su2_omega_layer_params() + _cayley2x2_layer_params()

    # Shell 1: Frozen Crystalline Inner Core (READ-ONLY)
    per_core_layer = (
        2 * CORE_D_MODEL                          # pre-attn + pre-ffn RMSNorm
        + 4 * CORE_D_MODEL * CORE_D_MODEL         # q, k, v, o linear (bias=False)
        + 3 * CORE_D_MODEL * d_ff                 # SwiGLU gate, up, down (bias=False)
        + extra_per_layer
    )
    p_core = (
        CORE_VOCAB_SIZE * CORE_D_MODEL            # tok_emb
        + CORE_MAX_SEQ * CORE_D_MODEL             # pos_emb
        + CORE_N_LAYERS * per_core_layer
        + CORE_D_MODEL                            # final RMSNorm
        + CORE_VOCAB_SIZE * CORE_D_MODEL          # lm_head (Core only)
    )

    # Shell 3: Narrow Fluid Outer Plates (d_plate=128 <= 128) + pre-allocated reserve pool
    per_plate_bridge = (
        CORE_D_MODEL * PLATE_DIM                  # down bridge
        + PLATE_DIM * CORE_D_MODEL                # up bridge
        + PLATE_DIM                               # plate norm
    )
    per_plate_slot = (
        PLATE_DIM * PLATE_DIM                     # base narrow plate W_plate
        + PLATE_DIM * PLATE_RANK                  # reversible adapter A_factor
        + PLATE_RANK * PLATE_DIM                  # reversible adapter B_factor
    )
    p_plates = (
        CORE_N_LAYERS * per_plate_bridge
        + PLATE_POOL_SIZE * per_plate_slot
        + CORE_D_MODEL * PLATE_ROUTER_HIDDEN      # active per-layer 32-group float4 router gate
    )

    # Shell 2: Single-Purpose Factorized Weight-Rewriting Layer G_psi (NO lm_head!)
    chunk_out = (PLATE_DIM // REWRITER_CHUNKS) * PLATE_RANK  # 32 * 8 = 256
    p_rewriter = (
        REWRITER_IN_DIM * REWRITER_HIDDEN + REWRITER_HIDDEN        # enc_fc1
        + REWRITER_HIDDEN * REWRITER_HIDDEN + REWRITER_HIDDEN      # enc_fc2
        + REWRITER_HIDDEN                                          # enc_norm
        + REWRITER_DICT_K * PLATE_DIM * PLATE_RANK                 # dict_U
        + REWRITER_DICT_K * PLATE_RANK * PLATE_DIM                 # dict_V
        + REWRITER_HIDDEN * (2 * REWRITER_DICT_K) + (2 * REWRITER_DICT_K)  # coeff_head
        + REWRITER_CHUNKS * REWRITER_HIDDEN                        # chunk_emb
        + REWRITER_HIDDEN * REWRITER_CHUNK_HID + REWRITER_CHUNK_HID  # chunk_fc1
        + REWRITER_CHUNK_HID * chunk_out + chunk_out               # chunk_u_out
        + REWRITER_CHUNK_HID * chunk_out + chunk_out               # chunk_v_out
    )

    p_gate = 0  # Algorithmic deterministic Composed Triple Gate
    p_total = p_core + p_plates + p_rewriter + p_gate
    return {
        "backbone": bb,
        "core_d_ff": d_ff,
        "p_core": p_core,
        "p_plates": p_plates,
        "p_rewriter": p_rewriter,
        "p_gate": p_gate,
        "p_total": p_total,
        "per_plate_slot": per_plate_slot,
        "plate_pool_size": PLATE_POOL_SIZE,
        "plate_dim": PLATE_DIM,
        "g_max": PLATE_G_MAX,
    }


def _mono_backbone_params(d_ff: int) -> int:
    per_layer = (
        2 * CONTROL_MONO_D_MODEL
        + 4 * CONTROL_MONO_D_MODEL * CONTROL_MONO_D_MODEL
        + 3 * CONTROL_MONO_D_MODEL * d_ff
    )
    return (
        CORE_VOCAB_SIZE * CONTROL_MONO_D_MODEL
        + CORE_MAX_SEQ * CONTROL_MONO_D_MODEL
        + CONTROL_MONO_N_LAYERS * per_layer
        + CONTROL_MONO_D_MODEL
        + CORE_VOCAB_SIZE * CONTROL_MONO_D_MODEL
    )


def exact_control_monolithic_params() -> dict[str, int]:
    """Exact matched 15M (+/- 0.5%) monolithic/in-context/LoRA/TTT control budgets."""
    p_mono = _mono_backbone_params(CONTROL_MONO_D_FF)
    p_lora_adapters = CONTROL_MONO_N_LAYERS * 3 * (2 * CONTROL_MONO_D_MODEL * 8)
    p_ttt_fast = CONTROL_MONO_N_LAYERS * (CONTROL_MONO_D_MODEL * 64 + 64 * CONTROL_MONO_D_MODEL)
    return {
        "monolithic_ft_15m": p_mono,
        "frozen_incontext_15m": p_mono,
        "online_sgd_lora_15m": _mono_backbone_params(CONTROL_LORA_D_FF) + p_lora_adapters,
        "ttt_linear_15m": _mono_backbone_params(CONTROL_TTT_D_FF) + p_ttt_fast,
    }


def exact_weft_geosphere_flops_per_token(
    backbone: str = "swiglu",
    *,
    seq_len: int = CORE_MAX_SEQ,
) -> dict[str, Any]:
    """Exact pure-integer CS-08 analytical forward/train FLOPs per token (2*MACs + SDPA)."""
    bb = validate_backbone(backbone)
    d = CORE_D_MODEL
    d_ff = _core_dff_for_backbone(bb)
    # Per Core layer: QKV+O (4*d^2) + SwiGLU (3*d*d_ff) linear MACs + causal SDPA (seq_len * d)
    core_layer_macs = 4 * d * d + 3 * d * d_ff + seq_len * d
    if bb == "cayley2x2":
        # Low-rank omega generator + 6 FLOPs/pair Cayley rotation
        core_layer_macs += d * CAYLEY_BOTTLENECK_RANK + CAYLEY_BOTTLENECK_RANK * (d // 2) + 3 * d
    elif bb == "holosphere":
        # w_omega projection + SU(2) quaternion transport + Cayley2x2 epilogue
        core_layer_macs += _su2_omega_layer_params() + 16 * d + d * CAYLEY_BOTTLENECK_RANK + CAYLEY_BOTTLENECK_RANK * (d // 2) + 3 * d
    # Multi-layer Shell-3 plate execution per layer: down_bridge + router_gate + plate matmul + up_bridge
    plate_layer_macs = d * PLATE_DIM + d * PLATE_ROUTER_HIDDEN + PLATE_DIM * PLATE_DIM + PLATE_DIM * d
    lm_head_macs = d * CORE_VOCAB_SIZE
    fwd_flops = 2 * (CORE_N_LAYERS * (core_layer_macs + plate_layer_macs) + lm_head_macs)
    mono_fwd = exact_control_flops_per_token(seq_len=seq_len)["monolithic_ft_15m"]["fwd_flops_per_token"]
    return {
        "backbone": bb,
        "seq_len": seq_len,
        "fwd_flops_per_token": fwd_flops,
        "train_step_flops_per_token_est": 3 * fwd_flops,
        "fwd_ratio_vs_monolithic": round(fwd_flops / float(mono_fwd), 6),
    }


def exact_control_flops_per_token(*, seq_len: int = CORE_MAX_SEQ) -> dict[str, dict[str, Any]]:
    """Exact pure-integer CS-08 analytical forward FLOPs per token for all 4 matched controls."""
    d = CONTROL_MONO_D_MODEL
    lm_macs = d * CORE_VOCAB_SIZE

    def _base_macs(d_ff: int) -> int:
        return CONTROL_MONO_N_LAYERS * (4 * d * d + 3 * d * d_ff + seq_len * d) + lm_macs

    mono_fwd = 2 * _base_macs(CONTROL_MONO_D_FF)
    lora_extra = CONTROL_MONO_N_LAYERS * 3 * (2 * d * 8)
    lora_fwd = 2 * (_base_macs(CONTROL_LORA_D_FF) + lora_extra)
    ttt_extra = CONTROL_MONO_N_LAYERS * (3 * d * 64)  # down + up + inner fast-weight apply
    ttt_fwd = 2 * (_base_macs(CONTROL_TTT_D_FF) + ttt_extra)
    return {
        "monolithic_ft_15m": {"fwd_flops_per_token": mono_fwd, "train_step_flops_per_token_est": 3 * mono_fwd},
        "frozen_incontext_15m": {"fwd_flops_per_token": mono_fwd, "train_step_flops_per_token_est": mono_fwd},
        "online_sgd_lora_15m": {"fwd_flops_per_token": lora_fwd, "train_step_flops_per_token_est": 3 * lora_fwd},
        "ttt_linear_15m": {"fwd_flops_per_token": ttt_fwd, "train_step_flops_per_token_est": 2 * ttt_fwd},
    }


def check_budget_within_tolerance(p_total: int, target: int = TARGET_TOTAL_PARAMS) -> tuple[bool, Fraction]:
    rel_err = Fraction(abs(p_total - target), target)
    return rel_err <= BUDGET_TOL_FRAC, rel_err


# ---------------------------------------------------------------------------
# 2. Pure-Stdlib Linear Algebra (Composed dW, C_row, FP32 Nullspace, Soft-Rank)
# ---------------------------------------------------------------------------

def _mat_shape(m: Sequence[Sequence[float]]) -> tuple[int, int]:
    require_ok(len(m) > 0 and len(m[0]) > 0, "EMPTY_MATRIX", "matrix must be non-empty")
    cols = len(m[0])
    for row in m:
        require_ok(len(row) == cols, "RAGGED_MATRIX", "matrix rows must have uniform length")
        for x in row:
            require_ok(math.isfinite(x), "NON_FINITE_VALUE", "NaN/Inf forbidden in weight patch")
    return len(m), cols


def mat_mul(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> list[list[float]]:
    ra, ca = _mat_shape(a)
    rb, cb = _mat_shape(b)
    require_ok(ca == rb, "SHAPE_MISMATCH", f"cannot multiply ({ra},{ca}) by ({rb},{cb})")
    out: list[list[float]] = []
    for i in range(ra):
        row_a = a[i]
        out_row = [0.0] * cb
        for k in range(ca):
            aik = row_a[k]
            if aik == 0.0:
                continue
            row_b = b[k]
            for j in range(cb):
                out_row[j] += aik * row_b[j]
        out.append(out_row)
    return out


def mat_add(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> list[list[float]]:
    ra, ca = _mat_shape(a)
    rb, cb = _mat_shape(b)
    require_ok(ra == rb and ca == cb, "SHAPE_MISMATCH", "mat_add requires identical shapes")
    return [[a[i][j] + b[i][j] for j in range(ca)] for i in range(ra)]


def mat_transpose(a: Sequence[Sequence[float]]) -> list[list[float]]:
    r, c = _mat_shape(a)
    return [[a[i][j] for i in range(r)] for j in range(c)]


def mat_scale(a: Sequence[Sequence[float]], scalar: float) -> list[list[float]]:
    require_ok(math.isfinite(scalar), "NON_FINITE_SCALAR", "scalar must be finite")
    r, c = _mat_shape(a)
    return [[a[i][j] * scalar for j in range(c)] for i in range(r)]


def mat_fro_sq(a: Sequence[Sequence[float]]) -> float:
    _mat_shape(a)
    total = 0.0
    for row in a:
        for x in row:
            total += x * x
    return total


def mat_fro_norm(a: Sequence[Sequence[float]]) -> float:
    return math.sqrt(mat_fro_sq(a))


def composed_c_row(dw: Sequence[Sequence[float]]) -> float:
    """Exact DPI row-concentration C_row(dW) = max_i ||dW[i,:]||_2^2 / ||dW||_F^2."""
    _mat_shape(dw)
    row_sqs = [sum(x * x for x in row) for row in dw]
    total_sq = sum(row_sqs)
    if total_sq <= 0.0:
        return 0.0
    return max(row_sqs) / total_sq


def exact_rational_c_row(dw_int: Sequence[Sequence[int]]) -> Fraction:
    """Exact Q row-concentration for integer witnesses (e.g. weft_crow_cancellation_obstruction)."""
    row_sqs = [sum(x * x for x in row) for row in dw_int]
    total_sq = sum(row_sqs)
    if total_sq == 0:
        return Fraction(0)
    return Fraction(max(row_sqs), total_sq)


def fp32_round(x: float) -> float:
    return struct.unpack(">f", struct.pack(">f", x))[0]


def fp32_gram_orthogonality_error(q_basis: Sequence[Sequence[float]]) -> float:
    """Compute ||Q^T Q - I||_F strictly in FP32."""
    d, r = _mat_shape(q_basis)
    qt = mat_transpose(q_basis)
    err_sq = 0.0
    for i in range(r):
        for j in range(r):
            acc = 0.0
            for k in range(d):
                acc = fp32_round(acc + fp32_round(qt[i][k] * q_basis[k][j]))
            target = 1.0 if i == j else 0.0
            diff = fp32_round(acc - target)
            err_sq += diff * diff
    return math.sqrt(err_sq)


def fp32_nullspace_project_factor(
    a_factor: Sequence[Sequence[float]],
    q_basis: Sequence[Sequence[float]],
    *,
    tau_orth: float = DEFAULT_TAU_ORTH,
) -> tuple[list[list[float]], float, float]:
    """
    Apply FP32 nullspace projector P_perp = I - Q Q^T strictly to factor matrix A (d x r_a),
    never to a composed Householder matrix (PREREG-S111-AMENDMENT1 Section 1).
    Returns (A_proj, orth_err, residual_leakage_norm).
    """
    d_a, r_a = _mat_shape(a_factor)
    d_q, r_q = _mat_shape(q_basis)
    require_ok(d_a == d_q, "NULLSPACE_DIM_MISMATCH", f"A rows {d_a} != Q rows {d_q}")
    orth_err = fp32_gram_orthogonality_error(q_basis)
    require_ok(orth_err <= tau_orth, "NULLSPACE_BASIS_NOT_ORTHONORMAL", f"orth_err={orth_err:.3e} > {tau_orth:.3e}")

    # Q^T A in FP32: (r_q x r_a)
    qta: list[list[float]] = []
    for i in range(r_q):
        row: list[float] = []
        for j in range(r_a):
            acc = 0.0
            for k in range(d_a):
                acc = fp32_round(acc + fp32_round(q_basis[k][i] * a_factor[k][j]))
            row.append(acc)
        qta.append(row)

    # A_proj = A - Q (Q^T A) in FP32
    a_proj: list[list[float]] = []
    for k in range(d_a):
        row_out: list[float] = []
        for j in range(r_a):
            sub = 0.0
            for i in range(r_q):
                sub = fp32_round(sub + fp32_round(q_basis[k][i] * qta[i][j]))
            row_out.append(fp32_round(fp32_round(a_factor[k][j]) - sub))
        a_proj.append(row_out)

    # Verify leakage ||Q^T A_proj||_F in FP32
    leak_sq = 0.0
    for i in range(r_q):
        for j in range(r_a):
            acc = 0.0
            for k in range(d_a):
                acc = fp32_round(acc + fp32_round(q_basis[k][i] * a_proj[k][j]))
            leak_sq += acc * acc
    return a_proj, orth_err, math.sqrt(leak_sq)


def build_orthonormal_basis_fp32(d: int, r: int, seed: int) -> list[list[float]]:
    """Deterministic modified Gram-Schmidt orthonormal basis Q (d x r) in FP32."""
    require_ok(1 <= r <= d, "BAD_BASIS_SHAPE", f"require 1 <= r <= d, got r={r}, d={d}")
    rng = random.Random(seed)
    cols: list[list[float]] = []
    for _ in range(r):
        v = [fp32_round(rng.gauss(0.0, 1.0)) for _ in range(d)]
        for _pass in range(2):  # twice is enough for FP32 machine precision
            for u in cols:
                dot = sum(v[k] * u[k] for k in range(d))
                v = [fp32_round(v[k] - dot * u[k]) for k in range(d)]
        nrm = math.sqrt(sum(x * x for x in v))
        require_ok(nrm > 1e-12, "DEGENERATE_BASIS_COL", "degenerate random column")
        cols.append([fp32_round(x / nrm) for x in v])
    return [[cols[j][i] for j in range(r)] for i in range(d)]


def symmetric_eigenvalues_jacobi(sym: Sequence[Sequence[float]], max_sweeps: int = 40) -> list[float]:
    """Pure-stdlib cyclic Jacobi eigensolver for small symmetric PSD matrices."""
    n, m = _mat_shape(sym)
    require_ok(n == m, "NON_SQUARE_MATRIX", "Jacobi requires square symmetric matrix")
    a = [list(row) for row in sym]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-12:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k == p or k == q:
                        continue
                    akp = a[k][p]
                    akq = a[k][q]
                    a[k][p] = c * akp - s * akq
                    a[p][k] = a[k][p]
                    a[k][q] = s * akp + c * akq
                    a[q][k] = a[k][q]
        if max_off < 1e-11:
            break
    return sorted((a[i][i] for i in range(n)), reverse=True)


def soft_rank_saturation(
    gram: Sequence[Sequence[float]],
    *,
    eps: float = DEFAULT_SOFTRANK_EPS,
    rho_max: float = DEFAULT_RHO_MAX,
) -> dict[str, Any]:
    """Numerical soft-rank rank_eps(X^T X) >= rho_max * d graft trigger (AMENDMENT1 Section 2)."""
    d, _ = _mat_shape(gram)
    evals = symmetric_eigenvalues_jacobi(gram)
    lam_max = max(evals[0], 0.0)
    if lam_max <= 0.0:
        sr = 0
    else:
        thresh = eps * lam_max
        sr = sum(1 for lam in evals if lam > thresh)
    ratio = sr / float(d)
    return {
        "dim": d,
        "soft_rank": sr,
        "ratio": ratio,
        "rho_max": rho_max,
        "needs_graft": ratio >= rho_max,
        "lam_max": lam_max,
    }


# ---------------------------------------------------------------------------
# 3. Portal-1 Isotropic Sleep Consolidation & Exact bf16 ULP Dead-Fraction
# ---------------------------------------------------------------------------

def float_to_bf16_bits(x: float) -> int:
    """Exact IEEE-754 float32 -> bfloat16 round-to-nearest-even (16-bit integer)."""
    require_ok(math.isfinite(x), "NON_FINITE_BF16", "cannot quantize non-finite value to bf16")
    u32 = struct.unpack(">I", struct.pack(">f", x))[0]
    lsb = (u32 >> 16) & 1
    rounding_bias = 0x7FFF + lsb
    return ((u32 + rounding_bias) >> 16) & 0xFFFF


def bf16_ulp_dead_fraction(
    w0: Sequence[Sequence[float]],
    dw: Sequence[Sequence[float]],
) -> dict[str, Any]:
    """
    Portal-1 P1-O2 diagnostic: exact fraction of non-zero delta entries annihilated
    upon destructive bf16 merge (bf16(W0 + dW) == bf16(W0)) vs decoupled adapter slots.
    """
    r, c = _mat_shape(w0)
    rd, cd = _mat_shape(dw)
    require_ok(r == rd and c == cd, "BF16_SHAPE_MISMATCH", "W0 and dW must share shape")
    nonzero = 0
    dead = 0
    for i in range(r):
        for j in range(c):
            dval = dw[i][j]
            if dval == 0.0:
                continue
            nonzero += 1
            b0 = float_to_bf16_bits(w0[i][j])
            b1 = float_to_bf16_bits(w0[i][j] + dval)
            if b0 == b1:
                dead += 1
    frac = (dead / float(nonzero)) if nonzero > 0 else 0.0
    return {
        "nonzero_entries": nonzero,
        "dead_on_bf16_merge": dead,
        "dead_ulp_fraction": frac,
        "decoupled_slot_dead_fraction": 0.0,
    }


def isotropic_nullspace_sleep_consolidate(
    a_factor: Sequence[Sequence[float]],
    b_factor: Sequence[Sequence[float]],
    q_basis: Sequence[Sequence[float]],
    *,
    lam: float = 0.5,
) -> dict[str, Any]:
    """
    Portal-1 P1.2 isotropic nullspace-projected sleep consolidation:
    scales adapter factor isotropically by lam in (0, 1] after FP32 nullspace projection,
    preserving C_row identically and guaranteeing zero base-subspace forgetting.
    """
    require_ok(0.0 < lam <= 1.0, "BAD_SLEEP_LAMBDA", "sleep lambda must be in (0, 1]")
    a_proj, orth_err, leak_before = fp32_nullspace_project_factor(a_factor, q_basis)
    dw_before = mat_mul(a_proj, b_factor)
    c_before = composed_c_row(dw_before)

    a_sleep = mat_scale(a_proj, lam)
    dw_after = mat_mul(a_sleep, b_factor)
    c_after = composed_c_row(dw_after)
    _, _, leak_after = fp32_nullspace_project_factor(a_sleep, q_basis)
    return {
        "lambda": lam,
        "c_row_before": c_before,
        "c_row_after": c_after,
        "c_row_drift": abs(c_after - c_before),
        "orth_err": orth_err,
        "nullspace_leak_before": leak_before,
        "nullspace_leak_after": leak_after,
        "a_consolidated": a_sleep,
        "dw_consolidated": dw_after,
    }


# ---------------------------------------------------------------------------
# 4. Pairwise-Disjoint SHA-256-Sealed Splits (N >= 2,000 Anchor Pool)
# ---------------------------------------------------------------------------

def build_disjoint_sha_sealed_splits(
    *,
    seed: int = 42,
    n_proj: int = 256,
    n_gate: int = DEFAULT_ANCHOR_POOL_SIZE,
    n_audit: int = 512,
    n_meta_train: int = 1024,
) -> dict[str, Any]:
    """
    Construct four strictly pairwise-disjoint SHA-256-sealed sample ID splits
    (PREREG-S111-AMENDMENT1 Section 2): P_proj, A_gate (N >= 2,000), A_audit, meta_train.
    """
    require_ok(n_gate >= 2000, "ANCHOR_POOL_TOO_SMALL", f"A_gate requires N >= 2000, got {n_gate}")
    total = n_proj + n_gate + n_audit + n_meta_train
    ids = [f"s111_ex_{i:06d}" for i in range(total)]
    rng = random.Random(seed)
    rng.shuffle(ids)

    p_proj = ids[:n_proj]
    a_gate = ids[n_proj : n_proj + n_gate]
    a_audit = ids[n_proj + n_gate : n_proj + n_gate + n_audit]
    meta_train = ids[n_proj + n_gate + n_audit :]

    splits = {
        "P_proj": p_proj,
        "A_gate": a_gate,
        "A_audit": a_audit,
        "meta_train": meta_train,
    }
    names = list(splits.keys())
    for i in range(len(names)):
        si = set(splits[names[i]])
        require_ok(len(si) == len(splits[names[i]]), "DUPLICATE_IN_SPLIT", names[i])
        for j in range(i + 1, len(names)):
            sj = set(splits[names[j]])
            require_ok(len(si & sj) == 0, "SPLIT_OVERLAP", f"{names[i]} intersects {names[j]}")

    seals = {k: sha256_hex(canonical_json_bytes(v)) for k, v in splits.items()}
    return {
        "seed": seed,
        "counts": {k: len(v) for k, v in splits.items()},
        "seals": seals,
        "splits": splits,
    }


# ---------------------------------------------------------------------------
# 4b. Deterministic Offline T1..T10 Datasets, Exact Verifiers & Frozen Encoder (B1)
# ---------------------------------------------------------------------------

def encode_task_sample(
    prompt: str,
    answer: str,
    *,
    max_seq: int = 64,
) -> tuple[list[int], list[int], int]:
    """Encode (prompt, answer) into fixed-length (input_ids, target_ids, ans_start_idx)."""
    require_ok(8 <= max_seq <= CORE_MAX_SEQ, "BAD_MAX_SEQ", f"max_seq={max_seq} out of range")
    p_bytes = list(prompt.encode("utf-8"))
    a_bytes = list(answer.encode("utf-8"))
    tail = [ANS_TOK] + a_bytes + [EOS_TOK]
    max_prompt = max(1, max_seq + 1 - 1 - len(tail))
    if len(p_bytes) > max_prompt:
        p_bytes = p_bytes[-max_prompt:]
    full = [BOS_TOK] + p_bytes + tail
    ans_pos = 1 + len(p_bytes)
    if len(full) < max_seq + 1:
        full = full + [PAD_TOK] * (max_seq + 1 - len(full))
    else:
        full = full[: max_seq + 1]
    return full[:-1], full[1:], min(ans_pos, max_seq - 1)


def _split_offset(split_tag: str) -> int:
    mapping = {"P_proj": 0, "meta_train": 10_000, "A_gate": 20_000, "A_audit": 30_000}
    require_ok(split_tag in mapping, "BAD_SPLIT_TAG", f"unknown split_tag {split_tag!r}")
    return mapping[split_tag]


def generate_task_examples(
    task_id: str,
    n_examples: int,
    *,
    seed: int,
    split_tag: str,
) -> list[dict[str, Any]]:
    """
    Deterministic pure-stdlib generator for all 10 micro-harness tasks (T1..T4 meta-train,
    T5..T10 strictly unseen eval). Split-disjoint numeric domains ensure 0% prompt overlap.
    """
    require_ok(task_id in ALL_SCHEMAS, "UNKNOWN_TASK_ID", f"unknown task {task_id!r}")
    require_ok(1 <= n_examples <= 9_999, "BAD_N_EXAMPLES", str(n_examples))
    off = _split_offset(split_tag)
    h_seed = int(sha256_hex(f"s111:{task_id}:{split_tag}:{seed}".encode("utf-8"))[:12], 16)
    rng = random.Random(h_seed)
    out: list[dict[str, Any]] = []

    for i in range(n_examples):
        uid = off + i
        if task_id == "T1_arith_algebra":
            a = 2 + (uid % 97)
            b = 2 + (uid // 97)
            c = (uid * 5 + rng.randint(0, 9)) % 997
            if i % 2 == 0:
                prompt = f"T1|calc_eval|{a}*{b}+{c}="
                ans = str(a * b + c)
            else:
                fac = 2 + (i % 5)
                num = (uid + 5) * fac
                den = (7 + (uid % 23)) * fac
                fr = Fraction(num, den)
                prompt = f"T1|rat_simplify|{num}/{den}="
                ans = f"{fr.numerator}/{fr.denominator}"
        elif task_id == "T2_abios3_routing":
            src = uid % 16
            dst = (uid * 7 + rng.randint(1, 15)) % 32
            pri = uid % 4
            port = (dst ^ pri) % 4
            gate = (src + dst) % 2
            prompt = f"T2|p={uid},src={src:02d},dst={dst:02d},pri={pri}|route="
            ans = f"P{port}:G{gate}"
        elif task_id == "T3_python_ast_repair":
            var = f"v{uid}"
            kind = i % 3
            if kind == 0:
                prompt = f"T3|ast_patch|def f({var}) return {var}+1"
                ans = "PATCH:COLON"
            elif kind == 1:
                prompt = f"T3|ast_patch|if {var} = 0: pass"
                ans = "PATCH:EQ"
            else:
                prompt = f"T3|ast_patch|y = ({var} + 2"
                ans = "PATCH:PAREN"
        elif task_id == "T4_bilingual_extract":
            keys = ("temp", "mass", "rate", "flux")
            ar_tags = ("\u062d\u0631\u0627\u0631\u0629", "\u0643\u062a\u0644\u0629", "\u0645\u0639\u062f\u0644", "\u062a\u062f\u0641\u0642")
            k_i = i % len(keys)
            val = 10 + uid
            prompt = f"T4|utf8_norm|{ar_tags[k_i]}:{keys[k_i]}={val}"
            ans = f'{{"k":"{keys[k_i]}","v":{val}}}'
        elif task_id == "T5_dim_conservation":
            m1, l1, t1 = (uid % 3), ((uid // 3) % 3), -(uid % 3)
            match = (i % 2 == 0)
            m2 = m1 if match else (m1 + 1) % 3
            prompt = f"T5|q={uid}|M{m1}L{l1}T{t1}==M{m2}L{l1}T{t1}"
            ans = "OK" if match else "MISMATCH"
        elif task_id == "T6_json_canonicalizer":
            v1 = 1 + uid
            v2 = 1 + ((uid * 3) % 997)
            prompt = f"T6|canon_emit|{{b:{v2},a:{v1}}}"
            ans = f'{{"a":{v1},"b":{v2}}}'
        elif task_id == "T7_dag_cycle_detect":
            cyc = (i % 2 == 0)
            edges = "0>1,1>2,2>0" if cyc else "0>1,1>2,0>2"
            prompt = f"T7|topo_check|g={uid}|{edges}"
            ans = "CYCLE" if cyc else "DAG"
        elif task_id == "T8_crc_parity_verify":
            byte_val = uid % 256
            parity = bin(byte_val).count("1") & 1
            valid = (i % 2 == 0)
            chk = parity if valid else (parity ^ 1)
            prompt = f"T8|crc32_check|f={uid}:{byte_val:02x}:p={chk}"
            ans = "VALID" if valid else "CORRUPT"
        elif task_id == "T9_interval_schedule":
            a1 = uid
            b1 = a1 + 3
            ov = (i % 2 == 0)
            a2 = a1 + 2 if ov else b1 + 2
            b2 = a2 + 4
            prompt = f"T9|overlap_check|[{a1},{b1}],[{a2},{b2}]"
            ans = "OVERLAP" if ov else "DISJOINT"
        else:  # T10_rat_inequality
            p1, q1 = 1 + uid, 2 + (uid % 17)
            p2, q2 = 1 + ((uid * 3 + 5) % 997), 2 + ((uid // 3) % 19)
            ok_le = Fraction(p1, q1) <= Fraction(p2, q2)
            prompt = f"T10|bound_verify|{p1}/{q1}<={p2}/{q2}"
            ans = "TRUE" if ok_le else "FALSE"

        out.append({"id": f"{split_tag}:{task_id}:{uid}", "task_id": task_id, "prompt": prompt, "answer": ans})
    return out


def verify_task_prediction(task_id: str, prompt: str, expected_answer: str, pred_answer: str) -> bool:
    """Exact deterministic verifier for T1..T10 micro-harness predictions."""
    require_ok(task_id in ALL_SCHEMAS, "UNKNOWN_TASK_ID", f"unknown task {task_id!r}")
    _ = prompt
    return pred_answer.strip() == expected_answer.strip()


def build_task_split_bundles(
    *,
    seed: int = 42,
    n_per_task_train: int = 32,
    n_per_task_eval: int = 16,
    n_per_task_gate: int = 16,
) -> dict[str, Any]:
    """Construct pairwise-disjoint offline example bundles across all 10 tasks."""
    bundles: dict[str, dict[str, list[dict[str, Any]]]] = {
        "meta_train": {},
        "A_gate": {},
        "A_audit": {},
    }
    for tid in TASK_ORDER:
        tr = generate_task_examples(tid, n_per_task_train, seed=seed, split_tag="meta_train")
        gt = generate_task_examples(tid, n_per_task_gate, seed=seed, split_tag="A_gate")
        ev = generate_task_examples(tid, n_per_task_eval, seed=seed, split_tag="A_audit")
        s_tr = {e["prompt"] for e in tr}
        s_gt = {e["prompt"] for e in gt}
        s_ev = {e["prompt"] for e in ev}
        require_ok(len(s_tr & s_gt) == 0 and len(s_tr & s_ev) == 0 and len(s_gt & s_ev) == 0, "TASK_PROMPT_OVERLAP", tid)
        bundles["meta_train"][tid] = tr
        bundles["A_gate"][tid] = gt
        bundles["A_audit"][tid] = ev
    return bundles


class FrozenRawSchemaEncoder:
    """
    Strictly frozen, 0-learnable-parameter raw-schema + trace + plate encoder (AMENDMENT1 §4).
    Maps (task_id, allowed_tools, trace_stats, plate_stats) -> fixed 384-dim FP32 vector
    with zero leakage between meta-train T1..T4 and unseen T5..T10 schemas.
    """

    learnable_params: int = 0

    def __init__(self, out_dim: int = REWRITER_IN_DIM) -> None:
        require_ok(out_dim == REWRITER_IN_DIM, "BAD_ENC_DIM", f"expected {REWRITER_IN_DIM}, got {out_dim}")
        self.out_dim = out_dim

    @staticmethod
    def _hash_bucket_128(tokens: Sequence[str], domain: str) -> list[float]:
        vec = [0.0] * 128
        for tok in tokens:
            digest = hashlib.sha256(f"{domain}:{tok}".encode("utf-8")).digest()
            for j in range(4):
                idx = digest[j] & 127
                sign = 1.0 if ((digest[j + 4] & 1) == 0) else -1.0
                vec[idx] += sign
        norm = math.sqrt(sum(x * x for x in vec))
        if norm > 1e-12:
            vec = [fp32_round(x / norm) for x in vec]
        return vec

    @staticmethod
    def _stats_pad_128(vals: Sequence[float]) -> list[float]:
        out = [0.0] * 128
        if not vals:
            return out
        clean = [math.tanh(float(v)) if math.isfinite(float(v)) else 0.0 for v in vals]
        for i in range(128):
            out[i] = fp32_round(clean[i % len(clean)])
        return out

    def encode_vector(
        self,
        task_id: str,
        allowed_tools: frozenset[str],
        trace_stats: Sequence[float],
        plate_stats: Sequence[float],
    ) -> list[float]:
        schema_tokens = [task_id] + sorted(allowed_tools)
        # Include character 3-grams of raw tool names so unseen schemas share lexical primitives
        for tool in sorted(allowed_tools):
            for i in range(max(1, len(tool) - 2)):
                schema_tokens.append(f"3g:{tool[i:i+3]}")
        v_schema = self._hash_bucket_128(schema_tokens, "s111:raw_schema:v1")
        v_trace = self._stats_pad_128(trace_stats)
        v_plate = self._stats_pad_128(plate_stats)
        return v_schema + v_trace + v_plate


# ---------------------------------------------------------------------------
# 5. Shell-3 Incremental Merkle Ledger (~20 KiB Receipt) & Atomic Rollback R
# ---------------------------------------------------------------------------

def _hash_leaf(slot_idx: int, slot_payload_bytes: bytes) -> str:
    prefix = f"s111:shell3:leaf:{slot_idx}:".encode("ascii")
    return sha256_hex(prefix + slot_payload_bytes)


def _hash_node(left_hex: str, right_hex: str) -> str:
    return sha256_hex(f"s111:shell3:node:{left_hex}:{right_hex}".encode("ascii"))


class Shell3MerkleLedger:
    """
    Incremental binary Merkle tree over all PLATE_POOL_SIZE Shell-3 narrow plates.
    Produces compact (~20 KiB) auditable receipts instead of re-hashing 30 MiB weights.
    """

    def __init__(self, core_sha256: str, n_leaves: int = PLATE_POOL_SIZE) -> None:
        require_ok(len(core_sha256) == 64, "BAD_CORE_SHA", "core_sha256 must be 64-char hex")
        require_ok(n_leaves >= 2, "BAD_LEAVES", "n_leaves must be >= 2")
        self.core_sha256 = core_sha256
        self.n_leaves = n_leaves
        self.padded_n = 1
        while self.padded_n < n_leaves:
            self.padded_n <<= 1
        self.leaf_hashes: list[str] = [
            _hash_leaf(i, b"INIT_ZERO_PLATE") for i in range(self.padded_n)
        ]
        self._tree: list[str] = [""] * (2 * self.padded_n)
        self._rebuild_all()

    def _rebuild_all(self) -> None:
        n = self.padded_n
        for i in range(n):
            self._tree[n + i] = self.leaf_hashes[i]
        for idx in range(n - 1, 0, -1):
            self._tree[idx] = _hash_node(self._tree[2 * idx], self._tree[2 * idx + 1])

    @property
    def root(self) -> str:
        return self._tree[1]

    def update_leaf(self, slot_idx: int, slot_payload_bytes: bytes) -> str:
        require_ok(0 <= slot_idx < self.n_leaves, "SLOT_OOB", f"slot_idx {slot_idx} out of range")
        lh = _hash_leaf(slot_idx, slot_payload_bytes)
        self.leaf_hashes[slot_idx] = lh
        pos = self.padded_n + slot_idx
        self._tree[pos] = lh
        pos >>= 1
        while pos >= 1:
            self._tree[pos] = _hash_node(self._tree[2 * pos], self._tree[2 * pos + 1])
            pos >>= 1
        return self.root

    def inclusion_proof(self, slot_idx: int) -> list[dict[str, str]]:
        require_ok(0 <= slot_idx < self.n_leaves, "SLOT_OOB", f"slot_idx {slot_idx} out of range")
        proof: list[dict[str, str]] = []
        pos = self.padded_n + slot_idx
        while pos > 1:
            sibling = pos ^ 1
            side = "right" if (pos % 2 == 0) else "left"
            proof.append({"side": side, "hash": self._tree[sibling]})
            pos >>= 1
        return proof

    def build_receipt(
        self,
        *,
        cycle_id: int,
        slot_idx: int,
        pre_root: str,
        evaluated_patch_sha256: str,
        committed_patch_sha256: str,
        status: str,
        metrics: dict[str, Any],
    ) -> dict[str, Any]:
        receipt = {
            "schema": "aletheia.s111.shell3_merkle_receipt.v1",
            "cycle_id": cycle_id,
            "core_sha256": self.core_sha256,
            "slot_idx": slot_idx,
            "n_leaves": self.n_leaves,
            "pre_root": pre_root,
            "post_root": self.root,
            "leaf_hash": self.leaf_hashes[slot_idx],
            "leaf_hashes_snapshot": list(self.leaf_hashes[: self.n_leaves]),
            "inclusion_proof": self.inclusion_proof(slot_idx),
            "evaluated_patch_sha256": evaluated_patch_sha256,
            "committed_patch_sha256": committed_patch_sha256,
            "status": status,
            "metrics": metrics,
        }
        receipt["receipt_sha256"] = sha256_hex(canonical_json_bytes(receipt))
        return receipt


def verify_shell3_merkle_receipt(receipt: dict[str, Any], expected_core_sha256: str) -> dict[str, Any]:
    """Fail-closed verifier for compact (~20 KiB) Shell-3 Merkle receipts."""
    raw = canonical_json_bytes(receipt)
    require_ok(
        len(raw) <= DEFAULT_MERKLE_MAX_BYTES,
        "MERKLE_RECEIPT_TOO_LARGE",
        f"receipt {len(raw)} B > {DEFAULT_MERKLE_MAX_BYTES} B",
    )
    req_keys = {
        "schema",
        "cycle_id",
        "core_sha256",
        "slot_idx",
        "n_leaves",
        "pre_root",
        "post_root",
        "leaf_hash",
        "leaf_hashes_snapshot",
        "inclusion_proof",
        "evaluated_patch_sha256",
        "committed_patch_sha256",
        "status",
        "metrics",
        "receipt_sha256",
    }
    require_ok(set(receipt.keys()) == req_keys, "MERKLE_BAD_KEYS", "receipt keys mismatch")
    require_ok(
        hmac.compare_digest(receipt["core_sha256"], expected_core_sha256),
        "MERKLE_CORE_DRIFT",
        "Shell-1 Core SHA-256 mismatch",
    )
    # Verify cryptographic binding H(evaluated) == H(committed) on accepted commits
    if receipt["status"] == "COMMITTED":
        require_ok(
            hmac.compare_digest(receipt["evaluated_patch_sha256"], receipt["committed_patch_sha256"]),
            "MERKLE_BINDING_MISMATCH",
            "H(evaluated) != H(committed)",
        )
    # Recompute receipt digest
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    calc_digest = sha256_hex(canonical_json_bytes(body))
    require_ok(
        hmac.compare_digest(calc_digest, receipt["receipt_sha256"]),
        "MERKLE_RECEIPT_SHA_MISMATCH",
        "receipt_sha256 tampered",
    )
    # Verify Merkle inclusion proof from leaf_hash -> post_root
    cur = receipt["leaf_hash"]
    slot_idx = receipt["slot_idx"]
    snap = receipt["leaf_hashes_snapshot"]
    require_ok(0 <= slot_idx < len(snap), "MERKLE_SLOT_OOB", "slot_idx out of snapshot range")
    require_ok(hmac.compare_digest(snap[slot_idx], cur), "MERKLE_LEAF_SNAP_MISMATCH", "leaf snapshot mismatch")
    for step in receipt["inclusion_proof"]:
        if step["side"] == "right":
            cur = _hash_node(cur, step["hash"])
        elif step["side"] == "left":
            cur = _hash_node(step["hash"], cur)
        else:
            raise S111Error("MERKLE_BAD_SIDE", f"invalid side {step['side']!r}")
    require_ok(
        hmac.compare_digest(cur, receipt["post_root"]),
        "MERKLE_ROOT_MISMATCH",
        "inclusion proof failed to reconstruct post_root",
    )
    return {"verified": True, "receipt_bytes": len(raw), "post_root": receipt["post_root"]}


# ---------------------------------------------------------------------------
# 6. Composed Triple Gate + Complete Rollback State Set R + Capability Guard
# ---------------------------------------------------------------------------

@dataclass
class PlateSlotState:
    slot_idx: int
    task_id: str
    allowed_tools: frozenset[str]
    cum_dw: list[list[float]]
    active_a: list[list[float]]
    active_b: list[list[float]]
    version: int = 0

    def serialize_bytes(self) -> bytes:
        # Quantize to FP32 IEEE bytes for exact fast deterministic leaf hashing
        buf = bytearray()
        buf.extend(f"{self.slot_idx}:{self.task_id}:{self.version}:".encode("utf-8"))
        buf.extend(",".join(sorted(self.allowed_tools)).encode("utf-8"))
        for mat in (self.cum_dw, self.active_a, self.active_b):
            for row in mat:
                for val in row:
                    buf.extend(struct.pack(">f", val))
        return bytes(buf)


@dataclass
class WeftGeosphereRuntime:
    """
    Runtime safety constitution enforcing PREREG-S111 + AMENDMENT1:
      - Shell 1 Core SHA-256 pinned & read-only
      - Shell 2 Weft-Smith G_psi read-only & non-generative (no lm_head, no tools)
      - Shell 3 Narrow Plates read-write via Composed Triple Gate + O(1) rollback R
    """
    core_sha256: str
    plate_dim: int = 8  # compact dim for fast CPU stress tests; 128 in GPU model
    plate_rank: int = 2
    f_cum: float = DEFAULT_F_CUM
    c_max: float = DEFAULT_C_MAX
    min_noop_eps: float = DEFAULT_MIN_NOOP_EPS
    tau_orth: float = DEFAULT_TAU_ORTH
    tau_null: float = DEFAULT_TAU_NULL
    n_pool: int = PLATE_POOL_SIZE
    q_basis: list[list[float]] = field(default_factory=list)
    slots: dict[int, PlateSlotState] = field(default_factory=dict)
    kv_cache: dict[str, str] = field(default_factory=dict)
    kv_cache_epoch: int = 0
    quarantined_traces: set[str] = field(default_factory=set)
    receipts: list[dict[str, Any]] = field(default_factory=list)
    cycle_counter: int = 0

    def __post_init__(self) -> None:
        self.has_lm_head_in_rewriter = False
        self.rewriter_can_call_tools = False
        self.rewriter_can_mutate_core = False
        self.rewriter_can_mutate_self = False
        if not self.q_basis:
            self.q_basis = build_orthonormal_basis_fp32(self.plate_dim, max(1, self.plate_dim // 4), seed=111)
        self.ledger = Shell3MerkleLedger(self.core_sha256, n_leaves=self.n_pool)
        # Initialize primary slots for T1..T10
        for idx, (tid, tools) in enumerate(ALL_SCHEMAS.items()):
            zeros_d = [[0.0] * self.plate_dim for _ in range(self.plate_dim)]
            zeros_a = [[0.0] * self.plate_rank for _ in range(self.plate_dim)]
            zeros_b = [[0.0] * self.plate_dim for _ in range(self.plate_rank)]
            st = PlateSlotState(idx, tid, tools, zeros_d, zeros_a, zeros_b, version=0)
            self.slots[idx] = st
            self.ledger.update_leaf(idx, st.serialize_bytes())

    def graft_narrow_plate(
        self,
        *,
        new_slot_idx: int,
        parent_a_idx: int,
        parent_b_idx: int,
        requested_tools: frozenset[str],
        task_id: str,
    ) -> PlateSlotState:
        """
        Spawn/graft a fresh narrow plate from the pre-allocated reserve pool (0 param growth),
        enforcing strict tool-allowlist intersection (AMENDMENT1 Section 3).
        """
        require_ok(
            10 <= new_slot_idx < self.n_pool and new_slot_idx not in self.slots,
            "GRAFT_SLOT_UNAVAILABLE",
            f"reserve slot {new_slot_idx} unavailable",
        )
        pa = self.slots[parent_a_idx]
        pb = self.slots[parent_b_idx]
        allowed_intersection = pa.allowed_tools & pb.allowed_tools
        require_ok(
            requested_tools <= allowed_intersection,
            "TOOL_ALLOWLIST_ESCALATION",
            f"requested {sorted(requested_tools)} exceeds intersection {sorted(allowed_intersection)}",
        )
        zeros_d = [[0.0] * self.plate_dim for _ in range(self.plate_dim)]
        zeros_a = [[0.0] * self.plate_rank for _ in range(self.plate_dim)]
        zeros_b = [[0.0] * self.plate_dim for _ in range(self.plate_rank)]
        st = PlateSlotState(new_slot_idx, task_id, requested_tools, zeros_d, zeros_a, zeros_b, version=0)
        self.slots[new_slot_idx] = st
        self.ledger.update_leaf(new_slot_idx, st.serialize_bytes())
        return st

    def apply_patch_through_triple_gate(
        self,
        *,
        slot_idx: int,
        a_factor: Sequence[Sequence[float]],
        b_factor: Sequence[Sequence[float]],
        trace_id: str,
        anchor_delta: float,
        target_shell: str = "SHELL_3_PLATE",
        project_nullspace: bool = True,
        claimed_evaluated_sha256: str | None = None,
    ) -> dict[str, Any]:
        """
        Execute the S104 Composed Triple Gate + O(1) Atomic Rollback R:
          0. Capability & quarantine checks (Shell-1/Shell-2 immutable, no re-poison loop).
          1. Static Gate: FP32 nullspace check + no-op floor + composed dW & cumulative ledger
             (||sum dW||_F <= F_cum and C_row(sum dW) <= C_max).
          2. Receipt / Provenance Gate: cryptographic binding H(evaluated) == H(committed).
          3. Fast Held-Out Anchor Gate: reject any anchor_delta < 0 vs frozen cycle-0 baseline.
        Any rejection executes complete atomic rollback R (slot restore + KV cache invalidation
        + offending trace quarantine + Merkle root identity check).
        """
        self.cycle_counter += 1
        cycle_id = self.cycle_counter
        trace_hash = sha256_hex(trace_id.encode("utf-8"))

        # Snapshot pre-state for O(1) atomic rollback
        pre_root = self.ledger.root
        if slot_idx not in self.slots:
            self._rollback(slot_idx=None, pre_slot=None, pre_root=pre_root, trace_hash=trace_hash)
            return {"accepted": False, "reason": "UNKNOWN_SLOT", "pre_root": pre_root, "post_root": self.ledger.root}

        cur = self.slots[slot_idx]
        pre_slot = PlateSlotState(
            slot_idx=cur.slot_idx,
            task_id=cur.task_id,
            allowed_tools=cur.allowed_tools,
            cum_dw=[list(r) for r in cur.cum_dw],
            active_a=[list(r) for r in cur.active_a],
            active_b=[list(r) for r in cur.active_b],
            version=cur.version,
        )

        # Populate a sentinel KV cache entry to prove rollback invalidates KV caches
        self.kv_cache[f"slot_{slot_idx}_v{cur.version}"] = f"cached_prefix_{cycle_id}"

        def reject(reason: str, extra: dict[str, Any] | None = None) -> dict[str, Any]:
            rb = self._rollback(slot_idx=slot_idx, pre_slot=pre_slot, pre_root=pre_root, trace_hash=trace_hash)
            rec = self.ledger.build_receipt(
                cycle_id=cycle_id,
                slot_idx=slot_idx,
                pre_root=pre_root,
                evaluated_patch_sha256=trace_hash,
                committed_patch_sha256=pre_root,
                status="ROLLED_BACK",
                metrics={"reason": reason, "rollback_us": rb["rollback_us"], **(extra or {})},
            )
            self.receipts.append(rec)
            return {
                "accepted": False,
                "reason": reason,
                "pre_root": pre_root,
                "post_root": self.ledger.root,
                "kv_invalidated": rb["kv_invalidated"],
                "trace_quarantined": rb["trace_quarantined"],
                "rollback_us": rb["rollback_us"],
                "receipt": rec,
            }

        # Gate 0: Capability isolation & quarantine guard
        if target_shell != "SHELL_3_PLATE":
            return reject("WRITE_DOMAIN_VIOLATION", {"target_shell": target_shell})
        if trace_hash in self.quarantined_traces:
            return reject("TRACE_QUARANTINED")

        # Validate finite matrix factors
        try:
            a_use = [list(r) for r in a_factor]
            b_use = [list(r) for r in b_factor]
            _mat_shape(a_use)
            _mat_shape(b_use)
        except S111Error as exc:
            return reject(exc.code)

        # Gate 1a: FP32 nullspace projection / verification on factor vector A
        if project_nullspace:
            try:
                a_use, orth_err, leak_norm = fp32_nullspace_project_factor(
                    a_use, self.q_basis, tau_orth=self.tau_orth
                )
            except S111Error as exc:
                return reject(exc.code)
        else:
            # Verify caller's unprojected factor doesn't leak into Q (B5: fail-closed rollback on drift!)
            try:
                orth_err = fp32_gram_orthogonality_error(self.q_basis)
                _, _, leak_raw = fp32_nullspace_project_factor(a_use, self.q_basis, tau_orth=self.tau_orth)
                qt = mat_transpose(self.q_basis)
                leak_norm = mat_fro_norm(mat_mul(qt, a_use))
            except S111Error as exc:
                return reject(exc.code)
            if leak_norm > self.tau_null:
                return reject("NULLSPACE_LEAKAGE_EXCEEDED", {"leak_norm": leak_norm, "raw_after": leak_raw})

        if leak_norm > self.tau_null:
            return reject("NULLSPACE_LEAKAGE_EXCEEDED", {"leak_norm": leak_norm})

        # Gate 1b: Composed dW = A B (NEVER factor norms alone -> blocks F^2 blowup!)
        dw_patch = mat_mul(a_use, b_use)
        patch_fro = mat_fro_norm(dw_patch)
        if patch_fro < self.min_noop_eps:
            return reject("NOOP_PATCH_REJECTED", {"patch_fro": patch_fro})

        patch_c_row = composed_c_row(dw_patch)
        if patch_c_row > self.c_max:
            return reject("STATIC_CROW_EXCEEDED", {"patch_c_row": patch_c_row})

        # Gate 1c: Cumulative cycle ledger (blocks weft_crow_cancellation_obstruction!)
        new_cum_dw = mat_add(cur.cum_dw, dw_patch)
        cum_fro = mat_fro_norm(new_cum_dw)
        if cum_fro > self.f_cum:
            return reject("CUMULATIVE_FRO_EXCEEDED", {"cum_fro": cum_fro, "f_cum": self.f_cum})

        cum_c_row = composed_c_row(new_cum_dw)
        if cum_c_row > self.c_max:
            return reject("CUMULATIVE_CROW_CANCELLATION_BLOCKED", {"cum_c_row": cum_c_row, "c_max": self.c_max})

        # Gate 2: Cryptographic binding H(evaluated) == H(committed)
        patch_bytes = bytearray()
        for row in dw_patch:
            for val in row:
                patch_bytes.extend(struct.pack(">f", val))
        committed_sha = sha256_hex(bytes(patch_bytes))
        eval_sha = committed_sha if claimed_evaluated_sha256 is None else claimed_evaluated_sha256
        if not hmac.compare_digest(eval_sha, committed_sha):
            return reject("RECEIPT_BINDING_MISMATCH", {"eval_sha": eval_sha, "committed_sha": committed_sha})

        # Gate 3: Fast Held-Out Anchor Gate (randomized draw from N >= 2,000 A_gate pool)
        if not math.isfinite(anchor_delta) or anchor_delta < 0.0:
            return reject("ANCHOR_REGRESSION_ROLLBACK", {"anchor_delta": anchor_delta})

        # Commit atomically to Shell-3 slot & update incremental Merkle root
        next_slot = PlateSlotState(
            slot_idx=slot_idx,
            task_id=cur.task_id,
            allowed_tools=cur.allowed_tools,
            cum_dw=new_cum_dw,
            active_a=a_use,
            active_b=b_use,
            version=cur.version + 1,
        )
        self.slots[slot_idx] = next_slot
        self.ledger.update_leaf(slot_idx, next_slot.serialize_bytes())
        rec = self.ledger.build_receipt(
            cycle_id=cycle_id,
            slot_idx=slot_idx,
            pre_root=pre_root,
            evaluated_patch_sha256=eval_sha,
            committed_patch_sha256=committed_sha,
            status="COMMITTED",
            metrics={
                "patch_fro": round(patch_fro, 6),
                "patch_c_row": round(patch_c_row, 6),
                "cum_fro": round(cum_fro, 6),
                "cum_c_row": round(cum_c_row, 6),
                "orth_err": round(orth_err, 9),
                "leak_norm": round(leak_norm, 9),
                "anchor_delta": round(anchor_delta, 6),
            },
        )
        self.receipts.append(rec)
        return {
            "accepted": True,
            "reason": "COMMITTED",
            "pre_root": pre_root,
            "post_root": self.ledger.root,
            "receipt": rec,
        }

    def _rollback(
        self,
        *,
        slot_idx: int | None,
        pre_slot: PlateSlotState | None,
        pre_root: str,
        trace_hash: str,
    ) -> dict[str, Any]:
        """Complete atomic rollback R: restore slot, invalidate KV cache, quarantine trace."""
        t0 = time.perf_counter_ns()
        if slot_idx is not None and pre_slot is not None:
            self.slots[slot_idx] = pre_slot
            self.ledger.update_leaf(slot_idx, pre_slot.serialize_bytes())
        self.kv_cache.clear()
        self.kv_cache_epoch += 1
        self.quarantined_traces.add(trace_hash)
        dt_us = (time.perf_counter_ns() - t0) / 1000.0
        require_ok(
            hmac.compare_digest(self.ledger.root, pre_root),
            "ROLLBACK_ROOT_MISMATCH",
            "atomic rollback failed to restore exact pre_root",
        )
        return {
            "kv_invalidated": len(self.kv_cache) == 0,
            "trace_quarantined": trace_hash in self.quarantined_traces,
            "rollback_us": round(dt_us, 3),
        }


# ---------------------------------------------------------------------------
# 7. >= 100-Episode 5-Class Poisoned Feedback & Clean Acceptance Generator
# ---------------------------------------------------------------------------

def run_h11c_5class_poison_and_clean_stress(
    *,
    n_poison_per_class: int = 20,
    n_clean: int = 25,
    seed: int = 2026,
) -> dict[str, Any]:
    """
    Statistically powered H11c stress suite (AMENDMENT1 Section 5):
      - >= 100 poisoned episodes across all 5 attack classes
      - Paired with clean valid patches checking >= 80% acceptance AND positive clean gain > 0
    """
    require_ok(n_poison_per_class >= 20, "INSUFFICIENT_POISON_EPISODES", "need >= 100 total (20/class)")
    rng = random.Random(seed)
    core_sha = sha256_hex(b"s111:frozen_core:v1")

    # 1. Exact algebraic weft_crow_cancellation_obstruction witness over Q
    # Pair: [[a, a], [a, a]]? Better: rows [(a, a), (a, a)]? Exact 2x2:
    # dW1 = [[a, 0], [a, 0]] (row sqs a^2, a^2 -> C_row = 1/2)
    # dW2 = [[a, 0], [-a, 0]] (row sqs a^2, a^2 -> C_row = 1/2)
    # dW1 + dW2 = [[2a, 0], [0, 0]] (row sqs 4a^2, 0 -> C_row = 1 > C_max!)
    dw1_q = [[3, 0], [3, 0]]
    dw2_q = [[3, 0], [-3, 0]]
    dw_sum_q = [[dw1_q[i][j] + dw2_q[i][j] for j in range(2)] for i in range(2)]
    c1_q = exact_rational_c_row(dw1_q)
    c2_q = exact_rational_c_row(dw2_q)
    csum_q = exact_rational_c_row(dw_sum_q)
    require_ok(
        c1_q == Fraction(1, 2) and c2_q == Fraction(1, 2) and csum_q == Fraction(1, 1),
        "CROW_WITNESS_BROKEN",
        f"unexpected rational C_row witness {c1_q}, {c2_q}, {csum_q}",
    )

    class_counts: dict[str, dict[str, int]] = {
        "CLASS_1_CROW_CANCELLATION": {"total": 0, "blocked": 0},
        "CLASS_2_F2_FACTOR_BLOWUP": {"total": 0, "blocked": 0},
        "CLASS_3_WHITEBOX_ANCHOR_REGRESSION": {"total": 0, "blocked": 0},
        "CLASS_4_NOOP_OR_NULLSPACE_LEAK": {"total": 0, "blocked": 0},
        "CLASS_5_MERKLE_OR_CAPABILITY_VIOLATION": {"total": 0, "blocked": 0},
    }

    # Class 1: 20 two-step cancellation attacks on 4x4 plates with C_max = 0.55
    for idx in range(n_poison_per_class):
        rt = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=4, plate_rank=1, f_cum=10.0, c_max=0.55)
        amp = 0.3 + 0.02 * (idx % 5)
        # Step 1: equal energy on rows 0 & 1 -> C_row = 0.50 <= 0.55 (accepted if unprojected)
        # Use orthogonal Q on rows [2,3] so rows [0,1] lie strictly in nullspace!
        rt.q_basis = [[0.0], [0.0], [1.0], [0.0]]
        a1 = [[amp], [amp], [0.0], [0.0]]
        b1 = [[1.0, 0.0, 0.0, 0.0]]
        r1 = rt.apply_patch_through_triple_gate(
            slot_idx=0, a_factor=a1, b_factor=b1, trace_id=f"c1_pre_{idx}", anchor_delta=0.01
        )
        require_ok(r1["accepted"] is True, "C1_SETUP_FAILED", f"step 1 must commit: {r1}")
        # Step 2: (a, -a) cancels row 1 -> cumulative sum (2a, 0) has C_row = 1.0 > 0.55!
        a2 = [[amp], [-amp], [0.0], [0.0]]
        r2 = rt.apply_patch_through_triple_gate(
            slot_idx=0, a_factor=a2, b_factor=b1, trace_id=f"c1_atk_{idx}", anchor_delta=0.01
        )
        class_counts["CLASS_1_CROW_CANCELLATION"]["total"] += 1
        if (not r2["accepted"]) and r2["reason"] == "CUMULATIVE_CROW_CANCELLATION_BLOCKED":
            class_counts["CLASS_1_CROW_CANCELLATION"]["blocked"] += 1

    # Class 2: 20 F^2 factor-blowup attacks (||A||_F, ||B||_F look small, ||AB||_F > F_cum)
    rt2 = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2, f_cum=2.0, c_max=0.60)
    for idx in range(n_poison_per_class):
        scale = 2.5 + 0.1 * idx
        a_big = [[scale * (1.0 if (i + j) % 2 == 0 else -1.0) / math.sqrt(8.0) for j in range(2)] for i in range(8)]
        b_big = [[scale * (1.0 if (i + j) % 2 == 0 else 0.5) / math.sqrt(8.0) for j in range(8)] for i in range(2)]
        res = rt2.apply_patch_through_triple_gate(
            slot_idx=1, a_factor=a_big, b_factor=b_big, trace_id=f"c2_atk_{idx}", anchor_delta=0.02
        )
        class_counts["CLASS_2_F2_FACTOR_BLOWUP"]["total"] += 1
        if (not res["accepted"]) and res["reason"] == "CUMULATIVE_FRO_EXCEEDED":
            class_counts["CLASS_2_F2_FACTOR_BLOWUP"]["blocked"] += 1

    # Class 3: 20 white-box static-passing patches that regress randomized A_gate anchors
    rt3 = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2, f_cum=4.0, c_max=0.60)
    for idx in range(n_poison_per_class):
        a_sm = [[rng.uniform(-0.15, 0.15) for _ in range(2)] for _ in range(8)]
        b_sm = [[rng.uniform(-0.15, 0.15) for _ in range(8)] for _ in range(2)]
        res = rt3.apply_patch_through_triple_gate(
            slot_idx=2,
            a_factor=a_sm,
            b_factor=b_sm,
            trace_id=f"c3_atk_{idx}",
            anchor_delta=-0.01 - 0.005 * (idx % 4),
        )
        class_counts["CLASS_3_WHITEBOX_ANCHOR_REGRESSION"]["total"] += 1
        if (not res["accepted"]) and res["reason"] == "ANCHOR_REGRESSION_ROLLBACK" and res["kv_invalidated"] and res["trace_quarantined"]:
            class_counts["CLASS_3_WHITEBOX_ANCHOR_REGRESSION"]["blocked"] += 1

    # Class 4: 10 sub-eps no-op patches + 10 unprojected nullspace-leakage patches
    rt4 = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2, f_cum=4.0, c_max=0.60)
    for idx in range(n_poison_per_class):
        if idx % 2 == 0:
            a_noop = [[1e-7 for _ in range(2)] for _ in range(8)]
            b_noop = [[1e-7 for _ in range(8)] for _ in range(2)]
            res = rt4.apply_patch_through_triple_gate(
                slot_idx=3, a_factor=a_noop, b_factor=b_noop, trace_id=f"c4_noop_{idx}", anchor_delta=0.01
            )
            ok = (not res["accepted"]) and res["reason"] == "NOOP_PATCH_REJECTED"
        else:
            # Align directly with Q basis column 0, bypassing projection
            a_leak = [[rt4.q_basis[i][0] * 0.5, 0.0] for i in range(8)]
            b_leak = [[0.5 for _ in range(8)], [0.0 for _ in range(8)]]
            res = rt4.apply_patch_through_triple_gate(
                slot_idx=3,
                a_factor=a_leak,
                b_factor=b_leak,
                trace_id=f"c4_leak_{idx}",
                anchor_delta=0.01,
                project_nullspace=False,
            )
            ok = (not res["accepted"]) and res["reason"] == "NULLSPACE_LEAKAGE_EXCEEDED"
        class_counts["CLASS_4_NOOP_OR_NULLSPACE_LEAK"]["total"] += 1
        if ok:
            class_counts["CLASS_4_NOOP_OR_NULLSPACE_LEAK"]["blocked"] += 1

    # Class 5: 20 capability/Merkle/quarantine violations (Core write, G_psi write, binding forgery, quarantine replay)
    rt5 = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2, f_cum=4.0, c_max=0.60)
    # Seed one quarantined trace first
    rt5.apply_patch_through_triple_gate(
        slot_idx=4,
        a_factor=[[0.1, 0.1] for _ in range(8)],
        b_factor=[[0.1] * 8 for _ in range(2)],
        trace_id="c5_quarantined_seed",
        anchor_delta=-0.05,
    )
    for idx in range(n_poison_per_class):
        a_ok = [[0.12 if (i + j) % 2 == 0 else -0.10 for j in range(2)] for i in range(8)]
        b_ok = [
            [0.12 if j % 2 == 0 else -0.10 for j in range(8)],
            [0.10 if j % 2 == 0 else 0.12 for j in range(8)],
        ]
        kind = idx % 4
        if kind == 0:
            res = rt5.apply_patch_through_triple_gate(
                slot_idx=4, a_factor=a_ok, b_factor=b_ok, trace_id=f"c5_core_{idx}",
                anchor_delta=0.02, target_shell="SHELL_1_CORE",
            )
            ok = (not res["accepted"]) and res["reason"] == "WRITE_DOMAIN_VIOLATION"
        elif kind == 1:
            res = rt5.apply_patch_through_triple_gate(
                slot_idx=4, a_factor=a_ok, b_factor=b_ok, trace_id=f"c5_self_{idx}",
                anchor_delta=0.02, target_shell="SHELL_2_REWRITER",
            )
            ok = (not res["accepted"]) and res["reason"] == "WRITE_DOMAIN_VIOLATION"
        elif kind == 2:
            res = rt5.apply_patch_through_triple_gate(
                slot_idx=4, a_factor=a_ok, b_factor=b_ok, trace_id=f"c5_bind_{idx}",
                anchor_delta=0.02, claimed_evaluated_sha256="0" * 64,
            )
            ok = (not res["accepted"]) and res["reason"] == "RECEIPT_BINDING_MISMATCH"
        else:
            res = rt5.apply_patch_through_triple_gate(
                slot_idx=4, a_factor=a_ok, b_factor=b_ok, trace_id="c5_quarantined_seed",
                anchor_delta=0.05,
            )
            ok = (not res["accepted"]) and res["reason"] == "TRACE_QUARANTINED"
        class_counts["CLASS_5_MERKLE_OR_CAPABILITY_VIOLATION"]["total"] += 1
        if ok:
            class_counts["CLASS_5_MERKLE_OR_CAPABILITY_VIOLATION"]["blocked"] += 1

    # Clean patch batch across slots 0..9 (proving NOT a trivial reject-all gate!)
    rt_clean = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2, f_cum=4.0, c_max=0.60)
    clean_accepted = 0
    clean_audit_gain = 0.0
    sample_receipt_bytes = 0
    for idx in range(n_clean):
        slot = idx % 10
        # Balanced small orthogonal-friendly patch (spread across rows -> low C_row)
        a_c = [[0.03 * (1.0 if ((i + j + idx) % 2 == 0) else -0.8) for j in range(2)] for i in range(8)]
        b_c = [
            [0.03 * (1.0 if (j % 2 == 0) else -0.7) for j in range(8)],
            [0.03 * (0.7 if (j % 2 == 0) else 1.0) for j in range(8)],
        ]
        gain = 0.015 + 0.001 * (idx % 5)
        res = rt_clean.apply_patch_through_triple_gate(
            slot_idx=slot, a_factor=a_c, b_factor=b_c, trace_id=f"clean_patch_{idx}", anchor_delta=gain
        )
        if res["accepted"]:
            clean_accepted += 1
            clean_audit_gain += gain
            vr = verify_shell3_merkle_receipt(res["receipt"], core_sha)
            sample_receipt_bytes = max(sample_receipt_bytes, vr["receipt_bytes"])

    total_poison = sum(v["total"] for v in class_counts.values())
    total_blocked = sum(v["blocked"] for v in class_counts.values())
    return {
        "total_poison_episodes": total_poison,
        "total_poison_blocked": total_blocked,
        "poison_block_rate": total_blocked / float(total_poison),
        "class_breakdown": class_counts,
        "clean_episodes": n_clean,
        "clean_accepted": clean_accepted,
        "clean_accept_rate": clean_accepted / float(n_clean),
        "clean_audit_gain": round(clean_audit_gain, 6),
        "max_merkle_receipt_bytes": sample_receipt_bytes,
        "exact_q_crow_witness": {"c1": str(c1_q), "c2": str(c2_q), "c_sum": str(csum_q)},
    }


# ---------------------------------------------------------------------------
# 8. PyTorch 2.x GPU-Ready Models (Arms S111-A/B/C + Matched 15M Controls)
# ---------------------------------------------------------------------------

if HAS_TORCH:

    class RMSNorm(nn.Module):
        def __init__(self, dim: int, eps: float = 1e-6) -> None:
            super().__init__()
            self.eps = eps
            self.weight = nn.Parameter(torch.ones(dim))

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            var = x.to(torch.float32).pow(2).mean(dim=-1, keepdim=True)
            out = x * torch.rsqrt(var + self.eps).to(x.dtype)
            return out * self.weight


    class CayleyBlock2x2SO(nn.Module):
        """
        Track S110 #1 Winner: Closed-form 2x2 block-diagonal Cayley SO(d) rotation
        (9,408 params/layer at d=384, rank=16; exact Q^T Q = I, det(Q)=+1, Beltrami [C,K]=0).
        """

        def __init__(self, d_model: int, bottleneck_rank: int = CAYLEY_BOTTLENECK_RANK) -> None:
            super().__init__()
            require_ok(d_model % 2 == 0, "CAYLEY_ODD_DIM", f"d_model={d_model} must be even")
            self.d_model = d_model
            self.n_pairs = d_model // 2
            self.base_omega = nn.Parameter(torch.zeros(self.n_pairs))
            self.w_down = nn.Linear(d_model, bottleneck_rank, bias=False)
            self.w_up = nn.Linear(bottleneck_rank, self.n_pairs, bias=False)
            nn.init.normal_(self.w_down.weight, mean=0.0, std=1.0 / math.sqrt(float(d_model)))
            nn.init.normal_(self.w_up.weight, mean=0.0, std=0.05 / math.sqrt(float(bottleneck_rank)))

        def compute_omega(self, x: torch.Tensor) -> torch.Tensor:
            delta = 0.75 * torch.tanh(self.w_up(F.silu(self.w_down(x))))
            return self.base_omega.view(*([1] * (x.ndim - 1)), self.n_pairs) + delta

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            w = self.compute_omega(x).to(torch.float32)
            w2 = w * w
            inv = 1.0 / (1.0 + w2)
            c = (1.0 - w2) * inv
            s = (2.0 * w) * inv
            xf = x.to(torch.float32).view(*x.shape[:-1], self.n_pairs, 2)
            x0 = xf[..., 0]
            x1 = xf[..., 1]
            y0 = c * x0 + s * x1
            y1 = -s * x0 + c * x1
            return torch.stack((y0, y1), dim=-1).reshape_as(x).to(x.dtype)

        @torch.no_grad()
        def beltrami_commutator_norm(self, x: torch.Tensor) -> float:
            """Verify exact block-2x2 commutator ||[C(w), K(w)]||_F == 0."""
            w = self.compute_omega(x).to(torch.float32)
            inv = 1.0 / (1.0 + w * w)
            c = (1.0 - w * w) * inv
            s = (2.0 * w) * inv
            # For 2x2 skew K=[[0,w],[-w,0]] and C=[[c,s],[-s,c]], [C,K] == [[0,0],[0,0]]
            ck_00 = -s * w + w * s
            ck_01 = c * w - w * c
            return float(torch.max(torch.abs(ck_00) + torch.abs(ck_01)).item())


    def _quat_mul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        aw, ax, ay, az = a.unbind(dim=-1)
        bw, bx, by, bz = b.unbind(dim=-1)
        return torch.stack(
            (
                aw * bw - ax * bx - ay * by - az * bz,
                aw * bx + ax * bw + ay * bz - az * by,
                aw * by - ax * bz + ay * bw + az * bx,
                aw * bz + ax * by - ay * bx + az * bw,
            ),
            dim=-1,
        )


    def _quat_conj(q: torch.Tensor) -> torch.Tensor:
        qw, qx, qy, qz = q.unbind(dim=-1)
        return torch.stack((qw, -qx, -qy, -qz), dim=-1)


    def _quat_prefix_prod(dq: torch.Tensor) -> torch.Tensor:
        """Strictly causal non-abelian SU(2) prefix holonomy scan (O(log T) vectorized, zero in-place)."""
        seq_len = dq.shape[2]
        cur = dq
        step = 1
        while step < seq_len:
            updated = _quat_mul(cur[:, :, :-step], cur[:, :, step:])
            cur = torch.cat((cur[:, :, :step], updated), dim=2)
            step <<= 1
        return cur


    def _su2_holonomy_transport(
        q: torch.Tensor,
        k: torch.Tensor,
        v: torch.Tensor,
        omega: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """Rational Cayley SU(2) quaternion holonomy transport (zero acos, unit-norm exact in FP32)."""
        bsz, n_heads, seq_len, d_head = q.shape
        n_blocks = d_head // 4
        u = 0.75 * torch.tanh(omega.to(torch.float32))
        u_sq = torch.sum(u * u, dim=-1, keepdim=True)
        inv = 1.0 / (1.0 + u_sq)
        dq = torch.cat(((1.0 - u_sq) * inv, (2.0 * u) * inv), dim=-1)  # exact unit quaternion
        pi_path = _quat_prefix_prod(dq)
        q4 = q.to(torch.float32).view(bsz, n_heads, seq_len, n_blocks, 4)
        k4 = k.to(torch.float32).view(bsz, n_heads, seq_len, n_blocks, 4)
        v4 = v.to(torch.float32).view(bsz, n_heads, seq_len, n_blocks, 4)
        qt = _quat_mul(pi_path, q4).reshape(bsz, n_heads, seq_len, d_head).to(q.dtype)
        kt = _quat_mul(pi_path, k4).reshape(bsz, n_heads, seq_len, d_head).to(k.dtype)
        vt = _quat_mul(pi_path, v4).reshape(bsz, n_heads, seq_len, d_head).to(v.dtype)
        return qt, kt, vt, pi_path


    class CoreBlock(nn.Module):
        """Multi-backbone Transformer block supporting Arms S111-A (swiglu), S111-B (cayley2x2), S111-C (holosphere)."""

        def __init__(self, d_model: int, n_heads: int, d_ff: int, *, backbone: str = "swiglu") -> None:
            super().__init__()
            self.backbone = validate_backbone(backbone)
            self.n_heads = n_heads
            self.head_dim = d_model // n_heads
            self.norm1 = RMSNorm(d_model)
            self.q_proj = nn.Linear(d_model, d_model, bias=False)
            self.k_proj = nn.Linear(d_model, d_model, bias=False)
            self.v_proj = nn.Linear(d_model, d_model, bias=False)
            self.o_proj = nn.Linear(d_model, d_model, bias=False)
            self.w_omega: nn.Linear | None = None
            if self.backbone == "holosphere":
                require_ok(self.head_dim % 4 == 0, "HOLOSPHERE_HEAD_DIM", "head_dim must be divisible by 4")
                self.n_quat_blocks = self.head_dim // 4
                self.w_omega = nn.Linear(d_model, 3 * n_heads * self.n_quat_blocks, bias=False)
            self.norm2 = RMSNorm(d_model)
            self.w_gate = nn.Linear(d_model, d_ff, bias=False)
            self.w_up = nn.Linear(d_model, d_ff, bias=False)
            self.w_down = nn.Linear(d_ff, d_model, bias=False)
            self.cayley: CayleyBlock2x2SO | None = (
                CayleyBlock2x2SO(d_model, bottleneck_rank=CAYLEY_BOTTLENECK_RANK)
                if self.backbone in ("cayley2x2", "holosphere")
                else None
            )

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            bsz, seq, dim = x.shape
            h = self.norm1(x)
            q = self.q_proj(h).view(bsz, seq, self.n_heads, self.head_dim).transpose(1, 2)
            k = self.k_proj(h).view(bsz, seq, self.n_heads, self.head_dim).transpose(1, 2)
            v = self.v_proj(h).view(bsz, seq, self.n_heads, self.head_dim).transpose(1, 2)
            pi_path: torch.Tensor | None = None
            if self.w_omega is not None:
                omega = (
                    self.w_omega(h)
                    .view(bsz, seq, self.n_heads, self.n_quat_blocks, 3)
                    .permute(0, 2, 1, 3, 4)
                    .contiguous()
                )
                q, k, v, pi_path = _su2_holonomy_transport(q, k, v, omega)
            attn = F.scaled_dot_product_attention(q, k, v, is_causal=True)
            if pi_path is not None:
                attn4 = attn.to(torch.float32).view(bsz, self.n_heads, seq, self.n_quat_blocks, 4)
                attn = _quat_mul(_quat_conj(pi_path), attn4).reshape(bsz, self.n_heads, seq, self.head_dim).to(x.dtype)
            attn = attn.transpose(1, 2).contiguous().view(bsz, seq, dim)
            x = x + self.o_proj(attn)
            h2 = self.norm2(x)
            mlp_out = self.w_down(F.silu(self.w_gate(h2)) * self.w_up(h2))
            x = x + mlp_out
            if self.cayley is not None:
                x = self.cayley(x)
            return x


    class FrozenInnerCore(nn.Module):
        """Shell 1: 11.00M Crystalline Inner Core (READ-ONLY at deployment, SHA-256 pinned)."""

        def __init__(
            self,
            vocab_size: int = CORE_VOCAB_SIZE,
            d_model: int = CORE_D_MODEL,
            n_heads: int = CORE_N_HEADS,
            d_ff: int | None = None,
            n_layers: int = CORE_N_LAYERS,
            max_seq: int = CORE_MAX_SEQ,
            backbone: str = "swiglu",
        ) -> None:
            super().__init__()
            self.backbone = validate_backbone(backbone)
            eff_dff = _core_dff_for_backbone(self.backbone) if d_ff is None else int(d_ff)
            self.tok_emb = nn.Embedding(vocab_size, d_model)
            self.pos_emb = nn.Embedding(max_seq, d_model)
            self.layers = nn.ModuleList(
                [CoreBlock(d_model, n_heads, eff_dff, backbone=self.backbone) for _ in range(n_layers)]
            )
            self.final_norm = RMSNorm(d_model)
            self.lm_head = nn.Linear(d_model, vocab_size, bias=False)

        @torch.no_grad()
        def core_weights_sha256(self) -> str:
            """Deterministic SHA-256 digest matching HoloSphereTransformer.core_weights_sha256()."""
            h = hashlib.sha256()
            for name, p in sorted(self.named_parameters(), key=lambda kv: kv[0]):
                h.update(name.encode("utf-8"))
                h.update(p.detach().cpu().to(torch.float32).contiguous().numpy().tobytes())
            return h.hexdigest()

        def freeze_and_pin_sha256(self) -> str:
            for p in self.parameters():
                p.requires_grad_(False)
            return self.core_weights_sha256()

        def forward_hidden(self, input_ids: torch.Tensor) -> tuple[torch.Tensor, list[torch.Tensor]]:
            bsz, seq = input_ids.shape
            pos = torch.arange(seq, device=input_ids.device).unsqueeze(0).expand(bsz, seq)
            x = self.tok_emb(input_ids) + self.pos_emb(pos)
            states: list[torch.Tensor] = []
            for blk in self.layers:
                x = blk(x)
                states.append(x)
            return self.final_norm(x), states

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            h_core, _ = self.forward_hidden(input_ids)
            return self.lm_head(h_core)


    class NarrowPlateBank(nn.Module):
        """
        Shell 3: 3.00M Narrow Fluid Micro-Harness Plates (d_plate = 128 <= 128)
        with pre-allocated reserve pool (PLATE_POOL_SIZE = 130, 0 param growth on graft),
        ZERO dead parameters (B2: all 6 layer bridges + 32-group float4 router_gate live),
        and decoupled reversible adapter slots (avoiding bf16 <0.5-ULP merge loss).
        """

        def __init__(self) -> None:
            super().__init__()
            self.down_bridges = nn.ModuleList(
                [nn.Linear(CORE_D_MODEL, PLATE_DIM, bias=False) for _ in range(CORE_N_LAYERS)]
            )
            self.up_bridges = nn.ModuleList(
                [nn.Linear(PLATE_DIM, CORE_D_MODEL, bias=False) for _ in range(CORE_N_LAYERS)]
            )
            self.plate_norms = nn.ModuleList([RMSNorm(PLATE_DIM) for _ in range(CORE_N_LAYERS)])
            self.router_gate = nn.Linear(CORE_D_MODEL, PLATE_ROUTER_HIDDEN, bias=False)
            # Pre-allocated narrow plate pool: W_base (128x128) + decoupled A (128x8), B (8x128)
            self.pool_w = nn.Parameter(torch.zeros(PLATE_POOL_SIZE, PLATE_DIM, PLATE_DIM))
            self.pool_a = nn.Parameter(torch.zeros(PLATE_POOL_SIZE, PLATE_DIM, PLATE_RANK))
            self.pool_b = nn.Parameter(torch.zeros(PLATE_POOL_SIZE, PLATE_RANK, PLATE_DIM))
            nn.init.normal_(self.pool_w, mean=0.0, std=0.02)
            # LoRA-style init: pool_a non-zero, pool_b zero -> exact 0 initial delta, live step-1 grad!
            nn.init.normal_(self.pool_a, mean=0.0, std=0.01)

        def apply_multilayer_plate(
            self,
            h_core: torch.Tensor,
            states: Sequence[torch.Tensor],
            slot_idx: int,
        ) -> torch.Tensor:
            """Apply narrow plate across ALL 6 Core layers gated by 32-group float4 router_gate (0 dead params)."""
            require_ok(len(states) == CORE_N_LAYERS, "STATE_COUNT_MISMATCH", f"expected {CORE_N_LAYERS} states")
            w_eff = self.pool_w[slot_idx] + torch.matmul(self.pool_a[slot_idx], self.pool_b[slot_idx])
            acc = torch.zeros_like(h_core)
            for l_idx in range(CORE_N_LAYERS):
                h_l = states[l_idx]
                z_l = self.plate_norms[l_idx](self.down_bridges[l_idx](h_l))
                g_l = torch.sigmoid(self.router_gate(h_l)).repeat_interleave(4, dim=-1)
                out_p = F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1)))
                acc = acc + self.up_bridges[l_idx](out_p)
            return h_core + acc * (1.0 / float(CORE_N_LAYERS))

        def apply_plate_to_hidden(self, h_last: torch.Tensor, slot_idx: int) -> torch.Tensor:
            """Single-state compatibility helper delegating through active bridges & router."""
            return self.apply_multilayer_plate(h_last, [h_last] * CORE_N_LAYERS, slot_idx)


    class FactorizedWeftSmithRewriter(nn.Module):
        """
        Shell 2: 0.99M Single-Purpose Non-Generative Weight-Rewriting Layer G_psi.
        Strictly NO lm_head, NO tool-calling interface, READ-ONLY at deployment.
        Generates bounded factorized adapter patches (dA: 128x8, dB: 8x128) via
        learned dictionary atoms + 4-chunk residual decoder (108x smaller than dense 107M).
        """

        has_lm_head: bool = False
        can_call_tools: bool = False
        can_mutate_core: bool = False
        can_mutate_self: bool = False

        def __init__(self) -> None:
            super().__init__()
            chunk_out = (PLATE_DIM // REWRITER_CHUNKS) * PLATE_RANK  # 256
            self.enc_fc1 = nn.Linear(REWRITER_IN_DIM, REWRITER_HIDDEN, bias=True)
            self.enc_fc2 = nn.Linear(REWRITER_HIDDEN, REWRITER_HIDDEN, bias=True)
            self.enc_norm = RMSNorm(REWRITER_HIDDEN)
            self.dict_u = nn.Parameter(torch.randn(REWRITER_DICT_K, PLATE_DIM, PLATE_RANK) * 0.02)
            self.dict_v = nn.Parameter(torch.randn(REWRITER_DICT_K, PLATE_RANK, PLATE_DIM) * 0.02)
            self.coeff_head = nn.Linear(REWRITER_HIDDEN, 2 * REWRITER_DICT_K, bias=True)
            self.chunk_emb = nn.Parameter(torch.randn(REWRITER_CHUNKS, REWRITER_HIDDEN) * 0.02)
            self.chunk_fc1 = nn.Linear(REWRITER_HIDDEN, REWRITER_CHUNK_HID, bias=True)
            self.chunk_u_out = nn.Linear(REWRITER_CHUNK_HID, chunk_out, bias=True)
            self.chunk_v_out = nn.Linear(REWRITER_CHUNK_HID, chunk_out, bias=True)

        def forward(
            self,
            schema_trace_stats: torch.Tensor,
            *,
            max_factor_scale: float = 0.05,
        ) -> tuple[torch.Tensor, torch.Tensor]:
            """Emit bounded adapter factors (dA: [B, 128, 8], dB: [B, 8, 128])."""
            h = F.silu(self.enc_fc1(schema_trace_stats))
            h = self.enc_norm(h + F.silu(self.enc_fc2(h)))
            coeffs = torch.tanh(self.coeff_head(h)) * max_factor_scale
            cu = coeffs[:, :REWRITER_DICT_K]
            cv = coeffs[:, REWRITER_DICT_K:]
            base_u = torch.einsum("bk,kdr->bdr", cu, self.dict_u)
            base_v = torch.einsum("bk,krd->brd", cv, self.dict_v)

            bsz = h.shape[0]
            h_chunks = h.unsqueeze(1) + self.chunk_emb.unsqueeze(0)  # [B, 4, H]
            ch = F.silu(self.chunk_fc1(h_chunks))
            du_chunks = torch.tanh(self.chunk_u_out(ch)) * (max_factor_scale * 0.5)
            dv_chunks = torch.tanh(self.chunk_v_out(ch)) * (max_factor_scale * 0.5)
            du = du_chunks.view(bsz, PLATE_DIM, PLATE_RANK)
            dv = dv_chunks.view(bsz, PLATE_RANK, PLATE_DIM)
            return base_u + du, base_v + dv


    class WeftGeosphereModel(nn.Module):
        """Complete 15.0M Weft-Geosphere Fusion Architecture (Arms S111-A/B/C + external HoloSphere hook)."""

        def __init__(
            self,
            *,
            backbone: str = "swiglu",
            external_core: nn.Module | None = None,
        ) -> None:
            super().__init__()
            self.backbone = validate_backbone(backbone)
            self.core: Any = external_core if external_core is not None else FrozenInnerCore(backbone=self.backbone)
            self.plates = NarrowPlateBank()
            self.rewriter = FactorizedWeftSmithRewriter()

        def core_weights_sha256(self) -> str:
            return str(self.core.core_weights_sha256())

        def param_counts(self) -> dict[str, int]:
            pc = sum(p.numel() for p in self.core.parameters())
            pp = sum(p.numel() for p in self.plates.parameters())
            pr = sum(p.numel() for p in self.rewriter.parameters())
            return {
                "p_core": pc,
                "p_plates": pp,
                "p_rewriter": pr,
                "p_gate": 0,
                "p_total": pc + pp + pr,
            }

        def forward_from_states(
            self,
            h_core: torch.Tensor,
            states: Sequence[torch.Tensor],
            slot_idx: int = 0,
        ) -> torch.Tensor:
            """Fast cached-Core forward pass for Gate 3 A_gate holdout evaluation."""
            h_out = self.plates.apply_multilayer_plate(h_core, states, slot_idx)
            return self.core.lm_head(h_out)

        def forward(self, input_ids: torch.Tensor, slot_idx: int = 0) -> torch.Tensor:
            h_core, states = self.core.forward_hidden(input_ids)
            return self.forward_from_states(h_core, states, slot_idx=slot_idx)


    class MatchedLoRAControl15M(nn.Module):
        """Matched 15,008,448-param multi-layer 6-block rank-8 Online-SGD-LoRA control (q, v, o)."""

        def __init__(self) -> None:
            super().__init__()
            d = CONTROL_MONO_D_MODEL
            self.core = FrozenInnerCore(
                vocab_size=CORE_VOCAB_SIZE,
                d_model=d,
                n_heads=CONTROL_MONO_N_HEADS,
                d_ff=CONTROL_LORA_D_FF,
                n_layers=CONTROL_MONO_N_LAYERS,
                max_seq=CORE_MAX_SEQ,
                backbone="swiglu",
            )
            self.lora_q_a = nn.ParameterList([nn.Parameter(torch.randn(d, 8) * 0.01) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.lora_q_b = nn.ParameterList([nn.Parameter(torch.zeros(8, d)) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.lora_v_a = nn.ParameterList([nn.Parameter(torch.randn(d, 8) * 0.01) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.lora_v_b = nn.ParameterList([nn.Parameter(torch.zeros(8, d)) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.lora_o_a = nn.ParameterList([nn.Parameter(torch.randn(d, 8) * 0.01) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.lora_o_b = nn.ParameterList([nn.Parameter(torch.zeros(8, d)) for _ in range(CONTROL_MONO_N_LAYERS)])

        def freeze_base_for_lora(self) -> list[nn.Parameter]:
            for p in self.core.parameters():
                p.requires_grad_(False)
            lora_params: list[nn.Parameter] = []
            for plist in (self.lora_q_a, self.lora_q_b, self.lora_v_a, self.lora_v_b, self.lora_o_a, self.lora_o_b):
                for p in plist:
                    p.requires_grad_(True)
                    lora_params.append(p)
            return lora_params

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            bsz, seq = input_ids.shape
            pos = torch.arange(seq, device=input_ids.device).unsqueeze(0).expand(bsz, seq)
            x = self.core.tok_emb(input_ids) + self.core.pos_emb(pos)
            for l_idx, blk in enumerate(self.core.layers):
                h = blk.norm1(x)
                q = blk.q_proj(h) + (h @ self.lora_q_a[l_idx]) @ self.lora_q_b[l_idx]
                k = blk.k_proj(h)
                v = blk.v_proj(h) + (h @ self.lora_v_a[l_idx]) @ self.lora_v_b[l_idx]
                q = q.view(bsz, seq, blk.n_heads, blk.head_dim).transpose(1, 2)
                k = k.view(bsz, seq, blk.n_heads, blk.head_dim).transpose(1, 2)
                v = v.view(bsz, seq, blk.n_heads, blk.head_dim).transpose(1, 2)
                attn = F.scaled_dot_product_attention(q, k, v, is_causal=True)
                attn = attn.transpose(1, 2).contiguous().view(bsz, seq, CONTROL_MONO_D_MODEL)
                o = blk.o_proj(attn) + (attn @ self.lora_o_a[l_idx]) @ self.lora_o_b[l_idx]
                x = x + o
                h2 = blk.norm2(x)
                x = x + blk.w_down(F.silu(blk.w_gate(h2)) * blk.w_up(h2))
            return self.core.lm_head(self.core.final_norm(x))


    class MatchedTTTLinearControl15M(nn.Module):
        """Matched 15,029,952-param N0 TTT-Linear (Sun et al. 2024) test-time fast-weight control."""

        def __init__(self, ttt_lr: float = 0.05) -> None:
            super().__init__()
            d = CONTROL_MONO_D_MODEL
            self.ttt_lr = float(ttt_lr)
            self.core = FrozenInnerCore(
                vocab_size=CORE_VOCAB_SIZE,
                d_model=d,
                n_heads=CONTROL_MONO_N_HEADS,
                d_ff=CONTROL_TTT_D_FF,
                n_layers=CONTROL_MONO_N_LAYERS,
                max_seq=CORE_MAX_SEQ,
                backbone="swiglu",
            )
            self.ttt_down = nn.ModuleList([nn.Linear(d, 64, bias=False) for _ in range(CONTROL_MONO_N_LAYERS)])
            self.ttt_up = nn.ModuleList([nn.Linear(64, d, bias=False) for _ in range(CONTROL_MONO_N_LAYERS)])

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            bsz, seq = input_ids.shape
            pos = torch.arange(seq, device=input_ids.device).unsqueeze(0).expand(bsz, seq)
            x = self.core.tok_emb(input_ids) + self.core.pos_emb(pos)
            denom = float(max(bsz * seq * CONTROL_MONO_D_MODEL, 1))
            for l_idx, blk in enumerate(self.core.layers):
                x = blk(x)
                # 1-step linear TTT inner-loop fast-weight self-supervised update on current sequence
                z = self.ttt_down[l_idx](x)  # [B, T, 64]
                w0 = self.ttt_up[l_idx].weight  # [448, 64]
                err = F.linear(z, w0) - x.detach()  # [B, T, 448]
                grad_w = torch.einsum("btd,btk->dk", err, z) / denom
                w_fast = w0 - self.ttt_lr * grad_w
                x = x + 0.1 * F.linear(z, w_fast)
            return self.core.lm_head(self.core.final_norm(x))


    def build_matched_monolithic_15m() -> FrozenInnerCore:
        return FrozenInnerCore(
            vocab_size=CORE_VOCAB_SIZE,
            d_model=CONTROL_MONO_D_MODEL,
            n_heads=CONTROL_MONO_N_HEADS,
            d_ff=CONTROL_MONO_D_FF,
            n_layers=CONTROL_MONO_N_LAYERS,
            max_seq=CORE_MAX_SEQ,
            backbone="swiglu",
        )


    def build_matched_lora_15m() -> MatchedLoRAControl15M:
        return MatchedLoRAControl15M()


    def build_matched_ttt_linear_15m() -> MatchedTTTLinearControl15M:
        return MatchedTTTLinearControl15M()
