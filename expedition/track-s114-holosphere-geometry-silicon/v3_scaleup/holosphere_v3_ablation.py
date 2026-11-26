#!/usr/bin/env python3
"""Slot-6 Flagship: HoloSphere-V3 Zero-Embedding T=8192 (15M -> 50M) 4-Row Ablation Harness.

Implements the exact 4-row CS-08 (<= 0.5% non-embedding parameter parity) ablation matrix
at BOTH 15M (D=512, H=16, L=6) and 50M (D=768, H=24, L=10) scales, designed to plug directly
into Track S117's TORCH_LIBRARY(holosphere_s117) torch.compile(fullgraph=True) operator:

  - Row 0 (RoPE-nGPT):
      Dense hyperspherical token embedding + RoPE-2D nGPT causal attention + SwiGLU FFN.
  - Row 1 (+ CayleySU2):
      Dense hyperspherical token embedding + trig-free rational Cayley SU(2) covariant
      Q/K/V/O holonomy (r_max=1.5) + CS-08-matched SwiGLU FFN.
  - Row 2 (+ Step-0 SiliquantA16BlockH4STE + int8 Error-Feedback Momentum):
      Row 1 with Step-0 Extended Hamming [16,11,4] Block-H4 INT4/IMMA QAT (0.5 * scale
      exact hardware match from track-s116/s116_a16_hamming_ste.py) across every block linear
      projection + W10-OBS-54 / OBS-ORDA-15 int8 momentum + lattice error-feedback optimizer.
  - Row 3 (HoloSphere-V3 Unified CellOp):
      * Zero-VRAM H_256 x bent4 orthogonal byte injection (0 embedding parameters, 0/2048
        constant warps, bit-exact vectorized XOR-fold match to s117_sm86::h256_bent4_byte_inject_s8)
      * Step-0 SiliquantA16BlockH4STE across all block projections (in_features % 32 == 0)
      * CayleySU2 + S_fast Chunk32 Woodbury layer wired directly to
        track-s117/s117_track_a_custom_op.py::chunk32_holosphere_layer (holosphere_s117::chunk32_fwd)
      * HardFMNMX 23-bit finite Gumbel (W10-OBS-56, strictly finite in [-2.811541, +16.635532])
        + Relational Macro Holonomy V_ring (Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger left-action
        with exact S^3 tangent-space Cayley-STE gradient projection, W10-OBS-60).

Pure-stdlib mode (--budget-json):
  Runs under stock /usr/bin/python3 -I with zero third-party imports, verifying:
    - Exact analytical non-embedding parameter parity (<= 0.5%) across Rows 0-3 at 15M & 50M
    - Exact 8 GiB RTX 3080 (GA104M) T=8192 VRAM budget (< 6.5 GiB peak) via Chunk32 Woodbury
    - Exhaustive H_256 x bent4 orthogonality & 0/2048 constant warps
    - Exact 23-bit finite Gumbel boundary extrema (u32=0 and u32=0xFFFFFFFF).

PyTorch CPU smoke mode (--smoke-cpu --json):
  Runs strictly on CPU (CUDA_VISIBLE_DEVICES=""), instantiating ALL 4 rows at micro (D=256),
  verifying actual instantiated nn.Module param parity at 15M and 50M (meta/exact count),
  running 2-step forward+backward with A16Int8ErrorFeedbackAdamW, verifying Relational V_ring
  left-action closure & S^3 tangent projection, and tracing Row 3's Chunk32 operator under
  torch.compile(fullgraph=True, backend="aot_eager")!

Zero bare asserts; zero acos/arccos calls; zero /home/ leaks; zero repo weights.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

VOCAB_SIZE = 260  # 256 UTF-8 bytes + BOS(256), EOS(257), PAD(258), MASK(259)
GA104M_VRAM_MIB = 8192.0
PEAK_VRAM_CEILING_MIB = 6656.0  # 6.5 GiB strict safety ceiling on 8 GiB RTX 3080
CS08_MAX_DIFF_PCT = 0.5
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
# 1. Pure-Stdlib Exact Mathematical Oracles (H_256 x bent4, 23-bit Gumbel, CS-08, VRAM)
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
    """Exact closed-form parameter count breakdown for Rows 0-3 (matches nn.Module 100%)."""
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
    # Row 0: W_q,W_k,W_v,W_o (4*d^2) + SwiGLU (3*d*d_ff_0) + (alpha_attn, alpha_mlp, s_qk) (3*d)
    r0_blocks = L * (4 * d * d + 3 * d * spec.d_ff_row0 + 3 * d)
    # Row 1 & Row 2: Row 0 + W_omega (d -> 3*(d//4)) + omega_scale (d//4), d_ff adjusted by d//4
    r12_blocks = L * (4 * d * d + d * (3 * (d // 4)) + (d // 4) + 3 * d * spec.d_ff_row12 + 3 * d)
    # Row 3 (Unified CellOp):
    r3_non_ffn = d * (3 * (d // 4)) + (d // 4) + (h * 32 * 32) + 4 * d * d + d * (3 * h) + 3 * d
    r3_blocks = sum(r3_non_ffn + 3 * d * df for df in r3_sched)

    out: Dict[str, Dict[str, Any]] = {}
    ref_non_emb = r0_blocks + lm_head + logit_scale
    for name, emb_p, blocks_p, dff in (
        (ROW_NAMES[0], tok_emb, r0_blocks, spec.d_ff_row0),
        (ROW_NAMES[1], tok_emb, r12_blocks, spec.d_ff_row12),
        (ROW_NAMES[2], tok_emb, r12_blocks, spec.d_ff_row12),
        (ROW_NAMES[3], 0, r3_blocks, list(r3_sched) if len(set(r3_sched)) > 1 else r3_sched[0]),
    ):
        non_emb = blocks_p + lm_head + logit_scale
        diff_pct = 100.0 * (non_emb - ref_non_emb) / float(ref_non_emb)
        out[name] = {
            "d_ff": dff,
            "input_embedding_params": emb_p,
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
    d_model_override: Optional[int] = None,
    n_layers_override: Optional[int] = None,
    non_emb_params_override: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact byte-level RTX 3080 (8 GiB GA104M) peak VRAM budget for T=8192 training & inference."""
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

    # 1. Naive unchunked per-token state storage vs Chunk32 Woodbury checkpointing (matching Track S117 formula)
    naive_sfast_b = batch_size * n_layers * seq_len * n_heads * 32 * 32 * 2
    naive_u_b = batch_size * n_layers * seq_len * n_spinors * 4 * 4
    naive_act_b = batch_size * n_layers * seq_len * d_model * 2 * 6
    naive_total_b = naive_sfast_b + naive_u_b + naive_act_b

    chunk_sfast_b = batch_size * n_layers * n_chunks * n_heads * 32 * 32 * 2
    chunk_u_b = batch_size * n_layers * n_chunks * n_spinors * 4 * 4
    chunk_act_b = batch_size * n_layers * seq_len * (d_model + n_heads * 2)  # int8 x + fp16 head scales
    chunk_total_b = chunk_sfast_b + chunk_u_b + chunk_act_b

    # 2. Row 3 Model, Gradients, Optimizer (int8 EF-AdamW vs FP32 AdamW)
    master_fp32_b = r3_params * 4
    a16_packed_b = int(r3_params * 0.5625)  # 4-bit nibbles + fp16 scale per 32 weights
    grad_bf16_b = r3_params * 2
    # int8 EF-AdamW: int8 m (1 B) + fp16 m_scale/32 (0.0625 B) + fp16 v (2 B) + int8 lattice EF (1.0625 B) = 4.125 B
    opt_int8_ef_b = int(r3_params * 4.125)
    opt_fp32_adamw_b = r3_params * 8
    embed_table_row3_b = 0  # H_256 x bent4 zero-VRAM byte injection!
    embed_table_row0_b = VOCAB_SIZE * d_model * 4

    # 3. Active FFN & Chunk32 Workspace + Chunked Cross-Entropy Logit Buffer
    ffn_per_layer_b = batch_size * seq_len * (3 * d_ff_r3 + 4 * d_model) * 2  # BF16
    active_ffn_b = ffn_per_layer_b if grad_checkpoint_ffn else (n_layers * ffn_per_layer_b)
    chunk32_scratch_b = batch_size * chunk_size * (d_model * 8) * 4  # FP32 active chunk scratch
    v_ring_b = batch_size * n_layers * n_heads * 8 * (4 * 4 + 32 * 2)  # Delta U (FP32) + K_ring (FP16)
    ce_chunk_logits_b = batch_size * 256 * VOCAB_SIZE * 4  # 256-token chunked FP32 CE logits

    # 4. CUDA context + caching allocator reserve + 15% fragmentation buffer on dynamic tensors
    cuda_context_b = 512 * 1024 * 1024
    dynamic_b = chunk_total_b + active_ffn_b + chunk32_scratch_b + v_ring_b + ce_chunk_logits_b
    frag_margin_b = int(0.15 * dynamic_b)

    total_int8_ef_b = (
        master_fp32_b + a16_packed_b + grad_bf16_b + opt_int8_ef_b + embed_table_row3_b + dynamic_b + frag_margin_b + cuda_context_b
    )
    total_fp32_opt_b = (
        master_fp32_b + a16_packed_b + grad_bf16_b + opt_fp32_adamw_b + embed_table_row3_b + dynamic_b + frag_margin_b + cuda_context_b
    )

    # 5. Inference state comparison at T=8192 (O(T) RoPE KV cache vs O(1) HoloSphere-V3 state)
    row0_kv_cache_b = 2 * n_layers * batch_size * seq_len * d_model * 2  # BF16 K,V
    row3_o1_state_b = (
        n_layers * batch_size * n_heads * 32 * 32 * 2  # S_fast FP16
        + n_layers * batch_size * n_spinors * 4 * 4    # U holonomy FP32
        + v_ring_b                                     # V_ring macro holonomies
    )
    row0_dense_attn_1layer_b = batch_size * n_heads * seq_len * seq_len * 2

    return {
        "scale": scale_name,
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
        "active_ffn_and_scratch_mib": round((active_ffn_b + chunk32_scratch_b + v_ring_b + ce_chunk_logits_b) / mib, 2),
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
    """Deterministic pure-stdlib CS-08 parity + GA104M VRAM budget + H_256/Gumbel certificate."""
    h256_check = verify_h256_bent4_zero_const_warps_stdlib()
    gumbel_check = verify_gumbel_23bit_bounds_stdlib()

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
        "15M_B4_T8192": estimate_v3_vram_budget(scale_name="15M", batch_size=4, seq_len=8192, chunk_size=32),
        "S117_ref_D512_L12_B4_T8192": estimate_v3_vram_budget(
            scale_name="S117_ref", batch_size=4, seq_len=8192, chunk_size=32, d_model_override=512, n_layers_override=12
        ),
        "50M_B2_T8192": estimate_v3_vram_budget(scale_name="50M", batch_size=2, seq_len=8192, chunk_size=32),
        "50M_B1_T8192": estimate_v3_vram_budget(scale_name="50M", batch_size=1, seq_len=8192, chunk_size=32),
    }
    for k, b in vram_budgets.items():
        require_ok(b["fits_under_6_5_gib_int8_ef"], "VRAM_OVER_6_5_GIB", f"{k}: {b['peak_vram_int8_ef_gib']} GiB")

    payload: Dict[str, Any] = {
        "schema": "holosphere.v3_scaleup.budget_and_cs08.v1",
        "ga104m_vram_mib": GA104M_VRAM_MIB,
        "peak_ceiling_mib": PEAK_VRAM_CEILING_MIB,
        "passed": True,
        "h256_bent4_verification": h256_check,
        "gumbel_23bit_verification": gumbel_check,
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
    """Construct all PyTorch modules & optimizer for Rows 0-3 cleanly."""
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    LinearA16 = s116_a16.LinearA16BlockH4STE
    SiliquantA16 = s116_a16.SiliquantA16BlockH4STE

    def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
        return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)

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
        w2 = (w * w).sum(dim=-1, keepdim=True)
        inv = 1.0 / (1.0 + w2)
        return torch.cat(((1.0 - w2) * inv, 2.0 * w * inv), dim=-1)

    def bounded_omega(raw_w: torch.Tensor, r_max: float = 1.5) -> torch.Tensor:
        """Exact rational saturation (zero trig/tanh) keeping ||w|| <= r_max."""
        n2 = (raw_w * raw_w).sum(dim=-1, keepdim=True)
        return raw_w * (r_max * torch.rsqrt(r_max * r_max + n2))

    def su2_prefix_left_action(du: torch.Tensor) -> torch.Tensor:
        """Causal parallel Blelloch-style left-action prefix product U_t = du_t * ... * du_0 on dim=1."""
        seq_len = du.shape[1]
        cur = du
        step = 1
        while step < seq_len:
            prev = cur[:, :-step]
            nxt = cur[:, step:]
            prod = quat_mul(nxt, prev)
            prod = safe_unit_norm(prod, dim=-1, eps=1e-12)
            cur = torch.cat((cur[:, :step], prod), dim=1)
            step *= 2
        return cur

    def h256_bent4_inject_zero_vram(byte_ids: torch.Tensor, d_model: int) -> torch.Tensor:
        """Zero-parameter, zero-table-VRAM, torch.compile(fullgraph=True)-safe H_256 x bent4 injection.

        Bit-exact match to s117_sm86::h256_bent4_byte_inject_s8 on bank 0 (d=0..255) and bank 1
        negated (matching s117_track_a_custom_op.h256_bent4_embed_torch(d_model=512)), plus an
        exact orthogonal bank 2 for D=768. Each 32-lane warp slice has exact unit norm on S^{31}.
        """
        require_ok(d_model % 256 == 0 and d_model > 0, "BAD_H256_D", f"d_model={d_model}")
        dev = byte_ids.device
        d_idx = torch.arange(256, dtype=torch.int64, device=dev)
        lane = d_idx & 31
        db = d_idx ^ ((lane & 7) << 5)
        b4_raw = (lane & 3) & ((lane >> 2) & 3)
        bent4 = (b4_raw ^ (b4_raw >> 1)) & 1  # exact 2-bit popcount parity

        inv_sqrt32 = 1.0 / math.sqrt(32.0)
        b_u8 = (byte_ids.to(torch.int64) & 0xFF).unsqueeze(-1)  # [..., 1]
        special_tag = ((byte_ids.to(torch.int64) >> 8) & 3).unsqueeze(-1)  # 0 for 0..255, 1 for 256..259

        def _bank_eval(b_eff: torch.Tensor, sign_mult: float) -> torch.Tensor:
            v = b_eff & db
            v = v ^ (v >> 4)
            v = v ^ (v >> 2)
            v = v ^ (v >> 1)
            # Flip alternating warps cleanly for special tokens >= 256 so they stay orthogonal to bytes 0..3
            sp_flip = (special_tag & ((d_idx >> 5) & 1))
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
                # Cyclic XOR mask 0xA5 preserves exact H_256 bijection & 0/2048 constant warps!
                banks.append(_bank_eval(b_u8 ^ (0xA5 * (bk - 1) & 0xFF), 1.0))
        return torch.cat(banks, dim=-1)

    def gumbel_23bit_finite_torch(shape: Tuple[int, ...], *, device: torch.device, seed: int) -> torch.Tensor:
        """W10-OBS-56 branchless 23-bit finite Gumbel in [-2.811541, +16.635532] with seeded RNG."""
        gen = torch.Generator(device="cpu").manual_seed(int(seed) & 0x7FFFFFFF)
        u32 = torch.randint(0, 1 << 32, shape, generator=gen, dtype=torch.int64).to(device=device)
        u = ((u32 >> 9).to(torch.float64) + 0.5) * (2.0 ** -23)
        g = -torch.log(-torch.log(u))
        return g.to(torch.float32)

    class HardFMNMXTangentCayleySTE(torch.autograd.Function):
        """Hard argmax forward over V_ring relational macro holonomies Delta U_{L_k} in SU(2),
        with exact S^3 tangent-space projected Cayley-STE backward:
            g_tan = g - <g, Delta U_{tau*}>_4 * Delta U_{tau*} in T_{Delta U_{tau*}} S^3.
        """

        @staticmethod
        def forward(
            ctx: Any,
            scores: torch.Tensor,       # [..., M]
            v_ring: torch.Tensor,       # [..., M, 8, 4] unit quaternions Delta U_{L_k}
            beta: float,
        ) -> torch.Tensor:
            idx = scores.argmax(dim=-1)  # [...]
            m_slots = scores.shape[-1]
            onehot = F.one_hot(idx, num_classes=m_slots).to(v_ring.dtype)
            selected = (onehot.unsqueeze(-1).unsqueeze(-1) * v_ring).sum(dim=-3)  # [..., 8, 4]
            selected = safe_unit_norm(selected, dim=-1, eps=1e-12)
            probs = torch.softmax(scores.float() * float(beta), dim=-1).to(v_ring.dtype)
            ctx.save_for_backward(probs, v_ring, selected, onehot)
            ctx.beta = float(beta)
            return selected

        @staticmethod
        def backward(ctx: Any, grad_out: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, None]:
            probs, v_ring, selected, onehot = ctx.saved_tensors
            # Project grad_out strictly onto T_{selected} S^3 so <g_tan, selected>_4 == 0 identically!
            radial = (grad_out * selected).sum(dim=-1, keepdim=True)
            g_tan = grad_out - radial * selected  # [..., 8, 4]

            # Exact softmax-surrogate gradient wrt scores: dL/ds_m = beta * p_m * (d_m - sum_j p_j d_j)
            slot_dots = (v_ring * g_tan.unsqueeze(-3)).sum(dim=(-1, -2))  # [..., M]
            mean_dot = (probs * slot_dots).sum(dim=-1, keepdim=True)
            grad_scores = float(ctx.beta) * probs * (slot_dots - mean_dot)

            # Tangent-projected straight-through gradient into selected V_ring slot
            grad_v_ring = onehot.unsqueeze(-1).unsqueeze(-1) * g_tan.unsqueeze(-3)
            return grad_scores, grad_v_ring, None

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
        # x: [B, H, T, Dh], cos/sin: [1, 1, T, Dh/2]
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

            # nGPT hyperspherical QK norm
            sqk = self.s_qk.view(1, 1, self.n_heads, self.head_dim)
            q = safe_unit_norm(q, dim=-1, eps=1e-6) * sqk
            k = safe_unit_norm(k, dim=-1, eps=1e-6) * sqk

            if self.use_cayley_su2 and self.w_omega is not None:
                raw_w = self.w_omega(x).view(bsz, seq_len, d // 4, 3)
                w = bounded_omega(raw_w * self.omega_scale.view(1, 1, d // 4, 1), r_max=1.5)
                du = cayley_su2(w.float())
                u = su2_prefix_left_action(du).to(x.dtype)  # [B, T, d//4, 4]
                u_h = u.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)
                q = quat_mul(u_h, q.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(q)
                k = quat_mul(u_h, k.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(k)
                v = quat_mul(u_h, v.view(bsz, seq_len, self.n_heads, self.head_dim // 4, 4)).reshape_as(v)
                q_t = q.transpose(1, 2)
                k_t = k.transpose(1, 2)
                v_t = v.transpose(1, 2)
                attn_out = F.scaled_dot_product_attention(q_t, k_t, v_t, is_causal=True).transpose(1, 2)
                # Exact covariant untransport conj(U_t) * O_t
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
        """Row 3 (HoloSphere-V3 Unified CellOp):
          1. Step-0 SiliquantA16BlockH4STE linear projections (in_features % 32 == 0).
          2. CayleySU2 + S_fast Chunk32 Woodbury wired directly to
             s117_track_a_custom_op.chunk32_holosphere_layer (holosphere_s117::chunk32_fwd).
          3. HardFMNMX 23-bit finite Gumbel + Relational Macro Holonomy V_ring:
             stores relative macro holonomies Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger
             and left-multiplies retrieved Delta U_{L_k} onto active spinors with
             exact S^3 tangent-space Cayley-STE backward!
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

        def _relational_v_ring_readout(
            self,
            x: torch.Tensor,       # [B, T, D]
            w_su2: torch.Tensor,   # [B, T, H, 8, 3]
            *,
            gumbel_temp: float,
            step_seed: int,
        ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
            """Build causal relational macro holonomies Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger
            into M=8 V_ring slots and retrieve via HardFMNMX + 23-bit finite Gumbel + S^3 Cayley-STE.
            """
            bsz, seq_len, d = x.shape
            h = self.n_heads
            m = self.v_ring_slots

            # Cumulative causal left-action holonomy path U_t = du_t * ... * du_0
            du = cayley_su2(w_su2.float())  # [B, T, H, 8, 4]
            u_path = su2_prefix_left_action(du.reshape(bsz, seq_len, h * 8, 4)).reshape(bsz, seq_len, h, 8, 4)

            # Partition sequence into M causal macro segments to populate relational V_ring slots:
            # Slot k stores exact relative macro holonomy Delta U_{L_k} = U_{tau_1(k)} * U_{tau_0(k)}^dagger!
            seg_len = max(1, seq_len // m)
            k_proj = safe_unit_norm(self.w_k_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            q_proj = safe_unit_norm(self.w_q_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            ctrl = torch.sigmoid(self.w_ring_ctrl(x).view(bsz, seq_len, h, 3))
            write_gate = ctrl[..., 0]   # [B, T, H]
            close_gate = ctrl[..., 1]   # [B, T, H]
            recall_gate = ctrl[..., 2]  # [B, T, H]

            k_slots: List[torch.Tensor] = []
            du_slots: List[torch.Tensor] = []
            id_q = torch.zeros((bsz, h, 8, 4), dtype=torch.float32, device=x.device)
            id_q[..., 0] = 1.0

            for k_idx in range(m):
                tau_0 = min(k_idx * seg_len, seq_len - 1)
                tau_1 = min((k_idx + 1) * seg_len - 1, seq_len - 1)
                u_0 = u_path[:, tau_0]  # [B, H, 8, 4]
                u_1 = u_path[:, tau_1]  # [B, H, 8, 4]
                # Exact left-action relational macro holonomy: Delta U_{L_k} = U_{tau_1} * U_{tau_0}^dagger
                delta_u = safe_unit_norm(quat_mul(u_1, quat_conj(u_0)), dim=-1, eps=1e-12)
                # Gate-blended geodesic interpolation between identity and Delta U_{L_k}
                g_slot = (write_gate[:, tau_0] * close_gate[:, tau_1]).unsqueeze(-1).unsqueeze(-1).float()
                delta_u_gated = safe_unit_norm((1.0 - g_slot) * id_q + g_slot * delta_u, dim=-1, eps=1e-12)
                k_slots.append(k_proj[:, tau_1])  # [B, H, 32]
                du_slots.append(delta_u_gated)    # [B, H, 8, 4]

            k_ring = torch.stack(k_slots, dim=2)    # [B, H, M, 32]
            v_ring = torch.stack(du_slots, dim=2)   # [B, H, M, 8, 4]

            # Causal slot mask: token t may only retrieve slots closed strictly at or before t (tau_1 <= t)
            t_pos = torch.arange(seq_len, device=x.device).unsqueeze(1)  # [T, 1]
            slot_end = torch.tensor(
                [min((k_idx + 1) * seg_len - 1, seq_len - 1) for k_idx in range(m)],
                device=x.device,
                dtype=torch.long,
            ).unsqueeze(0)  # [1, M]
            # Always keep slot 0 visible so at least 1 slot is finite for t < seg_len
            causal_ok = (slot_end <= t_pos) | (torch.arange(m, device=x.device).unsqueeze(0) == 0)

            # Scores: [B, T, H, M]
            scores = torch.einsum("bthd,bhmd->bthm", q_proj.float(), k_ring.float()) * (1.0 / math.sqrt(32.0))
            if gumbel_temp > 0.0:
                g_noise = gumbel_23bit_finite_torch(tuple(scores.shape), device=x.device, seed=step_seed)
                scores = scores + float(gumbel_temp) * g_noise
            scores = scores.masked_fill(~causal_ok.unsqueeze(0).unsqueeze(2), -1e4)

            v_ring_exp = v_ring.unsqueeze(1).expand(bsz, seq_len, h, m, 8, 4)
            delta_u_sel = HardFMNMXTangentCayleySTE.apply(scores, v_ring_exp, 4.0)  # [B, T, H, 8, 4]

            # Left-action application: U_eff_t = Delta U_{L_k} * U_t, rotating local spinors covariantly
            u_eff = safe_unit_norm(quat_mul(delta_u_sel, u_path), dim=-1, eps=1e-12)
            x_spin = x.float().view(bsz, seq_len, h, 8, 4)
            x_rot = quat_mul(delta_u_sel, x_spin).reshape(bsz, seq_len, d).to(x.dtype)
            mem_out = self.w_mem_out(x_rot) * recall_gate.unsqueeze(-1).expand(bsz, seq_len, h, 32).reshape(bsz, seq_len, d)
            return safe_unit_norm(mem_out, dim=-1, eps=1e-6), {
                "v_ring": v_ring,
                "u_path": u_path,
                "u_eff": u_eff,
                "delta_u_sel": delta_u_sel,
            }

        def forward(
            self,
            x: torch.Tensor,
            *,
            gumbel_temp: float = 0.0,
            step_seed: int = 42,
        ) -> Tuple[torch.Tensor, Dict[str, Any]]:
            bsz, seq_len, d = x.shape
            h = self.n_heads
            require_ok(seq_len % self.chunk_size == 0, "SEQ_DIV_CHUNK32", f"T={seq_len} must be divisible by {self.chunk_size}")

            # 1. Bounded rational SU(2) angular velocities w_su2: [B, T, H, 8, 3]
            raw_w = self.w_omega(x).view(bsz, seq_len, d // 4, 3)
            w_su2 = bounded_omega(raw_w * self.omega_scale.view(1, 1, d // 4, 1), r_max=1.5).view(bsz, seq_len, h, 8, 3)

            # 2. Direct call to Track S117 TORCH_LIBRARY(holosphere_s117) Chunk32 Woodbury op!
            s_0 = torch.zeros((bsz, h, 32, 32), dtype=x.dtype, device=x.device)
            u_0 = torch.zeros((bsz, h, 8, 4), dtype=x.dtype, device=x.device)
            u_0[..., 0] = 1.0
            y_cell, s_end, u_end = s117_op.chunk32_holosphere_layer(
                x,
                w_su2,
                self.w_q_fast.to(x.dtype),
                s_0,
                u_0,
                cayley_t=0.25,
                gamma=0.90,
                eta=0.15,
                eps=1e-6,
                chunk_size=self.chunk_size,
                use_choice_b=True,
            )
            h_cell = safe_unit_norm(self.w_cell_out(y_cell), dim=-1, eps=1e-6)
            x = safe_unit_norm(x + self.alpha_cell.abs() * (h_cell - x), dim=-1, eps=1e-6)

            # 3. HardFMNMX 23-bit Gumbel + Relational Delta U_{L_k} V_ring readout
            h_ring, ring_aux = self._relational_v_ring_readout(x, w_su2, gumbel_temp=gumbel_temp, step_seed=step_seed)
            x = safe_unit_norm(x + self.alpha_ring.abs() * (h_ring - x), dim=-1, eps=1e-6)

            # 4. Step-0 A16 SwiGLU FFN on hypersphere
            h_mlp = safe_unit_norm(self.ffn(x), dim=-1, eps=1e-6)
            x = safe_unit_norm(x + self.alpha_mlp.abs() * (h_mlp - x), dim=-1, eps=1e-6)
            return x, {"s_end": s_end, "u_end": u_end, "ring_aux": ring_aux}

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
                self.tok_emb: Optional[nn.Embedding] = None  # ZERO learnable embedding parameters!
            else:
                self.tok_emb = nn.Embedding(spec.vocab_size, spec.d_model)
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
            tot_p = int(sum(p.numel() for p in self.parameters()))
            return {
                "input_embedding_params": emb_p,
                "non_embedding_params": tot_p - emb_p,
                "total_params": tot_p,
            }

        def forward(
            self,
            byte_ids: torch.Tensor,
            *,
            gumbel_temp: float = 0.0,
            step_seed: int = 42,
        ) -> Tuple[torch.Tensor, Dict[str, Any]]:
            if self.tok_emb is None:
                x = h256_bent4_inject_zero_vram(byte_ids, self.d_model)
            else:
                x = safe_unit_norm(self.tok_emb(byte_ids), dim=-1, eps=1e-6)

            aux: Dict[str, Any] = {}
            if self.row_name == ROW_NAMES[3]:
                for i, blk in enumerate(self.blocks):
                    x, b_aux = blk(x, gumbel_temp=gumbel_temp, step_seed=step_seed + i * 31)
                    if i == len(self.blocks) - 1:
                        aux = b_aux
            else:
                rope_cos, rope_sin = self._rope_tables(byte_ids.shape[1], x.device, x.dtype)
                for blk in self.blocks:
                    x = blk(x, rope_cos, rope_sin)

            x_unit = safe_unit_norm(x, dim=-1, eps=1e-6)
            logits = self.lm_head(x_unit) * (self.logit_scale.to(x_unit.dtype) / math.sqrt(float(self.d_model)))
            return logits, aux

    class A16Int8ErrorFeedbackAdamW:
        """W10-OBS-54 / OBS-ORDA-15 int8-momentum + [16,11,4] lattice error-feedback optimizer.

        Stores first moment m in blockwise int8 + fp16 per-32 scale (3.75x compression vs FP32),
        second moment v in fp16, and accumulates the Extended Hamming A_16 quantization residual
        r_t = w_fp - Quant_{A_16}(w_fp) into an error-feedback buffer before stepping so parity-
        nibble snaps remain unbiased across training steps.
        """

        def __init__(
            self,
            model: nn.Module,
            *,
            lr: float = 1e-3,
            betas: Tuple[float, float] = (0.9, 0.95),
            eps: float = 1e-8,
            weight_decay: float = 0.01,
            ef_decay: float = 0.25,
        ) -> None:
            self.model = model
            self.lr = float(lr)
            self.beta1 = float(betas[0])
            self.beta2 = float(betas[1])
            self.eps = float(eps)
            self.weight_decay = float(weight_decay)
            self.ef_decay = float(ef_decay)
            self.step_count = 0
            self.a16_weight_ids = {
                id(m.weight) for m in model.modules() if isinstance(m, LinearA16)
            }
            self.state: Dict[int, Dict[str, torch.Tensor]] = {}

        @staticmethod
        def _quantize_int8_blk32(t: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
            flat = t.float().reshape(-1)
            pad = (-flat.numel()) % 32
            if pad > 0:
                flat = F.pad(flat, (0, pad))
            blks = flat.view(-1, 32)
            scale = (blks.abs().amax(dim=-1, keepdim=True) / 127.0).clamp_min(1e-7).to(torch.float16)
            q = torch.clamp(torch.round(blks / scale.float()), -127.0, 127.0).to(torch.int8)
            return q, scale.squeeze(-1)

        @staticmethod
        def _dequantize_int8_blk32(q: torch.Tensor, scale: torch.Tensor, orig_shape: Tuple[int, ...]) -> torch.Tensor:
            n = 1
            for s in orig_shape:
                n *= s
            vals = (q.float() * scale.float().unsqueeze(-1)).reshape(-1)[:n]
            return vals.view(orig_shape)

        def zero_grad(self) -> None:
            for p in self.model.parameters():
                p.grad = None

        @torch.no_grad()
        def step(self) -> Dict[str, float]:
            self.step_count += 1
            bc1 = 1.0 - self.beta1 ** self.step_count
            bc2 = 1.0 - self.beta2 ** self.step_count
            max_ef_norm = 0.0
            a16_tensors_updated = 0

            for p in self.model.parameters():
                if p.grad is None:
                    continue
                g = p.grad.float()
                pid = id(p)
                st = self.state.get(pid)
                if st is None:
                    m_q, m_s = self._quantize_int8_blk32(torch.zeros_like(g))
                    v_h = torch.zeros_like(g, dtype=torch.float16)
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
                    # Decoupled weight decay + AdamW step + lattice error-feedback compensation
                    p_cand = p.float() * (1.0 - self.lr * self.weight_decay) - self.lr * update + self.ef_decay * ef_prev
                    w_q = SiliquantA16.apply(p_cand).float()
                    ef_new = p_cand - w_q
                    max_ef_norm = max(max_ef_norm, float(ef_new.abs().max().item()))
                    st["ef_q"], st["ef_s"] = self._quantize_int8_blk32(ef_new)
                    p.copy_(p_cand.to(p.dtype))
                    a16_tensors_updated += 1
                else:
                    p.mul_(1.0 - self.lr * self.weight_decay)
                    p.add_((-self.lr * update).to(p.dtype))

                st["m_q"], st["m_s"] = self._quantize_int8_blk32(m)
                st["v"] = v.clamp(max=65000.0).to(torch.float16)

            return {
                "step": float(self.step_count),
                "a16_tensors_updated": float(a16_tensors_updated),
                "max_lattice_ef_abs": round(max_ef_norm, 6),
            }

    return {
        "HoloSphereV3RowLM": HoloSphereV3RowLM,
        "A16Int8ErrorFeedbackAdamW": A16Int8ErrorFeedbackAdamW,
        "HardFMNMXTangentCayleySTE": HardFMNMXTangentCayleySTE,
        "h256_bent4_inject_zero_vram": h256_bent4_inject_zero_vram,
        "gumbel_23bit_finite_torch": gumbel_23bit_finite_torch,
        "quat_mul": quat_mul,
        "quat_conj": quat_conj,
        "cayley_su2": cayley_su2,
        "safe_unit_norm": safe_unit_norm,
    }


def run_cpu_smoke_and_compile_check() -> Dict[str, Any]:
    """Strict CPU-only verification of all 4 rows, exact 15M/50M CS-08 parity, V_ring algebra,
    int8 error-feedback step, and torch.compile(fullgraph=True) trace on Chunk32 Woodbury."""
    torch, s116_a16, s117_op = _import_torch_stack()
    import torch.nn.functional as F  # type: ignore[import-not-found]

    torch.set_num_threads(1)
    torch.manual_seed(11703)
    comps = _build_torch_components(torch, s116_a16, s117_op)
    RowLM = comps["HoloSphereV3RowLM"]
    EFAdamW = comps["A16Int8ErrorFeedbackAdamW"]
    h256_inj = comps["h256_bent4_inject_zero_vram"]
    q_mul = comps["quat_mul"]
    q_conj = comps["quat_conj"]
    s_norm = comps["safe_unit_norm"]
    HardFMNMX = comps["HardFMNMXTangentCayleySTE"]

    budget_report = build_stdlib_budget_report()

    # 1. Verify bit-exact match of vectorized h256_bent4_inject_zero_vram against S117 scalar & torch refs
    all_bytes = torch.arange(256, dtype=torch.long)
    inj_256 = h256_inj(all_bytes, 256)
    ref_256 = s117_op.h256_bent4_embed_torch(all_bytes, d_model=256)
    err_256 = float((inj_256 - ref_256).abs().max().item())
    inj_512 = h256_inj(all_bytes, 512)
    ref_512 = s117_op.h256_bent4_embed_torch(all_bytes, d_model=512)
    err_512 = float((inj_512 - ref_512).abs().max().item())
    inj_768 = h256_inj(all_bytes, 768)
    gram_768 = inj_768 @ inj_768.T
    err_768_ortho = float((gram_768 - torch.eye(256) * 24.0).abs().max().item())
    require_ok(err_256 < 1e-6 and err_512 < 1e-6, "H256_VECTOR_MISMATCH", f"e256={err_256} e512={err_512}")
    require_ok(err_768_ortho < 1e-4, "H256_768_ORTHO", f"err={err_768_ortho}")

    # 2. Verify exact real CPU-instantiated nn.Module param counts match analytical formulas at micro_cpu, 15M, and 50M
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
        }

    # 3. Verify Relational Macro Holonomy V_ring left-action closure & S^3 tangent-projection orthogonality
    gen = torch.Generator(device="cpu").manual_seed(777)
    u0 = s_norm(torch.randn((2, 4, 8, 4), generator=gen), dim=-1, eps=1e-12)
    u1 = s_norm(torch.randn((2, 4, 8, 4), generator=gen), dim=-1, eps=1e-12)
    delta_u = s_norm(q_mul(u1, q_conj(u0)), dim=-1, eps=1e-12)
    recon_u1 = q_mul(delta_u, u0)
    vring_closure_err = float((recon_u1 - u1).abs().max().item())
    require_ok(vring_closure_err < 1e-6, "VRING_CLOSURE_FAIL", f"err={vring_closure_err}")

    scores_t = torch.randn((2, 4, 8), generator=gen, requires_grad=True)
    vr_t = s_norm(torch.randn((2, 4, 8, 8, 4), generator=gen), dim=-1, eps=1e-12).detach().requires_grad_(True)
    sel_q = HardFMNMX.apply(scores_t, vr_t, 4.0)
    g_ext = torch.randn_like(sel_q)
    sel_q.backward(g_ext)
    # Check grad on winning slot is strictly orthogonal to sel_q (lies in T_{sel_q} S^3)!
    win_idx = scores_t.detach().argmax(dim=-1)
    win_oh = F.one_hot(win_idx, num_classes=8).to(vr_t.dtype).unsqueeze(-1).unsqueeze(-1)
    win_grad = (vr_t.grad * win_oh).sum(dim=-3)
    tangent_orth_err = float((win_grad * sel_q.detach()).sum(dim=-1).abs().max().item())
    require_ok(tangent_orth_err < 1e-6, "VRING_TANGENT_ORTH_FAIL", f"err={tangent_orth_err}")

    # 4. Run real 2-step CPU forward+backward smoke on ALL 4 ROWS at micro_cpu (D=256, H=8, L=2, T=64)
    micro_spec = SCALE_SPECS["micro_cpu"]
    gen_x = torch.Generator(device="cpu").manual_seed(11704)
    seq = torch.randint(0, 256, (2, 65), generator=gen_x, dtype=torch.long)
    bx, by = seq[:, :-1], seq[:, 1:]  # [2, 64], divisible by chunk_size=32!

    row_smoke: Dict[str, Any] = {}
    for r_idx, rname in enumerate(ROW_NAMES):
        model = RowLM(micro_spec, rname, seed=42 + r_idx)
        model.train()
        use_ef_opt = rname in (ROW_NAMES[2], ROW_NAMES[3])
        opt: Any = EFAdamW(model, lr=1e-3) if use_ef_opt else torch.optim.AdamW(model.parameters(), lr=1e-3, weight_decay=0.01)
        step_losses: List[float] = []
        step_gnorms: List[float] = []
        ef_stats: List[Dict[str, float]] = []
        for st in range(2):
            if use_ef_opt:
                opt.zero_grad()
            else:
                opt.zero_grad(set_to_none=True)
            g_temp = 0.05 if rname == ROW_NAMES[3] else 0.0
            logits, _ = model(bx, gumbel_temp=g_temp, step_seed=900 + st)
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
                ef_stats.append(st_info)
            step_losses.append(round(float(loss.item()), 6))
            step_gnorms.append(round(gnorm, 6))
        row_smoke[rname] = {
            "micro_non_emb_params": model.param_summary()["non_embedding_params"],
            "micro_input_emb_params": model.param_summary()["input_embedding_params"],
            "optimizer": "A16Int8ErrorFeedbackAdamW" if use_ef_opt else "AdamW",
            "step_losses": step_losses,
            "step_grad_norms": step_gnorms,
            "ef_step_receipts": ef_stats,
            "finite_ok": True,
        }

    # 5. Verify torch.compile(fullgraph=True, backend="aot_eager") on H_256 x bent4 + holosphere_s117::chunk32_fwd!
    def _v3_core_compiled_target(
        byte_t: torch.Tensor,
        w_su2_t: torch.Tensor,
        wq_t: torch.Tensor,
        s0_t: torch.Tensor,
        u0_t: torch.Tensor,
    ) -> torch.Tensor:
        x_in = h256_inj(byte_t, 256)
        y_o, s_o, u_o = s117_op.chunk32_holosphere_layer(
            x_in, w_su2_t, wq_t, s0_t, u0_t, chunk_size=32, use_choice_b=True
        )
        return y_o.pow(2).mean() + 0.01 * s_o.pow(2).mean() + 0.01 * u_o.pow(2).mean()

    gen_c = torch.Generator(device="cpu").manual_seed(11705)
    c_bytes = torch.randint(0, 256, (1, 64), generator=gen_c, dtype=torch.long)
    c_w = (torch.randn((1, 64, 8, 8, 3), generator=gen_c) * 0.2).detach().requires_grad_(True)
    c_wq = (torch.randn((8, 32, 32), generator=gen_c) * 0.1).detach().requires_grad_(True)
    c_s0 = torch.zeros((1, 8, 32, 32), dtype=torch.float32)
    c_u0 = torch.zeros((1, 8, 8, 4), dtype=torch.float32)
    c_u0[..., 0] = 1.0

    eager_loss = _v3_core_compiled_target(c_bytes, c_w, c_wq, c_s0, c_u0)
    eager_grads = torch.autograd.grad(eager_loss, (c_w, c_wq))

    compiled_fn = torch.compile(_v3_core_compiled_target, fullgraph=True, backend="aot_eager")
    comp_loss = compiled_fn(c_bytes, c_w, c_wq, c_s0, c_u0)
    comp_grads = torch.autograd.grad(comp_loss, (c_w, c_wq))
    compile_max_diff = max(
        float((comp_loss - eager_loss).abs().item()),
        float((comp_grads[0] - eager_grads[0]).abs().max().item()),
        float((comp_grads[1] - eager_grads[1]).abs().max().item()),
    )
    require_ok(compile_max_diff < 1e-6, "V3_COMPILE_FULLGRAPH_DRIFT", f"diff={compile_max_diff}")

    payload: Dict[str, Any] = {
        "schema": "holosphere.v3_scaleup.cpu_smoke.v1",
        "device": "cpu",
        "cuda_used": False,
        "passed": True,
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


def run_gpu_ablation(
    *,
    scale_name: str = "15M",
    seq_len: int = 8192,
    batch_size: int = 4,
    steps: int = 400,
    seeds: Sequence[int] = (42, 137, 2026),
    out_json: Optional[Path] = None,
) -> Dict[str, Any]:
    """Slot-6 RTX 3080 Zone-B runnable T=8192 4-row ablation (requires CUDA & explicit invocation)."""
    torch, s116_a16, s117_op = _import_torch_stack()
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--run-gpu requires an active CUDA GPU")
    require_ok(scale_name in ("15M", "50M"), "BAD_GPU_SCALE", f"scale_name={scale_name}")
    spec = SCALE_SPECS[scale_name]
    budget = estimate_v3_vram_budget(scale_name=scale_name, batch_size=batch_size, seq_len=seq_len)
    require_ok(budget["fits_under_6_5_gib_int8_ef"], "VRAM_CEILING_EXCEEDED", f"{budget['peak_vram_int8_ef_gib']} GiB")

    comps = _build_torch_components(torch, s116_a16, s117_op)
    RowLM = comps["HoloSphereV3RowLM"]
    EFAdamW = comps["A16Int8ErrorFeedbackAdamW"]
    device = torch.device("cuda:0")

    base_text = (
        "HoloSphere-V3 zero-embedding Chunk32 Woodbury native long-context evaluation stream. "
        "def woodbury_chunk32(x, w, s0, u0): return holosphere_s117.chunk32_fwd(x, w, s0, u0)\n"
        '{"track":"S114-AMENDMENT2","scale":"' + scale_name + '","seq_len":8192}\n'
    ).encode("utf-8")
    corpus = base_text * (max(8, ((seq_len + 64) * batch_size) // len(base_text) + 4))

    t0 = time.perf_counter()
    row_results: Dict[str, List[Dict[str, Any]]] = {}
    for seed in seeds:
        for rname in ROW_NAMES:
            torch.cuda.reset_peak_memory_stats(device)
            model = RowLM(spec, rname, seed=seed).to(device)
            use_ef = rname in (ROW_NAMES[2], ROW_NAMES[3])
            opt: Any = EFAdamW(model, lr=6e-4) if use_ef else torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
            rng = random.Random(seed * 997 + ROW_NAMES.index(rname))
            model.train()
            last_bpb = 0.0
            for st in range(steps):
                starts = [rng.randint(0, len(corpus) - seq_len - 2) for _ in range(batch_size)]
                seq = torch.tensor([list(corpus[s : s + seq_len + 1]) for s in starts], dtype=torch.long, device=device)
                if use_ef:
                    opt.zero_grad()
                else:
                    opt.zero_grad(set_to_none=True)
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg, _ = model(seq[:, :-1], gumbel_temp=(0.05 if rname == ROW_NAMES[3] else 0.0), step_seed=seed * 10000 + st)
                    # Chunked cross-entropy (256-token tiles) to prevent [B, 8192, V] FP32 spike
                    loss_acc = torch.tensor(0.0, device=device, dtype=torch.float32)
                    for c0 in range(0, seq_len, 256):
                        c1 = min(seq_len, c0 + 256)
                        loss_acc = loss_acc + F.cross_entropy(
                            lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                            seq[:, 1 + c0 : 1 + c1].reshape(-1),
                            reduction="sum",
                        )
                    loss = loss_acc / float(batch_size * seq_len)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()
                last_bpb = float(loss.item()) / math.log(2.0)
            peak_mib = float(torch.cuda.max_memory_allocated(device)) / float(1024 * 1024)
            row_results.setdefault(rname, []).append({
                "seed": seed,
                "param_summary": model.param_summary(),
                "final_train_bpb": round(last_bpb, 6),
                "peak_vram_allocated_mib": round(peak_mib, 2),
                "under_6_5_gib": peak_mib < PEAK_VRAM_CEILING_MIB,
            })
            del model, opt
            torch.cuda.empty_cache()

    payload: Dict[str, Any] = {
        "schema": "holosphere.v3_scaleup.gpu_ablation.v1",
        "scale": scale_name,
        "seq_len": seq_len,
        "batch_size": batch_size,
        "steps": steps,
        "gpu_name": str(torch.cuda.get_device_name(0)),
        "wall_seconds": round(time.perf_counter() - t0, 3),
        "budget_prediction": budget,
        "row_results": row_results,
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    if out_json is not None:
        out_json.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Slot-6 HoloSphere-V3 Zero-Embedding T=8192 4-Row Ablation")
    parser.add_argument("--budget-json", action="store_true", help="Pure-stdlib CS-08 parity + T=8192 VRAM budget certificate.")
    parser.add_argument("--smoke-cpu", action="store_true", help="Strict CPU-only 4-row 2-step smoke + torch.compile check.")
    parser.add_argument("--run-gpu", action="store_true", help="Execute live RTX 3080 T=8192 4-row ablation (requires CUDA).")
    parser.add_argument("--scale", choices=("15M", "50M"), default="15M", help="Target parameter scale for --run-gpu.")
    parser.add_argument("--seq-len", type=int, default=8192, help="Sequence length for --run-gpu.")
    parser.add_argument("--batch-size", type=int, default=4, help="Batch size for --run-gpu.")
    parser.add_argument("--steps", type=int, default=400, help="Training steps per row/seed for --run-gpu.")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional output JSON path.")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout.")
    args = parser.parse_args(argv)

    if args.run_gpu:
        res = run_gpu_ablation(
            scale_name=args.scale,
            seq_len=args.seq_len,
            batch_size=args.batch_size,
            steps=args.steps,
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
