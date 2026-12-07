#!/usr/bin/env python3
"""Track S182 (`EXP-Q76a/b` Prep) — CPU-Only Gemma-4-E2B-it Architecture Audit & SiliQuant Prep.

Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, 0 GPU use, `WEIGHTS = 0` inside `expedition/`).
Capabilities:
  1. `--selftest`: Fast pure-Python/deterministic self-test (`3x -I` bit-identical, zero external weights).
  2. `--measure`: Inspects cached `google/gemma-4-E2B-it` (`Gemma4ForConditionalGeneration`),
     builds the complete 35-layer architecture + `SiliQuant A_16-BlockH4` compatibility map across
     all 2,011 tensors, runs real CPU `SiliQuant A_16-BlockH4` vs `A_16-Axis` vs `RTN-4.5`
     + `E_l = W_BF16 - W_A16` rank-4 residual needle checks on 5 representative layers (`L00, L04,
     L14, L19, L34`), and measures the full 35-layer `step_norm_rel` / `state_turn` laminar profile
     on `S172` general (WikiText-2 + Python) and `S175d` Countdown prompts.
  3. `--check <file>`: Strictly validates a measurement or preregistration JSON file.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

try:
    import pyarrow.parquet as pq
    import torch
    import transformers
    from safetensors import safe_open
    from transformers import AutoTokenizer, Gemma4Config, Gemma4TextConfig, Gemma4TextModel

    _HAS_TORCH = True
except ModuleNotFoundError:
    pq = None  # type: ignore[assignment]
    torch = None  # type: ignore[assignment]
    transformers = None  # type: ignore[assignment]
    safe_open = None  # type: ignore[assignment]
    AutoTokenizer = None  # type: ignore[assignment]
    Gemma4Config = None  # type: ignore[assignment]
    Gemma4TextConfig = None  # type: ignore[assignment]
    Gemma4TextModel = None  # type: ignore[assignment]
    _HAS_TORCH = False

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
SCHEMA_MEASURE = "aletheia.s182.gemma4_prep.v1"
SCHEMA_SELFTEST = "aletheia.s182.gemma4_selftest.v1"

MODEL_ID = "google/gemma-4-E2B-it"
EXPECTED_SNAPSHOT_REV = "4adf15748de9e1a0097b6274cee9c15836c41c37"

SEED_S172 = 20261126
TRAIN_SPLIT_SEED = 175001
SEQ_LEN = 256
N_WIKI_CHUNKS = 4
N_PY_CHUNKS = 4
WINDOW_K = 8
GROUP_SIZE = 128
A16_BOUND_45 = 5213.0
LORA_RANK = 4
N_PAIRS_ES = 6
REPRESENTATIVE_LAYERS = (0, 4, 14, 19, 34)

A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)

STDLIB_PY_MODULES = (
    "fractions.py",
    "difflib.py",
    "decimal.py",
    "statistics.py",
    "argparse.py",
    "json/decoder.py",
)

COUNTDOWN_HEADER = (
    "Reach the target using each number at most once with +, -, *.\n"
    "Numbers: [3, 5, 2], Target: 13 -> 3 * 5 - 2\n"
    "Numbers: [4, 6, 3], Target: 30 -> (4 + 6) * 3\n"
    "Numbers: [9, 2, 7], Target: 11 -> 9 * 2 - 7\n"
)


class S182Error(ValueError):
    """Fail-closed typed error for Track S182 Gemma-4 prep."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S182Error(code, message)


def _require_torch() -> None:
    _require(_HAS_TORCH and torch is not None, "TORCH_REQUIRED", "PyTorch + transformers + safetensors required")


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")

    def _reject_const(tok: str) -> Any:
        raise S182Error("JSON_NONFINITE", f"{label}: non-finite {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S182Error:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S182Error("JSON_SYNTAX", f"{label}: {exc}") from exc


def atomic_write_bytes(path_obj: Path, payload: bytes) -> None:
    path_obj.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path_obj.parent / f".tmp_{path_obj.name}_{os.getpid()}"
    fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    try:
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            _require(n > 0, "SHORT_WRITE", "zero-byte write")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(str(tmp_path), str(path_obj))
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()


def check_a16_syndrome_py(y_row: Sequence[int]) -> int:
    """Pure-Python [16, 11, 4] Extended Hamming syndrome check for one 16-vector."""
    _require(len(y_row) == 16, "BAD_A16_LEN", f"expected length 16, got {len(y_row)}")
    bits = [int(v) & 1 for v in y_row]
    p0 = sum(bits) & 1
    s0 = sum(bits[j] for j in range(16) if (j & 1)) & 1
    s1 = sum(bits[j] for j in range(16) if (j & 2)) & 1
    s2 = sum(bits[j] for j in range(16) if (j & 4)) & 1
    s3 = sum(bits[j] for j in range(16) if (j & 8)) & 1
    return 0 if (p0 | s0 | s1 | s2 | s3) == 0 else 1


def enumerate_c16_11_4_codewords_py() -> list[tuple[int, ...]]:
    """Return exact 2,048 binary codewords of Extended Hamming [16, 11, 4]."""
    cws: list[tuple[int, ...]] = []
    for msg in range(2048):
        b = [0] * 16
        for idx, pos in enumerate(A16_INFO_POSITIONS):
            b[pos] = (msg >> idx) & 1
        b[1] = b[3] ^ b[5] ^ b[7] ^ b[9] ^ b[11] ^ b[13] ^ b[15]
        b[2] = b[3] ^ b[6] ^ b[7] ^ b[10] ^ b[11] ^ b[14] ^ b[15]
        b[4] = b[5] ^ b[6] ^ b[7] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[8] = b[9] ^ b[10] ^ b[11] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[0] = sum(b[1:]) & 1
        cws.append(tuple(b))
    return cws


def plastic_ratio_float(dim: int) -> float:
    """Solve x^(dim+1) - x - 1 = 0 (positive root > 1) via deterministic bisection."""
    _require(dim >= 1, "BAD_PLASTIC_DIM", f"dim must be >= 1, got {dim}")
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (mid ** (dim + 1)) - mid - 1.0 < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def compute_es_snr_and_variance_stats(d_subspace: int, n_pairs: int) -> dict[str, float]:
    """Exact antithetic ES gradient variance & cosine SNR scaling on subspace dimension d_subspace."""
    _require(d_subspace >= 1 and n_pairs >= 1, "BAD_ES_DIMS", "d_subspace and n_pairs must be >= 1")
    d_f = float(d_subspace)
    p_f = float(n_pairs)
    return {
        "d_subspace": d_subspace,
        "n_pairs": n_pairs,
        "d_over_p": d_f / p_f,
        "grad_rel_variance": (d_f + 1.0) / p_f,
        "expected_step_cosine_snr": math.sqrt(p_f / (p_f + d_f + 1.0)),
    }


def compute_inverse_curvature_weights(step_norm_rel: Sequence[float], clip_ratio: float = 4.0) -> list[float]:
    """Compute normalized inverse-curvature weights w_l ~ 1 / step_norm_rel_l (clipped mean=1.0)."""
    _require(len(step_norm_rel) >= 2 and clip_ratio >= 1.0, "BAD_CURV_ARGS", "invalid step_norm_rel or clip_ratio")
    raw = []
    for v in step_norm_rel:
        fv = float(v)
        _require(math.isfinite(fv) and fv > 0.0, "BAD_SNR_VAL", f"non-positive step_norm_rel {v}")
        raw.append(1.0 / fv)
    med = sorted(raw)[len(raw) // 2]
    lo = med / clip_ratio
    hi = med * clip_ratio
    clipped = [max(lo, min(hi, x)) for x in raw]
    mean_v = sum(clipped) / float(len(clipped))
    return [x / mean_v for x in clipped]


def build_gemma4_35layer_arch_spec(
    *,
    num_layers: int = 35,
    num_kv_shared_layers: int = 20,
    hidden_size: int = 1536,
    head_dim: int = 256,
    global_head_dim: int = 512,
    num_attention_heads: int = 8,
    num_kv_heads: int = 1,
    intermediate_size: int = 6144,
    ple_dim: int = 256,
    use_double_wide_mlp: bool = True,
    layer_types: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Build exact 35-layer Gemma-4-E2B architecture & SiliQuant A_16 compatibility specification."""
    _require(num_layers == 35 and num_kv_shared_layers == 20, "BAD_GEMMA4_LAYERS", "expected 35L with 20 KV-shared")
    if layer_types is None:
        ltypes = ["full_attention" if ((i + 1) % 5 == 0) else "sliding_attention" for i in range(num_layers)]
    else:
        _require(len(layer_types) == num_layers, "BAD_LAYER_TYPES", f"expected {num_layers} layer_types")
        ltypes = list(layer_types)

    first_shared = num_layers - num_kv_shared_layers  # 15
    # Last producer of each attention type before first_shared (13=sliding, 14=full)
    store_indices = set()
    for lt in set(ltypes):
        for idx in range(first_shared - 1, -1, -1):
            if ltypes[idx] == lt:
                store_indices.add(idx)
                break

    layers: list[dict[str, Any]] = []
    tot_live_attn_params = 0
    tot_live_mlp_params = 0
    tot_live_ple_layer_params = 0
    tot_dead_kv_params = 0
    tot_lora_r4_d_all = 0
    n_live_2d_linears = 0
    n_compat_128 = 0

    for i in range(num_layers):
        ltype = ltypes[i]
        is_shared = i >= first_shared
        kv_mode = "reuse" if is_shared else ("store" if i in store_indices else "independent")
        hd = global_head_dim if ltype == "full_attention" else head_dim
        mlp_w = intermediate_size * (2 if (use_double_wide_mlp and is_shared) else 1)

        q_shape = [num_attention_heads * hd, hidden_size]
        o_shape = [hidden_size, num_attention_heads * hd]
        kv_shape = [num_kv_heads * hd, hidden_size]
        gate_shape = [mlp_w, hidden_size]
        down_shape = [hidden_size, mlp_w]
        ple_gate_shape = [ple_dim, hidden_size]
        ple_proj_shape = [hidden_size, ple_dim]

        live_shapes = [q_shape, o_shape, gate_shape, gate_shape, down_shape, ple_gate_shape, ple_proj_shape]
        if not is_shared:
            live_shapes.extend([kv_shape, kv_shape])
            dead_kv = 0
        else:
            # safetensors retains unused k_proj, v_proj, k_norm ignored via _keys_to_ignore_on_load_unexpected
            dead_kv = 2 * (kv_shape[0] * kv_shape[1]) + hd

        attn_p = q_shape[0] * q_shape[1] + o_shape[0] * o_shape[1]
        if not is_shared:
            attn_p += 2 * (kv_shape[0] * kv_shape[1])
        mlp_p = 2 * (gate_shape[0] * gate_shape[1]) + (down_shape[0] * down_shape[1])
        ple_p = (ple_gate_shape[0] * ple_gate_shape[1]) + (ple_proj_shape[0] * ple_proj_shape[1])

        lora_d = LORA_RANK * (q_shape[0] + q_shape[1] + o_shape[0] + o_shape[1])
        if not is_shared:
            lora_d += LORA_RANK * (2 * (kv_shape[0] + kv_shape[1]))

        compat = all(
            (s[1] % GROUP_SIZE == 0 and s[1] % 16 == 0 and s[1] % 4 == 0 and s[0] % 16 == 0)
            for s in live_shapes
        )
        n_live_2d_linears += len(live_shapes)
        if compat:
            n_compat_128 += len(live_shapes)

        tot_live_attn_params += attn_p
        tot_live_mlp_params += mlp_p
        tot_live_ple_layer_params += ple_p
        tot_dead_kv_params += dead_kv
        tot_lora_r4_d_all += lora_d

        layers.append({
            "layer_idx": i,
            "layer_type": ltype,
            "kv_sharing_mode": kv_mode,
            "is_kv_shared_layer": is_shared,
            "head_dim": hd,
            "mlp_intermediate_size": mlp_w,
            "q_shape": q_shape,
            "kv_shape": None if is_shared else kv_shape,
            "o_shape": o_shape,
            "mlp_gate_up_shape": gate_shape,
            "mlp_down_shape": down_shape,
            "live_attn_projs": ["q_proj", "o_proj"] if is_shared else ["q_proj", "k_proj", "v_proj", "o_proj"],
            "live_attn_params": attn_p,
            "live_mlp_params": mlp_p,
            "live_ple_layer_params": ple_p,
            "dead_checkpoint_kv_params": dead_kv,
            "lora_r4_attn_d": lora_d,
            "siliquant_a16_blockh4_compatible": compat,
        })

    return {
        "num_layers": num_layers,
        "first_kv_shared_layer_idx": first_shared,
        "kv_store_layers": sorted(store_indices),
        "n_live_layer_2d_linears": n_live_2d_linears,
        "n_siliquant_compatible_linears": n_compat_128,
        "all_layer_linears_compatible": n_compat_128 == n_live_2d_linears,
        "tot_live_attn_params": tot_live_attn_params,
        "tot_live_mlp_params": tot_live_mlp_params,
        "tot_live_ple_layer_params": tot_live_ple_layer_params,
        "tot_dead_checkpoint_kv_params": tot_dead_kv_params,
        "tot_lora_r4_attn_d_all_35L": tot_lora_r4_d_all,
        "layers": layers,
    }


def estimate_gemma4_vram_budget_mib(
    *,
    live_backbone_linear_params: int = 1_876_819_968,
    tied_embed_params: int = 402_653_184,
    ple_table_params: int = 2_348_810_240,
    vision_plus_audio_params: int = 475_729_088,
) -> dict[str, Any]:
    """Estimate exact RTX 3080 (8192 MiB, < 6656 MiB cap) memory footprint across placement modes."""
    gib_div = float(1024 ** 2)
    # Packed A_16 4.5 bpw: 0.5 B (k_bits=4) + 11/128 B (qham11) + 2/128 B (fp16 scale) + ~0.04 B CSR overhead ~ 0.6416 B/param (~5.13 bpw)
    # Worst-case packed bytes/param with CSR ~ 0.66 B/param; packed 4.5 bpw nominal = 0.5625 + 0.015625 = 0.578125 B/param
    a16_bytes_nominal = int(live_backbone_linear_params * 0.645)
    a16_3bpw_bytes = int(live_backbone_linear_params * 0.490)
    embed_bf16_bytes = tied_embed_params * 2
    ple_bf16_bytes = ple_table_params * 2
    ple_4bit_bytes = int(ple_table_params * 0.53)
    mm_bf16_bytes = vision_plus_audio_params * 2
    runtime_overhead_mib = 550.0  # CUDA ctx + KV cache + activations + norms

    configs = {
        "full_multimodal_bf16_gpu": (live_backbone_linear_params * 2 + embed_bf16_bytes + ple_bf16_bytes + mm_bf16_bytes) / gib_div + runtime_overhead_mib,
        "text_only_bf16_gpu": (live_backbone_linear_params * 2 + embed_bf16_bytes + ple_bf16_bytes) / gib_div + runtime_overhead_mib,
        "a16_45bpw_gpu_ple_bf16": (a16_bytes_nominal + embed_bf16_bytes + ple_bf16_bytes) / gib_div + runtime_overhead_mib,
        "a16_45bpw_gpu_ple_4bit": (a16_bytes_nominal + embed_bf16_bytes + ple_4bit_bytes) / gib_div + runtime_overhead_mib,
        "a16_45bpw_cpu_ple_exact_bf16": (a16_bytes_nominal + embed_bf16_bytes) / gib_div + runtime_overhead_mib,
        "a16_30bpw_cpu_ple_exact_bf16": (a16_3bpw_bytes + embed_bf16_bytes) / gib_div + runtime_overhead_mib,
    }
    return {
        "cap_mib": 6656.0,
        "estimates_mib": {k: round(v, 2) for k, v in configs.items()},
        "fits_under_6p5gib": {k: (v < 6656.0) for k, v in configs.items()},
    }


def build_countdown_train_prompts(seed: int = TRAIN_SPLIT_SEED, n_items: int = 16) -> list[str]:
    """Reproduce exact Track S175d/S179 16-item Countdown train split prompts."""
    rng = random.Random(seed)
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    seen = set(demo_keys)
    ops = (("+", lambda x, y: x + y), ("-", lambda x, y: x - y), ("*", lambda x, y: x * y))
    prompts: list[str] = []
    while len(prompts) < n_items:
        a, b, c = rng.randint(2, 12), rng.randint(2, 12), rng.randint(2, 12)
        use_two = (len(prompts) % 2) == 1
        _, f1 = rng.choice(ops)
        v1 = f1(a, b)
        if use_two:
            _, f2 = rng.choice(ops)
            tgt = f2(v1, c)
        else:
            tgt = v1
        if tgt <= 0 or tgt > 120 or tgt in (a, b, c):
            continue
        nums = [a, b, c]
        rng.shuffle(nums)
        key = (tuple(sorted(nums)), tgt)
        if key in seen:
            continue
        seen.add(key)
        prompts.append(COUNTDOWN_HEADER + f"Numbers: {nums}, Target: {tgt} ->")
    return prompts


# =============================================================================
# Torch CPU-Only Measurements on Cached google/gemma-4-E2B-it
# =============================================================================


def _sylvester_h4() -> Any:
    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32)
    h4 = torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0)
    return h4 / 2.0


def _build_c16_11_4_torch() -> Any:
    cws = enumerate_c16_11_4_codewords_py()
    return torch.tensor(cws, dtype=torch.float32, device="cpu")


def _a16_closest_cpu(u: Any, cw: Any) -> tuple[Any, int]:
    """Exact ML nearest lattice point in A_16 = 2 Z^16 + C_[16,11,4] with syndrome check."""
    e_val = 2.0 * torch.round(u * 0.5)
    o_val = 2.0 * torch.floor(u * 0.5) + 1.0
    diff = (u - o_val) ** 2 - (u - e_val) ** 2
    n_rows = int(u.shape[0])
    parts: list[Any] = []
    for r0 in range(0, n_rows, 16384):
        r1 = min(r0 + 16384, n_rows)
        parts.append((diff[r0:r1] @ cw.T).argmin(dim=1))
    best_idx = torch.cat(parts, dim=0)
    best_cw = cw[best_idx] > 0.5
    out = torch.where(best_cw, o_val, e_val)

    rec_int = torch.round(out).to(torch.int64)
    non_int = ((out - rec_int.to(out.dtype)).abs() > 1e-4).any(dim=1)
    rec_b = rec_int & 1
    vp0 = rec_b.sum(dim=1) & 1
    vs0 = rec_b[:, 1::2].sum(dim=1) & 1
    vs1 = (rec_b[:, 2::4].sum(dim=1) + rec_b[:, 3::4].sum(dim=1)) & 1
    vs2 = (rec_b[:, 4:8].sum(dim=1) + rec_b[:, 12:16].sum(dim=1)) & 1
    vs3 = rec_b[:, 8:16].sum(dim=1) & 1
    errs = int((non_int | ((vp0 | vs0 | vs1 | vs2 | vs3) != 0)).sum().item())
    return out, errs


def _quantize_a16_cpu(
    w_f32: Any,
    cw: Any,
    *,
    h4: Any | None,
    bound: float = A16_BOUND_45,
    group_size: int = GROUP_SIZE,
) -> tuple[Any, int, int, float, float]:
    """Quantize 2D matrix onto A_16 ball (with optional Block-H4) on CPU, checking 0 syndromes & OOB."""
    x = w_f32
    if h4 is not None:
        x = (x.reshape(x.shape[0], -1, 4) @ h4.T).reshape_as(w_f32)

    grp_raw = w_f32.reshape(-1, group_size)
    grp_rot = x.reshape(-1, group_size)
    crest_raw = float((grp_raw.abs().amax(dim=1) / (grp_raw.pow(2).mean(dim=1).sqrt() + 1e-12)).mean().item())
    crest_rot = float((grp_rot.abs().amax(dim=1) / (grp_rot.pow(2).mean(dim=1).sqrt() + 1e-12)).mean().item())

    n_groups = int(grp_rot.shape[0])
    b_vec = torch.full((n_groups,), float(bound), dtype=torch.float32)
    r_ball = math.sqrt(float(bound))
    margin = math.sqrt(group_size / 4.0 + 1.5 * (group_size / 16.0))
    g_norm = torch.sqrt((grp_rot ** 2).sum(dim=1)).clamp_min(1e-30)
    lo = g_norm / (r_ball + margin) * 0.99
    hi = g_norm / max(r_ball - margin, 0.05 * r_ball) * 1.01

    # 12 bisection steps gives < 1e-4 precision, well below FP16 10-bit mantissa granularity
    for _ in range(12):
        mid = torch.sqrt(lo * hi)
        scaled = grp_rot / mid.unsqueeze(1)
        y_cur, _ = _a16_closest_cpu(scaled.reshape(-1, 16), cw)
        y_cur = y_cur.reshape(-1, group_size)
        ok = (y_cur ** 2).sum(dim=1) <= b_vec + 1e-6
        hi = torch.where(ok, mid, hi)
        lo = torch.where(ok, lo, mid)

    scaled_f = grp_rot / hi.unsqueeze(1)
    y_fin, syn_errs = _a16_closest_cpu(scaled_f.reshape(-1, 16), cw)
    y_fin = y_fin.reshape(-1, group_size)
    scales_best = hi.to(torch.float16).to(torch.float32).clamp_min(1e-30)

    out_m = (y_fin ** 2).sum(dim=1) > b_vec + 1e-6
    if out_m.any():
        xo = scaled_f[out_m]
        bo = b_vec[out_m]
        s_lo = torch.zeros(xo.shape[0], dtype=torch.float32)
        s_hi = torch.ones(xo.shape[0], dtype=torch.float32)
        for _ in range(12):
            sm = 0.5 * (s_lo + s_hi)
            yt, _ = _a16_closest_cpu((xo * sm.unsqueeze(1)).reshape(-1, 16), cw)
            yt = yt.reshape(-1, group_size)
            good = (yt ** 2).sum(dim=1) <= bo + 1e-6
            s_lo = torch.where(good, sm, s_lo)
            s_hi = torch.where(good, s_hi, sm)
        s_raw = hi[out_m] / s_lo.clamp_min(1e-12)
        s_f16 = s_raw.to(torch.float16)
        s_up = torch.nextafter(s_f16, torch.full_like(s_f16, float("inf")))
        s_adj = torch.where(s_f16.to(torch.float32) < s_raw, s_up.to(torch.float32), s_f16.to(torch.float32)).clamp_min(1e-30)
        yf2, se2 = _a16_closest_cpu((grp_rot[out_m] / s_adj.unsqueeze(1)).reshape(-1, 16), cw)
        y_fin[out_m] = yf2.reshape(-1, group_size)
        scales_best[out_m] = s_adj
        syn_errs += se2

    oob_groups = int(((y_fin ** 2).sum(dim=1) > b_vec + 1e-6).sum().item())
    wq = (y_fin * scales_best.unsqueeze(1)).reshape(w_f32.shape)
    if h4 is not None:
        wq = (wq.reshape(w_f32.shape[0], -1, 4) @ h4).reshape_as(w_f32)  # H4 is symmetric orthogonal
    return wq, syn_errs, oob_groups, crest_raw, crest_rot


def _quantize_rtn_symmetric(w_f32: Any, qmax: int, group_size: int = GROUP_SIZE) -> Any:
    xg = w_f32.reshape(-1, group_size)
    amax = xg.abs().amax(dim=1).clamp_min(1e-30)
    scale = (amax / float(qmax)).to(torch.float16).to(torch.float32).clamp_min(1e-30)
    q = torch.clamp(torch.round(xg / scale.unsqueeze(1)), -float(qmax), float(qmax))
    return (q * scale.unsqueeze(1)).reshape(w_f32.shape)


def _svd_residual_metrics(err: Any, w_f2: float) -> dict[str, float]:
    e_f2 = float((err * err).sum().item())
    if err.shape[0] <= err.shape[1]:
        ev = torch.linalg.eigvalsh(err @ err.T)
    else:
        ev = torch.linalg.eigvalsh(err.T @ err)
    sv = torch.sqrt(ev.clamp_min(0.0).flip(0))
    top4_e2 = float((sv[:4] ** 2).sum().item())
    top8_e2 = float((sv[:8] ** 2).sum().item())
    sig1_e2 = float((sv[0] ** 2).item())
    return {
        "rel_err": math.sqrt(e_f2 / max(w_f2, 1e-30)),
        "e_fro2": e_f2,
        "w_fro2": w_f2,
        "top4_energy_frac": top4_e2 / max(e_f2, 1e-30),
        "top8_energy_frac": top8_e2 / max(e_f2, 1e-30),
        "cos_max_r4": math.sqrt(top4_e2 / max(e_f2, 1e-30)),
        "cos_max_r8": math.sqrt(top8_e2 / max(e_f2, 1e-30)),
        "stable_rank": e_f2 / max(sig1_e2, 1e-30),
    }


def compute_trajectory_metrics_from_batches(
    states_batches: Sequence[Sequence[Any]],
    *,
    window_k: int = WINDOW_K,
) -> dict[str, Any]:
    """Compute exact Track S172/S179 trajectory laminarity metrics across all 35 layers."""
    _require_torch()
    _require(len(states_batches) >= 1, "EMPTY_BATCHES", "need >= 1 batch")
    eps = 1e-12
    n_depths = len(states_batches[0])
    l_layers = n_depths - 1
    _require(l_layers >= 2, "BAD_DEPTHS", "need >= 2 layers")

    acc_e_bb = 0.0
    acc_t_lam = 0.0
    acc_t_sph = 0.0
    acc_state_turn = [0.0] * l_layers
    acc_step_norm_rel = [0.0] * l_layers
    acc_dx_turn_all = [0.0] * l_layers
    acc_crossing = [0.0] * l_layers
    acc_x_norm = [0.0] * n_depths
    acc_dx_norm = [0.0] * l_layers
    tot_tokens = 0
    tot_cross_pairs = 0

    for states in states_batches:
        _require(len(states) == n_depths, "DEPTH_MISMATCH", "inconsistent depth across batches")
        h = torch.stack([s.detach().to(dtype=torch.float64, device="cpu") for s in states], dim=1)
        bsz, _, seq_t, _ = h.shape
        dx = h[:, 1:, :, :] - h[:, :-1, :, :]
        dx_norm = torch.linalg.vector_norm(dx, dim=-1)
        x_norm_all = torch.linalg.vector_norm(h, dim=-1)
        x_norm = x_norm_all[:, :-1, :]

        chord = h[:, -1, :, :] - h[:, 0, :, :]
        chord_norm = torch.linalg.vector_norm(chord, dim=-1)
        path_len = dx_norm.sum(dim=1)
        action_sum = (dx_norm ** 2).sum(dim=1)

        e_bb = (float(l_layers) * action_sum) / (chord_norm ** 2 + eps)
        t_lam = path_len / (chord_norm + eps)

        h_hat = h / (x_norm_all.unsqueeze(-1) + eps)
        step_cos = torch.clamp((h_hat[:, 1:, :, :] * h_hat[:, :-1, :, :]).sum(dim=-1), -1.0, 1.0)
        step_arc = torch.acos(step_cos)
        net_cos = torch.clamp((h_hat[:, -1, :, :] * h_hat[:, 0, :, :]).sum(dim=-1), -1.0, 1.0)
        net_arc = torch.acos(net_cos)
        t_sph = step_arc.sum(dim=1) / (net_arc + eps)

        state_turn = 1.0 - step_cos
        step_norm_rel = dx_norm / (x_norm + eps)

        dx_unit = dx / (dx_norm.unsqueeze(-1) + eps)
        turn_0 = 1.0 - (dx_unit[:, 0, :, :] * h_hat[:, 0, :, :]).sum(dim=-1)
        dx_turn_int = 1.0 - (dx_unit[:, 1:, :, :] * dx_unit[:, :-1, :, :]).sum(dim=-1)

        nt = bsz * seq_t
        tot_tokens += nt
        acc_e_bb += float(e_bb.sum().item())
        acc_t_lam += float(t_lam.sum().item())
        acc_t_sph += float(t_sph.sum().item())

        for lv in range(n_depths):
            acc_x_norm[lv] += float(x_norm_all[:, lv, :].sum().item())
        for lv in range(l_layers):
            acc_dx_norm[lv] += float(dx_norm[:, lv, :].sum().item())
            acc_state_turn[lv] += float(state_turn[:, lv, :].sum().item())
            acc_step_norm_rel[lv] += float(step_norm_rel[:, lv, :].sum().item())
            if lv == 0:
                acc_dx_turn_all[lv] += float(turn_0.sum().item())
            else:
                acc_dx_turn_all[lv] += float(dx_turn_int[:, lv - 1, :].sum().item())

        if seq_t >= window_k + 4:
            max_t = seq_t - window_k
            dists_by_layer = []
            for lv in range(n_depths):
                hl = h[:, lv, :, :]
                anchor = hl[:, :max_t, :].unsqueeze(2)
                nbrs = torch.stack([hl[:, o : max_t + o, :] for o in range(1, window_k + 1)], dim=2)
                dists_by_layer.append(torch.linalg.vector_norm(anchor - nbrs, dim=-1))
            idx_i, idx_j = torch.triu_indices(window_k, window_k, offset=1)
            tot_cross_pairs += bsz * max_t * int(idx_i.numel())
            for lv in range(l_layers):
                d0 = dists_by_layer[lv]
                d1 = dists_by_layer[lv + 1]
                diff0 = d0[:, :, idx_i] - d0[:, :, idx_j]
                diff1 = d1[:, :, idx_i] - d1[:, :, idx_j]
                acc_crossing[lv] += float(((diff0 * diff1) < 0.0).to(torch.float64).sum().item())

    ft = float(max(tot_tokens, 1))
    fcp = float(max(tot_cross_pairs, 1))
    return {
        "n_layers": l_layers,
        "total_tokens": tot_tokens,
        "global": {
            "E_BB_mean": acc_e_bb / ft,
            "T_lam_mean": acc_t_lam / ft,
            "T_sph_mean": acc_t_sph / ft,
            "mean_step_norm_rel": sum(acc_step_norm_rel) / (ft * float(l_layers)),
            "mean_state_turn": sum(acc_state_turn) / (ft * float(l_layers)),
            "mean_dx_turn_all": sum(acc_dx_turn_all) / (ft * float(l_layers)),
        },
        "per_layer": {
            "step_norm_rel": [v / ft for v in acc_step_norm_rel],
            "state_turn": [v / ft for v in acc_state_turn],
            "dx_turn_all": [v / ft for v in acc_dx_turn_all],
            "x_norm_in": [v / ft for v in acc_x_norm[:-1]],
            "dx_norm": [v / ft for v in acc_dx_norm],
            "streamline_crossing": [v / fcp for v in acc_crossing] if tot_cross_pairs > 0 else [],
        },
    }


def summarize_gemma4_bands(per_layer: dict[str, list[float]]) -> dict[str, Any]:
    """Analyze 35L step_norm_rel across candidate mid-stack bands and edge cliffs."""
    snr = per_layer["step_norm_rel"]
    _require(len(snr) == 35, "BAD_35L", f"expected 35 layers, got {len(snr)}")

    def _stats(indices: Sequence[int], arr: Sequence[float]) -> dict[str, float]:
        vals = sorted(float(arr[i]) for i in indices)
        n = len(vals)
        med = vals[n // 2] if (n % 2 == 1) else 0.5 * (vals[n // 2 - 1] + vals[n // 2])
        return {"count": n, "mean": sum(vals) / float(n), "median": med, "min": vals[0], "max": vals[-1]}

    # Candidate mid-stack splits on 35L:
    # (A) Symmetric middle 18L: L10..27 (indices 10..27) vs Edge L0..9,28..34 (17L)
    # (B) Portal-216 aligned middle 17L: L9..25 vs Edge L0..8,26..34
    # (C) KV-shared transition mid 17L: L12..28 vs Edge L0..11,29..34
    # (D) Interior core 15L: L13..27 vs Edge L0..12,28..34
    candidates = {
        "mid_L10_27_18L": (list(range(10, 28)), list(range(0, 10)) + list(range(28, 35))),
        "mid_L09_25_17L": (list(range(9, 26)), list(range(0, 9)) + list(range(26, 35))),
        "mid_L12_28_17L": (list(range(12, 29)), list(range(0, 12)) + list(range(29, 35))),
        "mid_L13_27_15L": (list(range(13, 28)), list(range(0, 13)) + list(range(28, 35))),
    }
    band_reports: dict[str, Any] = {}
    for name, (mid_idx, edge_idx) in candidates.items():
        ms = _stats(mid_idx, snr)
        es = _stats(edge_idx, snr)
        edge_no0 = [i for i in edge_idx if i != 0]
        es_no0 = _stats(edge_no0, snr)
        band_reports[name] = {
            "mid_layers": mid_idx,
            "edge_layers": edge_idx,
            "mid_stats": ms,
            "edge_stats": es,
            "edge_excl_L0_stats": es_no0,
            "edge_mean_over_mid": es["mean"] / ms["mean"],
            "edge_median_over_mid": es["median"] / ms["median"],
            "edge_excl_L0_mean_over_mid": es_no0["mean"] / ms["mean"],
            "L0_over_mid": snr[0] / ms["mean"],
            "L34_over_mid": snr[34] / ms["mean"],
        }
    return {
        "candidate_bands": band_reports,
        "inverse_curvature_weights_clipped4x": compute_inverse_curvature_weights(snr, clip_ratio=4.0),
    }


def _resolve_cached_gemma4_dir() -> Path:
    home = Path.home()
    repo_dir = home / ".cache" / "huggingface" / "hub" / "models--google--gemma-4-E2B-it" / "snapshots"
    _require(repo_dir.is_dir(), "MISSING_GEMMA4_CACHE", "cached google/gemma-4-E2B-it snapshots dir missing")
    exact = repo_dir / EXPECTED_SNAPSHOT_REV
    if exact.is_dir():
        return exact
    snaps = sorted([p for p in repo_dir.iterdir() if p.is_dir()])
    _require(len(snaps) >= 1, "EMPTY_GEMMA4_CACHE", "no snapshot dirs in gemma-4-E2B-it cache")
    return snaps[-1]


def run_measure_cpu(skip_forward: bool = False) -> dict[str, Any]:
    """Run full CPU-only architecture audit, A_16-BlockH4 residual check, and 35L trajectory profile."""
    _require_torch()
    _require(
        os.environ.get("CUDA_VISIBLE_DEVICES", None) == "",
        "CUDA_MUST_BE_DISABLED",
        "Set CUDA_VISIBLE_DEVICES='' for CPU-only prep",
    )
    t0 = time.perf_counter()
    g_dir = _resolve_cached_gemma4_dir()
    st_path = g_dir / "model.safetensors"
    cfg_path = g_dir / "config.json"
    _require(st_path.is_file() and cfg_path.is_file(), "MISSING_GEMMA4_FILES", "model.safetensors or config.json missing")

    cfg_raw = parse_json_bytes_strict(cfg_path.read_bytes(), "gemma4_config")
    tcfg = cfg_raw["text_config"]
    arch_spec = build_gemma4_35layer_arch_spec(
        num_layers=int(tcfg["num_hidden_layers"]),
        num_kv_shared_layers=int(tcfg["num_kv_shared_layers"]),
        hidden_size=int(tcfg["hidden_size"]),
        head_dim=int(tcfg["head_dim"]),
        global_head_dim=int(tcfg["global_head_dim"]),
        num_attention_heads=int(tcfg["num_attention_heads"]),
        num_kv_heads=int(tcfg["num_key_value_heads"]),
        intermediate_size=int(tcfg["intermediate_size"]),
        ple_dim=int(tcfg["hidden_size_per_layer_input"]),
        use_double_wide_mlp=bool(tcfg["use_double_wide_mlp"]),
        layer_types=list(tcfg["layer_types"]),
    )

    # 1) Exact parameter breakdown across all 2,011 safetensors tensors
    categories: dict[str, dict[str, int]] = {}
    def _acc_cat(cat: str, nparams: int, nbytes: int) -> None:
        if cat not in categories:
            categories[cat] = {"tensors": 0, "params": 0, "bf16_bytes": 0}
        categories[cat]["tensors"] += 1
        categories[cat]["params"] += nparams
        categories[cat]["bf16_bytes"] += nbytes

    extra_2d_linears_compat: list[dict[str, Any]] = []
    with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
        keys = list(f_st.keys())
        for k in sorted(keys):
            sl = f_st.get_slice(k)
            shape = list(sl.get_shape())
            nparams = 1
            for d in shape:
                nparams *= int(d)
            nbytes = nparams * 2  # all BF16
            if k.startswith("model.vision_tower."):
                _acc_cat("vision_tower", nparams, nbytes)
            elif k.startswith("model.audio_tower."):
                _acc_cat("audio_tower", nparams, nbytes)
            elif k.startswith("model.embed_vision."):
                _acc_cat("embed_vision", nparams, nbytes)
            elif k.startswith("model.embed_audio."):
                _acc_cat("embed_audio", nparams, nbytes)
            elif "embed_tokens_per_layer" in k:
                _acc_cat("text_ple_embed_table", nparams, nbytes)
            elif k == "model.language_model.embed_tokens.weight":
                _acc_cat("text_token_embed_tied_lm_head", nparams, nbytes)
            elif k == "model.language_model.per_layer_model_projection.weight":
                _acc_cat("text_ple_projections", nparams, nbytes)
                extra_2d_linears_compat.append({
                    "name": k,
                    "shape": shape,
                    "compat_blockh4_g128": (shape[1] % GROUP_SIZE == 0 and shape[0] % 16 == 0),
                })
            elif k.startswith("model.language_model.layers."):
                lid = int(k.split(".")[3])
                is_shared = lid >= arch_spec["first_kv_shared_layer_idx"]
                if is_shared and any(f".self_attn.{nm}" in k for nm in ("k_proj", "v_proj", "k_norm", "v_norm")):
                    _acc_cat("text_dead_kv_shared_ignored", nparams, nbytes)
                elif ".self_attn." in k and len(shape) == 2:
                    _acc_cat("text_live_attn_linear", nparams, nbytes)
                elif ".mlp." in k and len(shape) == 2:
                    _acc_cat("text_live_mlp_linear", nparams, nbytes)
                elif "per_layer" in k and len(shape) == 2:
                    _acc_cat("text_ple_projections", nparams, nbytes)
                else:
                    _acc_cat("text_live_norms_and_scalars", nparams, nbytes)
            else:
                _acc_cat("text_other_norms", nparams, nbytes)

    total_params = sum(v["params"] for v in categories.values())
    total_bf16_bytes = sum(v["bf16_bytes"] for v in categories.values())
    eff_text_params = (
        categories["text_live_attn_linear"]["params"]
        + categories["text_live_mlp_linear"]["params"]
        + categories["text_ple_projections"]["params"]
        + categories["text_token_embed_tied_lm_head"]["params"]
        + categories["text_live_norms_and_scalars"]["params"]
        + categories["text_other_norms"]["params"]
    )
    live_backbone_2d = (
        categories["text_live_attn_linear"]["params"]
        + categories["text_live_mlp_linear"]["params"]
        + categories["text_ple_projections"]["params"]
    )
    vram_budget = estimate_gemma4_vram_budget_mib(
        live_backbone_linear_params=live_backbone_2d,
        tied_embed_params=categories["text_token_embed_tied_lm_head"]["params"],
        ple_table_params=categories["text_ple_embed_table"]["params"],
        vision_plus_audio_params=(
            categories["vision_tower"]["params"]
            + categories["audio_tower"]["params"]
            + categories["embed_vision"]["params"]
            + categories["embed_audio"]["params"]
        ),
    )

    # 2) Representative 5-layer CPU SiliQuant A_16-BlockH4 + E_l = W_BF16 - W_A16 residual check
    t_q0 = time.perf_counter()
    cw = _build_c16_11_4_torch()
    h4 = _sylvester_h4()
    rep_records: list[dict[str, Any]] = []
    tot_syn_errs = 0
    tot_oob_groups = 0
    with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
        for lid in REPRESENTATIVE_LAYERS:
            linfo = arch_spec["layers"][lid]
            projs = list(linfo["live_attn_projs"])
            for ptype in projs:
                tname = f"model.language_model.layers.{lid}.self_attn.{ptype}.weight"
                w_bf16 = f_st.get_tensor(tname).to(torch.float32)
                w_f2 = float((w_bf16 * w_bf16).sum().item())

                wq_h4, syn_h4, oob_h4, crest_raw, crest_h4 = _quantize_a16_cpu(w_bf16, cw, h4=h4)
                tot_syn_errs += syn_h4
                tot_oob_groups += oob_h4
                svd_h4 = _svd_residual_metrics(w_bf16 - wq_h4, w_f2)

                # Unrotated RTN 4.5-bit matched (qmax=11) & strict <= 4.5 bpw (qmax=9)
                w_rtn11 = _quantize_rtn_symmetric(w_bf16, qmax=11, group_size=GROUP_SIZE)
                rtn11_e2 = float(((w_bf16 - w_rtn11) ** 2).sum().item())
                w_rtn9 = _quantize_rtn_symmetric(w_bf16, qmax=9, group_size=GROUP_SIZE)
                rtn9_e2 = float(((w_bf16 - w_rtn9) ** 2).sum().item())

                # Unrotated A_16-Axis check on q_proj & o_proj of representative layers to verify Block-H4 gain
                axis_ratio = None
                if ptype in ("q_proj", "o_proj"):
                    wq_ax, syn_ax, oob_ax, _, _ = _quantize_a16_cpu(w_bf16, cw, h4=None)
                    tot_syn_errs += syn_ax
                    tot_oob_groups += oob_ax
                    ax_e2 = float(((w_bf16 - wq_ax) ** 2).sum().item())
                    axis_ratio = ax_e2 / max(svd_h4["e_fro2"], 1e-30)

                rep_records.append({
                    "layer_idx": lid,
                    "layer_type": linfo["layer_type"],
                    "kv_sharing_mode": linfo["kv_sharing_mode"],
                    "proj": ptype,
                    "shape": list(w_bf16.shape),
                    "syndrome_errors": syn_h4,
                    "oob_groups": oob_h4,
                    "rel_err": svd_h4["rel_err"],
                    "cos_max_r4": svd_h4["cos_max_r4"],
                    "top4_energy_frac": svd_h4["top4_energy_frac"],
                    "stable_rank": svd_h4["stable_rank"],
                    "rtn45_q11_mse_over_a16_h4": rtn11_e2 / max(svd_h4["e_fro2"], 1e-30),
                    "rtn45_q09_mse_over_a16_h4": rtn9_e2 / max(svd_h4["e_fro2"], 1e-30),
                    "a16_axis_mse_over_a16_h4": axis_ratio,
                    "crest_raw": crest_raw,
                    "crest_block_h4": crest_h4,
                })
    t_quant_s = time.perf_counter() - t_q0
    _require(tot_syn_errs == 0, "A16_SYNDROME_FAIL", f"syndrome_errors={tot_syn_errs}")
    _require(tot_oob_groups == 0, "A16_OOB_FAIL", f"oob_groups={tot_oob_groups}")

    # 3) Full 35-layer Gemma4TextModel laminar trajectory measurement (CPU-only BF16)
    traj_section: dict[str, Any] = {"skipped": skip_forward}
    t_fwd_s = 0.0
    if not skip_forward:
        home = Path.home()
        wt_pq = (
            home
            / ".cache"
            / "huggingface"
            / "hub"
            / "datasets--Salesforce--wikitext"
            / "snapshots"
            / "b08601e04326c79dfdd32d625aee71d232d685c3"
            / "wikitext-2-raw-v1"
            / "test-00000-of-00001.parquet"
        )
        _require(wt_pq.is_file(), "MISSING_WT2", "cached WikiText-2 test parquet missing")
        tokenizer = AutoTokenizer.from_pretrained(str(g_dir), local_files_only=True)
        wt_table = pq.read_table(str(wt_pq))
        wt_texts = [t for t in wt_table.column("text").to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
        wt_full = "\n\n".join(wt_texts)
        wt_ids = tokenizer(wt_full, return_tensors="pt", add_special_tokens=False).input_ids[0]
        n_wt_avail = int(wt_ids.numel()) // SEQ_LEN
        rng_s172 = random.Random(SEED_S172)
        wt_indices = sorted(rng_s172.sample(range(n_wt_avail), N_WIKI_CHUNKS))
        wt_chunks = [wt_ids[idx * SEQ_LEN : (idx + 1) * SEQ_LEN] for idx in wt_indices]

        stdlib_dir = Path(json.__file__).resolve().parent.parent
        py_pool: list[tuple[str, Any]] = []
        for rel in STDLIB_PY_MODULES:
            txt = (stdlib_dir / rel).read_bytes().decode("utf-8", errors="ignore")
            ids = tokenizer(txt, return_tensors="pt", add_special_tokens=False).input_ids[0]
            n_m = int(ids.numel()) // SEQ_LEN
            for j in range(n_m):
                py_pool.append((f"{rel}#chunk{j}", ids[j * SEQ_LEN : (j + 1) * SEQ_LEN]))
        py_pick = sorted(rng_s172.sample(range(len(py_pool)), N_PY_CHUNKS))
        py_chunks = [py_pool[i][1] for i in py_pick]
        py_labels = [py_pool[i][0] for i in py_pick]
        gen_chunks = torch.stack(wt_chunks + py_chunks, dim=0).contiguous()

        cd_prompts = build_countdown_train_prompts(seed=TRAIN_SPLIT_SEED, n_items=16)
        cd_toks = [tokenizer(p, return_tensors="pt", add_special_tokens=False).input_ids for p in cd_prompts]

        t_m0 = time.perf_counter()
        # Load ONLY text backbone (`Gemma4TextModel`) in native BF16 via meta+assign
        # (skips 0.9 GiB vision+audio towers and avoids redundant 2x memory spikes)
        from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding  # noqa: E402

        full_cfg = Gemma4Config(**cfg_raw)
        with torch.device("meta"):
            txt_model = Gemma4TextModel(full_cfg.text_config)
        txt_sd: dict[str, Any] = {}
        pfx = "model.language_model."
        valid_keys = set(txt_model.state_dict().keys())
        with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
            for k in f_st.keys():
                if k.startswith(pfx):
                    sub_k = k[len(pfx) :]
                    if sub_k in valid_keys:
                        txt_sd[sub_k] = f_st.get_tensor(k)
        missing_k, unexpected_k = txt_model.load_state_dict(txt_sd, strict=False, assign=True)
        del txt_sd
        _require(len(unexpected_k) == 0, "UNEXPECTED_TXT_KEYS", f"unexpected: {unexpected_k[:5]}")
        _require(len(missing_k) == 0, "MISSING_TXT_KEYS", f"missing: {missing_k[:5]}")
        txt_model.embed_tokens.register_buffer(
            "embed_scale", torch.tensor(txt_model.embed_tokens.scalar_embed_scale), persistent=False
        )
        txt_model.embed_tokens_per_layer.register_buffer(
            "embed_scale", torch.tensor(txt_model.embed_tokens_per_layer.scalar_embed_scale), persistent=False
        )
        txt_model.rotary_emb = Gemma4TextRotaryEmbedding(full_cfg.text_config, device="cpu")
        meta_rem = [
            n for n, t in list(txt_model.named_parameters()) + list(txt_model.named_buffers()) if t.is_meta
        ]
        _require(len(meta_rem) == 0, "META_TENSORS_REMAIN", f"meta left: {meta_rem[:5]}")
        txt_model.eval()
        t_load_s = time.perf_counter() - t_m0

        t_f0 = time.perf_counter()
        gen_batches: list[list[Any]] = []
        with torch.no_grad():
            for i in range(gen_chunks.shape[0]):
                out = txt_model(gen_chunks[i : i + 1], output_hidden_states=True, use_cache=False)
                gen_batches.append([hs.cpu() for hs in out.hidden_states])
                del out
        gen_traj = compute_trajectory_metrics_from_batches(gen_batches, window_k=WINDOW_K)
        gen_bands = summarize_gemma4_bands(gen_traj["per_layer"])
        t_gen_s = time.perf_counter() - t_f0

        t_c0 = time.perf_counter()
        cd_batches: list[list[Any]] = []
        with torch.no_grad():
            for inp in cd_toks:
                out = txt_model(inp, output_hidden_states=True, use_cache=False)
                cd_batches.append([hs.cpu() for hs in out.hidden_states])
                del out
        cd_traj = compute_trajectory_metrics_from_batches(cd_batches, window_k=WINDOW_K)
        cd_bands = summarize_gemma4_bands(cd_traj["per_layer"])
        t_cd_s = time.perf_counter() - t_c0
        del txt_model
        t_fwd_s = t_load_s + t_gen_s + t_cd_s

        traj_section = {
            "skipped": False,
            "model_dtype": "bfloat16",
            "load_s": round(t_load_s, 3),
            "general_8x256_s": round(t_gen_s, 3),
            "countdown_16_s": round(t_cd_s, 3),
            "corpora": {
                "wikitext2_chunk_indices": wt_indices,
                "python_chunk_sources": py_labels,
                "countdown_train_seed": TRAIN_SPLIT_SEED,
                "n_countdown_prompts": len(cd_prompts),
            },
            "general_8x256": {"trajectory": gen_traj, "band_analysis": gen_bands},
            "countdown_16": {"trajectory": cd_traj, "band_analysis": cd_bands},
        }

    total_wall_s = time.perf_counter() - t0
    return {
        "schema": SCHEMA_MEASURE,
        "track_id": "TRACK-S182",
        "model_id": MODEL_ID,
        "snapshot_revision": g_dir.name,
        "cpu_only": True,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "transformers_version": transformers.__version__,
        "native_gemma4_supported": hasattr(transformers, "Gemma4ForConditionalGeneration"),
        "wall_clock_s": {
            "a16_residual_5layers_s": round(t_quant_s, 3),
            "forward_35L_trajectory_s": round(t_fwd_s, 3),
            "total_s": round(total_wall_s, 3),
        },
        "checkpoint_parameter_breakdown": {
            "total_tensors": len(keys),
            "total_params": total_params,
            "total_bf16_bytes": total_bf16_bytes,
            "effective_text_params_excl_ple_mm_dead": eff_text_params,
            "live_backbone_2d_linear_params": live_backbone_2d,
            "categories": categories,
            "extra_2d_compatibility": extra_2d_linears_compat,
        },
        "architecture_35layer_map": arch_spec,
        "vram_roofline_rtx3080": vram_budget,
        "representative_5layer_siliquant_a16_check": {
            "layers_tested": list(REPRESENTATIVE_LAYERS),
            "total_matrices_tested": len(rep_records),
            "total_syndrome_errors": tot_syn_errs,
            "total_oob_groups": tot_oob_groups,
            "mean_rtn45_q11_mse_over_a16_h4": sum(r["rtn45_q11_mse_over_a16_h4"] for r in rep_records) / len(rep_records),
            "mean_rtn45_q09_mse_over_a16_h4": sum(r["rtn45_q09_mse_over_a16_h4"] for r in rep_records) / len(rep_records),
            "mean_cos_max_r4": sum(r["cos_max_r4"] for r in rep_records) / len(rep_records),
            "max_cos_max_r4": max(r["cos_max_r4"] for r in rep_records),
            "matrices": rep_records,
        },
        "laminar_trajectory_35L": traj_section,
    }


def run_selftest() -> dict[str, Any]:
    """Fast pure-Python deterministic CPU self-test (`3x -I` bit-identical)."""
    cws = enumerate_c16_11_4_codewords_py()
    _require(len(cws) == 2048, "BAD_CW_COUNT", f"expected 2048, got {len(cws)}")
    syn_err = sum(check_a16_syndrome_py(cw) for cw in cws)
    _require(syn_err == 0, "BAD_CW_SYNDROME", f"codewords failed syndrome: {syn_err}")

    # Single-bit error must trigger nonzero syndrome
    corrupt = list(cws[123])
    corrupt[7] ^= 1
    _require(check_a16_syndrome_py(corrupt) == 1, "MISSED_SEC", "1-bit flip not caught")

    arch = build_gemma4_35layer_arch_spec()
    _require(arch["num_layers"] == 35, "BAD_NLAYERS", "expected 35 layers")
    _require(arch["first_kv_shared_layer_idx"] == 15, "BAD_FIRST_SHARED", "expected 15")
    _require(arch["kv_store_layers"] == [13, 14], "BAD_STORE", f"got {arch['kv_store_layers']}")
    _require(arch["all_layer_linears_compatible"] is True, "BAD_COMPAT", "expected 100% compat")

    vram = estimate_gemma4_vram_budget_mib()
    _require(vram["fits_under_6p5gib"]["a16_45bpw_cpu_ple_exact_bf16"] is True, "VRAM_CPU_PLE_FAIL", "must fit <6.5 GiB")
    _require(vram["fits_under_6p5gib"]["full_multimodal_bf16_gpu"] is False, "VRAM_BF16_FAIL", "full BF16 must exceed 6.5 GiB")

    phi4 = plastic_ratio_float(4)
    _require(abs((phi4 ** 5) - phi4 - 1.0) < 1e-12, "BAD_PHI4", f"phi4 residual {(phi4**5)-phi4-1.0}")

    snr_toy = [12.0, 2.0, 0.5, 0.4, 0.5, 3.0]
    w_icw = compute_inverse_curvature_weights(snr_toy, clip_ratio=4.0)
    _require(abs(sum(w_icw) / len(w_icw) - 1.0) < 1e-12, "BAD_ICW_MEAN", "mean != 1")
    _require(w_icw[3] > w_icw[0] and w_icw[3] > w_icw[5], "BAD_ICW_ORDER", "mid must exceed edges")

    prompts = build_countdown_train_prompts(seed=TRAIN_SPLIT_SEED, n_items=16)
    _require(len(prompts) == 16, "BAD_PROMPTS", f"got {len(prompts)}")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": "TRACK-S182",
        "a16_codewords_verified": len(cws),
        "gemma4_layers": arch["num_layers"],
        "gemma4_live_layer_2d_linears": arch["n_live_layer_2d_linears"],
        "gemma4_lora_r4_all_35L_d": arch["tot_lora_r4_attn_d_all_35L"],
        "vram_cpu_ple_a16_mib": vram["estimates_mib"]["a16_45bpw_cpu_ple_exact_bf16"],
        "phi4_qmc_root": round(phi4, 12),
        "n_countdown_prompts": len(prompts),
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


def check_json_artifact(path_obj: Path) -> dict[str, Any]:
    _require(path_obj.is_file(), "MISSING_FILE", f"not found: {path_obj}")
    _require(not path_obj.is_symlink(), "SYMLINK_FORBIDDEN", f"symlink forbidden: {path_obj}")
    doc = parse_json_bytes_strict(path_obj.read_bytes(), path_obj.name)
    schema = doc.get("schema")
    if schema == SCHEMA_MEASURE:
        rep = doc["representative_5layer_siliquant_a16_check"]
        _require(rep["total_syndrome_errors"] == 0, "NONZERO_SYNDROME", "expected 0 syndromes")
        _require(rep["total_oob_groups"] == 0, "NONZERO_OOB", "expected 0 OOB")
        _require(doc["architecture_35layer_map"]["all_layer_linears_compatible"] is True, "INCOMPAT_LAYERS", "incompat")
        return {"status": "PASS", "schema": schema, "layers": 35, "syndrome_errors": 0}
    if schema == "aletheia.w22.preregistration.v2":
        gates = doc.get("kill_gates", {})
        for gid in ("KG-GM1", "KG-GM2", "KG-GM3"):
            _require(gid in gates, "MISSING_GATE", f"missing kill gate {gid}")
        inv = doc["hardware_and_governance_invariants"]
        _require(inv["weights_stored_in_expedition"] == 0, "BAD_WEIGHTS_INV", "weights must be 0")
        _require(inv["backprop_bytes"] == 0, "BAD_BACKPROP_INV", "backprop must be 0")
        _require(inv["secded_syndrome_tolerance"] == 0, "BAD_SECDED_INV", "secded must be 0")
        return {"status": "PASS", "schema": schema, "gates": sorted(gates.keys())}
    raise S182Error("UNKNOWN_SCHEMA", f"unsupported schema {schema!r}")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="s182_gemma4_prep.py",
        description="Track S182 CPU-only Gemma-4-E2B-it architecture audit & SiliQuant prep",
        allow_abbrev=False,
    )
    grp = parser.add_mutually_exclusive_group(required=False)
    grp.add_argument("--selftest", action="store_true", help="Run fast pure-Python CPU self-test (default)")
    grp.add_argument("--measure", action="store_true", help="Run full CPU measurements on cached Gemma-4-E2B-it")
    grp.add_argument("--check", type=str, default=None, help="Strictly validate measurement or prereg JSON")
    parser.add_argument("--skip-forward", action="store_true", help="Skip 35L forward pass during --measure")
    parser.add_argument("--out", type=str, default=str(TRACK_DIR / "gemma4_cpu_prep_measurements.json"))
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.selftest or (not args.measure and args.check is None):
            out = run_selftest()
            sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
            return 0
        if args.measure:
            res = run_measure_cpu(skip_forward=bool(args.skip_forward))
            out_path = Path(args.out)
            atomic_write_bytes(out_path, pretty_json_bytes(res))
            summary = {
                "status": "OK",
                "out": out_path.name,
                "wall_s": res["wall_clock_s"],
                "syn": res["representative_5layer_siliquant_a16_check"]["total_syndrome_errors"],
                "oob": res["representative_5layer_siliquant_a16_check"]["total_oob_groups"],
                "mean_rtn45_q11_over_a16_h4": round(
                    res["representative_5layer_siliquant_a16_check"]["mean_rtn45_q11_mse_over_a16_h4"], 4
                ),
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.check is not None:
            res = check_json_artifact(Path(args.check))
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        return 2
    except S182Error as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
