#!/usr/bin/env python3
"""Track S179 (`EXP-Q73` Prep) — CPU-Only Mechanistic Tomography Probe (`0` GPU use).

Measures on real cached `Qwen/Qwen2.5-1.5B` (28L) and `Qwen2.5-1.5B-Siliquant-A16-BlockH4`
(`81,887,232` A_16 blocks) plus pinned `S172` / `S175c` / `S175d` telemetry:
  1. Full 28-layer laminar trajectory profile (`step_norm_rel`, `state_turn`, `streamline_crossing`,
     `dx_turn_all`, `E_BB`, `T_lam`, `T_sph`) on `S172` held-out WT2+Python chunks and `S175d`
     Countdown train prompts, comparing `B2_MidStack_P216` (`L10..23`) vs frozen edge cliffs
     (`L0..9`, `L24..27`) and computing inverse-curvature mask weights (`1 / step_norm_rel`).
  2. Exact quantization residual `E_l = W_BF16 - W_A16` across all `196` quantized linears
     (`112` q/k/v/o LoRA targets + `84` MLP linears): `0`-syndrome check, relative error,
     top-4/top-8 singular energy fraction (`cos_max(r=4)` ceiling for rank-4 LoRA), stable rank,
     and `Block-H4` spectral preconditioning vs un-rotated group-128 `RTN` (`4-bit` / `axis`).
  3. Exact ES gradient SNR / variance scaling (`d_S / P` + Hessian trace decomposition) from
     theory and `S175d` `B1` vs `B2` telemetry.

Governance:
  - Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU allocation.
  - Zero bare asserts, zero unseeded RNG, zero personal home-path literals, `WEIGHTS = 0`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import random
import stat
import sys
import time
from typing import Any, Sequence

try:
    import pyarrow.parquet as pq
    import torch
    from safetensors import safe_open
    from transformers import AutoModelForCausalLM, AutoTokenizer

    _HAS_TORCH = True
except ModuleNotFoundError:
    pq = None  # type: ignore[assignment]
    torch = None  # type: ignore[assignment]
    safe_open = None  # type: ignore[assignment]
    AutoModelForCausalLM = None  # type: ignore[assignment]
    AutoTokenizer = None  # type: ignore[assignment]
    _HAS_TORCH = False

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
SCHEMA_MEASURE = "aletheia.s179.cpu_tomography_prep.v1"
SCHEMA_SELFTEST = "aletheia.s179.cpu_selftest.v1"

SEED_S172 = 20261126
TRAIN_SPLIT_SEED = 175001
SEQ_LEN = 256
N_WIKI_CHUNKS = 4
N_PY_CHUNKS = 4
WINDOW_K = 8
GROUP_SIZE = 128

N_LAYERS_15B = 28
HIDDEN_SIZE_15B = 1536
KV_SIZE_15B = 256
LORA_RANK = 4
N_PAIRS_15B = 6
MIDSTACK_P216 = tuple(range(10, 24))
EARLY_EDGE = tuple(range(0, 10))
LATE_EDGE = tuple(range(24, 28))
COMBINED_EDGE = EARLY_EDGE + LATE_EDGE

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


class S179Error(ValueError):
    """Fail-closed typed error for Track S179 CPU prep."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S179Error(code, message)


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
        raise S179Error("JSON_NONFINITE", f"{label}: non-finite {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S179Error:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S179Error("JSON_SYNTAX", f"{label}: {exc}") from exc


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


def compute_es_snr_and_variance_stats(d_subspace: int, n_pairs: int) -> dict[str, float]:
    """Exact antithetic ES gradient variance & cosine SNR scaling on subspace dimension d_subspace."""
    _require(d_subspace >= 1 and n_pairs >= 1, "BAD_ES_DIMS", "d_subspace and n_pairs must be >= 1")
    d_f = float(d_subspace)
    p_f = float(n_pairs)
    d_over_p = d_f / p_f
    var_ratio = (d_f + 1.0) / p_f
    cos_snr = math.sqrt(p_f / (p_f + d_f + 1.0))
    return {
        "d_subspace": d_subspace,
        "n_pairs": n_pairs,
        "d_over_p": d_over_p,
        "grad_rel_variance": var_ratio,
        "expected_step_cosine_snr": cos_snr,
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


def build_countdown_train_prompts(seed: int = TRAIN_SPLIT_SEED, n_items: int = 16) -> list[str]:
    """Reproduce exact Track S175d 16-item Countdown train split prompts (zero test touch)."""
    rng = random.Random(seed)
    demo_keys = {((2, 3, 5), 13), ((3, 4, 6), 30), ((2, 7, 9), 11)}
    seen = set(demo_keys)
    ops = (("+", lambda x, y: x + y), ("-", lambda x, y: x - y), ("*", lambda x, y: x * y))
    prompts: list[str] = []
    while len(prompts) < n_items:
        a, b, c = rng.randint(2, 12), rng.randint(2, 12), rng.randint(2, 12)
        use_two = (len(prompts) % 2) == 1
        s1, f1 = rng.choice(ops)
        v1 = f1(a, b)
        if use_two:
            s2, f2 = rng.choice(ops)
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


def compute_trajectory_metrics_from_batches(
    states_batches: Sequence[Sequence[Any]],
    *,
    window_k: int = WINDOW_K,
) -> dict[str, Any]:
    """Compute exact Track S172 trajectory laminarity metrics averaged across token batches."""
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
    acc_sep_turn = [0.0] * l_layers
    acc_log_jac = [0.0] * l_layers
    acc_x_norm = [0.0] * n_depths
    acc_dx_norm = [0.0] * l_layers
    tot_tokens = 0
    tot_sep_tokens = 0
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
            sep = h[:, :, 1:, :] - h[:, :, :-1, :]
            sep_norm = torch.linalg.vector_norm(sep, dim=-1)
            sep_unit = sep / (sep_norm.unsqueeze(-1) + eps)
            sep_turn = 1.0 - (sep_unit[:, 1:, :, :] * sep_unit[:, :-1, :, :]).sum(dim=-1)
            log_jac = torch.abs(torch.log((sep_norm[:, 1:, :] + eps) / (sep_norm[:, :-1, :] + eps)))
            tot_sep_tokens += bsz * (seq_t - 1)
            for lv in range(l_layers):
                acc_sep_turn[lv] += float(sep_turn[:, lv, :].sum().item())
                acc_log_jac[lv] += float(log_jac[:, lv, :].sum().item())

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
    fst = float(max(tot_sep_tokens, 1))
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
            "streamline_sep_turn": [v / fst for v in acc_sep_turn] if tot_sep_tokens > 0 else [],
            "log_jac_div": [v / fst for v in acc_log_jac] if tot_sep_tokens > 0 else [],
        },
    }


def _summarize_band_profile(per_layer: dict[str, list[float]]) -> dict[str, Any]:
    snr = per_layer["step_norm_rel"]
    st = per_layer["state_turn"]
    cr = per_layer["streamline_crossing"]

    def _stats(indices: Sequence[int], arr: Sequence[float]) -> dict[str, float]:
        vals = sorted(float(arr[i]) for i in indices)
        n = len(vals)
        mid_v = vals[n // 2] if (n % 2 == 1) else 0.5 * (vals[n // 2 - 1] + vals[n // 2])
        return {
            "count": n,
            "mean": sum(vals) / float(n),
            "median": mid_v,
            "min": vals[0],
            "max": vals[-1],
        }

    mid_s = _stats(MIDSTACK_P216, snr)
    early_s = _stats(EARLY_EDGE, snr)
    early_no0_s = _stats(tuple(range(1, 10)), snr)
    late_s = _stats(LATE_EDGE, snr)
    comb_s = _stats(COMBINED_EDGE, snr)
    comb_no0_s = _stats(tuple(range(1, 10)) + LATE_EDGE, snr)

    out: dict[str, Any] = {
        "step_norm_rel_bands": {
            "midstack_L10_23": mid_s,
            "early_edge_L0_9": early_s,
            "early_edge_L1_9_excl_L0": early_no0_s,
            "late_edge_L24_27": late_s,
            "combined_edge_14L": comb_s,
            "combined_edge_13L_excl_L0": comb_no0_s,
        },
        "ratios_vs_midstack_step_norm_rel": {
            "combined_edge_mean_over_mid": comb_s["mean"] / mid_s["mean"],
            "combined_edge_median_over_mid": comb_s["median"] / mid_s["median"],
            "combined_edge_excl_L0_mean_over_mid": comb_no0_s["mean"] / mid_s["mean"],
            "early_L0_9_mean_over_mid": early_s["mean"] / mid_s["mean"],
            "early_L1_9_mean_over_mid": early_no0_s["mean"] / mid_s["mean"],
            "late_L24_27_mean_over_mid": late_s["mean"] / mid_s["mean"],
            "L0_over_mid_mean": snr[0] / mid_s["mean"],
            "L27_over_mid_mean": snr[27] / mid_s["mean"],
        },
        "state_turn_bands": {
            "midstack_L10_23": _stats(MIDSTACK_P216, st),
            "combined_edge_14L": _stats(COMBINED_EDGE, st),
            "combined_edge_13L_excl_L0": _stats(tuple(range(1, 10)) + LATE_EDGE, st),
            "late_edge_L24_27": _stats(LATE_EDGE, st),
        },
        "inverse_curvature_weights_clipped4x": compute_inverse_curvature_weights(snr, clip_ratio=4.0),
    }
    if cr:
        cr_mid = _stats(MIDSTACK_P216, cr)
        cr_edge = _stats(COMBINED_EDGE, cr)
        out["crossing_bands"] = {
            "midstack_L10_23": cr_mid,
            "combined_edge_14L": cr_edge,
            "edge_over_mid_mean": cr_edge["mean"] / cr_mid["mean"],
        }
    return out


def _sylvester_h4() -> Any:
    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32)
    h4 = torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0)
    return h4 / 2.0


def _quantize_rtn_symmetric(w_f32: Any, qmax: int, group_size: int = GROUP_SIZE) -> Any:
    xg = w_f32.reshape(-1, group_size)
    amax = xg.abs().amax(dim=1).clamp_min(1e-30)
    scale = (amax / float(qmax)).to(torch.float16).to(torch.float32).clamp_min(1e-30)
    q = torch.clamp(torch.round(xg / scale.unsqueeze(1)), -float(qmax), float(qmax))
    return (q * scale.unsqueeze(1)).reshape(w_f32.shape)


def _measure_1p5b_models_cpu() -> dict[str, Any]:
    _require_torch()
    t_start = time.perf_counter()
    home = Path.home()
    q_dir = (
        home
        / ".cache"
        / "huggingface"
        / "hub"
        / "models--Qwen--Qwen2.5-1.5B"
        / "snapshots"
        / "8faed761d45a263340a0528343f099c05c9a4323"
    )
    sq_dir = home / "hf-releases" / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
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
    _require(q_dir.is_dir(), "MISSING_QWEN_15B", "cached Qwen2.5-1.5B snapshot missing")
    _require(sq_dir.is_dir(), "MISSING_SQ_15B", "cached Qwen2.5-1.5B-Siliquant missing")
    _require(wt_pq.is_file(), "MISSING_WT2", "cached WikiText-2 test parquet missing")

    # 1) Weight-space & residual E_l = W_BF16 - W_A16 tomography across all 196 quantized linears
    if str(sq_dir) not in sys.path:
        sys.path.insert(0, str(sq_dir))
    from modeling_siliquant import dequantize_a16_weight  # noqa: E402

    sq_cfg = parse_json_bytes_strict((sq_dir / "config.json").read_bytes(), "sq_config")
    layer_map: dict[str, dict[str, Any]] = sq_cfg["siliquant_layer_map"]
    _require(len(layer_map) == 196, "BAD_LAYER_MAP", f"expected 196 quantized layers, got {len(layer_map)}")

    h4 = _sylvester_h4()
    total_syn_errors = 0
    per_layer_attn_res: list[dict[str, Any]] = [
        {"layer": l, "band": "midstack_p216" if l in MIDSTACK_P216 else "frozen_edge", "projs": {}}
        for l in range(N_LAYERS_15B)
    ]
    per_layer_mlp_res: list[dict[str, Any]] = [{"layer": l, "projs": {}} for l in range(N_LAYERS_15B)]

    t_w0 = time.perf_counter()
    with (
        safe_open(str(q_dir / "model.safetensors"), framework="pt", device="cpu") as f_fp,
        safe_open(str(sq_dir / "model.safetensors"), framework="pt", device="cpu") as f_sq,
    ):
        for lname in sorted(layer_map.keys()):
            meta = layer_map[lname]
            parts = lname.split(".")
            lid = int(parts[2])
            ptype = parts[4]
            n_ov = int(meta.get("n_overflow", 0))
            wq, syn = dequantize_a16_weight(
                f_sq.get_tensor(f"{lname}.qquot"),
                f_sq.get_tensor(f"{lname}.qham11"),
                f_sq.get_tensor(f"{lname}.scales_fp16_bits"),
                out_features=int(meta["out_features"]),
                in_features=int(meta["in_features"]),
                group_size=int(meta["group_size"]),
                rotation=str(meta["rotation"]),
                k_bits=int(meta["k_bits"]),
                qov_rowptr=f_sq.get_tensor(f"{lname}.qov_rowptr") if n_ov > 0 else None,
                qov_col=f_sq.get_tensor(f"{lname}.qov_col") if n_ov > 0 else None,
                qov_val=f_sq.get_tensor(f"{lname}.qov_val") if n_ov > 0 else None,
                colscale_fp32_bits=(
                    f_sq.get_tensor(f"{lname}.colscale_fp32_bits") if meta.get("has_colscale") else None
                ),
                perm_in=f_sq.get_tensor(f"{lname}.perm_in") if meta.get("has_perm_in") else None,
                verify_syndrome=True,
                target_dtype=torch.float32,
            )
            total_syn_errors += int(syn)
            w_bf16_f32 = f_fp.get_tensor(f"{lname}.weight").to(torch.float32)
            err = w_bf16_f32 - wq
            w_f2 = float((w_bf16_f32 * w_bf16_f32).sum().item())
            e_f2 = float((err * err).sum().item())
            rel_err = math.sqrt(e_f2 / max(w_f2, 1e-30))

            if parts[3] == "self_attn":
                # Exact singular spectrum of residual E_l via symmetric Gram matrix
                if err.shape[0] <= 256:
                    sv = torch.linalg.svdvals(err)
                else:
                    ev = torch.linalg.eigvalsh(err @ err.T)
                    sv = torch.sqrt(ev.clamp_min(0.0).flip(0))
                top4_e2 = float((sv[:4] ** 2).sum().item())
                top8_e2 = float((sv[:8] ** 2).sum().item())
                sig1_e2 = float((sv[0] ** 2).item())

                # Unrotated RTN 4-bit (qmax=7) and 4.5-bit matched (qmax=11) vs SiliQuant A16 Block-H4
                w_rtn4 = _quantize_rtn_symmetric(w_bf16_f32, qmax=7, group_size=GROUP_SIZE)
                rtn4_e2 = float(((w_bf16_f32 - w_rtn4) ** 2).sum().item())
                w_rtn45 = _quantize_rtn_symmetric(w_bf16_f32, qmax=11, group_size=GROUP_SIZE)
                rtn45_e2 = float(((w_bf16_f32 - w_rtn45) ** 2).sum().item())

                # Block-H4 peak-to-RMS crest reduction on input-group blocks
                w_rot = (w_bf16_f32.reshape(w_bf16_f32.shape[0], -1, 4) @ h4.T).reshape_as(w_bf16_f32)
                grp_raw = w_bf16_f32.reshape(-1, GROUP_SIZE)
                grp_rot = w_rot.reshape(-1, GROUP_SIZE)
                crest_raw = float((grp_raw.abs().amax(dim=1) / (grp_raw.pow(2).mean(dim=1).sqrt() + 1e-12)).mean().item())
                crest_rot = float((grp_rot.abs().amax(dim=1) / (grp_rot.pow(2).mean(dim=1).sqrt() + 1e-12)).mean().item())

                per_layer_attn_res[lid]["projs"][ptype] = {
                    "rel_err": rel_err,
                    "e_fro2": e_f2,
                    "w_fro2": w_f2,
                    "top4_energy_frac": top4_e2 / max(e_f2, 1e-30),
                    "top8_energy_frac": top8_e2 / max(e_f2, 1e-30),
                    "cos_max_r4": math.sqrt(top4_e2 / max(e_f2, 1e-30)),
                    "cos_max_r8": math.sqrt(top8_e2 / max(e_f2, 1e-30)),
                    "stable_rank": e_f2 / max(sig1_e2, 1e-30),
                    "rtn4_mse_over_a16": rtn4_e2 / max(e_f2, 1e-30),
                    "rtn45_mse_over_a16": rtn45_e2 / max(e_f2, 1e-30),
                    "crest_raw": crest_raw,
                    "crest_block_h4": crest_rot,
                }
            else:
                per_layer_mlp_res[lid]["projs"][ptype] = {
                    "rel_err": rel_err,
                    "e_fro2": e_f2,
                    "w_fro2": w_f2,
                }
    t_weights_s = time.perf_counter() - t_w0
    _require(total_syn_errors == 0, "A16_SYNDROME_FAIL", f"syndrome_errors={total_syn_errors}")

    # Aggregate midstack vs edge residual statistics
    def _agg_attn(indices: Sequence[int]) -> dict[str, float]:
        vals = [per_layer_attn_res[l]["projs"][p] for l in indices for p in ("q_proj", "k_proj", "v_proj", "o_proj")]
        n = float(len(vals))
        return {
            "n_matrices": len(vals),
            "mean_rel_err": sum(v["rel_err"] for v in vals) / n,
            "mean_top4_energy_frac": sum(v["top4_energy_frac"] for v in vals) / n,
            "mean_cos_max_r4": sum(v["cos_max_r4"] for v in vals) / n,
            "max_cos_max_r4": max(v["cos_max_r4"] for v in vals),
            "mean_stable_rank": sum(v["stable_rank"] for v in vals) / n,
            "mean_rtn4_mse_over_a16": sum(v["rtn4_mse_over_a16"] for v in vals) / n,
            "mean_rtn45_mse_over_a16": sum(v["rtn45_mse_over_a16"] for v in vals) / n,
            "mean_crest_raw": sum(v["crest_raw"] for v in vals) / n,
            "mean_crest_block_h4": sum(v["crest_block_h4"] for v in vals) / n,
        }

    # 2) Build exact S172 8 held-out chunks (4 WT2 + 4 Py, seed=20261126) + S175d 16 Countdown train prompts
    tokenizer = AutoTokenizer.from_pretrained(str(q_dir), local_files_only=True)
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

    # 3) Load Qwen2.5-1.5B FP32 on CPU & extract exact 28-layer trajectories
    t_m0 = time.perf_counter()
    model = AutoModelForCausalLM.from_pretrained(str(q_dir), local_files_only=True, dtype=torch.float32)
    model.eval()
    t_load_s = time.perf_counter() - t_m0

    t_f0 = time.perf_counter()
    gen_batches: list[list[Any]] = []
    with torch.no_grad():
        for i in range(gen_chunks.shape[0]):
            out = model(gen_chunks[i : i + 1], output_hidden_states=True, use_cache=False)
            gen_batches.append([hs.cpu() for hs in out.hidden_states])
            del out
    gen_traj = compute_trajectory_metrics_from_batches(gen_batches, window_k=WINDOW_K)
    gen_bands = _summarize_band_profile(gen_traj["per_layer"])
    t_gen_fwd_s = time.perf_counter() - t_f0

    t_c0 = time.perf_counter()
    cd_batches: list[list[Any]] = []
    with torch.no_grad():
        for inp in cd_toks:
            out = model(inp, output_hidden_states=True, use_cache=False)
            cd_batches.append([hs.cpu() for hs in out.hidden_states])
            del out
    cd_traj = compute_trajectory_metrics_from_batches(cd_batches, window_k=WINDOW_K)
    cd_bands = _summarize_band_profile(cd_traj["per_layer"])
    t_cd_fwd_s = time.perf_counter() - t_c0

    del model

    # 4) Load S172 (0.5B) & S175d (1.5B) pinned telemetry for exact SNR & curvature synthesis
    s172_doc = parse_json_bytes_strict(
        (EXPEDITION_DIR / "track-s172-laminar-data-flow-stage1" / "exp_q63a_results.json").read_bytes(),
        "s172_results",
    )
    s175d_doc = parse_json_bytes_strict(
        (EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "STAGE1_VERDICT.json").read_bytes(),
        "s175d_verdict",
    )

    s172_snr_05b = s172_doc["qwen25_05b"]["full_24L"]["per_layer"]["step_norm_rel"]
    s175d_b1 = s175d_doc["qwen15b_arm_summaries"]["B1_LoRA_ES_Uniform_28L"]
    s175d_b2 = s175d_doc["qwen15b_arm_summaries"]["B2_LoRA_ES_MidStack_P216"]
    s175d_b0 = s175d_doc["b0_base_1p5b_a16"]
    s175d_b1_runs = s175d_doc["qwen15b_seed_runs"]["B1_LoRA_ES_Uniform_28L"]
    s175d_b2_runs = s175d_doc["qwen15b_seed_runs"]["B2_LoRA_ES_MidStack_P216"]

    b1_mean_dw2 = sum(float(r["delta_w_rms"]) ** 2 for r in s175d_b1_runs) / float(len(s175d_b1_runs))
    b2_mean_dw2 = sum(float(r["delta_w_rms"]) ** 2 for r in s175d_b2_runs) / float(len(s175d_b2_runs))
    b1_kl = float(s175d_b1["mean_post_prompt_kl_to_b0"])
    b2_kl = float(s175d_b2["mean_post_prompt_kl_to_b0"])
    b1_wt2_d = float(s175d_b1["mean_wt2_test_nll"]) - float(s175d_b0["wt2_test_nll"])
    b2_wt2_d = float(s175d_b2["mean_wt2_test_nll"]) - float(s175d_b0["wt2_test_nll"])
    b1_gt_gain = float(s175d_b0["test_verified_gt_nll"]) - float(s175d_b1["mean_test_verified_gt_nll"])
    b2_gt_gain = float(s175d_b0["test_verified_gt_nll"]) - float(s175d_b2["mean_test_verified_gt_nll"])

    # Additive variance / Hessian trace inference (B1 = MidStack + Edge, 28L vs 14L).
    # Note: S175d delta_w_rms averages over active entries (28L for B1 vs 14L for B2), so total
    # squared perturbation energy at matched per-layer rms^2 scales 2:1 (14L mid + 14L edge vs 14L mid).
    kl_dens_b1 = b1_kl / b1_mean_dw2
    kl_dens_b1_mean = 0.5 * kl_dens_b1
    kl_dens_b2 = b2_kl / b2_mean_dw2
    kl_dens_edge_inferred = max(0.0, kl_dens_b1 - kl_dens_b2)
    wt2_dens_b1 = b1_wt2_d / b1_mean_dw2
    wt2_dens_b1_mean = 0.5 * wt2_dens_b1
    wt2_dens_b2 = b2_wt2_d / b2_mean_dw2
    wt2_dens_edge_inferred = max(0.0, wt2_dens_b1 - wt2_dens_b2)
    total_dw_energy_ratio_b1_over_b2 = 2.0 * (b1_mean_dw2 / b2_mean_dw2)

    d_per_layer = LORA_RANK * (
        (HIDDEN_SIZE_15B + HIDDEN_SIZE_15B) * 2 + (KV_SIZE_15B + HIDDEN_SIZE_15B) * 2
    )
    es_b1 = compute_es_snr_and_variance_stats(28 * d_per_layer, N_PAIRS_15B)
    es_b2 = compute_es_snr_and_variance_stats(14 * d_per_layer, N_PAIRS_15B)

    total_wall_s = time.perf_counter() - t_start
    return {
        "schema": SCHEMA_MEASURE,
        "track_id": "TRACK-S179",
        "cpu_only": True,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "wall_clock_summary_s": {
            "weights_dequant_and_svd_s": round(t_weights_s, 3),
            "qwen15b_load_s": round(t_load_s, 3),
            "general_8x256_forward_s": round(t_gen_fwd_s, 3),
            "countdown_16_forward_s": round(t_cd_fwd_s, 3),
            "total_s": round(total_wall_s, 3),
        },
        "corpora": {
            "general_s172_seed": SEED_S172,
            "wikitext2_chunk_indices": wt_indices,
            "python_chunk_sources": py_labels,
            "countdown_train_seed": TRAIN_SPLIT_SEED,
            "n_countdown_train_prompts": len(cd_prompts),
        },
        "siliquant_a16_residual_tomography": {
            "total_quantized_layers": len(layer_map),
            "total_syndrome_errors": total_syn_errors,
            "band_summary_attn_qkv_o": {
                "all_28L": _agg_attn(range(N_LAYERS_15B)),
                "midstack_p216_L10_23": _agg_attn(MIDSTACK_P216),
                "frozen_edge_14L": _agg_attn(COMBINED_EDGE),
                "early_edge_L0_9": _agg_attn(EARLY_EDGE),
                "late_edge_L24_27": _agg_attn(LATE_EDGE),
            },
            "per_layer_attn": per_layer_attn_res,
            "per_layer_mlp": per_layer_mlp_res,
        },
        "qwen15b_laminar_profile_general_8x256": {
            "trajectory": gen_traj,
            "band_analysis": gen_bands,
        },
        "qwen15b_laminar_profile_countdown_16": {
            "trajectory": cd_traj,
            "band_analysis": cd_bands,
        },
        "s172_qwen05b_reference_24L": {
            "step_norm_rel": s172_snr_05b,
            "l0": s172_snr_05b[0],
            "l23": s172_snr_05b[23],
            "mid_L8_19_mean": sum(s172_snr_05b[8:20]) / 12.0,
        },
        "s175d_es_snr_and_curvature_scaling": {
            "d_per_layer": d_per_layer,
            "b1_uniform_es": es_b1,
            "b2_midstack_es": es_b2,
            "b1_over_b2_d_over_p_ratio": es_b1["d_over_p"] / es_b2["d_over_p"],
            "b2_over_b1_snr_gain": es_b2["expected_step_cosine_snr"] / es_b1["expected_step_cosine_snr"],
            "b1_mean_dw_rms2": b1_mean_dw2,
            "b2_mean_dw_rms2": b2_mean_dw2,
            "total_dw_energy_ratio_b1_over_b2": total_dw_energy_ratio_b1_over_b2,
            "b1_gt_nll_gain": b1_gt_gain,
            "b2_gt_nll_gain": b2_gt_gain,
            "b1_prompt_kl": b1_kl,
            "b2_prompt_kl": b2_kl,
            "b1_wt2_delta": b1_wt2_d,
            "b2_wt2_delta": b2_wt2_d,
            "kl_curvature_density_b1_per_28L_rms2": kl_dens_b1,
            "kl_curvature_density_b1_mean_per_band": kl_dens_b1_mean,
            "kl_curvature_density_b2": kl_dens_b2,
            "kl_curvature_density_edge_inferred": kl_dens_edge_inferred,
            "kl_edge_over_mid_curvature_ratio": kl_dens_edge_inferred / kl_dens_b2,
            "wt2_curvature_density_b1_per_28L_rms2": wt2_dens_b1,
            "wt2_curvature_density_b1_mean_per_band": wt2_dens_b1_mean,
            "wt2_curvature_density_b2": wt2_dens_b2,
            "wt2_curvature_density_edge_inferred": wt2_dens_edge_inferred,
            "wt2_edge_over_mid_curvature_ratio": wt2_dens_edge_inferred / wt2_dens_b2,
        },
    }


def run_selftest() -> dict[str, Any]:
    """Fast pure-Python CPU self-test (3x -I bit-identical, zero external weights)."""
    snr_toy = [10.0, 1.0, 1.0, 1.0, 2.0, 4.0]
    w_inv = compute_inverse_curvature_weights(snr_toy, clip_ratio=4.0)
    mean_w = sum(w_inv) / float(len(w_inv))
    _require(abs(mean_w - 1.0) < 1e-12, "INV_MEAN_FAIL", f"mean={mean_w}")
    _require(w_inv[1] > w_inv[0] and w_inv[1] > w_inv[5], "INV_ORDER_FAIL", "mid weights should exceed edge cliffs")

    es_b1 = compute_es_snr_and_variance_stats(1089536, 6)
    es_b2 = compute_es_snr_and_variance_stats(544768, 6)
    _require(abs(es_b1["d_over_p"] / es_b2["d_over_p"] - 2.0) < 1e-12, "D_RATIO_FAIL", "expected 2.0x d/P ratio")
    _require(
        abs(es_b2["expected_step_cosine_snr"] / es_b1["expected_step_cosine_snr"] - math.sqrt(2.0)) < 1e-4,
        "SNR_RATIO_FAIL",
        "expected ~sqrt(2) SNR boost",
    )

    prompts = build_countdown_train_prompts(seed=TRAIN_SPLIT_SEED, n_items=16)
    _require(len(prompts) == 16, "PROMPT_COUNT_FAIL", f"got {len(prompts)}")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": "TRACK-S179",
        "d_over_p_b1": es_b1["d_over_p"],
        "d_over_p_b2": es_b2["d_over_p"],
        "snr_ratio_b2_over_b1": round(es_b2["expected_step_cosine_snr"] / es_b1["expected_step_cosine_snr"], 6),
        "toy_inv_curvature_weights": [round(x, 6) for x in w_inv],
        "n_countdown_train_prompts": len(prompts),
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


def check_measurements_file(path_obj: Path) -> dict[str, Any]:
    _require(path_obj.is_file(), "MISSING_FILE", f"not found: {path_obj}")
    _require(not path_obj.is_symlink(), "SYMLINK_FORBIDDEN", "symlink forbidden")
    doc = parse_json_bytes_strict(path_obj.read_bytes(), str(path_obj.name))
    _require(doc.get("schema") == SCHEMA_MEASURE, "BAD_SCHEMA", f"got {doc.get('schema')!r}")
    sq = doc["siliquant_a16_residual_tomography"]
    _require(sq["total_quantized_layers"] == 196, "BAD_LAYER_COUNT", "expected 196")
    _require(sq["total_syndrome_errors"] == 0, "NONZERO_SYNDROME", "expected 0 syndromes")
    snr_gen = doc["qwen15b_laminar_profile_general_8x256"]["trajectory"]["per_layer"]["step_norm_rel"]
    _require(len(snr_gen) == 28, "BAD_28L", f"got {len(snr_gen)}")
    return {"status": "PASS", "schema": doc["schema"], "layers": len(snr_gen), "syndrome_errors": 0}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="s179_cpu_tomography_prep.py",
        description="Track S179 CPU-only mechanistic prep probe",
        allow_abbrev=False,
    )
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--selftest", action="store_true", help="Run fast pure-Python CPU self-test")
    grp.add_argument("--measure", action="store_true", help="Run full CPU tomography measurements on Qwen2.5-1.5B")
    grp.add_argument("--check", type=str, default=None, help="Strictly validate cpu_prep_measurements.json")
    parser.add_argument("--out", type=str, default=str(TRACK_DIR / "cpu_prep_measurements.json"))
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.selftest:
            out = run_selftest()
            sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
            return 0
        if args.measure:
            res = _measure_1p5b_models_cpu()
            out_path = Path(args.out)
            atomic_write_bytes(out_path, pretty_json_bytes(res))
            summary = {
                "status": "OK",
                "out": out_path.name,
                "wall_s": res["wall_clock_summary_s"],
                "syn": res["siliquant_a16_residual_tomography"]["total_syndrome_errors"],
                "gen_edge_over_mid": round(
                    res["qwen15b_laminar_profile_general_8x256"]["band_analysis"]["ratios_vs_midstack_step_norm_rel"][
                        "combined_edge_mean_over_mid"
                    ],
                    4,
                ),
                "cd_edge_over_mid": round(
                    res["qwen15b_laminar_profile_countdown_16"]["band_analysis"]["ratios_vs_midstack_step_norm_rel"][
                        "combined_edge_mean_over_mid"
                    ],
                    4,
                ),
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.check is not None:
            res = check_measurements_file(Path(args.check))
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        return 2
    except S179Error as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
