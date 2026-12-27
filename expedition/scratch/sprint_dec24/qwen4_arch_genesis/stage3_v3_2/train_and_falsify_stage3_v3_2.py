#!/usr/bin/env python3
"""Unified Stage-3 RTX 3080 / Hopper Falsification Runner for FC-Static-Deep v3.

Integrates ALL Stage-3 modules cleanly with zero monolithic duplication:
  - Reusable core: vram_monitor.py (R2-10), finalizer.py (R2-11), kg_validator_v3_2.py
    (KG-V3-1..4 + R2-8a/8b/R3-1 + #8497 precision locks), pre_audit_cpu_gate.py (G1..G6).
  - Anti-shortcut variable-lag tasks: tasks_v3.py (std(dt)/L >= 0.15, kills dt=192).
  - Stage-3 models & kernels: architecture_v3.py wiring Astra's fused Triton kernels
    (`../fused_householder_delta.py` C<=32 FP32 IEEE & `../fused_sparse_gather_attn.py`
    FP32 logits -> BF16 gather incl. ALiBi biases) + pluggable `wd_csd` congruence hook
    (`wd_csd_calibrator.py`) + Hopper Dory 2.0 guard (`FLA_TILELANG=0`, `Triton>=3.7.1`).
  - Deterministic FP64 causal-leak check on ALL arms (eliminating Stage-2 qwen4 FP32 noise).
  - Zero bare asserts (R4-safe under python -O), H4=0, CPU-selftest RO-FS safe!
"""

from __future__ import annotations

import argparse
import copy
import gc
import json
import subprocess
import math
import os
import pathlib
import random
import sys
import time
from typing import Any

import torch
import torch.nn.functional as F

os.environ.setdefault("TRITON_DEFAULT_FP_FUSION", "1")

if __package__:
    from .architecture_v3_2 import (
        FCStaticDeepV3,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        STAGE3_CORE_ARMS,
        StaticFCStaticDeepV3Decoder,
        _load_stage2_baselines,
        build_arm_v3,
        charged_train_flops_per_seq_v3,
        check_hopper_triton_guard,
        count_params,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from .finalizer import (
        FinalizerSpec,
        atomic_write_json,
        check_writable_output_path,
        finalize_post_exit_vram,
    )
    from .pre_audit_cpu_gate import run_pre_audit_gate
    from .tasks_v3 import (
        IGNORE_INDEX,
        TASKS_V3_NAMES,
        get_task_generators,
        load_wikitext_bytes,
        curriculum_batch,
        sample_lm_window,
    )
    from .vram_monitor import (
        VRAM_ALLOC_CEILING_MIB,
        VRAM_ALLOC_HEADROOM_MIB,
        VRAM_CAP_MIB,
        PhysicalVRAMMonitor,
        enforce_phase_vram,
        finite_in_range,
        measure_device_vram_mib,
        require,
        safe_max_finite,
        safe_vram_max,
    )
else:
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from architecture_v3_2 import (
        FCStaticDeepV3,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        STAGE3_CORE_ARMS,
        StaticFCStaticDeepV3Decoder,
        _load_stage2_baselines,
        build_arm_v3,
        charged_train_flops_per_seq_v3,
        check_hopper_triton_guard,
        count_params,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from finalizer import (
        FinalizerSpec,
        atomic_write_json,
        check_writable_output_path,
        finalize_post_exit_vram,
    )
    from pre_audit_cpu_gate import run_pre_audit_gate
    from tasks_v3 import (
        IGNORE_INDEX,
        TASKS_V3_NAMES,
        get_task_generators,
        load_wikitext_bytes,
        curriculum_batch,
        sample_lm_window,
    )
    from vram_monitor import (
        VRAM_ALLOC_CEILING_MIB,
        VRAM_ALLOC_HEADROOM_MIB,
        VRAM_CAP_MIB,
        PhysicalVRAMMonitor,
        enforce_phase_vram,
        finite_in_range,
        measure_device_vram_mib,
        require,
        safe_max_finite,
        safe_vram_max,
    )

HARNESS_DIR = pathlib.Path(__file__).resolve().parent
IMMUTABLE_STAGE3_SEEDS = ("370", "371")
PARAM_PARITY_MAX_REL = 0.0005


def sqrt_token_ce_loss(logits: torch.Tensor, targets: torch.Tensor) -> torch.Tensor:
    """Weight nonempty sequence means by sqrt(supervised tokens), across all arms."""
    require(logits.ndim == 3 and targets.shape == logits.shape[:2], "Invalid logits/targets")
    work = logits.double() if logits.dtype == torch.float64 else logits.float()
    token_ce = F.cross_entropy(work.flatten(0, 1), targets.flatten(),
                               ignore_index=IGNORE_INDEX, reduction="none").view_as(targets)
    roots = (targets != IGNORE_INDEX).sum(1).to(work.dtype).sqrt()
    return (token_ce.sum(1) / roots.clamp_min(1)).sum() / roots.sum().clamp_min(1)


def wall_fraction(elapsed: float, slot: float) -> float:
    require(math.isfinite(elapsed) and elapsed >= 0 and math.isfinite(slot) and slot > 0, "Invalid clock")
    return min(elapsed / slot, 1.0)


def learning_rate(step: int, progress: float) -> float:
    """64 update warm-up, then slot cosine to 10% of peak."""
    return 0.0025 * min(1., (step+1)/64.) * (0.55 + 0.45*math.cos(math.pi*progress))


def build_fair_adamw_param_groups(model: torch.nn.Module, weight_decay: float = 0.1) -> list[dict[str, Any]]:
    """Stage-3 v3.1 Fix 4: Fair decoupled decay across ALL 4 arms (wd=0.1 on >=2D matrices, wd=0.0 on 1D scalars/norms/log_temp)."""
    decay_params: list[torch.nn.Parameter] = []
    no_decay_params: list[torch.nn.Parameter] = []
    for p in model.parameters():
        if not p.requires_grad:
            continue
        if p.ndim >= 2:
            decay_params.append(p)
        else:
            no_decay_params.append(p)
    groups: list[dict[str, Any]] = []
    if decay_params:
        groups.append({"params": decay_params, "weight_decay": float(weight_decay)})
    if no_decay_params:
        groups.append({"params": no_decay_params, "weight_decay": 0.0})
    return groups


EXPECTED_KILL_GATES_V3 = tuple(f"KG-V3.2-{i}" for i in range(1, 5))
EQ_WORK_FLOP_TOL = 0.0005
E2E_SPARSE_LOGIT_MAX_ERR = 0.50


def score_seed(arms: dict, post_exit: float | None) -> dict:
    """The only interface to the independent validator is a serialized record."""
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(HARNESS_DIR / "kg_validator_v3_2.py"), "--seed-json"],
        input=json.dumps({"arms": arms, "post_exit_vram_mib": post_exit}, allow_nan=False),
        text=True, capture_output=True, timeout=10, check=True,
        env={**os.environ, "CUDA_VISIBLE_DEVICES": ""},
    )
    return json.loads(proc.stdout)


# ---------------------------------------------------------------------------
# 1. Clean Snapshot / Rollback Helpers (B11 + N4)
# ---------------------------------------------------------------------------


def capture_full_training_snapshot(
    model: torch.nn.Module,
    opt: torch.optim.Optimizer,
    rng: random.Random,
    device: torch.device,
) -> dict[str, Any]:
    opt.zero_grad(set_to_none=True)
    raw_opt = opt.state_dict()
    opt_cpu = {
        "param_groups": copy.deepcopy(raw_opt["param_groups"]),
        "state": {
            pid: {sk: (sv.detach().cpu().clone() if torch.is_tensor(sv) else copy.deepcopy(sv)) for sk, sv in st.items()}
            for pid, st in raw_opt["state"].items()
        },
    }
    snap: dict[str, Any] = {
        "model": {k: v.detach().cpu().clone() for k, v in model.state_dict().items()},
        "opt": opt_cpu,
        "py_rng": rng.getstate(),
        "torch_rng": torch.get_rng_state().clone(),
    }
    if device.type == "cuda":
        snap["cuda_rng"] = [s.clone() for s in torch.cuda.get_rng_state_all()]
    return snap


def restore_full_training_snapshot(
    model: torch.nn.Module,
    opt: torch.optim.Optimizer,
    rng: random.Random,
    device: torch.device,
    snap: dict[str, Any],
) -> None:
    opt.zero_grad(set_to_none=True)
    model.load_state_dict({k: v.to(device) for k, v in snap["model"].items()})
    opt_rest = {
        "param_groups": copy.deepcopy(snap["opt"]["param_groups"]),
        "state": {
            pid: {
                sk: (sv.clone() if (torch.is_tensor(sv) and sk == "step") else (sv.to(device).clone() if torch.is_tensor(sv) else copy.deepcopy(sv)))
                for sk, sv in st.items()
            }
            for pid, st in snap["opt"]["state"].items()
        },
    }
    opt.load_state_dict(opt_rest)
    rng.setstate(snap["py_rng"])
    torch.set_rng_state(snap["torch_rng"].clone())
    if device.type == "cuda" and "cuda_rng" in snap:
        torch.cuda.set_rng_state_all([s.clone() for s in snap["cuda_rng"]])


# ---------------------------------------------------------------------------
# 2. Evaluation & Deterministic FP64 Integrity Verification
# ---------------------------------------------------------------------------


@torch.no_grad()
def evaluate_model_v3(
    model: torch.nn.Module,
    raw_val: bytes,
    seed: int,
    device: torch.device,
    lengths: tuple[int, ...] = (256, 1024),
    n_lm_windows: int = 64,
    n_task_examples: int = 64,
    eval_batch_size: int = 8,
) -> dict[str, Any]:
    model.eval()
    results: dict[str, Any] = {}
    task_gens = get_task_generators()
    for length in lengths:
        rng = random.Random(seed * 10000 + length)
        inps, tgts = [], []
        for _ in range(n_lm_windows):
            x_l, y_l = sample_lm_window(raw_val, rng, length)
            inps.append(x_l)
            tgts.append(y_l)
        lm_loss_sum, lm_toks = 0.0, 0
        for s in range(0, len(inps), eval_batch_size):
            x = torch.tensor(inps[s : s + eval_batch_size], dtype=torch.long, device=device)
            y = torch.tensor(tgts[s : s + eval_batch_size], dtype=torch.long, device=device)
            logits, _ = model(x)
            require(bool(torch.isfinite(logits).all().item()), f"Non-finite eval LM logits at L={length}")
            loss = F.cross_entropy(logits.reshape(-1, 256).float(), y.reshape(-1), reduction="sum")
            lm_loss_sum += float(loss.item())
            lm_toks += int(y.numel())
        lm_nats = lm_loss_sum / max(1, lm_toks)
        results[f"lm_nats_{length}"] = lm_nats
        results[f"lm_bpb_{length}"] = lm_nats / math.log(2.0)

        accs: dict[str, float] = {}
        for tname in TASKS_V3_NAMES:
            fn = task_gens[tname]
            t_inps, t_tgts = [], []
            for _ in range(n_task_examples):
                xi, yi = fn(rng, length)
                t_inps.append(xi)
                t_tgts.append(yi)
            correct, total = 0, 0
            for s in range(0, len(t_inps), eval_batch_size):
                x = torch.tensor(t_inps[s : s + eval_batch_size], dtype=torch.long, device=device)
                y = torch.tensor(t_tgts[s : s + eval_batch_size], dtype=torch.long, device=device)
                logits, _ = model(x)
                require(bool(torch.isfinite(logits).all().item()), f"Non-finite eval logits on {tname}")
                preds = logits.argmax(dim=-1)
                valid = y != IGNORE_INDEX
                correct += int((preds[valid] == y[valid]).sum().item())
                total += int(valid.sum().item())
            accs[tname] = correct / max(1, total)
        results[f"tasks_{length}"] = accs
        results[f"macro_acc_{length}"] = sum(accs.values()) / float(len(accs))
    return results


def verify_trained_arm_integrity_v3(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
) -> dict[str, Any]:
    """Deterministic FP64 causal-leak check + gradient/dead-tensor + archive soundness verification."""
    all_params_finite = all(bool(torch.isfinite(p).all().item()) for p in model.parameters())
    model.zero_grad(set_to_none=True)
    model.train()
    if isinstance(model, FCStaticDeepV3):
        prev_coef = model._ent_reg_coef
        model.set_ent_reg_progress(0.60)
    else:
        prev_coef = 0.0
    x_p = torch.tensor([list(raw_val[:32]), list(raw_val[32:64])], dtype=torch.long, device=device)
    y_p = torch.tensor([list(raw_val[1:33]), list(raw_val[33:65])], dtype=torch.long, device=device)
    lg, ax = model(x_p, targets=y_p)
    loss = F.cross_entropy(lg.reshape(-1, 256).float(), y_p.reshape(-1)) + ax
    loss.backward()
    dead: list[str] = []
    all_grads_finite = bool(torch.isfinite(loss).item())
    for name, p in model.named_parameters():
        if p.grad is None or not bool(torch.isfinite(p.grad).all().item()):
            all_grads_finite = False
            dead.append(name)
        elif float(p.grad.abs().max().item()) == 0.0:
            dead.append(name)
    model.zero_grad(set_to_none=True)
    if isinstance(model, FCStaticDeepV3):
        model._ent_reg_coef = prev_coef
    model.eval()

    # Deterministic FP64 + BF16 (L=520) causal-leak check across ALL arms (fail-closed on NaN/Inf!)
    causal_leak = verify_fp64_causal_leak(arm, model, seq_len=32, seed=370)
    bf16_leak = verify_bf16_causal_leak(arm, model, seq_len=520, cuts=(256, 257, 512, 513, 514), seed=370)
    leak_ok = math.isfinite(causal_leak) and (causal_leak == 0.0) and math.isfinite(bf16_leak) and (bf16_leak == 0.0)

    trained_log_temps: list[float] = []
    archive_sound_ok = True
    if isinstance(model, FCStaticDeepV3):
        attn_blk = model.blocks[model.cfg.attn_layer]
        if attn_blk.attn is not None:
            trained_log_temps = [float(v) for v in attn_blk.attn.log_temp.detach().float().cpu().tolist()]
        with torch.no_grad():
            st = FCStaticDeepV3Stream(model, certified_delta=1e-3, sparse_backend="ref")
            st.prefill(list(raw_val[:64]))
            for b in raw_val[64:72]:
                _ = st.step(int(b), verify_local_cert=True)
                if (not st.last_step_cert_ok) or st.last_step_cert_violations != 0:
                    archive_sound_ok = False
                    break

    passed = bool(all_params_finite and all_grads_finite and (len(dead) == 0) and leak_ok and archive_sound_ok)
    out: dict[str, Any] = {
        "arm": arm,
        "causal_leak_dtype": "float64",
        "all_params_finite": all_params_finite,
        "all_probe_grads_finite": all_grads_finite,
        "dead_tensors": dead,
        "trained_causal_leak": causal_leak,
        "trained_bf16_520_causal_leak": bf16_leak,
        "leak_ok": leak_ok,
        "archive_sound_ok": archive_sound_ok,
        "trained_log_temps": trained_log_temps,
        "pass": passed,
    }
    if isinstance(model, FCStaticDeepV3):
        # Attest ACTUAL observed HD backend, chunk size, & accum dtype from live probe execution (no inferred labels!)
        obs_backends = {blk.hd.last_hd_backend_used for blk in model.blocks}
        obs_chunks = {blk.hd.last_hd_chunk_size for blk in model.blocks}
        obs_dts = {blk.hd.last_hd_accum_dtype for blk in model.blocks}
        out["hd_backend_used"] = next(iter(obs_backends)) if len(obs_backends) == 1 else "mixed"
        out["hd_chunk_size"] = max(obs_chunks)
        out["hd_accum_dtype"] = next(iter(obs_dts)) if len(obs_dts) == 1 else "mixed"
        out["norm_style"] = str(model.cfg.norm_style)
    return out


# ---------------------------------------------------------------------------
# 3. Decode Benchmarks (Eager, Static CUDA Graph, & Certified Sparse-Gather + WD-CSD)
# ---------------------------------------------------------------------------


def _validate_timed_outputs(
    timed_logits: torch.Tensor,
    timed_ids: torch.Tensor,
    diag_logits: torch.Tensor,
    timed_cert_ok: torch.Tensor | None = None,
) -> dict[str, Any]:
    tl = timed_logits.detach().float().cpu()
    ti = timed_ids.detach().cpu()
    dg = diag_logits.detach().float().cpu()
    timed_all_finite = bool(torch.isfinite(tl).all().item())
    diag_all_finite = bool(torch.isfinite(dg).all().item())
    cert_all_ok = True if timed_cert_ok is None else bool(timed_cert_ok.detach().cpu().all().item())
    if not (timed_all_finite and diag_all_finite):
        return {
            "timed_all_finite": False, "timed_cert_all_ok": cert_all_ok,
            "timed_repeat_max_diff": float("nan"), "timed_vs_diag_max_diff": float("nan"),
            "timed_argmax_match": 0.0,
        }
    rep_diff = float((tl - tl[0:1]).abs().max().item()) if tl.shape[0] > 1 else 0.0
    vs_diag = float((tl - dg.unsqueeze(0)).abs().max().item())
    exp_ids = dg.argmax(dim=-1).unsqueeze(0).expand_as(ti)
    arg_match = float((ti == exp_ids).float().mean().item())
    return {
        "timed_all_finite": True, "timed_cert_all_ok": cert_all_ok,
        "timed_repeat_max_diff": rep_diff, "timed_vs_diag_max_diff": vs_diag,
        "timed_argmax_match": arg_match,
    }


def _make_baseline_stream(arm: str, model: torch.nn.Module):
    s2 = _load_stage2_baselines()
    if arm == "llama":
        return s2.LlamaStream(model)
    if arm == "qwen4_mini":
        return s2.Qwen4MiniStream(model)
    raise ValueError(f"Unexpected baseline arm: {arm}")


def _make_static_decoder(arm: str, model: torch.nn.Module, max_len: int, decode_attn_backend: str = "auto"):
    if arm == "qwen4_mini":
        return None
    if arm == "llama":
        s2 = _load_stage2_baselines()
        return s2.StaticLlamaDecoder(model, max_len=max_len)
    return StaticFCStaticDeepV3Decoder(model, max_len=max_len, decode_attn_backend=decode_attn_backend)


@torch.no_grad()
def benchmark_decode_eager_or_sparse_v3(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
    prefill_len: int = 4096,
    decode_steps: int = 128,
    n_repeats: int = 5,
    certified_delta: float = 0.0,
    sparse_backend: str = "auto",
    use_wd_csd: bool = False,
) -> dict[str, Any]:
    """Zero-host-sync decode benchmark enforcing R2-6, R2-8b, R3-1, #8497 FP32 logits, & optional WD-CSD."""
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    pref = prefix[:prefill_len]
    cont = prefix[prefill_len : prefill_len + decode_steps]
    cont_t = torch.tensor(cont, dtype=torch.long, device=device)
    vocab_size = int(model.embed.weight.shape[0])

    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)
    t_pf0 = time.perf_counter()
    if isinstance(model, FCStaticDeepV3):
        base_stream: Any = FCStaticDeepV3Stream(model, certified_delta=certified_delta, sparse_backend=sparse_backend)
        base_stream.prefill(pref)
    else:
        base_stream = _make_baseline_stream(arm, model)
        if arm == "llama":
            model(torch.tensor([pref], dtype=torch.long, device=device), kv_caches=base_stream.caches, offset=0)
            base_stream.t = prefill_len
        else:
            model(torch.tensor([pref], dtype=torch.long, device=device), states=base_stream.states, offset=0)
            base_stream.t = prefill_len
    if device.type == "cuda":
        torch.cuda.synchronize()
    prefill_s = time.perf_counter() - t_pf0

    wd_info: dict[str, Any] | None = None
    is_fc_sparse = isinstance(base_stream, FCStaticDeepV3Stream) and (certified_delta > 0.0)
    if is_fc_sparse and use_wd_csd and base_stream.archive.k_clus is not None:
        # R4 P1.2: Calibrate WD-CSD directly from exact full-context post-conv + post-HD prefill queries (0% deviation!)
        require(base_stream.last_prefill_q_tail is not None, "Missing exact full-context prefill queries for WD-CSD calibration")
        wd_info = base_stream.archive.calibrate_wd_csd(base_stream.last_prefill_q_tail)

    # Preallocate device capture buffers (zero host syncs inside timed loop!)
    timed_logits = torch.empty((n_repeats, decode_steps, vocab_size), dtype=torch.float32, device=device)
    timed_out_ids = torch.empty((n_repeats, decode_steps), dtype=torch.long, device=device)
    timed_cert_ok = torch.ones((n_repeats, decode_steps), dtype=torch.bool, device=device) if is_fc_sparse else None
    max_c = int(base_stream.archive.n_clusters) if is_fc_sparse else 0
    h_cnt = int(base_stream.archive.H) if is_fc_sparse else 0
    timed_kept_masks = torch.zeros((n_repeats, decode_steps, h_cnt, max_c), dtype=torch.bool, device=device) if is_fc_sparse else None
    diag_kept_masks = torch.zeros((decode_steps, h_cnt, max_c), dtype=torch.bool, device=device) if is_fc_sparse else None
    timed_mask_valid = torch.zeros((n_repeats, decode_steps), dtype=torch.bool, device=device) if is_fc_sparse else None
    diag_mask_valid = torch.zeros((decode_steps,), dtype=torch.bool, device=device) if is_fc_sparse else None
    timed_pruned_per_q = torch.full((n_repeats, decode_steps), float("nan"), dtype=torch.float64, device=device) if is_fc_sparse else None
    diag_pruned_per_q = torch.full((decode_steps,), float("nan"), dtype=torch.float64, device=device) if is_fc_sparse else None
    clus_cnt_cpu = base_stream.archive.clus_counts.detach().cpu().clone() if (is_fc_sparse and base_stream.archive.clus_counts is not None) else None

    window_bps: list[float] = []
    timed_backends_seen: set[str] = set()
    timed_accums_seen: set[str] = set()
    timed_dispatch_steps = 0
    _, _, dev_used_peak = measure_device_vram_mib(device)

    for rep in range(n_repeats):
        st = base_stream.clone()
        if device.type == "cuda":
            torch.cuda.synchronize()
        tw0 = time.perf_counter()
        for k in range(decode_steps):
            if isinstance(st, FCStaticDeepV3Stream):
                lg = st.step_tensor(cont_t[k : k + 1], sync_telemetry=False)
                # R4 P1.3: Record backend + accum dtype on EVERY dispatch step (pure Python strings -> 0 host syncs!)
                timed_backends_seen.add(st.last_sparse_backend_used)
                timed_accums_seen.add(st.last_sparse_logit_accum_dtype)
                timed_dispatch_steps += 1
                if is_fc_sparse and timed_cert_ok is not None and timed_kept_masks is not None and timed_mask_valid is not None and timed_pruned_per_q is not None:
                    timed_cert_ok[rep, k].copy_(st.last_step_cert_ok_t)
                    km = st.last_step_kept_mask
                    if isinstance(km, torch.Tensor) and km.dtype == torch.bool and tuple(km.shape) == (h_cnt, max_c):
                        timed_kept_masks[rep, k].copy_(km)
                        timed_mask_valid[rep, k].copy_(st._true_t)
                        timed_pruned_per_q[rep, k].copy_(st.last_step_pruned_t)
            else:
                lg = st.step_tensor(cont_t[k : k + 1])
            timed_logits[rep, k].copy_(lg)
            timed_out_ids[rep, k] = lg.argmax()
        if device.type == "cuda":
            torch.cuda.synchronize()
        window_bps.append(decode_steps / max(1e-9, time.perf_counter() - tw0))
        _, _, du_rep = measure_device_vram_mib(device)
        dev_used_peak = safe_vram_max(dev_used_peak, du_rep)
        del st

    # Separate untimed diagnostic & certification pass
    st_diag = base_stream.clone()
    pruned_tok_sum, total_causal_tok_sum = 0, 0
    pruned_c_sum, total_c_sum = 0, 0
    local_cert_ok = True
    local_cert_queries = 0
    local_cert_violations = 0
    local_cert_max_ratio = 0.0
    captured_logits: list[torch.Tensor] = []
    diag_backends_seen: set[str] = set()
    diag_accums_seen: set[str] = set()
    diag_dispatch_steps = 0
    for k in range(decode_steps):
        if isinstance(st_diag, FCStaticDeepV3Stream):
            lg = st_diag.step_tensor(cont_t[k : k + 1], verify_local_cert=(certified_delta > 0.0), sync_telemetry=True)
            diag_backends_seen.add(st_diag.last_sparse_backend_used)
            diag_accums_seen.add(st_diag.last_sparse_logit_accum_dtype)
            diag_dispatch_steps += 1
            pruned_tok_sum += st_diag.last_pruned_tokens
            total_causal_tok_sum += st_diag.last_total_causal_tokens
            pruned_c_sum += st_diag.last_pruned_clusters
            total_c_sum += st_diag.last_total_clusters
            if is_fc_sparse and diag_kept_masks is not None and diag_mask_valid is not None and diag_pruned_per_q is not None:
                km = st_diag.last_step_kept_mask
                if isinstance(km, torch.Tensor) and km.dtype == torch.bool and tuple(km.shape) == (h_cnt, max_c):
                    diag_kept_masks[k].copy_(km)
                    diag_mask_valid[k].copy_(st_diag._true_t)
                    diag_pruned_per_q[k].copy_(st_diag.last_step_pruned_t)
            if certified_delta > 0.0:
                if not st_diag.last_step_cert_ok:
                    local_cert_ok = False
                local_cert_queries += st_diag.last_step_cert_queries
                local_cert_violations += st_diag.last_step_cert_violations
                local_cert_max_ratio = safe_max_finite(local_cert_max_ratio, st_diag.last_step_cert_max_ratio)
        else:
            lg = st_diag.step_tensor(cont_t[k : k + 1])
        captured_logits.append(lg.detach().float().cpu())
    obs_sparse_backend = st_diag.last_sparse_backend_used if isinstance(st_diag, FCStaticDeepV3Stream) else "none"
    obs_sparse_accum = st_diag.last_sparse_logit_accum_dtype if isinstance(st_diag, FCStaticDeepV3Stream) else None
    if is_fc_sparse:
        require(
            timed_dispatch_steps == n_repeats * decode_steps
            and diag_dispatch_steps == decode_steps
            and len(timed_backends_seen) == 1
            and len(timed_accums_seen) == 1
            and timed_backends_seen == diag_backends_seen == {obs_sparse_backend}
            and timed_accums_seen == diag_accums_seen == {obs_sparse_accum},
            f"Backend/accum drift or intermittent fallback across decode steps: timed={timed_backends_seen}/{timed_accums_seen} (n={timed_dispatch_steps}) vs diag={diag_backends_seen}/{diag_accums_seen} (n={diag_dispatch_steps})",
        )
    del st_diag

    diag_stack = torch.stack(captured_logits, dim=0)
    timed_val = _validate_timed_outputs(timed_logits, timed_out_ids, diag_stack, timed_cert_ok=timed_cert_ok)
    if is_fc_sparse and timed_kept_masks is not None and diag_kept_masks is not None and timed_mask_valid is not None and diag_mask_valid is not None and timed_pruned_per_q is not None and diag_pruned_per_q is not None and clus_cnt_cpu is not None:
        tk_c = timed_kept_masks.detach().cpu()
        dk_c = diag_kept_masks.detach().cpu()
        tmv_c = timed_mask_valid.detach().cpu()
        dmv_c = diag_mask_valid.detach().cpu()
        tpq_c = timed_pruned_per_q.detach().cpu()
        dpq_c = diag_pruned_per_q.detach().cpu()
        timed_valid_masks_per_rep = [int(tmv_c[r].sum().item()) for r in range(n_repeats)]
        diag_valid_masks = int(dmv_c.sum().item())
        all_masks_present = (diag_valid_masks == decode_steps) and all(vm == decode_steps for vm in timed_valid_masks_per_rep)
        nonempty_m = (clus_cnt_cpu > 0.0).unsqueeze(0).expand_as(dk_c)
        drop_m = nonempty_m & (~dk_c)
        recomp_pruned_q = torch.where(drop_m, clus_cnt_cpu.unsqueeze(0).expand_as(dk_c), torch.zeros_like(dk_c, dtype=torch.float64)).sum(dim=(1, 2))
        recomp_tot_c = int(nonempty_m.sum().item())
        recomp_pr_c = int(drop_m.sum().item())
        timed_selection_exact = bool(all_masks_present and torch.equal(tk_c, dk_c.unsqueeze(0).expand_as(tk_c)))
        tp_fin = bool(torch.isfinite(tpq_c).all().item() and torch.isfinite(dpq_c).all().item())
        timed_pruned_tokens_per_rep = [int(round(float(tpq_c[r].sum().item()))) for r in range(n_repeats)] if tp_fin else []
        timed_pruned_exact = bool(
            all_masks_present and tp_fin
            and torch.equal(dpq_c, recomp_pruned_q)
            and torch.equal(tpq_c, dpq_c.unsqueeze(0).expand_as(tpq_c))
            and all(p == pruned_tok_sum for p in timed_pruned_tokens_per_rep)
        )
        timed_cluster_counts_exact = bool(all_masks_present and (total_c_sum == recomp_tot_c) and (pruned_c_sum == recomp_pr_c))
        # R7 P0.1 + R8 P0.1: Record exact per-head fixed-archive cluster sizes & per-cluster pruned step counts!
        per_head_pruning: list[dict[str, Any]] = []
        for h_i in range(h_cnt):
            ne_h = nonempty_m[:, h_i, :]
            dr_h = drop_m[:, h_i, :]
            cc_h = clus_cnt_cpu[h_i]
            ne_idx = cc_h > 0.0
            c_sizes_h = [int(round(float(x))) for x in cc_h[ne_idx].tolist()]
            c_drops_h = [int(x) for x in dr_h[:, ne_idx].sum(dim=0).tolist()]
            pr_tok_h = int(round(float(torch.where(dr_h, cc_h.unsqueeze(0).expand_as(dr_h), torch.zeros_like(dr_h, dtype=torch.float64)).sum().item())))
            per_head_pruning.append({
                "head": h_i,
                "total_cluster_evals": int(ne_h.sum().item()),
                "pruned_cluster_evals": int(dr_h.sum().item()),
                "pruned_token_evals": pr_tok_h,
                "max_cluster_size": max(c_sizes_h) if c_sizes_h else 0,
                "cluster_sizes": c_sizes_h,
                "cluster_pruned_steps": c_drops_h,
            })
    else:
        timed_valid_masks_per_rep = [0] * n_repeats
        diag_valid_masks = 0
        timed_selection_exact = True
        timed_pruned_exact = True
        timed_cluster_counts_exact = True
        timed_pruned_tokens_per_rep = [0] * n_repeats
        per_head_pruning = []

    all_finite = bool(torch.isfinite(diag_stack).all().item() and timed_val["timed_all_finite"])
    e2e_err = 0.0
    e2e_arg = 1.0 if all_finite else 0.0
    if is_fc_sparse:
        st_dense = base_stream.clone(certified_delta=0.0)
        matches = 0
        for idx in range(decode_steps):
            dl = st_dense.step_tensor(cont_t[idx : idx + 1], sync_telemetry=False).detach().float().cpu()
            cf = captured_logits[idx]
            if not (bool(torch.isfinite(dl).all().item()) and bool(torch.isfinite(cf).all().item())):
                all_finite = False
                e2e_err = float("nan")
            else:
                e2e_err = safe_max_finite(e2e_err, float((dl - cf).abs().max().item()))
                if int(dl.argmax().item()) == int(cf.argmax().item()):
                    matches += 1
        e2e_arg = (matches / max(1, decode_steps)) if all_finite else 0.0
        del st_dense

    tok_ratio = pruned_tok_sum / max(1, total_causal_tok_sum)
    clus_ratio = pruned_c_sum / max(1, total_c_sum)
    gate_thr = float(model.cfg.prune_auto_gate) if isinstance(model, FCStaticDeepV3) else 0.50
    local_cert_all_ok = bool(
        local_cert_ok and timed_val["timed_cert_all_ok"] and local_cert_violations == 0
        and finite_in_range(local_cert_max_ratio, 0.0, 1.0)
        and (certified_delta <= 0.0 or local_cert_queries > 0)
    )
    timed_match_ok = bool(
        timed_val["timed_all_finite"] and timed_val["timed_cert_all_ok"]
        and timed_selection_exact and timed_pruned_exact and timed_cluster_counts_exact
        and finite_in_range(timed_val["timed_repeat_max_diff"], 0.0, 0.0)
        and finite_in_range(timed_val["timed_vs_diag_max_diff"], 0.0, 0.0)
        and finite_in_range(timed_val["timed_argmax_match"], 1.0, 1.0)
    )
    prune_gate_active = bool(
        certified_delta > 0.0 and local_cert_all_ok and all_finite and timed_match_ok
        and math.isfinite(e2e_err) and e2e_err <= E2E_SPARSE_LOGIT_MAX_ERR
        and e2e_arg >= 0.99 and tok_ratio >= gate_thr
    )
    win_sorted = sorted(window_bps)
    peak_alloc_mib, peak_res_mib, dev_used_end = measure_device_vram_mib(device)
    dev_used_mib = safe_vram_max(dev_used_peak, dev_used_end)
    # Attest ACTUAL observed sparse backend & precision (never inferred from device/requested flags!)
    if is_fc_sparse:
        used_mode = (
            "sparse_gather_bf16"
            if obs_sparse_backend in ("triton_fused_sparse_gather", "triton_fused_override")
            else "sparse_clustered"
        )
    else:
        used_mode = "exact_eager"
    max_clus_sz = int(base_stream.archive.k_clus.shape[2]) if (is_fc_sparse and base_stream.archive.k_clus is not None) else 0
    obs_cluster_mode = str(base_stream.archive.cluster_mode) if is_fc_sparse else None
    obs_head_policy = list(base_stream.archive.head_cluster_policy) if is_fc_sparse else None
    del base_stream
    return {
        "mode": used_mode,
        "sparse_backend_used": obs_sparse_backend if is_fc_sparse else None,
        "sparse_logit_accum_dtype": obs_sparse_accum if is_fc_sparse else None,
        "cluster_mode": obs_cluster_mode,
        "head_cluster_policy": obs_head_policy,
        "wd_csd_info": wd_info,
        "prefill_len": prefill_len, "prefill_s": prefill_s,
        "decode_steps": decode_steps, "validated_steps": decode_steps, "n_repeats": n_repeats,
        "median_window_bytes_per_s": win_sorted[len(win_sorted) // 2],
        "window_bytes_per_s_all": window_bps,
        "peak_vram_mib": peak_alloc_mib, "peak_reserved_vram_mib": peak_res_mib, "device_used_vram_mib": dev_used_mib,
        "certified_delta": certified_delta,
        "total_causal_token_evals": total_causal_tok_sum, "pruned_token_evals": pruned_tok_sum, "token_prune_ratio": tok_ratio,
        "total_cluster_evals": total_c_sum, "pruned_cluster_evals": pruned_c_sum, "cluster_prune_ratio": clus_ratio,
        "max_cluster_size": max_clus_sz,
        "per_head_pruning": per_head_pruning if is_fc_sparse else None,
        "prune_auto_gate_threshold": gate_thr, "pruning_enabled_gate": prune_gate_active,
        "all_finite": all_finite, "sparse_all_finite": all_finite,
        "timed_all_finite": timed_val["timed_all_finite"], "timed_cert_all_ok": timed_val["timed_cert_all_ok"],
        "timed_selection_exact": timed_selection_exact, "timed_pruned_exact": timed_pruned_exact,
        "timed_cluster_counts_exact": timed_cluster_counts_exact,
        "timed_valid_masks_per_rep": timed_valid_masks_per_rep, "diag_valid_masks": diag_valid_masks,
        "timed_pruned_tokens_per_rep": timed_pruned_tokens_per_rep,
        "timed_repeat_max_diff": timed_val["timed_repeat_max_diff"],
        "timed_vs_diag_max_diff": timed_val["timed_vs_diag_max_diff"],
        "timed_argmax_match": timed_val["timed_argmax_match"],
        "local_attention_cert_ok": local_cert_all_ok, "local_cert_queries_checked": local_cert_queries,
        "local_cert_violations": local_cert_violations, "local_cert_max_ratio": local_cert_max_ratio,
        "end_to_end_logit_max_err": e2e_err, "end_to_end_argmax_match": e2e_arg,
    }


@torch.no_grad()
def benchmark_decode_static_graph_v3(
    arm: str,
    model: torch.nn.Module,
    raw_val: bytes,
    device: torch.device,
    prefill_len: int = 4096,
    decode_steps: int = 128,
    n_repeats: int = 5,
    vram_mon: PhysicalVRAMMonitor | None = None,
    decode_attn_backend: str = "auto",
) -> dict[str, Any] | None:
    if arm == "qwen4_mini":
        return None
    model.eval()
    prefix = list(raw_val[: prefill_len + decode_steps])
    pref = prefix[:prefill_len]
    cont = prefix[prefill_len : prefill_len + decode_steps]
    max_len = prefill_len + decode_steps + 2
    vocab_size = int(model.embed.weight.shape[0])

    if device.type == "cuda":
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)
    t_pf0 = time.perf_counter()
    dec = _make_static_decoder(arm, model, max_len=max_len, decode_attn_backend=decode_attn_backend)
    require(dec is not None, f"Static decoder missing for {arm}")
    saved_state: Any = None
    obs_dec_attn_be: str | None = None
    try:
        dec.prefill(pref)
        # P1.3: Out-of-band NVML v2 runs continuously right through CUDA graph capture (never paused on GPU!).
        if device.type == "cuda" and vram_mon is not None:
            require(vram_mon.backend == "nvml_v2", f"Continuous out-of-band nvml_v2 required on GPU (got {vram_mon.backend})")
        if hasattr(dec, "capture_cuda_graphs"):
            captured = bool(dec.capture_cuda_graphs())
        elif device.type == "cuda":
            dec.capture_cuda_graph()
            captured = True
        else:
            captured = False
        if device.type == "cuda":
            torch.cuda.synchronize()
        prefill_cap_s = time.perf_counter() - t_pf0

        cont_t = torch.tensor(cont, dtype=torch.long, device=device)
        slot_offs = (prefill_len + 1) if isinstance(model, FCStaticDeepV3) else prefill_len
        slots_t = torch.arange(slot_offs, slot_offs + decode_steps, dtype=torch.long, device=device)
        timed_logits = torch.empty((n_repeats, decode_steps, vocab_size), dtype=torch.float32, device=device)
        timed_ids = torch.empty((n_repeats, decode_steps), dtype=torch.long, device=device)

        # Save exact prefill state for clean repeat resets
        if isinstance(dec, StaticFCStaticDeepV3Decoder):
            saved_state = ([b.clone() for b in dec.conv_bufs], [s.clone() for s in dec.hd_states], dec.k_prev_raw.clone(), dec.k_buf.clone(), dec.v_buf.clone(), dec.t)
        else:
            saved_state = ([k.clone() for k in dec.k_bufs], [v.clone() for v in dec.v_bufs], dec.t)

        def _reset_dec() -> None:
            if isinstance(dec, StaticFCStaticDeepV3Decoder):
                sc, sh, skp, sk, sv, st = saved_state
                for b, sb in zip(dec.conv_bufs, sc):
                    b.copy_(sb)
                for s, sh_i in zip(dec.hd_states, sh):
                    s.copy_(sh_i)
                dec.k_prev_raw.copy_(skp)
                dec.k_buf.copy_(sk)
                dec.v_buf.copy_(sv)
                dec.t = st
            else:
                sk, sv, st = saved_state
                for b, sb in zip(dec.k_bufs, sk):
                    b.copy_(sb)
                for b, sb in zip(dec.v_bufs, sv):
                    b.copy_(sb)
                dec.t = st

        window_bps: list[float] = []
        _, _, dev_used_peak = measure_device_vram_mib(device)
        for rep in range(n_repeats):
            _reset_dec()
            if device.type == "cuda":
                torch.cuda.synchronize()
            tw0 = time.perf_counter()
            for k in range(decode_steps):
                lg = dec.step_tensor(cont_t[k : k + 1], slots_t[k : k + 1])
                timed_logits[rep, k].copy_(lg)
                timed_ids[rep, k] = lg.argmax()
            if device.type == "cuda":
                torch.cuda.synchronize()
            window_bps.append(decode_steps / max(1e-9, time.perf_counter() - tw0))
            _, _, du_rep = measure_device_vram_mib(device)
            dev_used_peak = safe_vram_max(dev_used_peak, du_rep)

        # Full 128/128 eager agreement check
        if isinstance(model, FCStaticDeepV3):
            st_e = FCStaticDeepV3Stream(model, certified_delta=0.0, sparse_backend="ref")
            st_e.prefill(pref)
        else:
            st_e = _make_baseline_stream(arm, model)
            model(torch.tensor([pref], dtype=torch.long, device=device), kv_caches=st_e.caches, offset=0)
            st_e.t = prefill_len
        eager_logits = torch.stack([st_e.step_tensor(cont_t[k : k + 1]).detach().float().cpu() for k in range(decode_steps)], dim=0)
        del st_e

        tl_cpu = timed_logits.detach().float().cpu()
        ti_cpu = timed_ids.detach().cpu()
        all_fin = bool(torch.isfinite(tl_cpu).all().item() and torch.isfinite(eager_logits).all().item())
        rep_diff = float((tl_cpu - tl_cpu[0:1]).abs().max().item()) if n_repeats > 1 else 0.0
        ids_exact = bool(torch.equal(ti_cpu, tl_cpu.argmax(dim=-1)))
        max_err = float((tl_cpu[0] - eager_logits).abs().max().item()) if all_fin else float("nan")
        arg_match = float((ti_cpu[0] == eager_logits.argmax(dim=-1)).float().mean().item()) if all_fin else 0.0

        win_sorted = sorted(window_bps)
        peak_alloc, peak_res, dev_end = measure_device_vram_mib(device)
        dev_used = safe_vram_max(dev_used_peak, dev_end)
        obs_dec_attn_be = str(dec.last_decode_attn_backend_used)
    finally:
        if hasattr(dec, "release_graphs"):
            dec.release_graphs()
        del dec, saved_state
    return {
        "mode": "exact_cuda_graph" if captured else "exact_static_cpu",
        "cuda_graph_captured": captured,
        "decode_attn_backend_used": obs_dec_attn_be,
        "prefill_len": prefill_len, "prefill_and_capture_s": prefill_cap_s,
        "decode_steps": decode_steps, "validated_steps": decode_steps, "n_repeats": n_repeats,
        "median_window_bytes_per_s": win_sorted[len(win_sorted) // 2],
        "window_bytes_per_s_all": window_bps,
        "peak_vram_mib": peak_alloc, "peak_reserved_vram_mib": peak_res, "device_used_vram_mib": dev_used,
        "graph_all_finite": all_fin, "timed_all_finite": all_fin, "timed_ids_exact": ids_exact,
        "graph_vs_eager_argmax_match": arg_match, "graph_vs_eager_max_logit_err": max_err,
        "graph_repeat_max_diff": rep_diff,
    }


# ---------------------------------------------------------------------------
# 4. Scoped Single-Arm GPU Runner & Main GPU Driver
# ---------------------------------------------------------------------------


def _run_single_gpu_arm_v3(
    arm: str,
    seed: int,
    raw_train: bytes,
    raw_val: bytes,
    device: torch.device,
    batch_size: int,
    seq_len: int,
    same_data_examples: int,
    target_flops: int,
    slot_seconds: float,
    hd_backend: str = "auto",
    sparse_backend: str = "auto",
    decode_attn_backend: str = "auto",
    use_wd_csd: bool = False,
) -> dict[str, Any]:
    torch.manual_seed(seed)
    torch.cuda.manual_seed_all(seed)
    rng = random.Random(seed)
    model = build_arm_v3(arm, hd_backend=hd_backend).float().to(device)
    count_at_launch = count_params(model)
    model_h2 = model.blocks[model.cfg.attn_layer].attn.induction_head if isinstance(model, FCStaticDeepV3) else None
    hd_width = model.cfg.hd_head_dim if isinstance(model, FCStaticDeepV3) else None
    if arm == "llama" and hasattr(model, "set_sdpa_backend"):
        # R5 P0.1: Force strict Flash-only SDPA on CUDA during Llama training (fail-closed if unavailable!)
        model.set_sdpa_backend("flash")
    opt = torch.optim.AdamW(build_fair_adamw_param_groups(model, weight_decay=0.1), lr=0.0025, betas=(0.9, 0.95), fused=True)

    llama_sdpa_backend = "flash" if arm == "llama" else None
    llama_sdpa_backends_seen: set[str] = set()
    warmup_steps_untimed = 2
    cuda_step0_profiled_mm_flops_per_seq: int | None = None
    cuda_step0_profiled_sdpa_fwd_flops_per_seq: int | None = None
    cuda_step0_profiled_sdpa_bwd_flops_per_seq: int | None = None
    cuda_step0_profiled_flops_per_seq: int | None = None
    alg_flops_ex = charged_train_flops_per_seq_v3(arm, seq_len, executed=False)
    exec_flops_ex = charged_train_flops_per_seq_v3(arm, seq_len, executed=True, llama_sdpa_backend=(llama_sdpa_backend or "flash"))
    target_eq_work_ex = max(1, int(round(target_flops / float(exec_flops_ex))))

    # R8 P1.3: Reset peak stats & start continuous 50 Hz NVML v2 monitor BEFORE warm-up & profiling
    # so warm-up + profiling + training + eval + decode are ALL continuously monitored!
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(device)
    train_only_s = 0.0
    seen_examples = 0
    step = 0
    same_data_state: dict[str, torch.Tensor] | None = None
    eq_work_state: dict[str, torch.Tensor] | None = None
    eq_time_state: dict[str, torch.Tensor] | None = None
    eq_time_train_s = 0.0
    eq_work_examples_actual: int | None = None
    eq_time_examples_actual: int | None = None
    cum_alg_flops, cum_exec_flops = 0, 0
    eq_work_alg_flops: int | None = None
    eq_work_exec_flops: int | None = None
    eq_time_alg_flops: int | None = None
    eq_time_exec_flops: int | None = None
    dev_train_used_peak = 0.0
    vram_mon = PhysicalVRAMMonitor(device, interval_s=0.02).start()
    require(vram_mon.backend == "nvml_v2", f"GPU Stage-3 requires live out-of-band nvml_v2 monitor (got {vram_mon.backend})")

    try:
        # R7 P1.1 + R8 P1.1: Identical untimed fwd+bwd+JIT warm-up + step-0 FlopCounterMode across EVERY arm,
        # followed by exact restoration of initial model/optimizer/RNG state (never resetting peak VRAM!).
        init_snap = capture_full_training_snapshot(model, opt, rng, device)
        for _ in range(warmup_steps_untimed):
            x_wu = torch.randint(0, 256, (batch_size, seq_len), dtype=torch.long, device=device)
            y_wu = torch.randint(0, 256, (batch_size, seq_len), dtype=torch.long, device=device)
            opt.zero_grad(set_to_none=True)
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                lg_wu, ax_wu = model(x_wu, targets=y_wu)
                l_wu = sqrt_token_ce_loss(lg_wu, y_wu) + ax_wu
            l_wu.backward()
            opt.step()
            del x_wu, y_wu, lg_wu, ax_wu, l_wu
        if device.type == "cuda":
            from torch.utils.flop_counter import FlopCounterMode

            x_pr = torch.randint(0, 256, (1, seq_len), dtype=torch.long, device=device)
            opt.zero_grad(set_to_none=True)
            with FlopCounterMode(display=False) as _fcm_f:
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    _lg_pr, _ax_pr = model(x_pr, targets=x_pr)
            with FlopCounterMode(display=False) as _fcm_b:
                (_lg_pr.sum() + _ax_pr).backward()
            f_ops = {str(k): int(v) for k, v in _fcm_f.get_flop_counts().get("Global", {}).items()}
            b_ops = {str(k): int(v) for k, v in _fcm_b.get_flop_counts().get("Global", {}).items()}
            p_mm = f_ops.get("aten.mm", 0) + b_ops.get("aten.mm", 0)
            cuda_step0_profiled_mm_flops_per_seq = p_mm
            if arm == "llama" or isinstance(model, FCStaticDeepV3):
                p_sf = sum(v for k, v in f_ops.items() if "scaled_dot_product" in k or "_efficient_attention_" in k)
                p_sb = sum(v for k, v in b_ops.items() if "scaled_dot_product" in k or "_efficient_attention_" in k)
                cuda_step0_profiled_sdpa_fwd_flops_per_seq = p_sf
                cuda_step0_profiled_sdpa_bwd_flops_per_seq = p_sb
                if arm == "llama":
                    cuda_step0_profiled_flops_per_seq = p_mm + ((p_sf + p_sb) * (seq_len + 1)) // (2 * seq_len)
                else:
                    cuda_step0_profiled_flops_per_seq = p_mm + p_sf + p_sb
            del x_pr, _lg_pr, _ax_pr
        restore_full_training_snapshot(model, opt, rng, device, init_snap)
        del init_snap
        torch.cuda.synchronize()
        # Single continuous clock, including data generation, checkpoints and synchronization.
        # The speculative terminal update is discarded. No optimizer state is needed
        # after EqT, and a surprise overrun outside the rollback window fails closed.
        copies = 0
        entropy_examples = 0
        first_entropy_s = None
        ent_peak = 0.0
        fc = isinstance(model, FCStaticDeepV3)
        train_be = None
        start = time.monotonic()
        while True:
            elapsed = time.monotonic() - start
            if elapsed >= slot_seconds:
                eq_time_state = model.state_dict()
                break
            cur_bs = min(batch_size, target_eq_work_ex - seen_examples) if eq_work_state is None else batch_size
            rollback = None
            if slot_seconds - elapsed <= 2.0:
                rollback = {k: v.detach().clone() for k, v in model.state_dict().items()}
            progress = wall_fraction(elapsed, slot_seconds)
            coef = model.set_ent_reg_progress(progress) if fc else 0.0
            require(not coef or eq_work_state is not None, "Entropy began before EqW ledger closed")
            x_b, y_b, n_copy = curriculum_batch(raw_train, rng, seen_examples, cur_bs, seq_len, device)
            for pg in opt.param_groups:
                pg["lr"] = learning_rate(step, progress)
            opt.zero_grad(set_to_none=True)
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                logits, aux = model(x_b, targets=y_b)
                loss = sqrt_token_ce_loss(logits, y_b) + aux
            if fc:
                train_be = model.blocks[model.cfg.attn_layer].attn.last_train_backend
                require(train_be == "efficient_bf16_alibi", "Unfused attention training path")
            if arm == "llama":
                llama_sdpa_backends_seen.update(blk.last_sdpa_backend_used for blk in model.layers)
            loss.backward()
            gnorm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            finite_update = torch.isfinite(gnorm) & torch.isfinite(loss.detach())
            opt.step()
            torch.cuda.synchronize()
            require(bool(finite_update.item()), f"Nonfinite update {arm}, seed {seed}, step {step}")
            end_s = time.monotonic() - start
            del x_b, y_b, logits, aux, loss, gnorm, finite_update
            if end_s > slot_seconds:
                require(rollback is not None, "Missed cutoff without rollback checkpoint")
                eq_time_state = rollback
                break
            del rollback
            train_only_s = end_s
            step += 1
            seen_examples += cur_bs
            copies += n_copy
            cum_alg_flops += cur_bs * alg_flops_ex
            cum_exec_flops += cur_bs * exec_flops_ex
            if coef:
                if first_entropy_s is None:
                    first_entropy_s = elapsed
                entropy_examples += cur_bs
                ent_peak = max(ent_peak, coef)
                # Three heads, dense QK and both gradients. No PV for entropy.
                cum_exec_flops += cur_bs * 6 * 3 * 32 * seq_len * (seq_len + 1)
            if seen_examples == same_data_examples:
                same_data_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
            if seen_examples == target_eq_work_ex:
                eq_work_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
                eq_work_examples_actual = seen_examples
                eq_work_alg_flops, eq_work_exec_flops = cum_alg_flops, cum_exec_flops
            if step % 8 == 0:
                dev_train_used_peak = safe_vram_max(dev_train_used_peak, vram_mon.peak_mib())
                require(finite_in_range(dev_train_used_peak, 0.0, VRAM_CAP_MIB), "Physical VRAM exceeded")
        eq_time_state = {k: v.detach().cpu().clone() for k, v in eq_time_state.items()}
        eq_time_train_s, eq_time_examples_actual = train_only_s, seen_examples
        eq_time_alg_flops, eq_time_exec_flops = cum_alg_flops, cum_exec_flops
        require(eq_time_state is not None and eq_time_train_s <= slot_seconds, f"Slot overrun: {eq_time_train_s:.6f} > {slot_seconds}")
        if arm == "llama":
            require(llama_sdpa_backends_seen == {"flash"}, f"Llama training requires strict Flash-only SDPA on every step (saw {llama_sdpa_backends_seen})")
            if hasattr(model, "set_sdpa_backend"):
                model.set_sdpa_backend("auto")
        require(eq_work_state is not None and same_data_state is not None, f"Incomplete checkpoints on {arm}")
        peak_train_alloc, peak_train_res, dev_train_end = measure_device_vram_mib(device)
        dev_train_used = safe_vram_max(dev_train_used_peak, dev_train_end, vram_mon.peak_mib())
        enforce_phase_vram("train", arm, peak_train_alloc, peak_train_res, dev_train_used)
        del opt

        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(device)

        def _eval_snap(st_dict: dict[str, torch.Tensor] | None) -> dict[str, Any] | None:
            if st_dict is None:
                return None
            model.load_state_dict({k: v.to(device) for k, v in st_dict.items()})
            return evaluate_model_v3(model, raw_val, seed, device, lengths=(256, 1024), n_lm_windows=64, n_task_examples=64, eval_batch_size=8)

        same_data_eval = _eval_snap(same_data_state)
        eq_work_eval = _eval_snap(eq_work_state)
        eq_time_eval = _eval_snap(eq_time_state)
        if eq_time_state is not None:
            model.load_state_dict({k: v.to(device) for k, v in eq_time_state.items()})
        integrity = verify_trained_arm_integrity_v3(arm, model, raw_val, device)

        peak_eval_alloc, peak_eval_res, dev_eval_now = measure_device_vram_mib(device)
        dev_eval_used = safe_vram_max(dev_eval_now, vram_mon.peak_mib())
        enforce_phase_vram("eval", arm, peak_eval_alloc, peak_eval_res, dev_eval_used)

        model_bf16 = copy.deepcopy(model).to(device=device, dtype=torch.bfloat16)
        dec_eager = benchmark_decode_eager_or_sparse_v3(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=0.0, sparse_backend="ref")
        dec_graph = benchmark_decode_static_graph_v3(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, vram_mon=vram_mon, decode_attn_backend=decode_attn_backend)
        dec_sparse = (
            benchmark_decode_eager_or_sparse_v3(arm, model_bf16, raw_val, device, prefill_len=4096, decode_steps=128, n_repeats=5, certified_delta=1e-3, sparse_backend=sparse_backend, use_wd_csd=use_wd_csd)
            if arm == "fc_static_deep_v3_2"
            else None
        )
    finally:
        vram_mon.stop()
    require(not vram_mon.shutdown_timed_out, f"R2-10 physical VRAM monitor worker hung on {arm}")
    mon_final_peak = vram_mon.peak_mib()

    peak_decode_alloc = safe_vram_max(
        float(dec_eager["peak_vram_mib"]),
        float(dec_graph["peak_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    peak_reserved_all = safe_vram_max(
        peak_train_res, peak_eval_res,
        float(dec_eager["peak_reserved_vram_mib"]),
        float(dec_graph["peak_reserved_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["peak_reserved_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    device_used_peak = safe_vram_max(
        dev_train_used, dev_eval_used, mon_final_peak,
        float(dec_eager["device_used_vram_mib"]),
        float(dec_graph["device_used_vram_mib"]) if dec_graph is not None else 0.0,
        float(dec_sparse["device_used_vram_mib"]) if dec_sparse is not None else 0.0,
    )
    enforce_phase_vram("decode", arm, peak_decode_alloc, peak_reserved_all, device_used_peak)
    del model, model_bf16, same_data_state, eq_work_state, eq_time_state
    return {
        "steps": step, "seen_examples": seen_examples, "train_only_s": train_only_s, "eq_time_train_s": eq_time_train_s,
        "loss_mode": "sqrt_token_ce",
        "param_count": count_at_launch,
        "curriculum": "copy8_1500_then3",
        "copy_examples_eq_time": copies,
        "lr_schedule": "cosine_0.0025_warm64_floor0.1",
        "attention_train_backend": train_be,
        "entropy_examples": entropy_examples,
        "entropy_first_s": first_entropy_s,
        "entropy_peak": ent_peak,
        "entropy_head_exempt": model_h2,
        "hd_head_dim": hd_width,
        "wd_1d_zero": True,
        "warmup_steps_untimed": warmup_steps_untimed,
        "llama_sdpa_backend": llama_sdpa_backend,
        "cuda_step0_profiled_mm_flops_per_seq": cuda_step0_profiled_mm_flops_per_seq,
        "cuda_step0_profiled_sdpa_fwd_flops_per_seq": cuda_step0_profiled_sdpa_fwd_flops_per_seq,
        "cuda_step0_profiled_sdpa_bwd_flops_per_seq": cuda_step0_profiled_sdpa_bwd_flops_per_seq,
        "cuda_step0_profiled_flops_per_seq": cuda_step0_profiled_flops_per_seq,
        "eq_work_examples_actual": eq_work_examples_actual, "eq_time_examples_actual": eq_time_examples_actual,
        "peak_train_vram_mib": peak_train_alloc, "peak_eval_vram_mib": peak_eval_alloc,
        "peak_decode_vram_mib": peak_decode_alloc, "peak_reserved_vram_mib": peak_reserved_all,
        "device_used_peak_mib": device_used_peak,
        "physical_vram_monitor_backend": vram_mon.backend, "physical_vram_monitor_samples": vram_mon.sample_count,
        "algorithmic_flops_eq_work": eq_work_alg_flops, "executed_flops_eq_work": eq_work_exec_flops,
        "algorithmic_flops_eq_time": eq_time_alg_flops, "executed_flops_eq_time": eq_time_exec_flops,
        "same_data_eval": same_data_eval, "equal_work_eval": eq_work_eval, "equal_time_eval": eq_time_eval,
        "decode_4k_exact_eager": dec_eager, "decode_4k_exact_graph": dec_graph, "decode_4k_sparse_clustered": dec_sparse,
        "integrity": integrity, "train_integrity_ok": True,  # Nonfinite steps abort before serialization.
    }


def run_gpu_stage3(args: argparse.Namespace) -> int:
    require(torch.cuda.is_available(), "CUDA required for --run-gpu")
    ok_h, msg_h = check_hopper_triton_guard()
    require(ok_h, f"Hopper Dory 2.0 guard failed before GPU run: {msg_h}")
    out_path = pathlib.Path(args.out_json)
    check_writable_output_path(out_path)

    device = torch.device(f"cuda:{torch.cuda.current_device()}")
    total_bytes = int(torch.cuda.get_device_properties(device).total_memory)
    alloc_budget_bytes = max(1.0, (VRAM_CAP_MIB - VRAM_ALLOC_HEADROOM_MIB) * (1024 ** 2))
    frac = min(1.0, alloc_budget_bytes / float(max(1, total_bytes)))
    torch.cuda.set_per_process_memory_fraction(frac, device=device)
    # P1.5: Disable TF32 globally so ALL FP32 attention/WY/linear ops run in true IEEE-754 FP32!
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False

    raw_train = load_wikitext_bytes("train", verify_hash=True)
    raw_val = load_wikitext_bytes("validation", verify_hash=True)

    arms = tuple(a.strip() for a in args.arms.split(",") if a.strip())
    seeds = [int(s) for s in args.seeds.split(",") if s.strip()]
    batch_size, seq_len = int(args.batch_size), int(args.seq_len)
    target_flops = int(args.eq_work_llama_examples) * charged_train_flops_per_seq_v3("llama", seq_len, executed=True, llama_sdpa_backend="flash")
    require(arms == STAGE3_CORE_ARMS and tuple(map(str, seeds)) == IMMUTABLE_STAGE3_SEEDS
            and (batch_size, seq_len, args.same_data_examples, args.eq_work_llama_examples, args.slot_seconds)
            == (16, 256, 2048, 6176, 140.) and args.use_wd_csd
            and args.hd_backend == args.sparse_backend == args.decode_attn_backend == "triton", "Protocol drift")

    p_counts = {a: count_params(build_arm_v3(a, hd_backend="ref")) for a in arms}
    ref_p = p_counts["llama"]
    for a, c in p_counts.items():
        require(abs(c - ref_p) / float(ref_p) <= PARAM_PARITY_MAX_REL, f"Arm {a} failed <=0.05% param parity: {c} vs {ref_p}")

    out: dict[str, Any] = {
        "mode": "gpu_stage3_v3_2_fc_static_deep",
        "run_id": args.run_id or f"stage3-v32-{os.getpid()}",
        "device": torch.cuda.get_device_name(device),
        "hd_backend": args.hd_backend,
        "sparse_backend": args.sparse_backend,
        "decode_attn_backend": args.decode_attn_backend,
        "use_wd_csd": bool(args.use_wd_csd),
        "allocator_fraction_ceiling": frac,
        "allocator_headroom_mib": VRAM_ALLOC_HEADROOM_MIB,
        "allocator_ceiling_mib": VRAM_ALLOC_CEILING_MIB,
        "param_counts": p_counts,
        "target_algorithmic_flops": target_flops,
        "eq_work_flop_tol": EQ_WORK_FLOP_TOL,
        "slot_seconds": float(args.slot_seconds),
        "expected_seeds": [str(s) for s in seeds],
        "post_exit_vram_mib": None,
        "finalized": False,
        "overall_status": "PENDING_POST_EXIT_VRAM",
        "seeds": {},
    }
    atomic_write_json(out_path, out)

    for seed in seeds:
        seed_res: dict[str, Any] = {}
        out["seeds"][str(seed)] = {"arms": seed_res, "kill_gates": None}
        arm_order = list(arms) if seed % 2 == 0 else list(reversed(arms))
        for arm in arm_order:
            res = _run_single_gpu_arm_v3(
                arm=arm, seed=seed, raw_train=raw_train, raw_val=raw_val, device=device,
                batch_size=batch_size, seq_len=seq_len, same_data_examples=args.same_data_examples,
                target_flops=target_flops, slot_seconds=args.slot_seconds,
                hd_backend=args.hd_backend, sparse_backend=args.sparse_backend,
                decode_attn_backend=args.decode_attn_backend, use_wd_csd=args.use_wd_csd,
            )
            gc.collect()
            torch.cuda.synchronize()
            torch.cuda.empty_cache()
            post_alloc = int(torch.cuda.memory_allocated(device))
            post_res_mib = torch.cuda.memory_reserved(device) / (1024 ** 2)
            require(post_alloc == 0, f"VRAM leak after {arm}: {post_alloc} bytes still allocated")
            res["post_teardown_allocated_bytes"] = post_alloc
            res["post_teardown_reserved_mib"] = post_res_mib
            seed_res[arm] = res
            atomic_write_json(out_path, out)

        out["seeds"][str(seed)]["kill_gates"] = score_seed(seed_res, None)
        atomic_write_json(out_path, out)

    all_pass = all(out["seeds"][str(s)]["kill_gates"]["status"] == "PASS" for s in seeds)
    out["overall_status"] = "PENDING_POST_EXIT_VRAM_PASS" if all_pass else "FAIL_SCIENTIFIC_GATES"
    atomic_write_json(out_path, out)
    print(f"Stage-3 GPU run complete ({out['overall_status']}) -> {out_path}")
    return 0 if all_pass else 2


# ---------------------------------------------------------------------------
# 5. CPU Dry-Run Self-Test (--cpu-selftest, ZERO GPU, RO-FS safe!)
# ---------------------------------------------------------------------------


def run_cpu_selftest(out_json: pathlib.Path | None = None) -> dict[str, Any]:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU selftest')
    torch.set_num_threads(1)
    if torch.get_num_interop_threads() != 1:
        torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    device = torch.device("cpu")

    # G4 authority remains external. Test its contract separately with fixtures.
    gate_res = run_pre_audit_gate(sums_path=HARNESS_DIR / "SHA256SUMS", prereg_path=HARNESS_DIR / "FC_NET_V3_2_PREREG.md")
    require(gate_res["overall_pass"], f"CPU gate failure after {gate_res['elapsed_s']:.2f}s: {[k for k, v in gate_res.items() if isinstance(v, dict) and v.get('pass') is False]}")

    # 2. Mini 4-arm dry-run (100% self-contained synthetic bytes — zero external WikiText reads outside snapshot!)
    rng_syn = random.Random(370)
    raw_train = bytes(rng_syn.randrange(256) for _ in range(16384))
    raw_val = bytes(rng_syn.randrange(256) for _ in range(8192))
    dry_arms: dict[str, Any] = {}
    for arm in STAGE3_CORE_ARMS:
        torch.manual_seed(370)
        rng = random.Random(370)
        m = build_arm_v3(arm, hd_backend="ref").float().to(device)
        opt = torch.optim.AdamW(build_fair_adamw_param_groups(m, weight_decay=0.1), lr=0.0025, betas=(0.9, 0.95), foreach=False)
        losses = []
        for st_i in range(2):
            if isinstance(m, FCStaticDeepV3):
                m.set_ent_reg_progress(wall_fraction(119. if st_i else 0., 140.))
            x_b, y_b, _ = curriculum_batch(raw_train, rng, 16*st_i, 16, 64, device)
            opt.zero_grad(set_to_none=True)
            lg, ax = m(x_b, targets=y_b)
            loss = sqrt_token_ce_loss(lg, y_b) + ax
            require(bool(torch.isfinite(loss).item()), f"Non-finite dry-run loss on {arm}")
            loss.backward()
            torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
            opt.step()
            losses.append(float(loss.item()))
        ev = evaluate_model_v3(m, raw_val, seed=370, device=device, lengths=(64,), n_lm_windows=2, n_task_examples=2, eval_batch_size=2)
        dec_ex = benchmark_decode_eager_or_sparse_v3(arm, m, raw_val, device=device, prefill_len=32, decode_steps=8, n_repeats=2, certified_delta=0.0, sparse_backend="ref")
        dec_gr = benchmark_decode_static_graph_v3(arm, m, raw_val, device=device, prefill_len=32, decode_steps=8, n_repeats=2)
        dec_sp = (
            benchmark_decode_eager_or_sparse_v3(arm, m, raw_val, device=device, prefill_len=32, decode_steps=8, n_repeats=2, certified_delta=1e-3, sparse_backend="ref", use_wd_csd=True)
            if arm == "fc_static_deep_v3_2"
            else None
        )
        require(dec_ex["timed_all_finite"] and dec_ex["timed_vs_diag_max_diff"] == 0.0 and dec_ex["timed_argmax_match"] == 1.0, dec_ex)
        if dec_gr is not None:
            require(dec_gr["validated_steps"] == 8 and dec_gr["graph_repeat_max_diff"] == 0.0 and dec_gr["timed_ids_exact"], dec_gr)
        if dec_sp is not None:
            exp_c, exp_q = 4 * sum(range(33, 41)), 8
            require(
                dec_sp["local_attention_cert_ok"] and dec_sp["local_cert_violations"] == 0
                and dec_sp["local_cert_queries_checked"] == exp_q and dec_sp["total_causal_token_evals"] == exp_c
                and dec_sp["timed_selection_exact"] and dec_sp["timed_pruned_exact"] and dec_sp["timed_cluster_counts_exact"]
                and dec_sp["wd_csd_info"] is not None,
                dec_sp,
            )
        integ = verify_trained_arm_integrity_v3(arm, m, raw_val, device)
        require(integ["pass"] and integ["trained_causal_leak"] == integ["trained_bf16_520_causal_leak"] == 0.0 and integ["causal_leak_dtype"] == "float64", f"Integrity failed on {arm}: {integ}")
        dry_arms[arm] = {"losses": losses, "fp64_leak": integ["trained_causal_leak"], "lm64": ev["lm_nats_64"], "wd_csd": None if dec_sp is None else dec_sp["wd_csd_info"]["backend"]}
        del m, opt

    report = {"mode": "stage3_cpu_selftest", "pre_audit_pass": True, "dry_arms": dry_arms}
    if out_json is not None:
        atomic_write_json(out_json, report)
    print(
        f"[Stage-3 Runner CPU Selftest PASS] G1,G2,G3,G5,G6=OK | 4-arm dry-run+FP64 leak=0.0 (incl. qwen4_mini) "
        f"| fc_static_deep_v3_2={dry_arms['fc_static_deep_v3_2']['losses'][0]:.3f}->{dry_arms['fc_static_deep_v3_2']['losses'][1]:.3f} "
        f"| wd_csd={dry_arms['fc_static_deep_v3_2']['wd_csd']}"
    )
    return report


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage-3 Unified GPU/CPU Falsification Harness for FC-Static-Deep v3")
    p.add_argument("--cpu-selftest", action="store_true", help="Run CPU dry-run & pre-audit selftest (ZERO GPU)")
    p.add_argument("--run-gpu", action="store_true", help="Execute Stage-3 GPU falsification protocol")
    p.add_argument("--finalize-post-exit-vram", type=float, default=None, help="One-shot transactional post-exit VRAM finalizer")
    p.add_argument("--run-id", default=None)
    p.add_argument("--run-rc", type=int, default=None)
    p.add_argument("--expected-seeds", default="370,371")
    p.add_argument("--arms", default=",".join(STAGE3_CORE_ARMS))
    p.add_argument("--seeds", default="370,371")
    p.add_argument("--batch-size", type=int, default=16)
    p.add_argument("--seq-len", type=int, default=256)
    p.add_argument("--same-data-examples", type=int, default=2048)
    p.add_argument("--eq-work-llama-examples", type=int, default=6176)
    p.add_argument("--slot-seconds", type=float, default=140.0)
    p.add_argument("--hd-backend", default="auto", choices=("ref", "auto", "triton"))
    p.add_argument("--sparse-backend", default="auto", choices=("ref", "auto", "triton"))
    p.add_argument("--decode-attn-backend", default="auto", choices=("ref", "auto", "triton"))
    p.add_argument("--use-wd-csd", action="store_true", help="Enable pluggable WD-CSD congruence bounds during sparse decode")
    p.add_argument("--out-json", default=None)
    return p.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.cpu_selftest:
        run_cpu_selftest(out_json=pathlib.Path(args.out_json) if args.out_json else None)
    elif args.finalize_post_exit_vram is not None:
        out_p = pathlib.Path(args.out_json) if args.out_json else (HARNESS_DIR / "stage3_v3_2_gpu_results.json")
        arms_t = tuple(a.strip() for a in args.arms.split(",") if a.strip())
        exp_s = tuple(s.strip() for s in args.expected_seeds.split(",") if s.strip())
        t_flops = int(args.eq_work_llama_examples) * charged_train_flops_per_seq_v3("llama", int(args.seq_len), executed=True, llama_sdpa_backend="flash")
        require(arms_t == STAGE3_CORE_ARMS and args.slot_seconds == 140 and args.eq_work_llama_examples == 6176 and args.seq_len == 256, "Finalizer protocol drift")
        spec = FinalizerSpec(
            arms=arms_t,
            expected_seeds=IMMUTABLE_STAGE3_SEEDS,
            expected_kill_gates=EXPECTED_KILL_GATES_V3,
            expected_target_flops=t_flops,
            expected_slot_seconds=float(args.slot_seconds),
        )

        def _eval_s(arms_d: dict[str, Any], post_v: float | None) -> dict[str, Any]:
            return score_seed(arms_d, post_v)

        raise SystemExit(
            finalize_post_exit_vram(
                out_p, post_exit_vram_mib=args.finalize_post_exit_vram, spec=spec, evaluate_seed_fn=_eval_s,
                expected_run_id=args.run_id, run_rc=args.run_rc, expected_seeds=exp_s,
            )
        )
    elif args.run_gpu:
        if args.out_json is None:
            args.out_json = str(HARNESS_DIR / "stage3_v3_2_gpu_results.json")
        raise SystemExit(run_gpu_stage3(args))
    else:
        raise SystemExit("Specify --cpu-selftest, --run-gpu, or --finalize-post-exit-vram")
