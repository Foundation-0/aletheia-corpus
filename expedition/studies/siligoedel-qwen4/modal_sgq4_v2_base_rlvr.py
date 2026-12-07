#!/usr/bin/env python3
"""Modal 1x H200 Runner for EXP-SGQ4-V2 (Zero-SFT Direct-from-Base Verifier-Guided Dr. GRPO).

OOM-Proof Zero-Colocation Iterated On-Policy Batch-GRPO Architecture:
- Parent process NEVER initializes CUDA (only pynvml monitoring, CPU prefix-cache Lean verify,
  CPU 8-shard safetensors delta-merge, and Modal Volume commits).
- Every GPU phase executes in a clean `mp.get_context("spawn")` subprocess whose OS teardown
  reclaims 100% of GPU VRAM (~0 MiB verified via pynvml between every phase) and 38.15 GiB
  CPU-PLE RAM:
    Step A (iter k): Spawn vLLM Rollout subprocess (G=8 TJI-seeded rollouts) -> exit -> 0 MiB VRAM
                     + Parent CPU persistent-cache 7.03x umbrella `leanchecker --fresh` verify
    Step B (iter k): Spawn PyTorch BF16 CPU-PLE Dr. GRPO + 1/sqrt(c) AST-Dedup + LoRA-toggle k3 KL
                     subprocess -> save `/checkpoints/v2_base_rlvr/iter_{k}/` -> exit -> 0 MiB VRAM
    Step C (final):  CPU 8-shard safetensors delta-merge -> Spawn vLLM Held-Out `test_pure_init`
                     (n=200/200, T=0.7, top_p=0.8, Pass@8 + repair3) subprocess -> exit -> 0 MiB VRAM

Governance & Safety:
- `--profile ahraz-arifuddin` ONLY (NEVER `mlabs`), zero active apps verified pre & post.
- Strict H4 0-Claude cryptographic pre-spend clearance receipt bound to PREREG_SGQ4_V2_BASE_RLVR.json.
- Hard all-in settled cap <= $15.00 conservative (`timeout=7680s x $6.90/hr = $14.72 <= $15.00`,
  target actual <= $12.50), with graceful deadline exit reserving >= 21 min for final n=200 eval.
- Strictly isolated checkpoint subdir `/checkpoints/v2_base_rlvr/` (sealed `stage1_sft_lora` and
  `stage1b_sop25_lora` are NEVER touched).
"""

from __future__ import annotations

import argparse
import gc
import importlib
import json
import multiprocessing as mp
import os
import shutil
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    is_strict_finite_number,
    is_strict_int,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    require_ok,
    sha256_bytes,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from sgq4_lean_verifier import SharedOleanPrefixCache
from modal_sgq4_stage01 import (
    ARTIFACTS_DIR,
    DATASET_SUMMARY_PATH,
    FORBIDDEN_H4_REVIEWERS,
    H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
    H200_CONSERVATIVE_RATE_USD_PER_HR,
    H200_CONTAINER_CPUS,
    H200_CONTAINER_RAM_GIB,
    H200_RATE_USD_PER_HR,
    HEX64_RE,
    MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    PREREG_PATH,
    REQUIRED_MODAL_PROFILE,
    SPEND_LEDGER_PATH,
    STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
    STAGE0_LEAN_TIMEOUT_S,
    STAGE0_LEANCHECKER_TIMEOUT_S,
    STAGE0_PASSK_ATTEMPTS,
    STAGE0_REMOTE_VERIFY_WORKERS,
    STAGE0_VLLM_BATCH_SIZE,
    STUDY_DIR,
    NvmlEnergyMonitor,
    _extract_candidate_proof,
    _format_qwen4_chat_prompt_ids,
    _read_checkpoint_bytes_mount_safe,
    _verify_candidates_batch,
    _verify_candidates_batch_with_deadline,
    build_tji_orthogonal_seed_prompts,
    enforce_modal_profile_guard,
    load_and_validate_stage0_rollout_receipt,
    query_modal_zero_deployments,
    validate_stage0_rollout_receipt_doc,
)
from sgq4_stage1 import (
    STAGE1_EVAL_DEADLINE_MARGIN_S,
    STAGE1_LORA_META_FILENAME,
    STAGE1_LORA_WEIGHTS_FILENAME,
    execute_stage1_eval_with_checkpoints,
    merge_lora_adapter_into_safetensors_dir,
    prepare_local_hf_snapshot_dir,
)
from sgq4_v2_base_rlvr import (
    SEALED_BASELINES_N200,
    STUDY_ID_V2,
    V2_CHECKPOINT_SUBDIR,
    V2_FINAL_ADAPTER_SUBDIR,
    aggregate_nvml_phase_summaries,
    build_v2_rl_prompt_pool,
    compute_dedup_dr_grpo_group_advantages,
    compute_v2_diversity_metrics,
    compute_v2_iter_lr,
    evaluate_v2_kill_gates,
    evaluate_v2_paired_stats_and_tail,
    run_v2_dr_grpo_macro_iter_torch,
    select_macro_iter_prompts,
    validate_v2_isolated_checkpoint_dir,
)

PREREG_V2_PATH = STUDY_DIR / "PREREG_SGQ4_V2_BASE_RLVR.json"
V2_HARD_BUDGET_CAP_USD = 15.00
V2_TARGET_ACTUAL_USD = 12.50
V2_GLOBAL_LADDER_HARD_CAP_USD = 107.00
V2_DEFAULT_TIMEOUT_SECONDS = 6600  # 110 min x $6.90/hr all-in bound = $12.65 (+ $1.9816 prior = $14.63 <= $15.00)
V2_EVAL_RESERVE_SECONDS = 1260.0   # 21 min guaranteed for 24s merge + ~780s n=200 eval
V2_MIN_ITER_MARGIN_SECONDS = 720.0  # 12 min minimum (+ adaptive 1.15x last iter) to start a new macro-iter
V2_VRAM_TEARDOWN_MAX_GIB = 2.0

V2_H4_BOUND_CODE_FILES: dict[str, str] = {
    "v2_core_sha256": "sgq4_v2_base_rlvr.py",
    "v2_runner_sha256": "modal_sgq4_v2_base_rlvr.py",
    "sgq4_common_sha256": "sgq4_common.py",
    "sgq4_dataset_sha256": "sgq4_dataset.py",
    "sgq4_lean_verifier_sha256": "sgq4_lean_verifier.py",
    "sgq4_stage1_sha256": "sgq4_stage1.py",
    "modal_sgq4_stage01_sha256": "modal_sgq4_stage01.py",
    "reverify_v2_local_sha256": "reverify_v2_local.py",
}


# ---------------------------------------------------------------------------
# 1. Parent-Safe NVML VRAM Check (Zero CUDA Context)
# ---------------------------------------------------------------------------


def query_nvml_used_vram_gib(device_index: int = 0) -> float | None:
    """Query current GPU VRAM used (GiB) via pynvml without creating any CUDA context."""
    try:
        import pynvml  # type: ignore[import-not-found]
        pynvml.nvmlInit()
        try:
            handle = pynvml.nvmlDeviceGetHandleByIndex(int(device_index))
            mem = pynvml.nvmlDeviceGetMemoryInfo(handle)
            return round(float(mem.used) / float(1024**3), 4)
        finally:
            try:
                pynvml.nvmlShutdown()
            except Exception:
                pass
    except Exception:
        return None


def wait_for_gpu_vram_teardown(
    *,
    max_used_gib: float = V2_VRAM_TEARDOWN_MAX_GIB,
    timeout_s: float = 15.0,
    device_index: int = 0,
    require_nvml: bool = False,
) -> dict[str, Any]:
    """Wait briefly after subprocess exit for NVIDIA driver VRAM release and certify teardown (fail-closed when require_nvml=True)."""
    t0 = time.monotonic()
    last_used = query_nvml_used_vram_gib(device_index)
    while last_used is not None and last_used > max_used_gib and (time.monotonic() - t0) < timeout_s:
        time.sleep(0.5)
        last_used = query_nvml_used_vram_gib(device_index)
    within_ok = (last_used is not None and last_used <= max_used_gib) if require_nvml else ((last_used is None) or (last_used <= max_used_gib))
    return {
        "used_vram_gib_after_exit": last_used,
        "nvml_observed": last_used is not None,
        "require_nvml": bool(require_nvml),
        "within_teardown_limit": bool(within_ok),
        "waited_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 2. V2 H4 Clearance Verification & Budget Guard
# ---------------------------------------------------------------------------


def verify_v2_h4_clearance_receipt(
    h4_clearance_sha: str,
    receipt_path: Path,
    *,
    prereg_v2_path: Path = PREREG_V2_PATH,
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Cryptographically bind live EXP-SGQ4-V2 spend to a blinded H4 (0-Claude) CLEAR_FOR_LIVE_SPEND (0|0) receipt."""
    require_ok(
        type(h4_clearance_sha) is str and HEX64_RE.match(h4_clearance_sha) is not None,
        "ERR_H4_CLEARANCE_SHA_FMT",
        "h4_clearance_sha must be a 64-char lowercase hex SHA-256",
    )
    raw = read_regular_bytes(receipt_path, allow_private_0600=True)
    actual_sha = sha256_bytes(raw)
    require_ok(
        actual_sha == h4_clearance_sha,
        "ERR_H4_CLEARANCE_SHA_MISMATCH",
        f"Clearance receipt SHA mismatch: expected={h4_clearance_sha[:16]} actual={actual_sha[:16]}",
    )
    doc = loads_strict_json(raw.decode("utf-8"))
    require_ok(type(doc) is dict, "ERR_H4_RECEIPT_FMT", "H4 clearance receipt must be JSON object")
    require_ok(doc.get("study_id") == STUDY_ID_V2, "ERR_H4_STUDY_ID", f"Expected study_id={STUDY_ID_V2!r}, got {doc.get('study_id')!r}")
    require_ok(doc.get("verdict") == "CLEAR_FOR_LIVE_SPEND", "ERR_H4_VERDICT_NOT_CLEAR", f"Verdict is {doc.get('verdict')!r}")
    require_ok(is_strict_int(doc.get("p0_count")) and doc["p0_count"] == 0, "ERR_H4_P0_NONZERO", "H4 p0_count must be 0")
    require_ok(is_strict_int(doc.get("p1_count")) and doc["p1_count"] == 0, "ERR_H4_P1_NONZERO", "H4 p1_count must be 0")
    require_ok(is_strict_int(doc.get("snap_gone")) and doc["snap_gone"] == 1, "ERR_H4_SNAP_NOT_GONE", "H4 snap_gone must be 1")

    reviewers = doc.get("reviewers")
    require_ok(type(reviewers) is list and len(reviewers) >= 1, "ERR_H4_REVIEWERS", "Need >=1 blinded non-Claude reviewer")
    for rev in reviewers:
        low = str(rev).lower()
        for bad in FORBIDDEN_H4_REVIEWERS:
            require_ok(bad not in low, "ERR_H4_CLAUDE_FORBIDDEN", f"H4 violation: forbidden reviewer {rev!r}")

    prereg_raw = read_regular_bytes(prereg_v2_path, allow_private_0600=True)
    expected_prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    require_ok(
        doc.get("prereg_v2_sha256") == expected_prereg_sha,
        "ERR_H4_PREREG_V2_SHA_MISMATCH",
        "H4 receipt prereg_v2_sha256 does not match on-disk PREREG_SGQ4_V2_BASE_RLVR.json",
    )
    ds_summary = load_strict_json_file(dataset_summary_path)
    require_ok(
        doc.get("dataset_summary_payload_sha256") == ds_summary["payload_sha256"],
        "ERR_H4_DATASET_SHA_MISMATCH",
        "H4 receipt dataset_summary_payload_sha256 does not match dataset_summary.json",
    )

    # Unconditionally bind ALL runtime code modules (core, runner, dataset, verifier, stage1, stage01, reverify)
    for key_name, rel_file in V2_H4_BOUND_CODE_FILES.items():
        fp = study_dir / rel_file
        require_ok(fp.is_file(), "ERR_H4_BOUND_FILE_MISSING", f"Missing required runtime module {rel_file}")
        actual_mod_sha = sha256_bytes(read_regular_bytes(fp, allow_private_0600=True))
        require_ok(
            doc.get(key_name) == actual_mod_sha,
            "ERR_H4_CODE_SHA_MISMATCH",
            f"H4 receipt {key_name} mismatch for {rel_file}",
        )

    # Unconditionally bind the 3 sealed A0/A2/A3B baseline comparator artifact SHAs
    sealed_art = dict(prereg_doc.get("sealed_baseline_artifacts", {}))
    for sha_key, file_key in (
        ("a0_stage0_live_sha256", "a0_stage0_live_file"),
        ("a2_stage1_live_sha256", "a2_stage1_live_file"),
        ("a3b_stage1b_live_sha256", "a3b_stage1b_live_file"),
    ):
        rel_f = str(sealed_art.get(file_key, ""))
        exp_sha = str(sealed_art.get(sha_key, ""))
        require_ok(bool(rel_f) and HEX64_RE.match(exp_sha) is not None, "ERR_H4_BASELINE_PREREG_MISSING", f"Missing {sha_key} in prereg")
        art_p = study_dir / rel_f
        require_ok(art_p.is_file(), "ERR_H4_BASELINE_FILE_MISSING", f"Missing sealed baseline artifact {rel_f}")
        act_sha = sha256_bytes(read_regular_bytes(art_p, allow_private_0600=True))
        require_ok(
            act_sha == exp_sha and doc.get(sha_key) == exp_sha,
            "ERR_H4_BASELINE_SHA_MISMATCH",
            f"Sealed baseline SHA mismatch for {rel_f}",
        )

    return {
        "clearance_verified": True,
        "h4_clearance_sha256": actual_sha,
        "reviewers": [str(r) for r in reviewers],
        "verdict": "CLEAR_FOR_LIVE_SPEND",
    }


def enforce_v2_cumulative_spend_guard(
    *,
    ledger_path: Path,
    worst_case_all_in_usd: float,
    v2_hard_cap_usd: float = V2_HARD_BUDGET_CAP_USD,
    global_ladder_cap_usd: float = V2_GLOBAL_LADDER_HARD_CAP_USD,
) -> dict[str, Any]:
    """Fail-closed ledger-aware cumulative pre-spend guard preventing V2 or global $107 ladder breach on retries."""
    require_ok(
        ledger_path.is_file(),
        "ERR_V2_LEDGER_MISSING",
        f"Spend ledger missing at {ledger_path}; refusing fail-open cumulative spend check",
    )
    ledger = load_strict_json_file(ledger_path)
    by_stage = dict(ledger.get("cumulative_usd_by_stage", {}))
    prior_v2_usd = float(by_stage.get("v2_base_rlvr", 0.0) or 0.0)
    prior_total_usd = float(ledger.get("cumulative_total_usd", 0.0) or 0.0)
    global_ladder_cap_usd = min(float(global_ladder_cap_usd), float(ledger.get("total_ladder_hard_cap_usd", global_ladder_cap_usd)))
    projected_v2_usd = round(prior_v2_usd + float(worst_case_all_in_usd), 4)
    projected_total_usd = round(prior_total_usd + float(worst_case_all_in_usd), 4)
    require_ok(
        projected_v2_usd <= float(v2_hard_cap_usd) + 1e-9,
        "ERR_V2_CUMULATIVE_CAP",
        f"Projected cumulative V2 spend ${projected_v2_usd:.4f} (prior ${prior_v2_usd:.4f} + run worst-case ${worst_case_all_in_usd:.4f}) "
        f"exceeds V2 hard cap ${v2_hard_cap_usd:.2f}",
    )
    require_ok(
        projected_total_usd <= float(global_ladder_cap_usd) + 1e-9,
        "ERR_V2_GLOBAL_LADDER_CAP",
        f"Projected cumulative global ladder spend ${projected_total_usd:.4f} exceeds cap ${global_ladder_cap_usd:.2f}",
    )
    return {
        "prior_v2_usd": round(prior_v2_usd, 4),
        "projected_v2_usd": projected_v2_usd,
        "prior_global_total_usd": round(prior_total_usd, 4),
        "projected_global_total_usd": projected_total_usd,
        "global_ladder_cap_usd": round(float(global_ladder_cap_usd), 4),
        "within_cumulative_caps": True,
    }


def validate_v2_budget_and_timeout(
    *,
    hard_budget_usd: float,
    timeout_seconds: int,
) -> dict[str, Any]:
    """Fail-closed enforcement of EXP-SGQ4-V2 conservative all-in settled <= $15.00 cap."""
    require_ok(
        is_strict_finite_number(hard_budget_usd) and 0.5 <= float(hard_budget_usd) <= V2_HARD_BUDGET_CAP_USD + 1e-9,
        "ERR_V2_BUDGET_CAP",
        f"hard_budget_usd=${hard_budget_usd} exceeds conservative cap ${V2_HARD_BUDGET_CAP_USD:.2f}",
    )
    require_ok(
        is_strict_int(timeout_seconds) and 1800 <= int(timeout_seconds) <= 7800,
        "ERR_V2_TIMEOUT_BOUNDS",
        f"timeout_seconds={timeout_seconds!r} out of safe bounds [1800, 7800]",
    )
    worst_all_in = round((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    require_ok(
        worst_all_in <= float(hard_budget_usd) + 1e-9 and worst_all_in <= V2_HARD_BUDGET_CAP_USD + 1e-9,
        "ERR_V2_SETTLED_TIMEOUT_CAP",
        f"Worst-case all-in settled cost ${worst_all_in:.4f} (timeout={timeout_seconds}s x ${H200_ALL_IN_SETTLED_RATE_USD_PER_HR:.2f}/hr) "
        f"exceeds cap ${min(float(hard_budget_usd), V2_HARD_BUDGET_CAP_USD):.2f}",
    )
    return {
        "hard_budget_usd": round(float(hard_budget_usd), 4),
        "target_actual_usd": V2_TARGET_ACTUAL_USD,
        "timeout_seconds": int(timeout_seconds),
        "all_in_settled_rate_bound_usd_per_hr": H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
        "worst_case_all_in_settled_usd": worst_all_in,
        "within_cap": True,
    }


def compute_v2_config_fingerprint(
    *,
    dataset_summary_payload_sha256: str,
    stage0_rollouts_sha256: str,
    prereg_v2_sha256: str,
    v2_core_sha256: str,
    v2_runner_sha256: str,
    verifier_sha256: str,
    dataset_mod_sha256: str,
    sealed_baseline_shas: dict[str, str],
    rlvr_hyperparams: dict[str, Any],
) -> str:
    payload = {
        "schema": "sgq4_v2_config_fingerprint.v1",
        "study_id": STUDY_ID_V2,
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "stage0_rollouts_sha256": stage0_rollouts_sha256,
        "prereg_v2_sha256": prereg_v2_sha256,
        "v2_core_sha256": v2_core_sha256,
        "v2_runner_sha256": v2_runner_sha256,
        "verifier_sha256": verifier_sha256,
        "dataset_mod_sha256": dataset_mod_sha256,
        "sealed_baseline_shas": dict(sorted(sealed_baseline_shas.items())),
        "rlvr_hyperparams": rlvr_hyperparams,
    }
    return sha256_bytes(canonical_json_bytes(payload))


# ---------------------------------------------------------------------------
# 3. Spawn-Isolated GPU Subprocess Workers (Zero VRAM Colocation!)
# ---------------------------------------------------------------------------


def _build_vllm_llm(model_dir: str) -> tuple[Any, bool]:
    """Initialize Qwen4 vLLM engine with explicit CPU-PLE offload & flashinfer autotune disabled."""
    from vllm import LLM  # type: ignore[import-not-found]

    llm_kwargs: dict[str, Any] = {
        "model": str(model_dir),
        "trust_remote_code": True,
        "dtype": "bfloat16",
        "tensor_parallel_size": 1,
        "gpu_memory_utilization": 0.88,
        "max_model_len": 8192,
        "enable_prefix_caching": True,
    }
    engram_offload_explicit = False
    try:
        from vllm.engine.arg_utils import EngineArgs  # type: ignore[import-not-found]
        ea_fields = set(getattr(EngineArgs, "__dataclass_fields__", {}).keys())
        if "language_model_only" in ea_fields:
            llm_kwargs["language_model_only"] = True
        if "disable_flashinfer_autotune" in ea_fields:
            llm_kwargs["disable_flashinfer_autotune"] = True
        if "engram_config" in ea_fields:
            for mod_path in ("vllm.config", "vllm.config.engram", "vllm.config.model"):
                try:
                    _ec_mod = __import__(mod_path, fromlist=["EngramConfig"])
                    _EngramConfig = getattr(_ec_mod, "EngramConfig", None)
                    if _EngramConfig is not None:
                        llm_kwargs["engram_config"] = _EngramConfig(cpu_offload=True)
                        engram_offload_explicit = True
                        break
                except Exception:
                    continue
        if "kernel_config" in ea_fields:
            try:
                from vllm.config import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
            except Exception:
                try:
                    from vllm.config.kernel import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                    llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
                except Exception:
                    pass
    except Exception:
        pass

    try:
        llm = LLM(**llm_kwargs)
    except TypeError as _llm_te:
        msg_te = str(_llm_te)
        dropped_any = False
        if "kernel_config" in llm_kwargs and "kernel_config" in msg_te:
            llm_kwargs.pop("kernel_config", None)
            dropped_any = True
        if "engram_config" in llm_kwargs and "engram_config" in msg_te:
            llm_kwargs.pop("engram_config", None)
            engram_offload_explicit = False
            dropped_any = True
        if dropped_any:
            llm = LLM(**llm_kwargs)
        else:
            raise
    return llm, engram_offload_explicit


def _cleanup_vllm_engine(llm: Any) -> None:
    """Best-effort explicit vLLM shutdown prior to subprocess OS exit."""
    try:
        if hasattr(llm, "llm_engine") and hasattr(llm.llm_engine, "engine_core"):
            ec = llm.llm_engine.engine_core
            if hasattr(ec, "shutdown"):
                ec.shutdown()
    except Exception:
        pass
    try:
        del llm
    except Exception:
        pass
    try:
        from vllm.distributed.parallel_state import destroy_model_parallel  # type: ignore[import-not-found]
        destroy_model_parallel()
    except Exception:
        pass
    gc.collect()
    try:
        import torch  # type: ignore[import-not-found]
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    except Exception:
        pass


def _v2_vllm_rollout_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Step A1: Spawn-isolated vLLM rollout generator for one macro-iteration. Exits cleanly to 0 MiB VRAM."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    from vllm import SamplingParams  # type: ignore[import-not-found]
    try:
        from vllm import TokensPrompt  # type: ignore[import-not-found]
    except Exception:
        TokensPrompt = None

    cfg = load_strict_json_file(Path(cfg_json_path))
    model_dir = str(cfg["model_dir"])
    prompts_spec = list(cfg["prompts"])
    g_attempts = int(cfg["group_size"])
    tji_jets = int(cfg.get("tji_jets", 4))
    temp = float(cfg.get("temperature", 0.7))
    top_p = float(cfg.get("top_p", 0.8))
    top_k = int(cfg.get("top_k", 20))
    max_prompt_tokens = int(cfg.get("max_prompt_tokens", 2048))
    max_completion_tokens = int(cfg.get("max_completion_tokens", 512))
    seed_base = int(cfg.get("seed_base", 20261207))
    iter_idx = int(cfg["iter_idx"])

    t0 = time.monotonic()
    llm, engram_explicit = _build_vllm_llm(model_dir)
    t_loaded = time.monotonic() - t0
    print(
        f"[SGQ4-V2][iter {iter_idx}][vllm_rollout_init] engram_cpu_offload={engram_explicit} load_wall={t_loaded:.1f}s",
        flush=True,
    )

    try:
        tok = llm.get_tokenizer()
        req_meta: list[dict[str, Any]] = []
        req_inputs: list[Any] = []
        sps: list[Any] = []
        seed_cursor = seed_base + iter_idx * 100000

        for p_idx, p_rec in enumerate(prompts_spec):
            tji = build_tji_orthogonal_seed_prompts(
                str(p_rec["statement_signature"]),
                str(p_rec["context_prefix"]),
                num_jets=tji_jets,
            )
            # Cache tokenized prompt IDs per jet for this theorem
            jet_ids_cache: dict[int, list[int]] = {}
            for att_idx in range(1, g_attempts + 1):
                jet_i = (att_idx - 1) % len(tji["prompts"])
                if jet_i not in jet_ids_cache:
                    jet_ids_cache[jet_i] = _format_qwen4_chat_prompt_ids(
                        tok,
                        tji["prompts"][jet_i]["prompt"],
                        max_input_tokens=max_prompt_tokens,
                    )
                p_ids = jet_ids_cache[jet_i]
                req_meta.append(
                    {
                        "prompt_index": p_idx,
                        "record_id": str(p_rec["record_id"]),
                        "attempt_index": att_idx,
                        "jet_index": jet_i,
                        "prompt_token_ids": p_ids,
                    }
                )
                req_inputs.append(
                    TokensPrompt(prompt_token_ids=p_ids)
                    if TokensPrompt is not None
                    else {"prompt_token_ids": p_ids}
                )
                sps.append(
                    SamplingParams(
                        temperature=temp,
                        top_p=top_p,
                        top_k=top_k,
                        max_tokens=max_completion_tokens,
                        seed=seed_cursor,
                    )
                )
                seed_cursor += 1

        rollouts_out: list[dict[str, Any]] = []
        total_gen_tokens = 0
        for start in range(0, len(req_inputs), STAGE0_VLLM_BATCH_SIZE):
            sub_in = req_inputs[start : start + STAGE0_VLLM_BATCH_SIZE]
            sub_sp = sps[start : start + STAGE0_VLLM_BATCH_SIZE]
            sub_meta = req_meta[start : start + STAGE0_VLLM_BATCH_SIZE]
            outs = llm.generate(sub_in, sub_sp, use_tqdm=False)
            for m, req_out in zip(sub_meta, outs, strict=True):
                comp = req_out.outputs[0]
                c_ids = [int(x) for x in list(comp.token_ids)[:max_completion_tokens]]
                total_gen_tokens += max(1, len(c_ids))
                rollouts_out.append(
                    {
                        "prompt_index": m["prompt_index"],
                        "record_id": m["record_id"],
                        "attempt_index": m["attempt_index"],
                        "jet_index": m["jet_index"],
                        "prompt_token_ids": m["prompt_token_ids"],
                        "completion_token_ids": c_ids,
                        "candidate_proof": _extract_candidate_proof(comp.text),
                    }
                )

        res = {
            "schema": "sgq4_v2_vllm_rollout_batch.v1",
            "iter_idx": iter_idx,
            "engram_cpu_offload_explicit": engram_explicit,
            "load_wall_s": round(t_loaded, 3),
            "total_wall_s": round(time.monotonic() - t0, 3),
            "generated_tokens": int(total_gen_tokens),
            "rollouts": rollouts_out,
        }
        write_atomic_text_lf(Path(out_json_path), json.dumps(res, separators=(",", ":"), ensure_ascii=False) + "\n")
        print(
            f"[SGQ4-V2][iter {iter_idx}][vllm_rollout_done] rollouts={len(rollouts_out)} "
            f"gen_tokens={total_gen_tokens} wall={res['total_wall_s']}s",
            flush=True,
        )
    finally:
        _cleanup_vllm_engine(llm)


def _v2_grpo_train_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Step B: Spawn-isolated PyTorch BF16 CPU-PLE Dr. GRPO + 1/sqrt(c) AST-Dedup + LoRA-toggle KL worker."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    import torch  # type: ignore[import-not-found]
    from accelerate import init_empty_weights  # type: ignore[import-not-found]
    from accelerate.hooks import remove_hook_from_module  # type: ignore[import-not-found]
    from accelerate.utils import check_device_map  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file  # type: ignore[import-not-found]
    from safetensors.torch import save_file as st_save_file  # type: ignore[import-not-found]
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

    try:
        from transformers import AutoModelForImageTextToText  # type: ignore[import-not-found]
        model_cls = AutoModelForImageTextToText
    except Exception:
        model_cls = AutoModelForCausalLM

    from modal_sgq4_stage01 import build_qwen4_cpu_ple_device_map

    cfg = load_strict_json_file(Path(cfg_json_path))
    iter_idx = int(cfg["iter_idx"])
    model_id = str(cfg["model_id"])
    model_load_path = str(cfg["model_load_path"])
    use_local_view = bool(cfg["use_local_view"])
    iter_ckpt_dir = Path(str(cfg["iter_ckpt_dir"]))
    prev_adapter_path = str(cfg.get("prev_adapter_path") or "")
    hp = dict(cfg["rlvr_hyperparams"])
    v2_fp = str(cfg["v2_config_fingerprint_sha256"])
    expected_prereg_sha = str(cfg["expected_prereg_v2_sha256"])

    # Defense-in-depth inside training subprocess: verify PREREG_SGQ4_V2_BASE_RLVR.json SHA-256 & isolated path!
    prereg_sub = Path("/root/sgq4/PREREG_SGQ4_V2_BASE_RLVR.json")
    require_ok(
        prereg_sub.is_file() and sha256_bytes(read_regular_bytes(prereg_sub, allow_private_0600=True)) == expected_prereg_sha,
        "ERR_V2_PREREG_SUBPROC_SHA",
        "Training subprocess failed PREREG_SGQ4_V2_BASE_RLVR.json SHA-256 check",
    )
    validate_v2_isolated_checkpoint_dir(str(cfg["checkpoint_subdir"]))

    active_groups_doc = load_strict_json_file(Path(str(cfg["active_groups_path"])))
    active_groups = list(active_groups_doc["active_groups"])

    t_sub0 = time.monotonic()
    tok_kwargs: dict[str, Any] = {"trust_remote_code": True}
    if not use_local_view:
        tok_kwargs["cache_dir"] = "/hf_cache"
    tok = AutoTokenizer.from_pretrained(model_load_path, **tok_kwargs)
    pad_id = int(tok.pad_token_id) if tok.pad_token_id is not None else (int(tok.eos_token_id) if tok.eos_token_id is not None else 0)

    cfg_kwargs: dict[str, Any] = {"trust_remote_code": True}
    if not use_local_view:
        cfg_kwargs["cache_dir"] = "/hf_cache"
    model_cfg = AutoConfig.from_pretrained(model_load_path, **cfg_kwargs)
    with init_empty_weights():
        meta_model = model_cls.from_config(model_cfg, trust_remote_code=True)
    verified_dmap = build_qwen4_cpu_ple_device_map(model=meta_model, gpu_device="cuda:0")
    check_device_map(meta_model, verified_dmap)
    del meta_model

    experts_pref = str(hp.get("experts_implementation_preferred", "grouped_mm"))
    load_kwargs: dict[str, Any] = {
        "trust_remote_code": True,
        "low_cpu_mem_usage": True,
        "dtype": torch.bfloat16,
        "device_map": verified_dmap,
        "use_kernels": False,
    }
    if not use_local_view:
        load_kwargs["cache_dir"] = "/hf_cache"

    experts_impl_active = "eager"
    try:
        model = model_cls.from_pretrained(model_load_path, experts_implementation=experts_pref, **load_kwargs)
        experts_impl_active = experts_pref
    except Exception as _exc:
        print(f"[SGQ4-V2][iter {iter_idx}][load] fallback to eager: {_exc}", flush=True)
        model = model_cls.from_pretrained(model_load_path, **load_kwargs)
        experts_impl_active = "eager"

    for m_name, mod in list(model.named_modules()):
        if m_name.endswith(".ple_embedding") or m_name == "ple_embedding":
            remove_hook_from_module(mod, recurse=True)
            for b_name, buf in list(mod.named_buffers(recurse=False)):
                if buf is not None and buf.device.type != "meta":
                    mod._buffers[b_name] = buf.to("cuda:0")
        elif m_name in ("model.visual", "visual"):
            remove_hook_from_module(mod, recurse=True)

    ple_devs = {str(p.device) for n, p in model.named_parameters() if "ple_embedding" in n}
    require_ok(len(ple_devs) > 0 and all(d == "cpu" for d in ple_devs), "ERR_V2_PLE_NOT_CPU", f"PLE devs={sorted(ple_devs)}")

    # Smoke forward check
    smoke_ids = torch.tensor([[1, 2, 3, 4]], dtype=torch.long, device="cuda:0")
    smoke_mask = torch.ones_like(smoke_ids)
    try:
        with torch.no_grad():
            _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
    except Exception as _smoke_exc:
        if experts_impl_active != "eager":
            print(f"[SGQ4-V2][iter {iter_idx}][smoke] grouped_mm smoke failed ({_smoke_exc}); switching to eager", flush=True)
            if hasattr(model, "config") and hasattr(model.config, "text_config"):
                setattr(model.config.text_config, "_experts_implementation", "eager")
            if hasattr(model, "config"):
                setattr(model.config, "_experts_implementation", "eager")
            experts_impl_active = "eager"
            with torch.no_grad():
                _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
        else:
            raise

    if hasattr(model, "gradient_checkpointing_enable"):
        try:
            model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
        except TypeError:
            model.gradient_checkpointing_enable()
    if hasattr(model, "enable_input_require_grads"):
        model.enable_input_require_grads()

    init_lora_state: dict[str, Any] | None = None
    if prev_adapter_path:
        init_lora_state = st_load_file(str(Path(prev_adapter_path).resolve()), device="cpu")

    hard_dl = float(cfg.get("iter_train_deadline_monotonic", 0.0))
    max_wall_s = max(90.0, hard_dl - time.monotonic()) if hard_dl > 0.0 else None

    iter_lr = float(cfg["iter_lr"])
    print(
        f"[SGQ4-V2][iter {iter_idx}][grpo_start] active_groups={len(active_groups)} "
        f"lr={iter_lr:.2e} prev_adapter={bool(prev_adapter_path)} experts={experts_impl_active} "
        f"vram_loaded={torch.cuda.memory_allocated(0) / (1024**3):.2f}GiB",
        flush=True,
    )

    grpo_res = run_v2_dr_grpo_macro_iter_torch(
        model=model,
        active_groups=active_groups,
        init_lora_state=init_lora_state,
        lora_rank=int(hp.get("lora_rank", 16)),
        lora_alpha=float(hp.get("lora_alpha", 32.0)),
        lr=iter_lr,
        ppo_epochs=int(hp.get("ppo_epochs", 2)),
        prompts_per_opt_step=int(hp.get("prompts_per_opt_step", 4)),
        micro_batch_size=int(hp.get("micro_batch_size", 1)),
        clip_eps=float(hp.get("clip_eps", 0.2)),
        kl_beta=float(hp.get("kl_beta", 0.02)),
        kl_stop_threshold=float(hp.get("kl_stop_threshold", 0.50)),
        kl_base_stop_threshold=float(hp.get("kl_base_stop_threshold", 1.50)),
        log_ratio_clamp=float(hp.get("log_ratio_clamp", 5.0)),
        length_norm_constant=float(hp.get("length_norm_constant", 128.0)),
        kl_chunk_tokens=int(hp.get("kl_chunk_tokens", 128)),
        max_grad_norm=float(hp.get("max_grad_norm", 1.0)),
        weight_decay=float(hp.get("weight_decay", 0.0)),
        adam_beta2=float(hp.get("adam_beta2", 0.95)),
        seed=int(hp.get("seed", 20261207)) + iter_idx * 97,
        device="cuda:0",
        lora_fp32_master=True,
        pad_token_id=pad_id,
        expected_lora_modules=int(hp.get("target_modules_count_qwen4_35b_a3b", 290)),
        expected_router_gate_modules=int(hp.get("target_router_gate_count_qwen4_35b_a3b", 40)),
        max_train_wall_s=max_wall_s,
        verbose=True,
    )

    lora_state_cpu = grpo_res.pop("lora_state_cpu")
    lora_meta = grpo_res.pop("lora_meta")

    iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
    weights_path = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
    tmp_weights = iter_ckpt_dir / f".{STAGE1_LORA_WEIGHTS_FILENAME}.tmp.{os.getpid()}"
    st_save_file(lora_state_cpu, str(tmp_weights), metadata={"format": "pt", "study_id": STUDY_ID_V2, "iter_idx": str(iter_idx)})
    os.replace(tmp_weights, weights_path)
    adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path))
    peak_vram_gib = round(float(torch.cuda.max_memory_allocated(0)) / float(1024**3), 4)

    adapter_cfg_core = {
        "schema": "sgq4_v2_lora_adapter_config.v1",
        "study_id": STUDY_ID_V2,
        "iter_idx": iter_idx,
        "model_id": model_id,
        "v2_config_fingerprint_sha256": v2_fp,
        "adapter_weights_filename": STAGE1_LORA_WEIGHTS_FILENAME,
        "adapter_weights_sha256": adapter_sha,
        "lora_rank": int(hp.get("lora_rank", 16)),
        "lora_alpha": int(hp.get("lora_alpha", 32)),
        "router_gate_scale_factor": 0.5,
        "ple_weights_sha256": str(grpo_res["ple_weights_sha256"]),
        "ple_bit_exact_unchanged": bool(grpo_res["ple_bit_exact_unchanged"]),
        "modules": lora_meta,
    }
    adapter_cfg = dict(adapter_cfg_core)
    adapter_cfg["payload_sha256"] = sha256_bytes(canonical_json_bytes(adapter_cfg_core))
    write_atomic_text_lf(iter_ckpt_dir / STAGE1_LORA_META_FILENAME, dumps_pretty_json_lf(adapter_cfg))

    out_bundle_core = {
        "schema": "sgq4_v2_train_iter_bundle.v1",
        "study_id": STUDY_ID_V2,
        "iter_idx": iter_idx,
        "v2_config_fingerprint_sha256": v2_fp,
        "experts_implementation_active": experts_impl_active,
        "peak_train_vram_gib": peak_vram_gib,
        "train_wall_s": round(time.monotonic() - t_sub0, 3),
        "adapter_weights_path": str(weights_path),
        "adapter_weights_sha256": adapter_sha,
        "adapter_config_path": str(iter_ckpt_dir / STAGE1_LORA_META_FILENAME),
        "grpo_result": grpo_res,
    }
    out_bundle = dict(out_bundle_core)
    out_bundle["payload_sha256"] = sha256_bytes(canonical_json_bytes(out_bundle_core))
    write_atomic_text_lf(iter_ckpt_dir / f"train_iter_{iter_idx}.json", dumps_pretty_json_lf(out_bundle))
    write_atomic_text_lf(Path(out_json_path), dumps_pretty_json_lf(out_bundle))
    print(
        f"[SGQ4-V2][iter {iter_idx}][grpo_done] steps={grpo_res['opt_steps_completed']} "
        f"kl_base={grpo_res['mean_k3_kl_to_base_last']} ent={grpo_res['mean_policy_entropy_last']} "
        f"peak_vram={peak_vram_gib}GiB adapter_sha={adapter_sha[:16]} wall={out_bundle['train_wall_s']}s",
        flush=True,
    )


def _v2_vllm_eval_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Step C: Spawn-isolated vLLM held-out test_pure_init (n=200/200) Pass@8 + repair3 evaluator."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    from vllm import SamplingParams  # type: ignore[import-not-found]
    try:
        from vllm import TokensPrompt  # type: ignore[import-not-found]
    except Exception:
        TokensPrompt = None

    cfg = load_strict_json_file(Path(cfg_json_path))
    merged_dir = str(cfg["merged_dir"])
    paired_test_recs = list(cfg["paired_test_records"])
    ds_sha = str(cfg["dataset_summary_payload_sha256"])
    v2_fp = str(cfg["v2_config_fingerprint_sha256"])
    adapter_sha = str(cfg["adapter_sha256"])
    eval_pol = dict(cfg["eval_policy"])
    v2_ckpt_dir = Path(str(cfg["v2_ckpt_dir"]))
    eval_deadline_mono = float(cfg["eval_deadline_monotonic"])

    t0 = time.monotonic()
    llm, engram_explicit = _build_vllm_llm(merged_dir)
    print(
        f"[SGQ4-V2][final_eval_vllm_init] engram_cpu_offload={engram_explicit} load_wall={time.monotonic() - t0:.1f}s",
        flush=True,
    )

    eval_tokens_cum = 0
    eval_tokens_inc = 0
    eval_temp = float(eval_pol.get("eval_temperature", 0.7))
    eval_top_p = float(eval_pol.get("eval_top_p", 0.8))
    eval_top_k = int(eval_pol.get("eval_top_k", 20))
    eval_max_toks = int(eval_pol.get("eval_max_tokens", 512))
    seed_cursor = int(eval_pol.get("eval_seed_base", 20261206))

    def _get_toks() -> int:
        return eval_tokens_cum

    def _set_toks(val: int) -> None:
        nonlocal eval_tokens_cum
        eval_tokens_cum = max(eval_tokens_cum, int(val))

    try:
        eval_tok = llm.get_tokenizer()

        def _vllm_batch_proposer(prompts: list[str]) -> list[str]:
            nonlocal eval_tokens_cum, eval_tokens_inc, seed_cursor
            out_texts: list[str] = []
            for start in range(0, len(prompts), STAGE0_VLLM_BATCH_SIZE):
                sub = prompts[start : start + STAGE0_VLLM_BATCH_SIZE]
                req_inputs: list[Any] = []
                sps: list[Any] = []
                for p_txt in sub:
                    p_ids = _format_qwen4_chat_prompt_ids(eval_tok, p_txt, max_input_tokens=7168)
                    req_inputs.append(
                        TokensPrompt(prompt_token_ids=p_ids)
                        if TokensPrompt is not None
                        else {"prompt_token_ids": p_ids}
                    )
                    sps.append(
                        SamplingParams(
                            temperature=eval_temp,
                            top_p=eval_top_p,
                            top_k=eval_top_k,
                            max_tokens=eval_max_toks,
                            seed=seed_cursor,
                        )
                    )
                    seed_cursor += 1
                outs = llm.generate(req_inputs, sps, use_tqdm=False)
                for req_out in outs:
                    comp = req_out.outputs[0]
                    n_tok = max(1, len(comp.token_ids))
                    eval_tokens_cum += n_tok
                    eval_tokens_inc += n_tok
                    out_texts.append(_extract_candidate_proof(comp.text))
            return out_texts

        eval_res = execute_stage1_eval_with_checkpoints(
            dataset_summary_payload_sha256=ds_sha,
            stage1_config_fingerprint_sha256=v2_fp,
            adapter_sha256=adapter_sha,
            paired_test_records=paired_test_recs,
            tji_jets=int(eval_pol.get("tji_jets", 4)),
            use_costate_allocation=True,
            base_turns_per_problem=int(eval_pol.get("max_repair_turns", 3)),
            k_attempts=STAGE0_PASSK_ATTEMPTS,
            axiom_mode="pure_init",
            use_leanchecker_fresh=True,
            batch_proposer_fn=_vllm_batch_proposer,
            verify_workers=STAGE0_REMOTE_VERIFY_WORKERS,
            batch_problems_per_chunk=STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
            lean_timeout_s=STAGE0_LEAN_TIMEOUT_S,
            leanchecker_timeout_s=STAGE0_LEANCHECKER_TIMEOUT_S,
            deadline_monotonic=eval_deadline_mono,
            checkpoint_dir=v2_ckpt_dir,
            checkpoint_filename="v2_eval_checkpoint.json",
            commit_fn=lambda: None,  # Parent commits volume immediately after proc.join()
            nvml_snapshot_fn=None,
            get_total_tokens_fn=_get_toks,
            set_total_tokens_fn=_set_toks,
            verbose=True,
        )
        out_doc = {
            "schema": "sgq4_v2_eval_subproc_result.v1",
            "engram_cpu_offload_explicit": engram_explicit,
            "eval_wall_s": round(time.monotonic() - t0, 3),
            "eval_tokens_incremental": int(eval_tokens_inc),
            "eval_tokens_cumulative": int(eval_tokens_cum),
            "eval_result": eval_res,
        }
        write_atomic_text_lf(Path(out_json_path), dumps_pretty_json_lf(out_doc))
    finally:
        _cleanup_vllm_engine(llm)


# ---------------------------------------------------------------------------
# 4. Remote H200 Parent Orchestrator (Zero CUDA Context in Parent!)
# ---------------------------------------------------------------------------


def execute_v2_rlvr_remote_h200(
    *,
    plan: dict[str, Any],
    data_dir: Path,
    ckpt_dir: Path,
    t_gpu0: float,
    timeout_s: int,
    commit_ckpt_vol_fn: Callable[[], None],
) -> dict[str, Any]:
    """Orchestrate EXP-SGQ4-V2 Iterated On-Policy Batch-GRPO + Final Held-Out n=200 Eval on 1x H200."""
    from safetensors.torch import load_file as st_load_file  # type: ignore[import-not-found]

    root_dir = Path("/root/sgq4")
    prereg_v2_path = root_dir / "PREREG_SGQ4_V2_BASE_RLVR.json"
    require_ok(prereg_v2_path.is_file(), "ERR_V2_PREREG_MISSING", "Missing PREREG_SGQ4_V2_BASE_RLVR.json in container")
    prereg_v2_raw = read_regular_bytes(prereg_v2_path, allow_private_0600=True)
    prereg_v2_sha = sha256_bytes(prereg_v2_raw)
    expected_prereg_sha = str(plan.get("prereg_v2_sha256", ""))
    require_ok(
        bool(expected_prereg_sha) and prereg_v2_sha == expected_prereg_sha,
        "ERR_V2_PREREG_SHA_MISMATCH",
        "Container PREREG_SGQ4_V2_BASE_RLVR.json SHA-256 mismatch",
    )
    prereg_v2 = loads_strict_json(prereg_v2_raw.decode("utf-8"))

    # Verify isolated checkpoint directory & mount-safe preflight BEFORE any model init
    ckpt_subdir = str(prereg_v2["checkpoint_policy"]["adapter_volume_subdir"])
    validate_v2_isolated_checkpoint_dir(ckpt_subdir)
    v2_ckpt_dir = ckpt_dir / ckpt_subdir
    v2_ckpt_dir.mkdir(parents=True, exist_ok=True)
    preflight_p = v2_ckpt_dir / ".v2_preflight.tmp"
    write_atomic_text_lf(preflight_p, "ok\n")
    require_ok(_read_checkpoint_bytes_mount_safe(preflight_p) == b"ok\n", "ERR_V2_CKPT_PREFLIGHT", "Mount-safe /checkpoints preflight failed")
    preflight_p.unlink(missing_ok=True)

    # Verify dataset summary & Stage-0 rollout receipt
    ds_summary = load_strict_json_file(data_dir / "dataset_summary.json")
    ds_sha = str(ds_summary["payload_sha256"])
    require_ok(ds_sha == str(plan["dataset_summary_payload_sha256"]), "ERR_V2_DS_SHA", "Dataset summary SHA mismatch")

    rollout_doc = plan["stage0_rollout_receipt"]
    expected_s0_sha = str(plan["stage0_rollouts_sha256"])
    val_s0 = validate_stage0_rollout_receipt_doc(
        rollout_doc,
        expected_dataset_sha256=ds_sha,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    require_ok(
        val_s0["payload_sha256"] == str(plan["stage0_rollouts_payload_sha256"]),
        "ERR_V2_S0_PAYLOAD_SHA",
        "Stage-0 rollout receipt payload_sha256 mismatch",
    )

    hp = dict(prereg_v2["rlvr_hyperparams"])
    eval_pol = dict(prereg_v2["eval_policy"])
    pool_pol = dict(prereg_v2["prompt_pool_policy"])
    model_id = str(prereg_v2["model_id"])

    v2_core_sha = sha256_bytes(read_regular_bytes(root_dir / "sgq4_v2_base_rlvr.py", allow_private_0600=True))
    v2_runner_sha = sha256_bytes(read_regular_bytes(root_dir / "modal_sgq4_v2_base_rlvr.py", allow_private_0600=True))
    verifier_sha = sha256_bytes(read_regular_bytes(root_dir / "sgq4_lean_verifier.py", allow_private_0600=True))
    dataset_mod_sha = sha256_bytes(read_regular_bytes(root_dir / "sgq4_dataset.py", allow_private_0600=True))
    sealed_art = dict(prereg_v2.get("sealed_baseline_artifacts", {}))
    sealed_baseline_shas = {
        "a0": str(sealed_art.get("a0_stage0_live_sha256", "")),
        "a2": str(sealed_art.get("a2_stage1_live_sha256", "")),
        "a3b": str(sealed_art.get("a3b_stage1b_live_sha256", "")),
    }
    v2_fp = compute_v2_config_fingerprint(
        dataset_summary_payload_sha256=ds_sha,
        stage0_rollouts_sha256=expected_s0_sha,
        prereg_v2_sha256=prereg_v2_sha,
        v2_core_sha256=v2_core_sha,
        v2_runner_sha256=v2_runner_sha,
        verifier_sha256=verifier_sha,
        dataset_mod_sha256=dataset_mod_sha,
        sealed_baseline_shas=sealed_baseline_shas,
        rlvr_hyperparams=hp,
    )

    # Materialize splits & build deterministic zero-leak 256-prompt RL pool
    mod_sources = load_strict_json_file(data_dir / "module_sources.json")
    train_all_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "train.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    val_all_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "val.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    test_all_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]

    pool_bundle = build_v2_rl_prompt_pool(
        train_records=train_all_recs,
        val_records=val_all_recs,
        test_records=test_all_recs,
        stage0_rollout_doc=rollout_doc,
        target_pool_size=int(pool_pol.get("target_pool_size", 256)),
        min_proof_chars=int(pool_pol.get("min_proof_chars", 25)),
        max_proof_chars=int(pool_pol.get("max_proof_chars", 320)),
        seed=int(hp.get("seed", 20261207)),
    )
    pool_records = pool_bundle["records"]
    print(
        f"[SGQ4-V2][preflight] fp={v2_fp[:16]} pool={len(pool_records)} "
        f"modules={pool_bundle['manifest']['unique_modules_covered']} zero_leak=True "
        f"elapsed={time.monotonic() - t_gpu0:.2f}s",
        flush=True,
    )

    # Prepare local HF snapshot symlink view & build persistent training `.olean` prefix cache ONCE
    base_view_dir = Path("/tmp/sgq4_base_model_view")
    local_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
    use_local_view = local_view is not None
    model_load_path = str(local_view) if local_view is not None else model_id
    require_ok(use_local_view and local_view is not None, "ERR_V2_HF_CACHE_MISSING", f"Warm HF cache snapshot missing for {model_id}")

    train_prefix_cache = SharedOleanPrefixCache(axiom_mode="pure_init")
    train_prefix_stats = train_prefix_cache.build_from_records(
        pool_records,
        workers=STAGE0_REMOTE_VERIFY_WORKERS,
        lean_timeout_s=max(20.0, float(STAGE0_LEAN_TIMEOUT_S)),
    )
    print(
        f"[SGQ4-V2][train_prefix_cache] ok={train_prefix_stats['compiled_ok']}/{train_prefix_stats['eligible_prefixes']} "
        f"wall={train_prefix_stats['build_wall_s']}s",
        flush=True,
    )

    # Macro-iteration execution loop
    num_iters = int(hp.get("num_macro_iters", 6))
    prompts_per_iter = int(hp.get("prompts_per_iter", 80))
    group_size = int(hp.get("group_size", 8))
    train_loop_deadline = t_gpu0 + min(float(hp.get("max_rlvr_loop_wall_s", 5400.0)), max(600.0, float(timeout_s) - V2_EVAL_RESERVE_SECONDS))

    tmp_work_dir = Path(tempfile.mkdtemp(prefix="sgq4_v2_ipc_"))
    iter_merged_dir = Path("/tmp/sgq4_v2_iter_merged")
    final_merged_dir = Path("/tmp/sgq4_v2_final_merged")
    ctx = mp.get_context("spawn")

    history_solved_by_id: dict[str, list[int]] = {}
    nvml_rollout_segments: list[dict[str, Any]] = []
    nvml_train_segments: list[dict[str, Any]] = []
    iter_summaries: list[dict[str, Any]] = []
    vram_teardown_checks: list[dict[str, Any]] = []
    peak_train_vram_max_gib = 0.0
    iters_completed = 0
    stopped_on_wall_budget = False
    stopped_on_oom = False
    last_adapter_weights_path: Path | None = None
    last_adapter_config_path: Path | None = None
    last_adapter_sha: str | None = None
    last_iter_wall_s = 0.0

    try:
        for iter_idx in range(num_iters):
            t_iter_start = time.monotonic()
            iter_ckpt_dir = v2_ckpt_dir / f"iter_{iter_idx}"
            iter_weights_p = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
            iter_meta_p = iter_ckpt_dir / STAGE1_LORA_META_FILENAME
            iter_train_p = iter_ckpt_dir / f"train_iter_{iter_idx}.json"
            iter_roll_p = iter_ckpt_dir / f"rollouts_iter_{iter_idx}.json"

            # Check clean resume for this exact config fingerprint (bind meta, train, AND rollout fingerprints!)
            resumed_iter = False
            if iter_weights_p.is_file() and iter_meta_p.is_file() and iter_train_p.is_file() and iter_roll_p.is_file():
                try:
                    c_meta = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_meta_p).decode("utf-8"))
                    c_tr = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_train_p).decode("utf-8"))
                    c_ro = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_roll_p).decode("utf-8"))
                    w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(iter_weights_p))
                    if (
                        c_meta.get("v2_config_fingerprint_sha256") == v2_fp
                        and c_tr.get("v2_config_fingerprint_sha256") == v2_fp
                        and c_ro.get("v2_config_fingerprint_sha256") == v2_fp
                        and c_meta.get("adapter_weights_sha256") == w_sha
                    ):
                        for rid, sc in c_ro.get("prompt_solved_counts", {}).items():
                            history_solved_by_id.setdefault(str(rid), []).append(int(sc))
                        if "nvml_rollout" in c_ro:
                            nvml_rollout_segments.append(c_ro["nvml_rollout"])
                        if "nvml_train" in c_tr:
                            nvml_train_segments.append(c_tr["nvml_train"])
                        peak_train_vram_max_gib = max(peak_train_vram_max_gib, float(c_tr.get("peak_train_vram_gib", 0.0)))
                        last_adapter_weights_path = iter_weights_p
                        last_adapter_config_path = iter_meta_p
                        last_adapter_sha = w_sha
                        iters_completed = iter_idx + 1
                        if bool(c_tr.get("grpo_result", {}).get("stopped_on_oom")):
                            stopped_on_oom = True
                        if bool(c_tr.get("grpo_result", {}).get("stopped_on_wall_budget")):
                            stopped_on_wall_budget = True
                        iter_summaries.append(
                            {
                                "iter_idx": iter_idx,
                                "resumed": True,
                                "rollout_summary": c_ro.get("summary", {}),
                                "train_summary": {
                                    k: v
                                    for k, v in c_tr.get("grpo_result", {}).items()
                                    if k != "step_metrics"
                                },
                                "peak_train_vram_gib": float(c_tr.get("peak_train_vram_gib", 0.0)),
                                "train_wall_s": float(c_tr.get("train_wall_s", 0.0)),
                                "adapter_weights_sha256": w_sha,
                            }
                        )
                        resumed_iter = True
                        print(f"[SGQ4-V2][iter {iter_idx}] resumed cleanly (sha={w_sha[:16]})", flush=True)
                except Exception:
                    resumed_iter = False
            if resumed_iter:
                if stopped_on_oom or stopped_on_wall_budget:
                    break
                continue

            rem_loop_s = train_loop_deadline - time.monotonic()
            req_margin_s = max(V2_MIN_ITER_MARGIN_SECONDS, 1.15 * last_iter_wall_s) if last_iter_wall_s > 0.0 else V2_MIN_ITER_MARGIN_SECONDS
            if iter_idx > 0 and rem_loop_s < req_margin_s:
                stopped_on_wall_budget = True
                print(
                    f"[SGQ4-V2][iter {iter_idx}] remaining RLVR loop budget {rem_loop_s:.1f}s < required margin {req_margin_s:.1f}s; "
                    f"exiting cleanly to Step C final eval with iter_{iter_idx - 1} adapter",
                    flush=True,
                )
                break

            iter_prompts = select_macro_iter_prompts(
                pool_records=pool_records,
                stage0_solved_by_id=pool_bundle["stage0_solved_by_id"],
                fresh_record_ids=pool_bundle["fresh_record_ids"],
                history_solved_by_id=history_solved_by_id,
                iter_idx=iter_idx,
                prompts_per_iter=prompts_per_iter,
                seed=int(hp.get("seed", 20261207)),
            )

            # Prepare rollout model dir: base at iter 0, 8-shard delta-merge at iter >= 1
            if iter_idx == 0:
                rollout_model_dir = str(local_view)
                merge_wall_s = 0.0
            else:
                require_ok(
                    last_adapter_weights_path is not None and last_adapter_config_path is not None,
                    "ERR_V2_PREV_ADAPTER_MISSING",
                    f"Missing prior adapter before iter {iter_idx}",
                )
                prev_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(last_adapter_config_path).decode("utf-8"))
                prev_state = st_load_file(str(last_adapter_weights_path.resolve()), device="cpu")
                m_rep = merge_lora_adapter_into_safetensors_dir(
                    base_snapshot_dir=local_view,
                    lora_state=prev_state,
                    lora_meta=dict(prev_cfg["modules"]),
                    output_dir=iter_merged_dir,
                )
                del prev_state
                gc.collect()
                require_ok(int(m_rep["ple_shards_modified"]) == 0, "ERR_V2_PLE_MERGE_MOD", "PLE shards modified during iter merge")
                rollout_model_dir = str(iter_merged_dir)
                merge_wall_s = float(m_rep["merge_wall_s"])
                print(
                    f"[SGQ4-V2][iter {iter_idx}][merge] rewritten={m_rep['touched_shards_rewritten']}/{m_rep['total_shards']} "
                    f"max_abs={m_rep['max_abs_delta']} wall={merge_wall_s}s",
                    flush=True,
                )

            # Step A1: Spawn-isolated vLLM Rollout (pure GPU NVML Rollout phase!)
            nvml_ro = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
            nvml_ro.start()
            ro_gen_tokens = 0
            nvml_ro_summary: dict[str, Any] | None = None
            ro_batch: dict[str, Any] | None = None
            try:
                ro_cfg_p = tmp_work_dir / f"rollout_cfg_{iter_idx}.json"
                ro_out_p = tmp_work_dir / f"rollout_out_{iter_idx}.json"
                ro_cfg = {
                    "iter_idx": iter_idx,
                    "model_dir": rollout_model_dir,
                    "group_size": group_size,
                    "tji_jets": int(hp.get("tji_jets", 4)),
                    "temperature": float(hp.get("rollout_temperature", 0.7)),
                    "top_p": float(hp.get("rollout_top_p", 0.8)),
                    "top_k": int(hp.get("rollout_top_k", 20)),
                    "max_prompt_tokens": int(hp.get("max_prompt_tokens", 2048)),
                    "max_completion_tokens": int(hp.get("max_completion_tokens", 512)),
                    "seed_base": int(hp.get("seed", 20261207)),
                    "prompts": [
                        {
                            "record_id": str(r["record_id"]),
                            "statement_signature": str(r["statement_signature"]),
                            "context_prefix": str(r["context_prefix"]),
                        }
                        for r in iter_prompts
                    ],
                }
                write_atomic_text_lf(ro_cfg_p, dumps_pretty_json_lf(ro_cfg))
                p_ro = ctx.Process(target=_v2_vllm_rollout_subprocess_worker, args=(str(ro_cfg_p), str(ro_out_p)))
                p_ro.start()
                p_ro.join()
                require_ok(
                    p_ro.exitcode == 0 and ro_out_p.is_file(),
                    "ERR_V2_ROLLOUT_SUBPROC_FAIL",
                    f"Iter {iter_idx} vLLM rollout subprocess failed with exitcode={p_ro.exitcode}",
                )
                ro_batch = load_strict_json_file(ro_out_p)
                ro_gen_tokens = int(ro_batch["generated_tokens"])
            finally:
                # Stop rollout NVML BEFORE CPU-only Lean verification so GPU rollout J/tok is pure!
                nvml_ro_summary = nvml_ro.stop_and_summarize(total_tokens=max(1, ro_gen_tokens))
                nvml_ro_summary["token_metric_unit"] = "rollout_generated_tokens_gpu_only"
            nvml_rollout_segments.append(nvml_ro_summary)

            td_ro = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ro["phase"] = f"iter_{iter_idx}_after_vllm_rollout"
            vram_teardown_checks.append(td_ro)
            require_ok(
                td_ro["within_teardown_limit"],
                "ERR_V2_VRAM_LEAK_ROLLOUT",
                f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after iter {iter_idx} rollout: {td_ro}",
            )

            require_ok(ro_batch is not None, "ERR_V2_ROLLOUT_BATCH_MISSING", "Missing rollout batch")
            raw_rollouts = list(ro_batch["rollouts"])

            # Step A2: Verify ALL rollouts via persistent `.olean` prefix cache + 7.03x umbrella leanchecker --fresh
            # Strictly bounded by `train_loop_deadline` so rollout verification NEVER consumes Step C eval reserve!
            t_ver0 = time.monotonic()
            ver_items = [
                (iter_prompts[int(ro["prompt_index"])], str(ro["candidate_proof"]))
                for ro in raw_rollouts
            ]
            verdicts, verify_dl_hit = _verify_candidates_batch_with_deadline(
                ver_items,
                axiom_mode="pure_init",
                use_leanchecker_fresh=True,
                verify_workers=STAGE0_REMOTE_VERIFY_WORKERS,
                prefix_cache=train_prefix_cache,
                lean_timeout_s=STAGE0_LEAN_TIMEOUT_S,
                leanchecker_timeout_s=STAGE0_LEANCHECKER_TIMEOUT_S,
                deadline_monotonic=train_loop_deadline,
            )
            verify_wall_s = round(time.monotonic() - t_ver0, 3)
            if verify_dl_hit:
                stopped_on_wall_budget = True
                print(
                    f"[SGQ4-V2][iter {iter_idx}][verify_deadline] Hit train_loop_deadline during rollout verification; "
                    f"aborting iter cleanly to preserve Step C eval reserve",
                    flush=True,
                )
                break

            # Group by prompt & compute exact 1/sqrt(c) AST-dedup Dr. GRPO advantages
            by_prompt: list[list[tuple[dict[str, Any], dict[str, Any]]]] = [[] for _ in iter_prompts]
            for ro, ver in zip(raw_rollouts, verdicts, strict=True):
                by_prompt[int(ro["prompt_index"])].append((ro, ver))

            active_groups_payload: list[dict[str, Any]] = []
            prompt_solved_counts: dict[str, int] = {}
            total_verified = 0
            total_tampered = 0
            total_sorry = 0
            total_disallowed_ax_rej = 0
            total_acc_ax_viol = 0
            total_distinct_ast = 0
            n_zero_of_8 = 0
            n_active_1_7 = 0
            n_full_8_of_8 = 0
            n_single_mode_ge2 = 0
            n_ge2 = 0

            for p_idx, p_rec in enumerate(iter_prompts):
                pairs = sorted(by_prompt[p_idx], key=lambda x: int(x[0]["attempt_index"]))
                rewards: list[int] = []
                proof_txts: list[str] = []
                for ro, ver in pairs:
                    is_ok = bool(ver.get("verified") is True and ver.get("leanchecker_fresh_ok") is True and ver.get("axiom_ok") is True)
                    rewards.append(1 if is_ok else 0)
                    proof_txts.append(str(ro["candidate_proof"]))
                    ec = str(ver.get("error_code", "") or "")
                    if is_ok:
                        total_verified += 1
                    elif ec == "ERR_STATEMENT_TAMPERED":
                        total_tampered += 1
                    elif ec == "ERR_BANNED_SORRY":
                        total_sorry += 1
                    elif ec == "ERR_DISALLOWED_AXIOM":
                        total_disallowed_ax_rej += 1
                    if ver.get("verified") is True and ver.get("axiom_ok") is False:
                        total_acc_ax_viol += 1

                adv_info = compute_dedup_dr_grpo_group_advantages(
                    rewards,
                    proof_txts,
                    statement_signature=str(p_rec["statement_signature"]),
                )
                sc = int(adv_info["solved_count"])
                rid = str(p_rec["record_id"])
                prompt_solved_counts[rid] = sc
                history_solved_by_id.setdefault(rid, []).append(sc)
                total_distinct_ast += int(adv_info["distinct_valid_ast"])
                if sc == 0:
                    n_zero_of_8 += 1
                elif sc == group_size:
                    n_full_8_of_8 += 1
                else:
                    n_active_1_7 += 1
                if sc >= 2:
                    n_ge2 += 1
                    if adv_info["single_mode_in_group"]:
                        n_single_mode_ge2 += 1

                if adv_info["active"]:
                    active_groups_payload.append(
                        {
                            "record_id": rid,
                            "solved_count": sc,
                            "distinct_valid_ast": int(adv_info["distinct_valid_ast"]),
                            "mean_dedup_reward": float(adv_info["mean_dedup_reward"]),
                            "rollouts": [
                                {
                                    "attempt_index": int(ro["attempt_index"]),
                                    "jet_index": int(ro["jet_index"]),
                                    "prompt_token_ids": ro["prompt_token_ids"],
                                    "completion_token_ids": ro["completion_token_ids"],
                                    "reward": int(r_j),
                                    "multiplicity": int(c_j),
                                    "advantage": float(a_j),
                                }
                                for (ro, _ver), r_j, c_j, a_j in zip(
                                    pairs,
                                    rewards,
                                    adv_info["multiplicities"],
                                    adv_info["advantages"],
                                    strict=True,
                                )
                            ],
                        }
                    )

            require_ok(total_acc_ax_viol == 0, "ERR_V2_ROLLOUT_ACC_AXIOM_VIOL", f"Accepted axiom violation in iter {iter_idx}")
            active_ratio = round(float(n_active_1_7) / float(max(1, len(iter_prompts))), 4)
            ro_summary = {
                "prompts_evaluated": len(iter_prompts),
                "rollouts_verified_total": len(raw_rollouts),
                "rollouts_accepted": total_verified,
                "attempt_accept_pct": round(100.0 * float(total_verified) / float(max(1, len(raw_rollouts))), 2),
                "pass8_train_batch_pct": round(100.0 * float(n_active_1_7 + n_full_8_of_8) / float(max(1, len(iter_prompts))), 2),
                "zero_of_8_prompts": n_zero_of_8,
                "active_1_to_7_prompts": n_active_1_7,
                "full_8_of_8_prompts": n_full_8_of_8,
                "active_group_ratio": active_ratio,
                "distinct_valid_ast_total": total_distinct_ast,
                "single_mode_ge2_pct": round(100.0 * float(n_single_mode_ge2) / float(max(1, n_ge2)), 2) if n_ge2 > 0 else 0.0,
                "tampered_errors": total_tampered,
                "banned_sorry_errors": total_sorry,
                "rejected_disallowed_axiom_errors": total_disallowed_ax_rej,
                "vllm_wall_s": float(ro_batch["total_wall_s"]),
                "verify_wall_s": verify_wall_s,
                "merge_wall_s": merge_wall_s,
                "generated_tokens": ro_gen_tokens,
            }
            print(
                f"[SGQ4-V2][iter {iter_idx}][verify_done] acc={total_verified}/{len(raw_rollouts)} ({ro_summary['attempt_accept_pct']}%) "
                f"active={n_active_1_7}/{len(iter_prompts)} ({active_ratio:.2%}) 0/8={n_zero_of_8} 8/8={n_full_8_of_8} "
                f"distinct_ast={total_distinct_ast} 1mode={ro_summary['single_mode_ge2_pct']}% "
                f"tamp={total_tampered} sorry={total_sorry} ver_wall={verify_wall_s}s",
                flush=True,
            )

            iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
            roll_ckpt_doc = {
                "schema": "sgq4_v2_rollout_iter_summary.v1",
                "study_id": STUDY_ID_V2,
                "iter_idx": iter_idx,
                "v2_config_fingerprint_sha256": v2_fp,
                "summary": ro_summary,
                "prompt_solved_counts": prompt_solved_counts,
                "nvml_rollout": nvml_ro_summary,
            }
            write_atomic_text_lf(iter_roll_p, dumps_pretty_json_lf(roll_ckpt_doc))

            # Clean ephemeral iter merged dir before PyTorch train
            if iter_merged_dir.exists():
                shutil.rmtree(iter_merged_dir, ignore_errors=True)

            # Step B: Spawn-isolated PyTorch Clipped Dr. GRPO + 1/sqrt(c) AST-Dedup + LoRA-Toggle k3 KL (NVML Train)
            active_ipc_p = tmp_work_dir / f"active_groups_{iter_idx}.json"
            write_atomic_text_lf(active_ipc_p, json.dumps({"active_groups": active_groups_payload}, separators=(",", ":"), ensure_ascii=False) + "\n")
            tr_cfg_p = tmp_work_dir / f"train_cfg_{iter_idx}.json"
            tr_out_p = tmp_work_dir / f"train_out_{iter_idx}.json"
            iter_lr = compute_v2_iter_lr(
                iter_idx,
                num_iters,
                lr_max=float(hp.get("lr_max", 1.5e-5)),
                lr_min=float(hp.get("lr_min", 5.0e-6)),
            )
            tr_cfg = {
                "iter_idx": iter_idx,
                "model_id": model_id,
                "model_load_path": model_load_path,
                "use_local_view": use_local_view,
                "iter_ckpt_dir": str(iter_ckpt_dir),
                "checkpoint_subdir": f"{ckpt_subdir}/iter_{iter_idx}",
                "prev_adapter_path": str(last_adapter_weights_path) if last_adapter_weights_path is not None else "",
                "active_groups_path": str(active_ipc_p),
                "rlvr_hyperparams": hp,
                "iter_lr": iter_lr,
                "v2_config_fingerprint_sha256": v2_fp,
                "expected_prereg_v2_sha256": prereg_v2_sha,
                "iter_train_deadline_monotonic": train_loop_deadline,
            }
            write_atomic_text_lf(tr_cfg_p, dumps_pretty_json_lf(tr_cfg))

            nvml_tr = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
            nvml_tr.start()
            tr_tokens = 0
            nvml_tr_summary: dict[str, Any] | None = None
            try:
                p_tr = ctx.Process(target=_v2_grpo_train_subprocess_worker, args=(str(tr_cfg_p), str(tr_out_p)))
                p_tr.start()
                p_tr.join()
                require_ok(
                    p_tr.exitcode == 0 and tr_out_p.is_file(),
                    "ERR_V2_TRAIN_SUBPROC_FAIL",
                    f"Iter {iter_idx} PyTorch Dr. GRPO subprocess failed with exitcode={p_tr.exitcode}",
                )
                td_tr = wait_for_gpu_vram_teardown(require_nvml=True)
                td_tr["phase"] = f"iter_{iter_idx}_after_grpo_train"
                vram_teardown_checks.append(td_tr)
                require_ok(
                    td_tr["within_teardown_limit"],
                    "ERR_V2_VRAM_LEAK_TRAIN",
                    f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after iter {iter_idx} train: {td_tr}",
                )
                tr_bundle = load_strict_json_file(tr_out_p)
                tr_tokens = int(tr_bundle["grpo_result"]["train_tokens_processed"])
            finally:
                nvml_tr_summary = nvml_tr.stop_and_summarize(total_tokens=max(1, tr_tokens))
                nvml_tr_summary["token_metric_unit"] = "grpo_train_tokens_processed"
            nvml_train_segments.append(nvml_tr_summary)

            # Persist NVML into iter train bundle and commit volume immediately!
            tr_bundle["nvml_train"] = nvml_tr_summary
            write_atomic_text_lf(iter_train_p, dumps_pretty_json_lf(tr_bundle))
            commit_ckpt_vol_fn()

            # Clean per-iter IPC payloads to keep /tmp tidy
            for f_rm in (ro_cfg_p, ro_out_p, active_ipc_p, tr_cfg_p, tr_out_p):
                f_rm.unlink(missing_ok=True)

            peak_train_vram_max_gib = max(peak_train_vram_max_gib, float(tr_bundle["peak_train_vram_gib"]))
            last_adapter_weights_path = iter_weights_p
            last_adapter_config_path = iter_meta_p
            last_adapter_sha = str(tr_bundle["adapter_weights_sha256"])
            iters_completed = iter_idx + 1
            if bool(tr_bundle["grpo_result"].get("stopped_on_oom")):
                stopped_on_oom = True
            if bool(tr_bundle["grpo_result"].get("stopped_on_wall_budget")):
                stopped_on_wall_budget = True

            last_iter_wall_s = round(time.monotonic() - t_iter_start, 3)
            iter_summaries.append(
                {
                    "iter_idx": iter_idx,
                    "resumed": False,
                    "iter_lr": iter_lr,
                    "iter_total_wall_s": last_iter_wall_s,
                    "rollout_summary": ro_summary,
                    "train_summary": {k: v for k, v in tr_bundle["grpo_result"].items() if k != "step_metrics"},
                    "peak_train_vram_gib": float(tr_bundle["peak_train_vram_gib"]),
                    "train_wall_s": float(tr_bundle["train_wall_s"]),
                    "adapter_weights_sha256": last_adapter_sha,
                }
            )
            if stopped_on_oom or stopped_on_wall_budget:
                break

        require_ok(
            last_adapter_weights_path is not None and last_adapter_config_path is not None and last_adapter_sha is not None,
            "ERR_V2_NO_FINAL_ADAPTER",
            "No trained V2 adapter produced before Step C eval",
        )

        # Copy final adapter cleanly into /checkpoints/v2_base_rlvr/final_adapter/
        final_adapter_dir = ckpt_dir / V2_FINAL_ADAPTER_SUBDIR
        final_adapter_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(last_adapter_weights_path, final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME)
        shutil.copy2(last_adapter_config_path, final_adapter_dir / STAGE1_LORA_META_FILENAME)
        final_adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME))
        require_ok(final_adapter_sha == last_adapter_sha, "ERR_V2_FINAL_ADAPTER_SHA", "Final adapter copy SHA mismatch")
        commit_ckpt_vol_fn()

        # Release training prefix cache before final eval
        train_prefix_cache.cleanup()

        # Step C: CPU 8-Shard Delta-Merge + Spawn-Isolated vLLM Held-Out test_pure_init n=200/200 Eval
        final_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_META_FILENAME).decode("utf-8"))
        final_state = st_load_file(str((final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME).resolve()), device="cpu")
        final_merge_report = merge_lora_adapter_into_safetensors_dir(
            base_snapshot_dir=local_view,
            lora_state=final_state,
            lora_meta=dict(final_cfg["modules"]),
            output_dir=final_merged_dir,
        )
        del final_state
        gc.collect()
        require_ok(int(final_merge_report["ple_shards_modified"]) == 0, "ERR_V2_PLE_FINAL_MERGE", "PLE shards modified on final merge")
        print(
            f"[SGQ4-V2][final_merge] rewritten={final_merge_report['touched_shards_rewritten']}/{final_merge_report['total_shards']} "
            f"max_abs={final_merge_report['max_abs_delta']} mean_rms={final_merge_report['mean_rms_delta']} "
            f"wall={final_merge_report['merge_wall_s']}s",
            flush=True,
        )

        test_by_id = {str(r["record_id"]): r for r in test_all_recs}
        tb = rollout_doc["test_eval_baseline"]
        paired_test_recs: list[dict[str, Any]] = []
        for rid in tb["record_ids"]:
            require_ok(rid in test_by_id, "ERR_V2_EVAL_REC_MISSING", f"Missing paired test_pure_init record_id {rid}")
            paired_test_recs.append(test_by_id[rid])

        eval_cfg_p = tmp_work_dir / "eval_cfg.json"
        eval_out_p = tmp_work_dir / "eval_out.json"
        eval_deadline_mono = t_gpu0 + max(180.0, float(timeout_s) - STAGE1_EVAL_DEADLINE_MARGIN_S)
        write_atomic_text_lf(
            eval_cfg_p,
            dumps_pretty_json_lf(
                {
                    "merged_dir": str(final_merged_dir),
                    "paired_test_records": paired_test_recs,
                    "dataset_summary_payload_sha256": ds_sha,
                    "v2_config_fingerprint_sha256": v2_fp,
                    "adapter_sha256": final_adapter_sha,
                    "eval_policy": eval_pol,
                    "v2_ckpt_dir": str(v2_ckpt_dir),
                    "eval_deadline_monotonic": eval_deadline_mono,
                }
            ),
        )

        nvml_ev = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
        nvml_ev.start()
        eval_gen_tokens = 0
        nvml_eval_summary: dict[str, Any] | None = None
        try:
            p_ev = ctx.Process(target=_v2_vllm_eval_subprocess_worker, args=(str(eval_cfg_p), str(eval_out_p)))
            p_ev.start()
            p_ev.join()
            require_ok(
                p_ev.exitcode == 0 and eval_out_p.is_file(),
                "ERR_V2_EVAL_SUBPROC_FAIL",
                f"Final eval subprocess failed with exitcode={p_ev.exitcode}",
            )
            td_ev = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ev["phase"] = "final_after_vllm_eval"
            vram_teardown_checks.append(td_ev)
            require_ok(
                td_ev["within_teardown_limit"],
                "ERR_V2_VRAM_LEAK_EVAL",
                f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after final eval: {td_ev}",
            )
            ev_sub = load_strict_json_file(eval_out_p)
            eval_gen_tokens = int(ev_sub["eval_tokens_incremental"])
        finally:
            nvml_eval_summary = nvml_ev.stop_and_summarize(total_tokens=max(1, eval_gen_tokens))
            nvml_eval_summary["token_metric_unit"] = "generated_eval_tokens_incremental"
            commit_ckpt_vol_fn()

        # Step D: Aggregate Separated NVML, 4-Arm Paired Stats, Diversity, & Kill Gates
        nvml_rollout_agg = aggregate_nvml_phase_summaries(
            nvml_rollout_segments,
            phase_name="v2_vllm_rollout_gpu_only",
            token_metric_unit="rollout_generated_tokens_gpu_only",
        )
        nvml_train_agg = aggregate_nvml_phase_summaries(
            nvml_train_segments,
            phase_name="v2_dr_grpo_train",
            token_metric_unit="grpo_train_tokens_processed",
        )
        eval_nvml_strict_ok = (
            bool(nvml_eval_summary.get("telemetry_complete"))
            and int(nvml_eval_summary.get("pwr_fail_cnt", 1)) == 0
            and float(nvml_eval_summary.get("pwr_valid_ratio", 0.0)) == 1.0
        )
        nvml_all_complete = bool(
            nvml_rollout_agg["telemetry_complete"]
            and nvml_train_agg["telemetry_complete"]
            and eval_nvml_strict_ok
        )
        write_atomic_text_lf(v2_ckpt_dir / "v2_nvml_rollout.json", dumps_pretty_json_lf(nvml_rollout_agg))
        write_atomic_text_lf(v2_ckpt_dir / "v2_nvml_train.json", dumps_pretty_json_lf(nvml_train_agg))
        write_atomic_text_lf(v2_ckpt_dir / "v2_nvml_eval.json", dumps_pretty_json_lf(nvml_eval_summary))

        ev_inner = ev_sub["eval_result"]
        a4_pass8 = ev_inner["test_pass8"]
        a4_repair = ev_inner["stage_repair"]
        eval_truncated = bool(ev_inner["deadline_truncated"])

        # Enrich Pass@8 records with module_family for per-family breakdown (safe even if truncated)
        for rec_p8 in a4_pass8.get("records", []):
            src_rec = test_by_id.get(str(rec_p8["record_id"]), {})
            rec_p8["module_family"] = str(src_rec.get("module_family", src_rec.get("module", "unknown")))

        diversity_metrics = compute_v2_diversity_metrics(list(a4_pass8.get("records", [])))
        paired_stats: dict[str, Any] | None = None
        kill_gates: dict[str, Any] | None = None

        if (not eval_truncated) and len(a4_pass8.get("records", [])) == len(paired_test_recs):
            expected_rids = [str(r["record_id"]) for r in paired_test_recs]
            expected_tnames = [str(r["theorem_name"]) for r in paired_test_recs]
            require_ok(
                [str(r["record_id"]) for r in a4_pass8["records"]] == expected_rids,
                "ERR_V2_A4_PASS8_ALIGN_ID",
                "A4 Pass@8 records misaligned with paired_test_recs record_ids",
            )
            require_ok(
                [str(tr.get("theorem_name")) for tr in a4_repair.get("traces", [])] == expected_tnames,
                "ERR_V2_A4_REPAIR_ALIGN_NAME",
                "A4 repair3 traces misaligned with paired_test_recs theorem_names",
            )
            paired_stats = evaluate_v2_paired_stats_and_tail(
                a4_pass8_records=list(a4_pass8["records"]),
                a4_repair_traces=list(a4_repair.get("traces", [])),
                a0_pass1_solved=list(plan["baseline_vectors"]["a0_pass1"]),
                a0_pass8_solved=list(plan["baseline_vectors"]["a0_pass8"]),
                a0_zero_shot_solved=list(plan["baseline_vectors"]["a0_zero_shot"]),
                a0_repair3_solved=list(plan["baseline_vectors"]["a0_repair3"]),
                a0_tail_1_of_8_record_ids=list(plan["baseline_vectors"]["a0_tail_1_of_8_record_ids"]),
                a2_vectors=plan["baseline_vectors"].get("a2"),
                a3b_vectors=plan["baseline_vectors"].get("a3b"),
                bootstrap_reps=2000,
                seed=int(hp.get("seed", 20261207)),
            )
            kill_gates = evaluate_v2_kill_gates(
                diversity_metrics=diversity_metrics,
                paired_stats=paired_stats,
                iters_planned=num_iters,
                iters_completed=iters_completed,
                stopped_on_wall_budget=stopped_on_wall_budget,
                stopped_on_oom=stopped_on_oom,
                eval_deadline_truncated=eval_truncated,
                nvml_all_complete=nvml_all_complete,
            )
            write_atomic_text_lf(v2_ckpt_dir / "v2_kill_gates.json", dumps_pretty_json_lf(kill_gates))
        else:
            trunc_core = {
                "schema": "sgq4_v2_kill_gates.v1",
                "study_id": STUDY_ID_V2,
                "protocol_complete": False,
                "KG-V2-1_anti_collapse": {"passed": False, "checks": {"protocol_complete": False}},
                "KG-V2-2_single_shot": {"passed": False, "checks": {"protocol_complete": False}},
                "KG-V2-3_primary_frontier": {"passed": False, "checks": {"protocol_complete": False}},
                "all_kill_gates_passed": False,
                "verdict": "FAIL_CLOSED_EVAL_TRUNCATED",
                "observed": {
                    "eval_deadline_truncated": eval_truncated,
                    "evaluated_records": len(a4_pass8.get("records", [])),
                    "expected_records": len(paired_test_recs),
                },
            }
            kill_gates = dict(trunc_core)
            kill_gates["payload_sha256"] = sha256_bytes(canonical_json_bytes(trunc_core))
            write_atomic_text_lf(v2_ckpt_dir / "v2_kill_gates.json", dumps_pretty_json_lf(kill_gates))

        # Export all unique accepted test proofs for Phase-4 independent local leanchecker --fresh re-verification
        verified_test_items: list[dict[str, Any]] = []
        seen_pairs: set[tuple[str, str]] = set()
        for rec_p8 in a4_pass8.get("records", []):
            rid = str(rec_p8["record_id"])
            for p_str in rec_p8.get("verified_proofs", []):
                clean_p = str(p_str).strip()
                if clean_p and (rid, clean_p) not in seen_pairs:
                    seen_pairs.add((rid, clean_p))
                    verified_test_items.append({"record_id": rid, "source": "pass8", "proof": clean_p})
        for idx_tr, tr_rec in enumerate(a4_repair.get("traces", [])):
            if idx_tr >= len(paired_test_recs):
                break
            rid = str(paired_test_recs[idx_tr]["record_id"])
            for h_ent in tr_rec.get("history", []):
                if h_ent.get("verified") is True and h_ent.get("verified_proof"):
                    clean_p = str(h_ent["verified_proof"]).strip()
                    if clean_p and (rid, clean_p) not in seen_pairs:
                        seen_pairs.add((rid, clean_p))
                        verified_test_items.append({"record_id": rid, "source": "repair3", "proof": clean_p})

        verified_proofs_core = {
            "schema": "sgq4_v2_verified_test_proofs.v1",
            "study_id": STUDY_ID_V2,
            "adapter_weights_sha256": final_adapter_sha,
            "unique_accepted_proofs_count": len(verified_test_items),
            "items": verified_test_items,
        }
        verified_proofs_doc = dict(verified_proofs_core)
        verified_proofs_doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(verified_proofs_core))
        vproofs_p = v2_ckpt_dir / "v2_verified_test_proofs.json"
        write_atomic_text_lf(vproofs_p, dumps_pretty_json_lf(verified_proofs_doc))

        stage_res = {
            "schema": "sgq4_v2_remote_stage_result.v1",
            "study_id": STUDY_ID_V2,
            "v2_config_fingerprint_sha256": v2_fp,
            "prereg_v2_sha256": prereg_v2_sha,
            "adapter_volume_subdir": V2_FINAL_ADAPTER_SUBDIR,
            "final_adapter_weights_sha256": final_adapter_sha,
            "iters_planned": num_iters,
            "iters_completed": iters_completed,
            "stopped_on_wall_budget": stopped_on_wall_budget,
            "stopped_on_oom": stopped_on_oom,
            "eval_deadline_truncated": eval_truncated,
            "peak_train_vram_max_gib": peak_train_vram_max_gib,
            "vram_teardown_checks": vram_teardown_checks,
            "prompt_pool_manifest": pool_bundle["manifest"],
            "train_prefix_cache_stats": train_prefix_stats,
            "iter_summaries": iter_summaries,
            "final_merge_report": final_merge_report,
            "nvml_separated": {
                "schema": "sgq4_v2_separated_nvml.v1",
                "study_id": STUDY_ID_V2,
                "all_phases_complete": nvml_all_complete,
                "rollout": nvml_rollout_agg,
                "train": nvml_train_agg,
                "eval": nvml_eval_summary,
            },
            "eval_prefix_cache_stats": ev_inner.get("prefix_cache_stats"),
            "a4_pass8_eval": a4_pass8,
            "a4_repair3_eval": a4_repair,
            "a4_diversity_metrics": diversity_metrics,
            "a4_paired_stats": paired_stats,
            "v2_kill_gates": kill_gates,
            "verified_test_proofs_count": len(verified_test_items),
            "verified_test_proofs_payload_sha256": verified_proofs_doc["payload_sha256"],
            "verified_test_proofs_doc": verified_proofs_doc,
        }
        write_atomic_text_lf(v2_ckpt_dir / "v2_final_result.json", dumps_pretty_json_lf({k: v for k, v in stage_res.items() if k != "verified_test_proofs_doc"}))
        commit_ckpt_vol_fn()
        return stage_res
    finally:
        for d_rm in (tmp_work_dir, iter_merged_dir, final_merged_dir):
            if d_rm.exists():
                shutil.rmtree(d_rm, ignore_errors=True)
        try:
            train_prefix_cache.cleanup()
        except Exception:
            pass


def _remote_sgq4_v2_h200_entrypoint(plan_json: str) -> str:
    """Modal H200 remote container entrypoint for EXP-SGQ4-V2."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    import modal as _modal_remote  # type: ignore[import-not-found]

    t_gpu0 = time.monotonic()
    plan = loads_strict_json(plan_json)
    timeout_s = int(plan["budget_guard"]["timeout_seconds"])
    ckpt_vol_handle = _modal_remote.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=False)

    # Query GPU name via pynvml (zero CUDA context in parent!)
    gpu_name = "NVIDIA H200"
    gpu_vram_gib = 141.0
    try:
        import pynvml  # type: ignore[import-not-found]
        pynvml.nvmlInit()
        try:
            h = pynvml.nvmlDeviceGetHandleByIndex(0)
            nm = pynvml.nvmlDeviceGetName(h)
            gpu_name = nm.decode("utf-8") if isinstance(nm, bytes) else str(nm)
            mem = pynvml.nvmlDeviceGetMemoryInfo(h)
            gpu_vram_gib = round(float(mem.total) / float(1024**3), 2)
        finally:
            pynvml.nvmlShutdown()
    except Exception:
        pass

    try:
        stage_res = execute_v2_rlvr_remote_h200(
            plan=plan,
            data_dir=Path("/root/sgq4/data"),
            ckpt_dir=Path("/checkpoints"),
            t_gpu0=t_gpu0,
            timeout_s=timeout_s,
            commit_ckpt_vol_fn=ckpt_vol_handle.commit,
        )
    except SGQ4Error as exc:
        # Convert SGQ4Error -> standard RuntimeError so Modal's local unpickler always deserializes cleanly
        raise RuntimeError(str(exc)) from None
    total_gpu_s = round(time.monotonic() - t_gpu0, 3)
    out = {
        "schema": "sgq4_v2_h200_remote_envelope.v1",
        "study_id": STUDY_ID_V2,
        "gpu_name": gpu_name,
        "gpu_vram_gib": gpu_vram_gib,
        "total_gpu_s": total_gpu_s,
        "peak_train_vram_max_gib": float(stage_res["peak_train_vram_max_gib"]),
        "stage_result": stage_res,
    }
    return canonical_json_bytes(out).decode("utf-8")


# ---------------------------------------------------------------------------
# 5. Modal App Builder (Exact Stage-1/1B Cached Base Image!) & Local Executor
# ---------------------------------------------------------------------------


def build_modal_v2_h200_app_spec(*, timeout_seconds: int = V2_DEFAULT_TIMEOUT_SECONDS) -> tuple[Any, Any]:
    """Construct Modal App + H200 function reusing the exact cached Qwen4 vLLM + Lean 4.36.0 base image."""
    import modal  # type: ignore[import-not-found]

    app = modal.App("exp-sgq4-v2-base-rlvr-h200")
    hf_vol = modal.Volume.from_name("sgq4-v1-hf-cache", create_if_missing=True)
    ckpt_vol = modal.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=True)

    # Identical base_image commands to modal_sgq4_stage01.py for 100% Modal layer cache hit!
    lean_install_cmd = (
        "curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst "
        "| tar --zstd -xf - -C /usr/local --strip-components=1"
    )
    lean_verify_cmd = "lean --version && test -x /usr/local/bin/leanchecker && command -v prlimit"
    extra_stage1_cmds = [
        "python -c 'import accelerate, safetensors, tiktoken' 2>/dev/null "
        "|| uv pip install --system accelerate safetensors tiktoken "
        "|| pip install accelerate safetensors tiktoken",
        "python -c 'import sys, transformers; "
        "from transformers.models.auto.configuration_auto import CONFIG_MAPPING_NAMES; "
        "sys.exit(0 if \"qwen4_moe\" in CONFIG_MAPPING_NAMES else 1)' "
        "|| uv pip install --system --no-deps 'transformers>=5.26.0' "
        "|| pip install --no-deps 'transformers>=5.26.0'",
        "python -c 'import sys, vllm, torch, transformers, accelerate, safetensors, tiktoken, pynvml; "
        "from transformers.models.auto.configuration_auto import CONFIG_MAPPING_NAMES; "
        "sys.exit(0 if \"qwen4_moe\" in CONFIG_MAPPING_NAMES else 1)'",
    ]
    base_image = (
        modal.Image.from_registry(
            "vllm/vllm-openai:qwen4",
            setup_dockerfile_commands=[
                "ENTRYPOINT []",
                (
                    'RUN PY3="$(command -v python3)" && '
                    '"$PY3" -c "import vllm, torch, sys; print(sys.executable, sys.version)" && '
                    'ln -sf "$PY3" /usr/local/bin/python && python --version'
                ),
            ],
        )
        .entrypoint([])
        .run_commands(
            "apt-get update -qq && apt-get install -y -qq curl zstd tar git util-linux ca-certificates "
            "&& rm -rf /var/lib/apt/lists/*",
            lean_install_cmd,
            lean_verify_cmd,
            "python -c 'import pynvml' 2>/dev/null || uv pip install --system --no-deps nvidia-ml-py || pip install --no-deps nvidia-ml-py",
            "python -c 'import vllm, torch, transformers, pynvml'",
            *extra_stage1_cmds,
        )
    )

    image = (
        base_image
        .env({"PYTHONPATH": "/root/sgq4", "PYTHONDONTWRITEBYTECODE": "1"})
        .add_local_file(str(STUDY_DIR / "sgq4_common.py"), remote_path="/root/sgq4/sgq4_common.py")
        .add_local_file(str(STUDY_DIR / "sgq4_dataset.py"), remote_path="/root/sgq4/sgq4_dataset.py")
        .add_local_file(str(STUDY_DIR / "sgq4_lean_verifier.py"), remote_path="/root/sgq4/sgq4_lean_verifier.py")
        .add_local_file(str(STUDY_DIR / "modal_sgq4_stage01.py"), remote_path="/root/sgq4/modal_sgq4_stage01.py")
        .add_local_file(str(STUDY_DIR / "sgq4_stage1.py"), remote_path="/root/sgq4/sgq4_stage1.py")
        .add_local_file(str(STUDY_DIR / "sgq4_v2_base_rlvr.py"), remote_path="/root/sgq4/sgq4_v2_base_rlvr.py")
        .add_local_file(str(STUDY_DIR / "modal_sgq4_v2_base_rlvr.py"), remote_path="/root/sgq4/modal_sgq4_v2_base_rlvr.py")
        .add_local_file(str(PREREG_PATH), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_file(str(PREREG_V2_PATH), remote_path="/root/sgq4/PREREG_SGQ4_V2_BASE_RLVR.json")
        .add_local_dir(str(STUDY_DIR / "data"), remote_path="/root/sgq4/data")
    )

    if __name__ == "__main__":
        remote_target = importlib.import_module("modal_sgq4_v2_base_rlvr")._remote_sgq4_v2_h200_entrypoint
    else:
        remote_target = _remote_sgq4_v2_h200_entrypoint

    remote_fn = app.function(
        image=image,
        gpu="H200",
        cpu=H200_CONTAINER_CPUS,
        memory=int(H200_CONTAINER_RAM_GIB * 1024),
        timeout=int(timeout_seconds),
        volumes={"/hf_cache": hf_vol, "/checkpoints": ckpt_vol},
        serialized=False,
    )(remote_target)
    return app, remote_fn


def _extract_aligned_baseline_vectors(
    record_ids: list[str],
    *,
    prereg_v2: dict[str, Any],
    stage0_rollout_doc: dict[str, Any],
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Load & cryptographically verify A0, A2, A3B paired solved vectors + A0 1/8 tail IDs against SEALED_BASELINES_N200."""
    sealed_art = dict(prereg_v2.get("sealed_baseline_artifacts", {}))

    def _load_verified_artifact(file_key: str, sha_key: str) -> tuple[dict[str, Any], str]:
        rel_f = str(sealed_art.get(file_key, ""))
        exp_sha = str(sealed_art.get(sha_key, ""))
        require_ok(bool(rel_f) and HEX64_RE.match(exp_sha) is not None, "ERR_V2_BASELINE_PREREG_MISSING", f"Missing {file_key}/{sha_key} in prereg")
        art_p = study_dir / rel_f
        require_ok(art_p.is_file(), "ERR_V2_BASELINE_FILE_MISSING", f"Missing sealed baseline file {rel_f}")
        raw = read_regular_bytes(art_p, allow_private_0600=True)
        act_sha = sha256_bytes(raw)
        require_ok(act_sha == exp_sha, "ERR_V2_BASELINE_SHA_MISMATCH", f"SHA mismatch for {rel_f}: expected={exp_sha[:16]} actual={act_sha[:16]}")
        return loads_strict_json(raw.decode("utf-8")), act_sha

    s0_live, s0_sha = _load_verified_artifact("a0_stage0_live_file", "a0_stage0_live_sha256")
    s1_live, s1_sha = _load_verified_artifact("a2_stage1_live_file", "a2_stage1_live_sha256")
    s1b_live, s1b_sha = _load_verified_artifact("a3b_stage1b_live_file", "a3b_stage1b_live_sha256")

    def _from_eval(p8_recs: list[dict[str, Any]], rep_traces: list[dict[str, Any]], arm_key: str) -> tuple[dict[str, list[bool]], list[str]]:
        require_ok(len(p8_recs) == len(record_ids) and len(rep_traces) == len(record_ids), "ERR_V2_BASE_ALIGN_LEN", f"{arm_key} baseline eval len mismatch")
        for r, tr, rid in zip(p8_recs, rep_traces, record_ids, strict=True):
            require_ok(str(r["record_id"]) == rid, "ERR_V2_BASE_ALIGN_ID", f"{arm_key} baseline record_id mismatch: {r['record_id']} != {rid}")
            require_ok(
                str(tr.get("theorem_name")) == str(r.get("theorem_name")),
                "ERR_V2_BASE_REPAIR_ALIGN_NAME",
                f"{arm_key} repair3 trace theorem_name mismatch: {tr.get('theorem_name')!r} != {r.get('theorem_name')!r}",
            )
        p1 = [bool(r["pass_at_1"]) for r in p8_recs]
        p8 = [bool(r["pass_at_k"]) for r in p8_recs]
        zs = [bool(tr.get("solved_turn") == 1) for tr in rep_traces]
        rep = [bool(tr.get("solved") is True) for tr in rep_traces]
        union = [a or b for a, b in zip(p8, rep, strict=True)]
        tail1 = [str(r["record_id"]) for r in p8_recs if int(r.get("solved_count", 0)) == 1]

        # Fail-closed verification against preregistered SEALED_BASELINES_N200 exact counts!
        exp = SEALED_BASELINES_N200[arm_key]
        require_ok(
            sum(1 for x in p1 if x) == int(exp["pass1_count"])
            and sum(1 for x in zs if x) == int(exp["zero_shot_count"])
            and sum(1 for x in rep if x) == int(exp["repair3_count"])
            and sum(1 for x in p8 if x) == int(exp["pass8_count"])
            and sum(1 for x in union if x) == int(exp["union_count"]),
            "ERR_V2_SEALED_BASELINE_COUNT_MISMATCH",
            f"Loaded {arm_key} counts do not match SEALED_BASELINES_N200: "
            f"got ({sum(p1)},{sum(zs)},{sum(rep)},{sum(p8)},{sum(union)}) vs expected "
            f"({exp['pass1_count']},{exp['zero_shot_count']},{exp['repair3_count']},{exp['pass8_count']},{exp['union_count']})",
        )
        return {"pass1": p1, "pass8": p8, "zero_shot": zs, "repair3": rep, "union": union}, tail1

    a0_vecs, a0_tail = _from_eval(
        list(s0_live["stage_result"]["test_pass8_eval"]["records"]),
        list(s0_live["stage_result"]["traces"]),
        "A0_base",
    )
    a2_vecs, _ = _from_eval(
        list(s1_live["stage_result"]["stage1_pass8_eval"]["records"]),
        list(s1_live["stage_result"]["stage1_repair3_eval"]["traces"]),
        "A2_plain_sft",
    )
    a3b_vecs, _ = _from_eval(
        list(s1b_live["stage_result"]["stage1_pass8_eval"]["records"]),
        list(s1b_live["stage_result"]["stage1_repair3_eval"]["traces"]),
        "A3B_sop25_sft",
    )

    # Cross-check A0 Pass@8 & A1 repair3 against hash-bound stage0_verified_pass8_rollouts.json
    tb = stage0_rollout_doc["test_eval_baseline"]
    require_ok(
        a0_vecs["pass8"] == [bool(x) for x in tb["a0_pass8_solved"]]
        and a0_vecs["repair3"] == [bool(x) for x in tb["a1_repair3_solved"]],
        "ERR_V2_S0_CROSSCHECK_MISMATCH",
        "A0 Pass@8 / A1 repair3 vectors disagree with hash-bound stage0_verified_pass8_rollouts.json",
    )
    require_ok(
        len(a0_tail) == int(SEALED_BASELINES_N200["A0_base"]["base_tail_1_of_8_total"]),
        "ERR_V2_TAIL_COUNT",
        f"Expected {SEALED_BASELINES_N200['A0_base']['base_tail_1_of_8_total']} Stage-0 1/8 tail theorems, got {len(a0_tail)}",
    )
    return {
        "a0_pass1": a0_vecs["pass1"],
        "a0_pass8": a0_vecs["pass8"],
        "a0_zero_shot": a0_vecs["zero_shot"],
        "a0_repair3": a0_vecs["repair3"],
        "a0_tail_1_of_8_record_ids": a0_tail,
        "a2": a2_vecs,
        "a3b": a3b_vecs,
        "verified_artifact_shas": {"a0": s0_sha, "a2": s1_sha, "a3b": s1b_sha},
    }


def build_v2_dry_run_plan(
    *,
    hard_budget_usd: float = V2_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2_DEFAULT_TIMEOUT_SECONDS,
    stage0_rollout_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
) -> dict[str, Any]:
    """Build & validate the complete $0 EXP-SGQ4-V2 dry-run plan (zero Modal spend)."""
    budget_guard = validate_v2_budget_and_timeout(hard_budget_usd=hard_budget_usd, timeout_seconds=timeout_seconds)
    cum_guard = enforce_v2_cumulative_spend_guard(
        ledger_path=ledger_path if ledger_path is not None else SPEND_LEDGER_PATH,
        worst_case_all_in_usd=float(budget_guard["worst_case_all_in_settled_usd"]),
        v2_hard_cap_usd=float(hard_budget_usd),
    )
    prereg_v2_raw = read_regular_bytes(PREREG_V2_PATH, allow_private_0600=True)
    prereg_v2_sha = sha256_bytes(prereg_v2_raw)
    prereg_v2 = loads_strict_json(prereg_v2_raw.decode("utf-8"))
    validate_v2_isolated_checkpoint_dir(str(prereg_v2["checkpoint_policy"]["adapter_volume_subdir"]))

    ds_summary = load_strict_json_file(DATASET_SUMMARY_PATH)
    s0_path = stage0_rollout_receipt_path if stage0_rollout_receipt_path is not None else (ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    s0_raw = read_regular_bytes(s0_path, allow_private_0600=True)
    s0_sha = sha256_bytes(s0_raw)
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=s0_sha,
        dataset_summary_path=DATASET_SUMMARY_PATH,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    baseline_check = _extract_aligned_baseline_vectors(
        list(s0_val["doc"]["test_eval_baseline"]["record_ids"]),
        prereg_v2=prereg_v2,
        stage0_rollout_doc=s0_val["doc"],
    )

    plan_core = {
        "schema": "sgq4_v2_dry_run_plan.v1",
        "study_id": STUDY_ID_V2,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "prereg_v2_file": "PREREG_SGQ4_V2_BASE_RLVR.json",
        "prereg_v2_sha256": prereg_v2_sha,
        "dataset_summary_payload_sha256": str(ds_summary["payload_sha256"]),
        "stage0_rollouts_sha256": s0_sha,
        "stage0_rollouts_payload_sha256": str(s0_val["payload_sha256"]),
        "sealed_baseline_artifact_shas": baseline_check["verified_artifact_shas"],
        "budget_guard": budget_guard,
        "cumulative_spend_guard": cum_guard,
        "rlvr_hyperparams": prereg_v2["rlvr_hyperparams"],
        "prompt_pool_policy": prereg_v2["prompt_pool_policy"],
        "checkpoint_policy": prereg_v2["checkpoint_policy"],
        "eval_policy": prereg_v2["eval_policy"],
    }
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def _write_v2_spend_receipt_safe(
    *,
    receipt_path: Path,
    ledger_path: Path,
    status: str,
    gpu_name: str,
    hard_budget_usd: float,
    total_gpu_s: float,
    client_wall_s: float,
    h4_clearance_sha: str,
    active_apps_post: int | None,
    error: str | None,
    update_ledger: bool = True,
) -> dict[str, Any]:
    billed_s = max(float(total_gpu_s), float(client_wall_s), 0.0)
    est_gpu_usd = round((billed_s / 3600.0) * H200_RATE_USD_PER_HR, 4)
    cons_gpu_usd = round((billed_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    all_in_bound_usd = round((billed_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    core = {
        "schema": "sgq4_v2_modal_spend_receipt.v1",
        "study_id": STUDY_ID_V2,
        "stage": "v2_base_rlvr",
        "status": status,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "gpu_type": "H200",
        "gpu_name": gpu_name,
        "hard_budget_usd": round(float(hard_budget_usd), 4),
        "total_gpu_s": round(float(total_gpu_s), 3),
        "client_wall_s": round(float(client_wall_s), 3),
        "billed_wall_s": round(billed_s, 3),
        "estimated_gpu_usd": est_gpu_usd,
        "conservative_gpu_usd": cons_gpu_usd,
        "all_in_settled_bound_usd": all_in_bound_usd,
        "within_hard_cap": all_in_bound_usd <= float(hard_budget_usd) + 1e-9,
        "active_apps_post_teardown": active_apps_post,
        "teardown_verified_zero": active_apps_post == 0,
        "h4_clearance_sha256": h4_clearance_sha,
        "error": error,
    }
    rcpt = dict(core)
    rcpt["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(receipt_path, dumps_pretty_json_lf(rcpt))

    if update_ledger and ledger_path.is_file():
        ledger = load_strict_json_file(ledger_path)
        by_stage = dict(ledger.get("cumulative_usd_by_stage", {}))
        by_stage["v2_base_rlvr"] = round(float(by_stage.get("v2_base_rlvr", 0.0)) + all_in_bound_usd, 4)
        ledger["cumulative_usd_by_stage"] = by_stage
        ledger["cumulative_total_usd"] = round(sum(float(v) for v in by_stage.values()), 4)
        runs = list(ledger.get("runs", []))
        runs.append(
            {
                "study_id": STUDY_ID_V2,
                "stage": "v2_base_rlvr",
                "status": status,
                "billed_wall_s": round(billed_s, 3),
                "conservative_usd": all_in_bound_usd,
                "receipt_payload_sha256": rcpt["payload_sha256"],
            }
        )
        ledger["runs"] = runs
        ledger["within_global_ladder_cap"] = float(ledger["cumulative_total_usd"]) <= float(ledger.get("total_ladder_hard_cap_usd", 107.0)) + 1e-9
        write_atomic_text_lf(ledger_path, dumps_pretty_json_lf(ledger))
    return rcpt


def execute_live_v2_modal(
    *,
    plan: dict[str, Any],
    h4_clearance_sha: str,
    h4_receipt_path: Path,
    stage0_rollout_receipt_path: Path | None = None,
    spend_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
    remote_executor: Callable[[str], str] | None = None,
    update_ledger: bool = True,
) -> dict[str, Any]:
    """Execute live EXP-SGQ4-V2 on Modal 1x H200 with strict H4, profile, zero-apps, and <= $15.00 cap."""
    budget = plan["budget_guard"]
    bg_live = validate_v2_budget_and_timeout(
        hard_budget_usd=float(budget["hard_budget_usd"]),
        timeout_seconds=int(budget["timeout_seconds"]),
    )
    led_out = ledger_path if ledger_path is not None else SPEND_LEDGER_PATH
    enforce_v2_cumulative_spend_guard(
        ledger_path=led_out,
        worst_case_all_in_usd=float(bg_live["worst_case_all_in_settled_usd"]),
        v2_hard_cap_usd=float(budget["hard_budget_usd"]),
    )
    verify_v2_h4_clearance_receipt(
        h4_clearance_sha,
        h4_receipt_path,
        prereg_v2_path=PREREG_V2_PATH,
        dataset_summary_path=DATASET_SUMMARY_PATH,
    )

    prereg_v2_live = load_strict_json_file(PREREG_V2_PATH)
    s0_path = stage0_rollout_receipt_path if stage0_rollout_receipt_path is not None else (ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=str(plan["stage0_rollouts_sha256"]),
        dataset_summary_path=DATASET_SUMMARY_PATH,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    record_ids = list(s0_val["doc"]["test_eval_baseline"]["record_ids"])
    remote_plan = dict(plan)
    remote_plan["stage0_rollout_receipt"] = s0_val["doc"]
    remote_plan["baseline_vectors"] = _extract_aligned_baseline_vectors(
        record_ids,
        prereg_v2=prereg_v2_live,
        stage0_rollout_doc=s0_val["doc"],
    )

    if remote_executor is None:
        enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, check_active_cli=True)
        query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    rcpt_out = spend_receipt_path if spend_receipt_path is not None else (ARTIFACTS_DIR / "MODAL_SPEND_RECEIPT_V2_BASE_RLVR.json")

    t0 = time.monotonic()
    remote_res: dict[str, Any] | None = None
    run_err: str | None = None
    gpu_name = "NVIDIA H200 (pending)"
    total_gpu_s = 0.0

    try:
        plan_json = canonical_json_bytes(remote_plan).decode("utf-8")
        if remote_executor is not None:
            raw_json = remote_executor(plan_json)
        else:
            import modal as _modal_mod  # type: ignore[import-not-found]
            app, remote_fn = build_modal_v2_h200_app_spec(timeout_seconds=int(budget["timeout_seconds"]))
            with _modal_mod.enable_output():
                with app.run():
                    raw_json = remote_fn.remote(plan_json)
        remote_res = loads_strict_json(raw_json)
        require_ok(type(remote_res) is dict, "ERR_V2_REMOTE_JSON", "Remote H200 result must be JSON dict")
        gpu_name = str(remote_res.get("gpu_name", gpu_name))
        total_gpu_s = float(remote_res.get("total_gpu_s", 0.0))
    except Exception as exc:
        run_err = f"{type(exc).__name__}: {exc}"
        raise
    finally:
        client_wall_s = time.monotonic() - t0
        active_post: int | None = None
        if remote_executor is None:
            # Allow brief Modal stopping->stopped settle before final zero-active check
            for _ in range(6):
                try:
                    q = query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=False)
                    active_post = int(q["active_apps"])
                    if active_post == 0:
                        break
                except Exception:
                    pass
                time.sleep(1.5)
        else:
            active_post = 0
        spend_rcpt = _write_v2_spend_receipt_safe(
            receipt_path=rcpt_out,
            ledger_path=led_out,
            status="OK" if run_err is None else "FAILED",
            gpu_name=gpu_name,
            hard_budget_usd=float(budget["hard_budget_usd"]),
            total_gpu_s=total_gpu_s,
            client_wall_s=client_wall_s,
            h4_clearance_sha=h4_clearance_sha,
            active_apps_post=active_post,
            error=run_err,
            update_ledger=update_ledger,
        )

    assert_res = remote_res
    require_ok(assert_res is not None, "ERR_V2_NO_RESULT", "Missing remote result")
    stage_res = assert_res["stage_result"]
    vproofs = stage_res.pop("verified_test_proofs_doc", None)
    if vproofs is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2_verified_test_proofs.json", dumps_pretty_json_lf(vproofs))
    if stage_res.get("v2_kill_gates") is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2_kill_gates_receipt.json", dumps_pretty_json_lf(stage_res["v2_kill_gates"]))

    assert_res["spend_receipt"] = spend_rcpt
    write_atomic_text_lf(ARTIFACTS_DIR / "v2_live_h200_result.json", dumps_pretty_json_lf(assert_res))
    return assert_res


# ---------------------------------------------------------------------------
# 6. CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V2 Zero-SFT Base-RLVR Dr. GRPO H200 Runner")
    parser.add_argument("--dry-run", action="store_true", help="Build and validate $0 dry-run plan")
    parser.add_argument("--live", action="store_true", help="Execute live Modal 1x H200 run (requires H4 clearance)")
    parser.add_argument("--budget-usd", type=float, default=V2_HARD_BUDGET_CAP_USD)
    parser.add_argument("--timeout-seconds", type=int, default=V2_DEFAULT_TIMEOUT_SECONDS)
    parser.add_argument("--h4-clearance-sha", type=str, default="")
    parser.add_argument("--h4-receipt", type=str, default="")
    parser.add_argument("--plan-out", type=str, default=str(ARTIFACTS_DIR / "v2_dry_run_plan.json"))
    args = parser.parse_args(argv)

    plan = build_v2_dry_run_plan(
        hard_budget_usd=float(args.budget_usd),
        timeout_seconds=int(args.timeout_seconds),
    )
    if args.dry_run or (not args.live):
        write_atomic_text_lf(Path(args.plan_out), dumps_pretty_json_lf(plan))
        print(dumps_pretty_json_lf(plan))
        return 0

    require_ok(bool(args.h4_clearance_sha) and bool(args.h4_receipt), "ERR_V2_H4_ARGS", "Live execution requires --h4-clearance-sha and --h4-receipt")
    res = execute_live_v2_modal(
        plan=plan,
        h4_clearance_sha=str(args.h4_clearance_sha),
        h4_receipt_path=Path(args.h4_receipt),
    )
    summary = {
        "study_id": STUDY_ID_V2,
        "gpu_name": res.get("gpu_name"),
        "total_gpu_s": res.get("total_gpu_s"),
        "peak_train_vram_max_gib": res.get("peak_train_vram_max_gib"),
        "iters_completed": res["stage_result"].get("iters_completed"),
        "final_adapter_weights_sha256": res["stage_result"].get("final_adapter_weights_sha256"),
        "a4_summary": (res["stage_result"].get("a4_paired_stats") or {}).get("a4_summary"),
        "a4_diversity_metrics": res["stage_result"].get("a4_diversity_metrics"),
        "v2_kill_gates": res["stage_result"].get("v2_kill_gates"),
        "spend_receipt": res.get("spend_receipt"),
    }
    print(dumps_pretty_json_lf(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
