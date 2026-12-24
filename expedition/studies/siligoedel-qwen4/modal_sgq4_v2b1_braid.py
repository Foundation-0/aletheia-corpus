#!/usr/bin/env python3
"""Modal 1x H200 Inference-Only Orthogonal Weight-Space Braid Sweep for EXP-SGQ4-V2B-1.

Scientific Protocol (`SOP-22b` + `CONV-C5-01`/`CONV-C5-02`):
- Strictly inference-only (0 training steps, 0 mutations of sealed A2 or A4 adapters).
- Pre-vLLM fail-fast (<= 5s): mount-safe leaf reads (`O_NOFOLLOW` + `fstat(S_ISREG)`) and
  SHA-256 integrity checks of BOTH `/checkpoints/stage1_sft_lora/adapter_lora.safetensors` (A2)
  and `/checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors` (A4) BEFORE loading
  any 35B weights, plus recursive check failing closed if raw G_dual tensors unexpectedly exist.
- Exact float64 geometry diagnostic across all 290/290 LoRA modules (`ple_shards_modified=0`
  measured directly over rewritten shard key sets): per-module & global ||dW_A2||_F, ||dW_A4||_F,
  cos(dW_A2, dW_A4), projection ratio, and catastrophic_cancellation_kappa.
- 4 preregistered Fisher-matched braid arms on held-out `test_pure_init` (n=200/200,
  T=0.7, top_p=0.8, top_k=20, exact A0/A2/A3B/A4 parity):
    B1: (alpha=0.20, beta=1.0) linear
    B2: (alpha=0.35, beta=1.0) linear
    B3: (alpha=0.20, beta=2.0) linear (1.035:1 RMS-matched)
    B4: (alpha=0.20, beta=2.0) per-module orthogonalized (dW_A4^perp)
- Decoupled OOM-proof zero-colocation pipeline (~28-33 min expected core inside
  timeout=2280s / $4.3700 + $0.1104 Run #1 fail-fast = $4.4804 <= $4.50 conservative cap):
    Phase 1: 4 sequential spawn-isolated GPU-only vLLM Pass@8 generation subprocesses (B1..B4,
             sustained NVML telemetry, pynvml VRAM teardown <= 2.0 GiB verified after every arm,
             exact seed schedule 20261206..20262805, checkpointed immediately under /checkpoints/v2b1_braid/).
    Phase 2: Arm-by-arm cross-arm memoized `verify_proofs_batch` on 14 CPU cores (lean_threads=2)
             using the sealed parent-built RO `.olean` prefix cache + 7.03x umbrella `leanchecker --fresh`,
             explicitly reserving `winner_repair3_reserve_seconds=360s` and committing every arm immediately.
    Phase 3: Guaranteed `repair3` (200x3, exact seed offset +1600) on the best-Pass@8 winning arm,
             plus ranked remaining arms while >= 360s wall margin remains.
"""

from __future__ import annotations

import argparse
import gc
import importlib
import math
import multiprocessing as mp
import os
import resource
import shutil
import sys
import tempfile
import time
from collections import Counter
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
    sha256_text,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from sgq4_lean_verifier import SharedOleanPrefixCache, verify_proofs_batch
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
    build_tji_orthogonal_seed_prompts,
    enforce_modal_profile_guard,
    load_and_validate_stage0_rollout_receipt,
    query_modal_zero_deployments,
    run_stage0_baseline_eval_loop,
)
from sgq4_stage1 import (
    STAGE1_LORA_META_FILENAME,
    STAGE1_LORA_WEIGHTS_FILENAME,
    _paired_bootstrap_diff_ci,
    compute_exact_mcnemar_test,
    prepare_local_hf_snapshot_dir,
)
from sgq4_v2_base_rlvr import (
    SEALED_BASELINES_N200,
    aggregate_nvml_phase_summaries,
    compute_v2_diversity_metrics,
)
from modal_sgq4_v2_base_rlvr import (
    PREREG_V2_PATH,
    _build_vllm_llm,
    _cleanup_vllm_engine,
    wait_for_gpu_vram_teardown,
)

STUDY_ID_V2B1 = "EXP-SGQ4-V2B-1"
PREREG_V2B1_PATH = STUDY_DIR / "PREREG_SGQ4_V2B1_BRAID.json"
V2B1_OUTPUT_SUBDIR = "v2b1_braid"
V2B1_FORBIDDEN_WRITE_SUBDIRS = ("stage1_sft_lora", "stage1b_sop25_lora", "v2_base_rlvr")
V2B1_HARD_BUDGET_CAP_USD = 4.50
V2B1_DEFAULT_TIMEOUT_SECONDS = 2280
V2B1_MIN_TIMEOUT_SECONDS = 600
V2B1_MAX_TIMEOUT_SECONDS = 2340
V2B1_VRAM_TEARDOWN_MAX_GIB = 2.0
V2B1_ORTH_EPS_SQ = 1e-30
V2B1_ORTH_EPS_NORM = 1e-15

V2B1_H4_BOUND_CODE_FILES: dict[str, str] = {
    "common_py_sha256": "sgq4_common.py",
    "dataset_py_sha256": "sgq4_dataset.py",
    "verifier_py_sha256": "sgq4_lean_verifier.py",
    "stage01_py_sha256": "modal_sgq4_stage01.py",
    "stage1_py_sha256": "sgq4_stage1.py",
    "v2_core_py_sha256": "sgq4_v2_base_rlvr.py",
    "v2_runner_py_sha256": "modal_sgq4_v2_base_rlvr.py",
    "v2b1_runner_py_sha256": "modal_sgq4_v2b1_braid.py",
}

SEALED_BASELINES_4ARM_N200: dict[str, dict[str, Any]] = {
    **SEALED_BASELINES_N200,
    "A4_base_rlvr": {
        "pass1_count": 62,
        "pass1_pct": 31.00,
        "zero_shot_count": 63,
        "zero_shot_pct": 31.50,
        "repair3_count": 101,
        "repair3_pct": 50.50,
        "pass8_count": 119,
        "pass8_pct": 59.50,
        "union_count": 124,
        "union_pct": 62.00,
        "single_mode_pct": 20.43,
        "distinct_proofs": 258,
        "tampered_attempts": 355,
        "base_tail_1_of_8_kept": 12,
    },
}

_RO_PREFIX_IFACE_ATTRS = (
    "axiom_mode",
    "cache_dir",
    "is_sealed",
    "lookup",
    "stats",
    "cleanup",
    "__enter__",
    "__exit__",
)


# ---------------------------------------------------------------------------
# 1. Float Hygiene, Governance, Isolation, Budget, & H4 Zero-Claude Guards
# ---------------------------------------------------------------------------


def _no_neg_zero(val: float) -> float:
    v = float(val)
    return 0.0 if v == 0.0 else v


def _r(val: float, ndigits: int) -> float:
    v = round(float(val), ndigits)
    return 0.0 if v == 0.0 else v


def _sanitize_json_neg_zero(obj: Any) -> Any:
    """Recursively normalize any IEEE-754 -0.0 float to +0.0 before strict JSON serialization."""
    if type(obj) is float:
        return 0.0 if obj == 0.0 else obj
    if type(obj) is dict:
        return {k: _sanitize_json_neg_zero(v) for k, v in obj.items()}
    if type(obj) is list:
        return [_sanitize_json_neg_zero(v) for v in obj]
    if type(obj) is tuple:
        return [_sanitize_json_neg_zero(v) for v in obj]
    return obj


def validate_v2b1_isolated_output_subdir(subdir_name: str) -> None:
    """Fail-closed guard ensuring EXP-SGQ4-V2B-1 writes ONLY under /checkpoints/v2b1_braid/."""
    raw = str(subdir_name or "").strip()
    require_ok(
        bool(raw) and not raw.startswith("/") and ".." not in Path(raw).parts,
        "ERR_V2B1_OUT_SUBDIR_PATH",
        f"Output subdir must be relative without parent traversal, got {subdir_name!r}",
    )
    clean = raw.strip("/")
    require_ok(
        clean == V2B1_OUTPUT_SUBDIR or clean.startswith(f"{V2B1_OUTPUT_SUBDIR}/"),
        "ERR_V2B1_OUT_SUBDIR",
        f"EXP-SGQ4-V2B-1 must write exclusively under {V2B1_OUTPUT_SUBDIR!r}, got {subdir_name!r}",
    )
    for bad in V2B1_FORBIDDEN_WRITE_SUBDIRS:
        require_ok(
            bad not in clean,
            "ERR_V2B1_FORBIDDEN_SIBLING_WRITE",
            f"Refusing to write inside sealed adapter subdir {bad!r}",
        )


def validate_v2b1_budget_and_timeout(
    *,
    hard_budget_usd: float = V2B1_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2B1_DEFAULT_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Enforce hard all-in conservative cap <= $4.50 and bounded Modal H200 timeout."""
    require_ok(
        is_strict_finite_number(hard_budget_usd) and 0.0 < float(hard_budget_usd) <= V2B1_HARD_BUDGET_CAP_USD + 1e-9,
        "ERR_V2B1_BUDGET_CAP",
        f"hard_budget_usd must be in (0, {V2B1_HARD_BUDGET_CAP_USD}], got {hard_budget_usd!r}",
    )
    require_ok(
        is_strict_int(timeout_seconds) and V2B1_MIN_TIMEOUT_SECONDS <= int(timeout_seconds) <= V2B1_MAX_TIMEOUT_SECONDS,
        "ERR_V2B1_TIMEOUT",
        f"timeout_seconds must be in [{V2B1_MIN_TIMEOUT_SECONDS}, {V2B1_MAX_TIMEOUT_SECONDS}], got {timeout_seconds!r}",
    )
    worst_gpu_usd = _r((float(timeout_seconds) / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    worst_all_in_usd = _r((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    require_ok(
        worst_all_in_usd <= float(hard_budget_usd) + 1e-9,
        "ERR_V2B1_TIMEOUT_EXCEEDS_CAP",
        f"timeout={timeout_seconds}s worst-case all-in ${worst_all_in_usd:.4f} > hard cap ${float(hard_budget_usd):.2f}",
    )
    return {
        "hard_budget_usd": _r(float(hard_budget_usd), 4),
        "timeout_seconds": int(timeout_seconds),
        "all_in_settled_rate_bound_usd_per_hr": H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
        "worst_case_gpu_conservative_usd": worst_gpu_usd,
        "worst_case_all_in_settled_usd": worst_all_in_usd,
        "within_hard_cap": True,
    }


def enforce_v2b1_cumulative_spend_guard(
    *,
    ledger_path: Path,
    worst_case_all_in_usd: float,
    v2b1_hard_cap_usd: float = V2B1_HARD_BUDGET_CAP_USD,
    global_ladder_hard_cap_usd: float = 107.0,
) -> dict[str, Any]:
    """Fail-closed cumulative spend guard against modal_spend_ledger.json."""
    require_ok(
        ledger_path.is_file(),
        "ERR_V2B1_LEDGER_MISSING",
        f"Cumulative spend ledger missing at {ledger_path}; refusing live spend",
    )
    ledger = load_strict_json_file(ledger_path)
    by_stage = dict(ledger.get("cumulative_usd_by_stage", {}))
    existing_v2b1 = float(by_stage.get("v2b1_braid", 0.0))
    existing_total = float(ledger.get("cumulative_total_usd", 0.0))
    ladder_cap = float(ledger.get("total_ladder_hard_cap_usd", global_ladder_hard_cap_usd))

    projected_v2b1 = _r(existing_v2b1 + float(worst_case_all_in_usd), 4)
    projected_total = _r(existing_total + float(worst_case_all_in_usd), 4)
    require_ok(
        projected_v2b1 <= float(v2b1_hard_cap_usd) + 1e-9,
        "ERR_V2B1_CUMULATIVE_CAP",
        f"Projected cumulative v2b1_braid ${projected_v2b1:.4f} (existing ${existing_v2b1:.4f} + "
        f"worst-case ${float(worst_case_all_in_usd):.4f}) exceeds cap ${float(v2b1_hard_cap_usd):.2f}",
    )
    require_ok(
        projected_total <= ladder_cap + 1e-9,
        "ERR_V2B1_GLOBAL_LADDER_CAP",
        f"Projected cumulative EXP-SGQ4 total ${projected_total:.4f} exceeds global cap ${ladder_cap:.2f}",
    )
    return {
        "existing_v2b1_usd": _r(existing_v2b1, 4),
        "projected_v2b1_worst_case_usd": projected_v2b1,
        "v2b1_hard_cap_usd": _r(float(v2b1_hard_cap_usd), 4),
        "existing_global_total_usd": _r(existing_total, 4),
        "projected_global_total_usd": projected_total,
        "global_ladder_hard_cap_usd": _r(ladder_cap, 4),
        "within_both_caps": True,
    }


def verify_v2b1_h4_clearance_receipt(
    h4_clearance_sha: str,
    receipt_path: Path,
    *,
    prereg_v2b1_path: Path = PREREG_V2B1_PATH,
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Cryptographically bind live EXP-SGQ4-V2B-1 spend to a blinded H4 (0-Claude) CLEAR_FOR_LIVE_SPEND (0|0) receipt."""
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
    require_ok(
        doc.get("study_id") == STUDY_ID_V2B1,
        "ERR_H4_STUDY_ID",
        f"Expected study_id={STUDY_ID_V2B1!r}, got {doc.get('study_id')!r}",
    )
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

    prereg_raw = read_regular_bytes(prereg_v2b1_path, allow_private_0600=True)
    expected_prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    require_ok(
        doc.get("prereg_v2b1_sha256") == expected_prereg_sha,
        "ERR_H4_PREREG_V2B1_SHA_MISMATCH",
        "H4 receipt prereg_v2b1_sha256 does not match on-disk PREREG_SGQ4_V2B1_BRAID.json",
    )
    ds_summary = load_strict_json_file(dataset_summary_path)
    require_ok(
        doc.get("dataset_summary_payload_sha256") == ds_summary["payload_sha256"],
        "ERR_H4_DATASET_SHA_MISMATCH",
        "H4 receipt dataset_summary_payload_sha256 does not match dataset_summary.json",
    )

    for key_name, rel_file in V2B1_H4_BOUND_CODE_FILES.items():
        fp = study_dir / rel_file
        require_ok(fp.is_file(), "ERR_H4_BOUND_FILE_MISSING", f"Missing required runtime module {rel_file}")
        actual_mod_sha = sha256_bytes(read_regular_bytes(fp, allow_private_0600=True))
        require_ok(
            doc.get(key_name) == actual_mod_sha,
            "ERR_H4_CODE_SHA_MISMATCH",
            f"H4 receipt {key_name} mismatch for {rel_file}",
        )

    sealed_art = dict(prereg_doc.get("sealed_baseline_artifacts", {}))
    for sha_key, file_key in (
        ("a0_stage0_live_sha256", "a0_stage0_live_file"),
        ("a2_stage1_live_sha256", "a2_stage1_live_file"),
        ("a3b_stage1b_live_sha256", "a3b_stage1b_live_file"),
        ("a4_v2_live_sha256", "a4_v2_live_file"),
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


def compute_v2b1_config_fingerprint(
    *,
    prereg_v2b1_sha256: str,
    dataset_summary_payload_sha256: str,
    stage0_rollouts_sha256: str,
    a2_weights_sha256: str,
    a4_weights_sha256: str,
    braid_arms: list[dict[str, Any]],
    eval_policy: dict[str, Any],
    runner_sha256: str,
) -> str:
    """Deterministic SHA-256 fingerprint binding prereg, source adapters, arms, eval protocol, and code."""
    payload = {
        "schema": "sgq4_v2b1_config_fp.v1",
        "study_id": STUDY_ID_V2B1,
        "prereg_v2b1_sha256": prereg_v2b1_sha256,
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "stage0_rollouts_sha256": stage0_rollouts_sha256,
        "a2_weights_sha256": a2_weights_sha256,
        "a4_weights_sha256": a4_weights_sha256,
        "braid_arms": braid_arms,
        "eval_policy": eval_policy,
        "runner_sha256": runner_sha256,
    }
    return sha256_bytes(canonical_json_bytes(payload))


# ---------------------------------------------------------------------------
# 2. Pre-vLLM Mount-Safe Adapter Reads, Braid Geometry, & BF16 Delta-Merge
# ---------------------------------------------------------------------------


def discover_persisted_g_dual_files(ckpt_dir: Path, *, max_depth: int = 3) -> list[str]:
    """Recursively scan /checkpoints (depth <= 3, excluding v2b1_braid, followlinks=False) for persisted G_dual/Fisher tensors."""
    found: list[str] = []
    if not ckpt_dir.is_dir():
        return found
    tensor_suffixes = (".safetensors", ".pt", ".pth", ".npz", ".npy")
    root_depth = len(ckpt_dir.parts)
    for cur_root, dirnames, filenames in os.walk(str(ckpt_dir), topdown=True, followlinks=False):
        cur_p = Path(cur_root)
        rel_depth = len(cur_p.parts) - root_depth
        dirnames[:] = sorted(
            d for d in dirnames
            if d != V2B1_OUTPUT_SUBDIR and not d.startswith(".") and rel_depth < max_depth
        )
        for name in sorted(filenames):
            low = name.lower()
            if ("g_dual" in low or "gdual" in low or "fisher" in low) and low.endswith(tensor_suffixes):
                try:
                    rel = str((cur_p / name).relative_to(ckpt_dir))
                except ValueError:
                    rel = str(cur_p / name)
                found.append(rel)
    return sorted(set(found))


def _classify_module_group(mod_name: str, meta: dict[str, Any]) -> str:
    if bool(meta.get("is_router_gate")) or mod_name.endswith(".mlp.gate"):
        return "router_gate"
    if ".self_attn." in mod_name:
        return "self_attn"
    if ".shared_experts." in mod_name or ".shared_expert." in mod_name:
        return "shared_expert"
    if ".mlp." in mod_name:
        return "mlp"
    return "other"


def _load_one_adapter_mount_safe(
    *,
    ckpt_dir: Path,
    subdir: str,
    weights_filename: str,
    config_filename: str,
    expected_weights_sha256: str | None,
    label: str,
) -> dict[str, Any]:
    """Mount-safe leaf read + SHA-256 verification + safetensors load directly from verified bytes."""
    from safetensors.torch import load as st_load_bytes  # type: ignore[import-not-found]

    base_dir = ckpt_dir / subdir
    weights_path = base_dir / weights_filename
    config_path = base_dir / config_filename

    raw_weights = _read_checkpoint_bytes_mount_safe(weights_path)
    actual_w_sha = sha256_bytes(raw_weights)
    if expected_weights_sha256:
        require_ok(
            actual_w_sha == expected_weights_sha256,
            f"ERR_V2B1_{label}_SHA_MISMATCH",
            f"{label} weights SHA mismatch: expected={expected_weights_sha256[:16]} actual={actual_w_sha[:16]}",
        )

    raw_cfg = _read_checkpoint_bytes_mount_safe(config_path)
    cfg_doc = loads_strict_json(raw_cfg.decode("utf-8"))
    require_ok(type(cfg_doc) is dict, f"ERR_V2B1_{label}_CFG_FMT", f"{label} adapter_config.json must be dict")
    if "payload_sha256" in cfg_doc:
        core_cfg = {k: v for k, v in cfg_doc.items() if k != "payload_sha256"}
        comp_cfg_sha = sha256_bytes(canonical_json_bytes(core_cfg))
        require_ok(
            str(cfg_doc["payload_sha256"]) == comp_cfg_sha,
            f"ERR_V2B1_{label}_CFG_SHA_MISMATCH",
            f"{label} adapter_config.json payload_sha256 mismatch",
        )
    if "adapter_weights_sha256" in cfg_doc:
        require_ok(
            str(cfg_doc["adapter_weights_sha256"]) == actual_w_sha,
            f"ERR_V2B1_{label}_CFG_WEIGHT_BIND",
            f"{label} adapter_config.json adapter_weights_sha256 does not match weights bytes",
        )
    if "ple_bit_exact_unchanged" in cfg_doc:
        require_ok(
            cfg_doc["ple_bit_exact_unchanged"] is True,
            f"ERR_V2B1_{label}_PLE_MUTATED",
            f"{label} adapter reports ple_bit_exact_unchanged != True",
        )
    modules = cfg_doc.get("modules")
    require_ok(type(modules) is dict and len(modules) > 0, f"ERR_V2B1_{label}_EMPTY_MODULES", f"{label} has no modules")

    state = st_load_bytes(raw_weights)
    del raw_weights
    return {
        "label": label,
        "weights_path": str(weights_path),
        "config_path": str(config_path),
        "weights_sha256": actual_w_sha,
        "config_doc": cfg_doc,
        "modules": modules,
        "state": state,
    }


def load_and_verify_source_adapters_mount_safe(
    ckpt_dir: Path,
    source_cfg: dict[str, Any],
    *,
    expected_module_count: int | None = None,
    expected_router_gate_count: int | None = None,
    fail_on_persisted_g_dual: bool = True,
) -> dict[str, Any]:
    """Pre-vLLM fail-fast: mount-safe read, verify SHAs, check 290/40 parity, and verify G_dual absence."""
    t0 = time.monotonic()
    a2 = _load_one_adapter_mount_safe(
        ckpt_dir=ckpt_dir,
        subdir=str(source_cfg["a2_subdir"]),
        weights_filename=str(source_cfg.get("a2_weights_filename", STAGE1_LORA_WEIGHTS_FILENAME)),
        config_filename=str(source_cfg.get("a2_config_filename", STAGE1_LORA_META_FILENAME)),
        expected_weights_sha256=str(source_cfg.get("a2_expected_weights_sha256", "") or "") or None,
        label="A2",
    )
    a4 = _load_one_adapter_mount_safe(
        ckpt_dir=ckpt_dir,
        subdir=str(source_cfg["a4_subdir"]),
        weights_filename=str(source_cfg.get("a4_weights_filename", STAGE1_LORA_WEIGHTS_FILENAME)),
        config_filename=str(source_cfg.get("a4_config_filename", STAGE1_LORA_META_FILENAME)),
        expected_weights_sha256=str(source_cfg.get("a4_expected_weights_sha256", "") or "") or None,
        label="A4",
    )

    keys_a2 = set(a2["modules"].keys())
    keys_a4 = set(a4["modules"].keys())
    require_ok(
        keys_a2 == keys_a4,
        "ERR_V2B1_MODULE_SET_MISMATCH",
        f"A2 and A4 LoRA module sets differ: |A2|={len(keys_a2)} |A4|={len(keys_a4)} sym_diff={len(keys_a2 ^ keys_a4)}",
    )
    exp_cnt = expected_module_count if expected_module_count is not None else source_cfg.get("expected_lora_modules_count")
    if exp_cnt is not None:
        require_ok(len(keys_a2) == int(exp_cnt), "ERR_V2B1_MODULE_COUNT", f"Expected {int(exp_cnt)} LoRA modules, got {len(keys_a2)}")
    exp_rg = expected_router_gate_count if expected_router_gate_count is not None else source_cfg.get("expected_router_gate_count")
    rg_cnt = sum(1 for m in keys_a2 if _classify_module_group(m, a2["modules"][m]) == "router_gate")
    if exp_rg is not None:
        require_ok(rg_cnt == int(exp_rg), "ERR_V2B1_ROUTER_GATE_COUNT", f"Expected {int(exp_rg)} router gate modules, got {rg_cnt}")

    for mod_name in sorted(keys_a2):
        require_ok(
            ".ple." not in mod_name and "ple_embedding" not in mod_name and ".indexer." not in mod_name,
            "ERR_V2B1_FORBIDDEN_MODULE",
            f"Forbidden PLE or indexer module found in adapter: {mod_name!r}",
        )
        for lbl, adp in (("A2", a2), ("A4", a4)):
            a_key = f"{mod_name}.lora_a"
            b_key = f"{mod_name}.lora_b"
            require_ok(a_key in adp["state"] and b_key in adp["state"], f"ERR_V2B1_{lbl}_TENSOR_MISSING", f"Missing {a_key}/{b_key} in {lbl}")
            scale_val = adp["modules"][mod_name].get("scale")
            require_ok(is_strict_finite_number(scale_val) and float(scale_val) > 0.0, f"ERR_V2B1_{lbl}_BAD_SCALE", f"Bad scale {scale_val!r} on {mod_name!r}")
        a2_a, a2_b = a2["state"][f"{mod_name}.lora_a"], a2["state"][f"{mod_name}.lora_b"]
        a4_a, a4_b = a4["state"][f"{mod_name}.lora_a"], a4["state"][f"{mod_name}.lora_b"]
        require_ok(
            tuple(a2_b.shape)[0] == tuple(a4_b.shape)[0] and tuple(a2_a.shape)[1] == tuple(a4_a.shape)[1],
            "ERR_V2B1_OUTER_SHAPE_MISMATCH",
            f"Outer delta shape mismatch on {mod_name!r}",
        )

    g_dual_files = discover_persisted_g_dual_files(ckpt_dir)
    if fail_on_persisted_g_dual:
        require_ok(
            len(g_dual_files) == 0,
            "ERR_V2B1_G_DUAL_PRESENT_UNSUPPORTED",
            f"Persisted G_dual/Fisher tensor files unexpectedly found on volume ({g_dual_files}); "
            "refusing silent fallback to Frobenius G=I",
        )
    return {
        "a2": a2,
        "a4": a4,
        "module_count": len(keys_a2),
        "router_gate_count": rg_cnt,
        "g_dual_files_found": g_dual_files,
        "preflight_wall_s": _r(time.monotonic() - t0, 3),
    }


def compute_lora_pair_inner_product(
    a_u: Any,
    b_u: Any,
    scale_u: float,
    a_v: Any,
    b_v: Any,
    scale_v: float,
    g_mat: Any | None = None,
) -> float:
    """Exact float64 low-rank inner product <U, V>_G = tr(U G V^T) = s_u*s_v*tr((B_v^T B_u)(A_u G A_v^T))."""
    import torch  # type: ignore[import-not-found]

    au = a_u.detach().cpu().to(torch.float64)
    bu = b_u.detach().cpu().to(torch.float64)
    av = a_v.detach().cpu().to(torch.float64)
    bv = b_v.detach().cpu().to(torch.float64)
    gram_b = bv.T @ bu
    gram_a = ((au @ g_mat.detach().cpu().to(torch.float64)) @ av.T) if g_mat is not None else (au @ av.T)
    tr_val = float((gram_b * gram_a.T).sum().item())
    return float(scale_u) * float(scale_v) * tr_val


def _low_rank_frobenius_norm_qr(b_mat: Any, a_mat: Any, g_chol: Any | None = None) -> float:
    """Float64 reduced-QR norm ||B @ A||_{F or G} = ||R_B R_A^T||_F (avoids outer-product squaring loss)."""
    import torch  # type: ignore[import-not-found]

    bf = b_mat.detach().cpu().to(torch.float64)
    af = a_mat.detach().cpu().to(torch.float64)
    if g_chol is not None:
        af = af @ g_chol.detach().cpu().to(torch.float64)
    _qb, rb = torch.linalg.qr(bf, mode="reduced")
    _qa, ra = torch.linalg.qr(af.T, mode="reduced")
    return float(torch.linalg.norm(rb @ ra.T, ord="fro").item())


def compute_braid_geometry(
    *,
    state_a2: dict[str, Any],
    meta_a2: dict[str, dict[str, Any]],
    state_a4: dict[str, Any],
    meta_a4: dict[str, dict[str, Any]],
    eps_sq: float = V2B1_ORTH_EPS_SQ,
    eps_norm: float = V2B1_ORTH_EPS_NORM,
    g_dual_map: dict[str, Any] | None = None,
    ref_alpha: float = 0.20,
    ref_beta: float = 2.0,
) -> dict[str, Any]:
    """Compute exact float64 per-module & global norms, cosine, projection, and catastrophic_cancellation_kappa."""
    import torch  # type: ignore[import-not-found]

    t0 = time.monotonic()
    mod_names = sorted(meta_a2.keys())
    require_ok(set(mod_names) == set(meta_a4.keys()) and len(mod_names) > 0, "ERR_V2B1_GEOM_MODS", "Mismatched modules")

    use_g_metric = g_dual_map is not None and len(g_dual_map) > 0
    metric_name = "dual_gram_fisher_exact_float64" if use_g_metric else "frobenius_exact_float64_confirmed_g_dual_absent"

    per_module: dict[str, dict[str, Any]] = {}
    group_acc: dict[str, dict[str, Any]] = {}

    sum_norm2_a2 = 0.0
    sum_norm2_a4 = 0.0
    sum_inner = 0.0
    sum_norm2_a4_perp = 0.0
    sum_norm2_lin_ref = 0.0
    sum_norm2_orth_ref = 0.0
    sum_orth_inner = 0.0
    rms_a2_list: list[float] = []
    rms_a4_list: list[float] = []
    cos_list: list[float] = []
    max_orth_rel_err = 0.0

    for mod_name in mod_names:
        a2_a = state_a2[f"{mod_name}.lora_a"].detach().cpu().to(torch.float64)
        a2_b = state_a2[f"{mod_name}.lora_b"].detach().cpu().to(torch.float64)
        s2 = float(meta_a2[mod_name]["scale"])
        a4_a = state_a4[f"{mod_name}.lora_a"].detach().cpu().to(torch.float64)
        a4_b = state_a4[f"{mod_name}.lora_b"].detach().cpu().to(torch.float64)
        s4 = float(meta_a4[mod_name]["scale"])

        g_mat = g_dual_map.get(mod_name) if g_dual_map is not None else None
        g_chol = torch.linalg.cholesky(g_mat.detach().cpu().to(torch.float64)) if g_mat is not None else None

        norm2_u = max(0.0, compute_lora_pair_inner_product(a2_a, a2_b, s2, a2_a, a2_b, s2, g_mat=g_mat))
        norm2_v = max(0.0, compute_lora_pair_inner_product(a4_a, a4_b, s4, a4_a, a4_b, s4, g_mat=g_mat))
        inner_uv = compute_lora_pair_inner_product(a2_a, a2_b, s2, a4_a, a4_b, s4, g_mat=g_mat)
        norm_u = math.sqrt(norm2_u)
        norm_v = math.sqrt(norm2_v)

        numel = int(a2_b.shape[0]) * int(a2_a.shape[1])
        rms_u = norm_u / math.sqrt(float(max(1, numel)))
        rms_v = norm_v / math.sqrt(float(max(1, numel)))
        cos_uv = max(-1.0, min(1.0, inner_uv / (norm_u * norm_v))) if (norm_u > 0.0 and norm_v > 0.0) else 0.0

        proj_coeff = (inner_uv / norm2_u) if norm2_u > eps_sq else 0.0
        b_perp_cat = torch.cat([s4 * a4_b, (-proj_coeff * s2) * a2_b], dim=1)
        a_perp_cat = torch.cat([a4_a, a2_a], dim=0)
        norm_v_perp = _low_rank_frobenius_norm_qr(b_perp_cat, a_perp_cat, g_chol=g_chol)
        norm2_v_perp = norm_v_perp * norm_v_perp

        # Independent rank-2r orthogonality residual <V^perp, U> (not tautological scalar subtraction)
        orth_inner_res = compute_lora_pair_inner_product(a2_a, a2_b, s2, a_perp_cat, b_perp_cat, 1.0, g_mat=g_mat)
        orth_rel_err = abs(orth_inner_res) / (norm_u * norm_v) if (norm2_u > eps_sq and norm_v > eps_norm) else 0.0
        max_orth_rel_err = max(max_orth_rel_err, orth_rel_err)

        b_lin_cat = torch.cat([(ref_alpha * s2) * a2_b, (ref_beta * s4) * a4_b], dim=1)
        a_lin_cat = torch.cat([a2_a, a4_a], dim=0)
        norm_lin_ref = _low_rank_frobenius_norm_qr(b_lin_cat, a_lin_cat, g_chol=g_chol)

        b_orth_cat = torch.cat([((ref_alpha - ref_beta * proj_coeff) * s2) * a2_b, (ref_beta * s4) * a4_b], dim=1)
        norm_orth_ref = _low_rank_frobenius_norm_qr(b_orth_cat, a_lin_cat, g_chol=g_chol)

        kappa_add_lin = ((ref_alpha * norm_u + ref_beta * norm_v) / (norm_lin_ref + eps_norm)) if norm_lin_ref > eps_norm else 1.0
        kappa_add_orth = ((ref_alpha * norm_u + ref_beta * norm_v_perp) / (norm_orth_ref + eps_norm)) if norm_orth_ref > eps_norm else 1.0
        kappa_orth_proj = (norm_v / (norm_v_perp + eps_norm)) if norm_v_perp > eps_norm else (1.0 if norm_v <= eps_norm else None)

        grp = _classify_module_group(mod_name, meta_a2[mod_name])
        per_module[mod_name] = {
            "group": grp,
            "shape": [int(a2_b.shape[0]), int(a2_a.shape[1])],
            "norm_a2": _r(norm_u, 10),
            "norm_a4": _r(norm_v, 10),
            "rms_a2": _r(rms_u, 10),
            "rms_a4": _r(rms_v, 10),
            "inner_a2_a4": _r(inner_uv, 12),
            "cos_a2_a4": _r(cos_uv, 8),
            "proj_coeff": _no_neg_zero(proj_coeff),
            "proj_ratio_abs": _r(abs(cos_uv), 8),
            "norm_a4_perp": _r(norm_v_perp, 10),
            "orth_rel_residual": _no_neg_zero(orth_rel_err),
            "kappa_add_linear_020_200": _r(kappa_add_lin, 8),
            "kappa_add_ortho_020_200": _r(kappa_add_orth, 8),
            "kappa_orth_proj": _r(kappa_orth_proj, 8) if kappa_orth_proj is not None else None,
        }

        sum_norm2_a2 += norm2_u
        sum_norm2_a4 += norm2_v
        sum_inner += inner_uv
        sum_norm2_a4_perp += norm2_v_perp
        sum_norm2_lin_ref += norm_lin_ref * norm_lin_ref
        sum_norm2_orth_ref += norm_orth_ref * norm_orth_ref
        sum_orth_inner += orth_inner_res
        rms_a2_list.append(rms_u)
        rms_a4_list.append(rms_v)
        cos_list.append(cos_uv)

        ga = group_acc.setdefault(
            grp,
            {
                "count": 0,
                "norm2_a2": 0.0,
                "norm2_a4": 0.0,
                "inner": 0.0,
                "cos_vals": [],
                "max_kappa_add_linear": 0.0,
                "max_kappa_add_ortho": 0.0,
            },
        )
        ga["count"] += 1
        ga["norm2_a2"] += norm2_u
        ga["norm2_a4"] += norm2_v
        ga["inner"] += inner_uv
        ga["cos_vals"].append(cos_uv)
        ga["max_kappa_add_linear"] = max(ga["max_kappa_add_linear"], kappa_add_lin)
        ga["max_kappa_add_ortho"] = max(ga["max_kappa_add_ortho"], kappa_add_orth)

    g_norm_a2 = math.sqrt(max(0.0, sum_norm2_a2))
    g_norm_a4 = math.sqrt(max(0.0, sum_norm2_a4))
    g_norm_a4_perp = math.sqrt(max(0.0, sum_norm2_a4_perp))
    g_cos = max(-1.0, min(1.0, sum_inner / (g_norm_a2 * g_norm_a4))) if (g_norm_a2 > 0.0 and g_norm_a4 > 0.0) else 0.0
    g_proj_coeff = (sum_inner / sum_norm2_a2) if sum_norm2_a2 > eps_sq else 0.0
    g_norm_lin_ref = math.sqrt(max(0.0, sum_norm2_lin_ref))
    g_norm_orth_ref = math.sqrt(max(0.0, sum_norm2_orth_ref))
    g_kappa_add_lin = ((ref_alpha * g_norm_a2 + ref_beta * g_norm_a4) / (g_norm_lin_ref + eps_norm)) if g_norm_lin_ref > eps_norm else 1.0
    g_kappa_add_orth = ((ref_alpha * g_norm_a2 + ref_beta * g_norm_a4_perp) / (g_norm_orth_ref + eps_norm)) if g_norm_orth_ref > eps_norm else 1.0
    g_kappa_orth_proj = (g_norm_a4 / (g_norm_a4_perp + eps_norm)) if g_norm_a4_perp > eps_norm else (1.0 if g_norm_a4 <= eps_norm else None)
    mean_rms_a2 = sum(rms_a2_list) / float(len(rms_a2_list))
    mean_rms_a4 = sum(rms_a4_list) / float(len(rms_a4_list))
    rms_ratio = (mean_rms_a2 / mean_rms_a4) if mean_rms_a4 > 0.0 else 0.0

    by_group: dict[str, dict[str, Any]] = {}
    for grp, ga in sorted(group_acc.items()):
        gn2 = math.sqrt(max(0.0, ga["norm2_a2"]))
        gn4 = math.sqrt(max(0.0, ga["norm2_a4"]))
        gcos = max(-1.0, min(1.0, ga["inner"] / (gn2 * gn4))) if (gn2 > 0.0 and gn4 > 0.0) else 0.0
        cvs = sorted(ga["cos_vals"])
        by_group[grp] = {
            "module_count": int(ga["count"]),
            "group_norm_a2": _r(gn2, 8),
            "group_norm_a4": _r(gn4, 8),
            "group_cos_a2_a4": _r(gcos, 8),
            "mean_module_cos": _r(sum(cvs) / float(len(cvs)), 8),
            "min_module_cos": _r(cvs[0], 8),
            "max_module_cos": _r(cvs[-1], 8),
            "max_kappa_add_linear_020_200": _r(float(ga["max_kappa_add_linear"]), 8),
            "max_kappa_add_ortho_020_200": _r(float(ga["max_kappa_add_ortho"]), 8),
        }

    sorted_cos = sorted(cos_list)
    summary = {
        "inner_product_metric": metric_name,
        "g_dual_used": bool(use_g_metric),
        "module_count": len(mod_names),
        "global_norm_a2": _r(g_norm_a2, 8),
        "global_norm_a4": _r(g_norm_a4, 8),
        "global_norm_a4_perp": _r(g_norm_a4_perp, 8),
        "global_inner_a2_a4": _r(sum_inner, 10),
        "global_cos_a2_a4": _r(g_cos, 8),
        "global_proj_coeff": _no_neg_zero(g_proj_coeff),
        "global_proj_ratio_abs": _r(abs(g_cos), 8),
        "global_a4_perp_energy_retained_pct": _r(100.0 * (sum_norm2_a4_perp / sum_norm2_a4), 4) if sum_norm2_a4 > eps_sq else 100.0,
        "global_orth_inner_residual_abs": _no_neg_zero(abs(sum_orth_inner)),
        "max_module_orth_rel_residual": _no_neg_zero(max_orth_rel_err),
        "mean_rms_a2": _r(mean_rms_a2, 10),
        "mean_rms_a4": _r(mean_rms_a4, 10),
        "rms_ratio_a2_over_a4": _r(rms_ratio, 6),
        "fisher_energy_ratio_a2_over_a4": _r(rms_ratio * rms_ratio, 6),
        "global_norm_ratio_a2_over_a4": _r(g_norm_a2 / g_norm_a4, 6) if g_norm_a4 > 0.0 else 0.0,
        "global_kappa_add_linear_020_200": _r(g_kappa_add_lin, 8),
        "global_kappa_add_ortho_020_200": _r(g_kappa_add_orth, 8),
        "global_a4_over_a4_perp_ratio": _r(g_kappa_orth_proj, 8) if g_kappa_orth_proj is not None else None,
        "module_cos_min": _r(sorted_cos[0], 8),
        "module_cos_median": _r(sorted_cos[len(sorted_cos) // 2], 8),
        "module_cos_max": _r(sorted_cos[-1], 8),
        "neg_cos_module_count": sum(1 for c in cos_list if c < 0.0),
        "pos_cos_module_count": sum(1 for c in cos_list if c > 0.0),
        "by_group": by_group,
        "geometry_wall_s": _r(time.monotonic() - t0, 3),
    }
    return {
        "schema": "sgq4_v2b1_braid_geometry.v1",
        "study_id": STUDY_ID_V2B1,
        "summary": summary,
        "per_module": per_module,
    }


def merge_braid_adapters_into_safetensors_dir(
    *,
    base_snapshot_dir: Path,
    state_a2: dict[str, Any],
    meta_a2: dict[str, dict[str, Any]],
    state_a4: dict[str, Any],
    meta_a4: dict[str, dict[str, Any]],
    alpha: float,
    beta: float,
    orthogonalize: bool,
    geometry: dict[str, Any],
    output_dir: Path,
) -> dict[str, Any]:
    """Delta-merge theta_0 + alpha*dW_A2 + beta*dW_A4 (or dW_A4^perp) into ONLY the 8 LoRA shards in float64->BF16."""
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

    t0 = time.monotonic()
    require_ok(is_strict_finite_number(alpha) and is_strict_finite_number(beta), "ERR_BRAID_COEFF", "alpha/beta must be finite")
    idx_path = base_snapshot_dir / "model.safetensors.index.json"
    require_ok(idx_path.exists(), "ERR_BRAID_INDEX_MISSING", f"Missing {idx_path}")
    idx_doc = loads_strict_json(idx_path.resolve().read_text(encoding="utf-8"))
    weight_map = idx_doc.get("weight_map")
    require_ok(type(weight_map) is dict and len(weight_map) > 0, "ERR_BRAID_BAD_INDEX", "Invalid weight_map")
    require_ok(set(meta_a2.keys()) == set(meta_a4.keys()) and len(meta_a2) > 0, "ERR_BRAID_META_MISMATCH", "Mismatched adapter modules")

    per_mod_geom = dict(geometry.get("per_module", {}))
    shard_to_mods: dict[str, list[tuple[str, str]]] = {}
    for mod_name in sorted(meta_a2.keys()):
        require_ok(
            ".ple." not in mod_name and "ple_embedding" not in mod_name,
            "ERR_BRAID_PLE_FORBIDDEN",
            f"Refusing to merge braid delta into forbidden PLE module {mod_name!r}",
        )
        wkey = f"{mod_name}.weight"
        require_ok(wkey in weight_map, "ERR_BRAID_WKEY_MISSING", f"Weight key {wkey!r} not in model.safetensors.index.json")
        if orthogonalize:
            require_ok(mod_name in per_mod_geom, "ERR_BRAID_GEOM_MISSING", f"Missing geometry entry for {mod_name!r}")
        shard_to_mods.setdefault(str(weight_map[wkey]), []).append((mod_name, wkey))

    if output_dir.exists():
        shutil.rmtree(output_dir, ignore_errors=True)
    output_dir.mkdir(parents=True, exist_ok=True)

    all_shards = sorted(set(str(v) for v in weight_map.values()))
    touched_shards = sorted(shard_to_mods.keys())
    untouched_shards = sorted(set(all_shards) - set(touched_shards))

    for entry in sorted(base_snapshot_dir.iterdir()):
        if entry.name.startswith(".") or entry.name in touched_shards:
            continue
        resolved = entry.resolve()
        if resolved.is_file():
            os.symlink(str(resolved), str(output_dir / entry.name))

    for sh_name in untouched_shards:
        require_ok((output_dir / sh_name).exists(), "ERR_BRAID_UNTOUCHED_MISSING", f"Untouched shard {sh_name!r} missing")

    merged_tensors = 0
    ple_shards_modified = 0
    ple_tensors_verified_bit_exact = 0
    max_abs_delta = 0.0
    rms_deltas: list[float] = []
    max_dense_orth_rel_err = 0.0
    a_f = float(alpha)
    b_f = float(beta)

    def _tensor_raw_sha256(t: Any) -> str:
        return sha256_bytes(t.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes())

    for sh_name in touched_shards:
        src_shard = (base_snapshot_dir / sh_name).resolve()
        require_ok(src_shard.is_file(), "ERR_BRAID_SHARD_MISSING", f"Missing touched shard {src_shard}")
        tensors = st_load_file(str(src_shard), device="cpu")
        # Cryptographically hash any co-packed PLE tensors pre-merge to prove bit-exact invariance!
        ple_pre_shas = {
            str(tk): _tensor_raw_sha256(tensors[tk])
            for tk in sorted(tensors.keys())
            if ".ple." in str(tk) or "ple_embedding" in str(tk)
        }
        for mod_name, wkey in shard_to_mods[sh_name]:
            require_ok(wkey in tensors, "ERR_BRAID_SHARD_KEY_MISSING", f"{wkey!r} missing inside {sh_name!r}")
            require_ok(
                wkey not in ple_pre_shas,
                "ERR_BRAID_PLE_FORBIDDEN",
                f"Refusing to overwrite PLE tensor {wkey!r} inside {sh_name!r}",
            )
            w_base = tensors[wkey]
            a2_a = state_a2[f"{mod_name}.lora_a"].detach().cpu().to(torch.float64)
            a2_b = state_a2[f"{mod_name}.lora_b"].detach().cpu().to(torch.float64)
            s2 = float(meta_a2[mod_name]["scale"])
            a4_a = state_a4[f"{mod_name}.lora_a"].detach().cpu().to(torch.float64)
            a4_b = state_a4[f"{mod_name}.lora_b"].detach().cpu().to(torch.float64)
            s4 = float(meta_a4[mod_name]["scale"])

            u_mat = (a2_b @ a2_a) * s2
            v_mat = (a4_b @ a4_a) * s4
            if orthogonalize:
                c_m = float(per_mod_geom[mod_name]["proj_coeff"])
                u_norm2 = float((u_mat * u_mat).sum().item())
                v_norm = float(torch.linalg.norm(v_mat).item())
                if u_norm2 > V2B1_ORTH_EPS_SQ and v_norm > V2B1_ORTH_EPS_NORM:
                    uv_dense = float((v_mat * u_mat).sum().item())
                    rel_err = abs(uv_dense - c_m * u_norm2) / (math.sqrt(u_norm2) * v_norm)
                    max_dense_orth_rel_err = max(max_dense_orth_rel_err, rel_err)
                    require_ok(rel_err <= 1e-9, "ERR_BRAID_ORTH_RESIDUAL", f"Dense orth residual {rel_err:.3e} on {mod_name!r}")
                # Lean memory accumulation: alpha*U + beta*(V - c*U) == (alpha - beta*c)*U + beta*V
                u_mat.mul_(a_f - b_f * c_m)
                u_mat.add_(v_mat, alpha=b_f)
            else:
                u_mat.mul_(a_f)
                u_mat.add_(v_mat, alpha=b_f)
            del v_mat

            require_ok(tuple(u_mat.shape) == tuple(w_base.shape), "ERR_BRAID_SHAPE_MISMATCH", f"Shape mismatch on {wkey!r}")
            require_ok(bool(torch.isfinite(u_mat).all().item()), "ERR_BRAID_NONFINITE_DELTA", f"Non-finite delta on {wkey!r}")
            max_abs_delta = max(max_abs_delta, float(u_mat.abs().max().item()))
            rms_deltas.append(float(torch.sqrt(torch.mean(u_mat * u_mat)).item()))

            u_mat.add_(w_base.to(torch.float64))
            w_merged = u_mat.to(dtype=w_base.dtype).contiguous()
            del u_mat
            require_ok(bool(torch.isfinite(w_merged).all().item()), "ERR_BRAID_NONFINITE_WEIGHT", f"Non-finite merged weight on {wkey!r}")
            tensors[wkey] = w_merged
            merged_tensors += 1
        # Verify every co-packed PLE tensor in this shard is bit-exact unchanged pre vs post!
        shard_ple_changed = False
        for tk, pre_sha in ple_pre_shas.items():
            post_sha = _tensor_raw_sha256(tensors[tk])
            if post_sha != pre_sha:
                shard_ple_changed = True
            else:
                ple_tensors_verified_bit_exact += 1
        if shard_ple_changed:
            ple_shards_modified += 1
        require_ok(
            ple_shards_modified == 0,
            "ERR_BRAID_PLE_MUTATED",
            f"Co-packed PLE tensor hash changed inside rewritten shard {sh_name!r}",
        )
        st_save_file(tensors, str(output_dir / sh_name), metadata={"format": "pt"})
        del tensors
        gc.collect()

    require_ok(merged_tensors == len(meta_a2), "ERR_BRAID_MERGE_INCOMPLETE", f"Expected {len(meta_a2)} merged tensors, got {merged_tensors}")
    mean_rms = sum(rms_deltas) / float(len(rms_deltas)) if rms_deltas else 0.0
    return {
        "schema": "sgq4_v2b1_merge_report.v1",
        "alpha": a_f,
        "beta": b_f,
        "orthogonalize": bool(orthogonalize),
        "output_dir": str(output_dir),
        "total_shards": len(all_shards),
        "touched_shards_rewritten": len(touched_shards),
        "untouched_shards_symlinked": len(untouched_shards),
        "touched_shard_names": touched_shards,
        "merged_lora_tensors": merged_tensors,
        "ple_shards_modified": ple_shards_modified,
        "ple_tensors_verified_bit_exact": ple_tensors_verified_bit_exact,
        "max_abs_delta": _r(max_abs_delta, 8),
        "mean_rms_delta": _r(mean_rms, 8),
        "max_dense_orth_rel_residual": _no_neg_zero(max_dense_orth_rel_err),
        "merge_wall_s": _r(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 3. Shared Read-Only `.olean` Prefix Cache View (Full Contract Parity!)
# ---------------------------------------------------------------------------


def export_prefix_cache_manifest(prefix_cache: SharedOleanPrefixCache) -> dict[str, Any]:
    """Serialize a sealed SharedOleanPrefixCache for zero-copy read-only use in spawn subprocesses."""
    require_ok(prefix_cache.is_sealed, "ERR_V2B1_PFX_NOT_SEALED", "Prefix cache must be sealed before export")
    ser_entries: dict[str, dict[str, Any]] = {}
    for pfx_sha, ent in prefix_cache._entries.items():
        ser_entries[str(pfx_sha)] = {
            "module_name": str(ent["module_name"]),
            "scope_footer": str(ent["scope_footer"]),
            "namespace_signature": list(ent["namespace_signature"]),
            "cache_dir": str(ent["cache_dir"]),
            "prefix_sha256": str(ent["prefix_sha256"]),
            "chained": bool(ent["chained"]),
            "chain_root": str(ent["chain_root"]),
        }
    return {
        "schema": "sgq4_v2b1_ro_prefix_cache_manifest.v1",
        "axiom_mode": str(prefix_cache.axiom_mode),
        "cache_dir": str(prefix_cache.cache_dir),
        "entries": ser_entries,
        "stats": prefix_cache.stats(),
    }


class ReadOnlyOleanPrefixCacheView:
    """Read-only view matching SharedOleanPrefixCache's full runtime interface across spawn subprocesses."""

    axiom_mode: str = "pure_init"

    def __init__(
        self,
        *,
        axiom_mode: str,
        cache_dir: Path,
        entries: dict[str, dict[str, Any]],
        stats: dict[str, Any] | None = None,
    ) -> None:
        self.axiom_mode = str(axiom_mode)
        self._cache_dir = Path(cache_dir)
        self._entries: dict[str, dict[str, Any]] = {}
        for pfx_sha, ent in entries.items():
            rec = dict(ent)
            rec["namespace_signature"] = tuple(str(x) for x in ent.get("namespace_signature", []))
            self._entries[str(pfx_sha)] = rec
        self._sealed = self._cache_dir.is_dir()
        self._closed = False
        self._stats: dict[str, Any] = dict(stats or {"axiom_mode": self.axiom_mode, "sealed_readonly": self._sealed})

    @classmethod
    def from_manifest(cls, manifest: dict[str, Any]) -> "ReadOnlyOleanPrefixCacheView":
        return cls(
            axiom_mode=str(manifest["axiom_mode"]),
            cache_dir=Path(str(manifest["cache_dir"])),
            entries=dict(manifest.get("entries", {})),
            stats=dict(manifest.get("stats", {})),
        )

    @property
    def cache_dir(self) -> Path:
        return self._cache_dir

    @property
    def is_sealed(self) -> bool:
        return self._sealed and (not self._closed)

    def __enter__(self) -> "ReadOnlyOleanPrefixCacheView":
        return self

    def __exit__(self, _exc_type: Any, _exc: Any, _tb: Any) -> None:
        self.cleanup()

    def lookup(self, context_prefix: str, *, axiom_mode: str) -> dict[str, Any] | None:
        if (not self.is_sealed) or axiom_mode != self.axiom_mode:
            return None
        pfx_sha = sha256_text(context_prefix)
        entry = self._entries.get(pfx_sha)
        if entry is None:
            return None
        olean_file = self._cache_dir / f"{entry['module_name']}.olean"
        if not olean_file.is_file():
            return None
        return dict(entry)

    def stats(self) -> dict[str, Any]:
        return dict(self._stats)

    def cleanup(self) -> None:
        # Read-only view NEVER deletes the parent-owned cache directory!
        self._closed = True


# ---------------------------------------------------------------------------
# 4. Arm Summaries, Winner Tie-Break, 4-Baseline Paired Stats, & KG-V2B1 Gates
# ---------------------------------------------------------------------------


def build_pass8_eval_from_verdicts(
    *,
    paired_test_records: list[dict[str, Any]],
    candidates_flat: list[str],
    verdicts_flat: list[dict[str, Any]],
    k_attempts: int,
    gen_deadline_truncated: bool = False,
) -> dict[str, Any]:
    """Assemble exact Stage-0/1/1B/V2-compatible `sgq4_verified_passk_rollouts.v1` record list from flat verdicts."""
    require_ok(
        len(candidates_flat) == len(verdicts_flat),
        "ERR_V2B1_VERDICT_LEN",
        f"candidates ({len(candidates_flat)}) != verdicts ({len(verdicts_flat)})",
    )
    if not gen_deadline_truncated:
        require_ok(
            len(candidates_flat) % int(k_attempts) == 0,
            "ERR_V2B1_CAND_MOD_K",
            f"Non-truncated candidates_flat len ({len(candidates_flat)}) must be divisible by k_attempts ({int(k_attempts)})",
        )
    complete_problems = len(candidates_flat) // int(k_attempts)
    require_ok(complete_problems <= len(paired_test_records), "ERR_V2B1_VERDICT_OVERFLOW", "Too many candidates")

    rollout_rows: list[dict[str, Any]] = []
    pass1_solved = 0
    passk_solved = 0
    axiom_violations = 0
    prefix_cache_hits = 0
    deadline_truncated = bool(gen_deadline_truncated or (complete_problems < len(paired_test_records)))

    for prob_i in range(complete_problems):
        rec = paired_test_records[prob_i]
        base_off = prob_i * int(k_attempts)
        cands_i = candidates_flat[base_off : base_off + int(k_attempts)]
        vers_i = verdicts_flat[base_off : base_off + int(k_attempts)]
        if any(str(v.get("error_code", "")) == "ERR_BATCH_DEADLINE_EXCEEDED" for v in vers_i):
            deadline_truncated = True
            break

        attempt_verdicts: list[dict[str, Any]] = []
        verified_proofs: list[str] = []
        solved_count = 0
        for att_0, (cand, ver) in enumerate(zip(cands_i, vers_i, strict=True)):
            if ver.get("prefix_cache_hit") is True:
                prefix_cache_hits += 1
            if ver.get("lean_compile_ok") is True and ver.get("axiom_ok") is False:
                axiom_violations += 1
            is_verified = bool(ver.get("verified") is True and ver.get("leanchecker_fresh_ok") is True)
            if is_verified:
                solved_count += 1
                verified_proofs.append(cand)
            attempt_verdicts.append(
                {
                    "attempt": att_0 + 1,
                    "verified": bool(ver.get("verified", False)),
                    "error_code": str(ver.get("error_code", "")),
                    "reward_bp": int(ver.get("reward_bp", 0)),
                    "lean_compile_ok": bool(ver.get("lean_compile_ok", False)),
                    "axiom_ok": bool(ver.get("axiom_ok", False)),
                    "leanchecker_fresh_ok": bool(ver.get("leanchecker_fresh_ok", False)),
                    "axioms_used": list(ver.get("axioms_used", [])),
                }
            )

        p1_ok = bool(attempt_verdicts[0]["verified"] is True and attempt_verdicts[0]["leanchecker_fresh_ok"] is True)
        pk_ok = solved_count > 0
        if p1_ok:
            pass1_solved += 1
        if pk_ok:
            passk_solved += 1
        rollout_rows.append(
            {
                "record_id": str(rec["record_id"]),
                "theorem_name": str(rec["theorem_name"]),
                "qualified_name": str(rec["qualified_name"]),
                "statement_signature": str(rec["statement_signature"]),
                "module_family": str(rec.get("module_family", rec.get("module", "unknown"))),
                "attempts": int(k_attempts),
                "pass_at_1": p1_ok,
                "pass_at_k": pk_ok,
                "solved_count": solved_count,
                "verified_proofs": verified_proofs,
                "attempt_verdicts": attempt_verdicts,
            }
        )

    eval_n = len(rollout_rows)
    if eval_n < len(paired_test_records):
        deadline_truncated = True
    return {
        "schema": "sgq4_verified_passk_rollouts.v1",
        "attempts_per_problem": int(k_attempts),
        "evaluated_count": eval_n,
        "pass1_solved": pass1_solved,
        "pass1_bp": int(round(10000.0 * float(pass1_solved) / float(eval_n))) if eval_n > 0 else 0,
        "passk_solved": passk_solved,
        "passk_bp": int(round(10000.0 * float(passk_solved) / float(eval_n))) if eval_n > 0 else 0,
        "axiom_violations": axiom_violations,
        "leanchecker_fresh_required": True,
        "prefix_cache_hits": prefix_cache_hits,
        "deadline_truncated": deadline_truncated,
        "records": rollout_rows,
    }


def compute_arm_summary(
    *,
    arm_spec: dict[str, Any],
    pass8_eval: dict[str, Any],
    repair3_eval: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Compute exact Pass@1/Pass@8/diversity/tamper/conditional-rate (+ repair3/Union) summary for one braid arm."""
    recs = list(pass8_eval.get("records", []))
    n = len(recs)
    div = compute_v2_diversity_metrics(recs)
    ec_counts: Counter[str] = Counter()
    hist: Counter[int] = Counter()
    for r in recs:
        hist[int(r.get("solved_count", 0))] += 1
        for av in r.get("attempt_verdicts", []):
            ec_counts[str(av.get("error_code", "") or "")] += 1

    k_att = int(pass8_eval.get("attempts_per_problem", STAGE0_PASSK_ATTEMPTS))
    total_attempts = n * k_att
    accepted_attempts = int(div["accepted_proofs_total"])
    tampered = int(div["tampered_errors"])
    sorry_cnt = int(div["banned_sorry_errors"])
    non_tampered = max(0, total_attempts - tampered)
    cond_nontamp_pct = _r(100.0 * float(accepted_attempts) / float(non_tampered), 2) if non_tampered > 0 else 0.0

    p1_cnt = sum(1 for r in recs if bool(r.get("pass_at_1")))
    p8_cnt = sum(1 for r in recs if bool(r.get("pass_at_k")))

    summary: dict[str, Any] = {
        "arm_id": str(arm_spec["arm_id"]),
        "label": str(arm_spec["label"]),
        "alpha": float(arm_spec["alpha"]),
        "beta": float(arm_spec["beta"]),
        "orthogonalize": bool(arm_spec["orthogonalize"]),
        "evaluated_n": n,
        "pass8_deadline_truncated": bool(pass8_eval.get("deadline_truncated", False)),
        "pass1_count": p1_cnt,
        "pass1_pct": _r(100.0 * float(p1_cnt) / float(n), 2) if n > 0 else 0.0,
        "pass8_count": p8_cnt,
        "pass8_pct": _r(100.0 * float(p8_cnt) / float(n), 2) if n > 0 else 0.0,
        "total_attempts": total_attempts,
        "accepted_attempts": accepted_attempts,
        "tampered_attempts": tampered,
        "sorry_attempts": sorry_cnt,
        "non_tampered_attempts": non_tampered,
        "conditional_non_tampered_solve_pct": cond_nontamp_pct,
        "single_mode_pct": _no_neg_zero(float(div["single_mode_collapse_pct"])),
        "single_mode_num": int(div["single_mode_collapse_count"]),
        "single_mode_den": int(div["multi_solved_ge2_count"]),
        "single_mode_ast_pct": _no_neg_zero(float(div["single_mode_ast_pct"])),
        "distinct_proofs": int(div["distinct_accepted_proofs"]),
        "distinct_ast_proofs": int(div["distinct_accepted_ast_proofs"]),
        "unique_over_accepted_pct": _no_neg_zero(float(div["uniq_over_accepted_pct"])),
        "accepted_axiom_violations": int(div["accepted_axiom_violations"]),
        "rejected_axiom_violations": int(div["rejected_disallowed_axiom_errors"]),
        "accepted_tamper_or_sorry_violations": int(div["accepted_tamper_or_sorry_violations"]),
        "histogram_0_to_8": {str(k): int(hist.get(k, 0)) for k in range(9)},
        "zero_of_8_count": int(div["bucket_0_of_8"]),
        "frontier_1_to_6_count": int(div["bucket_1_to_6_of_8"]),
        "seven_eight_of_8_count": int(div["bucket_7_to_8_of_8"]),
        "error_code_counts": dict(sorted(ec_counts.items())),
        "repair3_evaluated": False,
        "repair3_deadline_truncated": None,
        "zero_shot_count": None,
        "zero_shot_pct": None,
        "repair3_count": None,
        "repair3_pct": None,
        "union_count": None,
        "union_pct": None,
        "repair_only_wins": None,
    }

    if repair3_eval is not None:
        traces = list(repair3_eval.get("traces", []))
        rep_trunc = bool(repair3_eval.get("deadline_truncated", False)) or len(traces) != n
        summary["repair3_evaluated"] = (len(traces) == n and n > 0 and not rep_trunc)
        summary["repair3_deadline_truncated"] = rep_trunc
        if len(traces) == n and n > 0:
            zs_vec = [bool(tr.get("solved_turn") == 1) for tr in traces]
            rep_vec = [bool(tr.get("solved") is True) for tr in traces]
            p8_vec = [bool(r.get("pass_at_k")) for r in recs]
            union_vec = [p or r for p, r in zip(p8_vec, rep_vec, strict=True)]
            zs_c = sum(1 for x in zs_vec if x)
            rep_c = sum(1 for x in rep_vec if x)
            uni_c = sum(1 for x in union_vec if x)
            summary["zero_shot_count"] = zs_c
            summary["zero_shot_pct"] = _r(100.0 * float(zs_c) / float(n), 2)
            summary["repair3_count"] = rep_c
            summary["repair3_pct"] = _r(100.0 * float(rep_c) / float(n), 2)
            summary["union_count"] = uni_c
            summary["union_pct"] = _r(100.0 * float(uni_c) / float(n), 2)
            summary["repair_only_wins"] = sum(1 for p, r in zip(p8_vec, rep_vec, strict=True) if (not p) and r)
    return summary


def compute_arm_rank_tuple(arm_summary: dict[str, Any], arm_order_idx: int) -> list[float]:
    """Preregistered deterministic winner tie-break key (higher is better; 0 -0.0)."""
    sound_and_complete = 1.0 if (
        int(arm_summary["accepted_axiom_violations"]) == 0
        and int(arm_summary["accepted_tamper_or_sorry_violations"]) == 0
        and not bool(arm_summary["pass8_deadline_truncated"])
    ) else 0.0
    return [
        _no_neg_zero(sound_and_complete),
        _no_neg_zero(float(arm_summary["pass8_count"])),
        _no_neg_zero(float(arm_summary["pass1_count"])),
        _no_neg_zero(-float(arm_summary["tampered_attempts"])),
        _no_neg_zero(-float(arm_summary["single_mode_pct"])),
        _no_neg_zero(float(arm_summary["distinct_proofs"])),
        _no_neg_zero(-float(arm_order_idx)),
    ]


def extract_aligned_4arm_baseline_vectors(
    record_ids: list[str],
    *,
    prereg_v2b1: dict[str, Any],
    stage0_rollout_doc: dict[str, Any],
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Cryptographically load & verify A0, A2, A3B, A4 paired solved vectors + A0 1/8 tail IDs."""
    sealed_art = dict(prereg_v2b1.get("sealed_baseline_artifacts", {}))

    def _load_verified(file_key: str, sha_key: str) -> tuple[dict[str, Any], str]:
        rel_f = str(sealed_art.get(file_key, ""))
        exp_sha = str(sealed_art.get(sha_key, ""))
        require_ok(bool(rel_f) and HEX64_RE.match(exp_sha) is not None, "ERR_V2B1_BASE_PREREG", f"Missing {file_key}/{sha_key}")
        art_p = study_dir / rel_f
        require_ok(art_p.is_file(), "ERR_V2B1_BASE_FILE", f"Missing sealed baseline file {rel_f}")
        raw = read_regular_bytes(art_p, allow_private_0600=True)
        act_sha = sha256_bytes(raw)
        require_ok(act_sha == exp_sha, "ERR_V2B1_BASE_SHA", f"SHA mismatch for {rel_f}: {act_sha[:16]} != {exp_sha[:16]}")
        return loads_strict_json(raw.decode("utf-8")), act_sha

    s0_live, s0_sha = _load_verified("a0_stage0_live_file", "a0_stage0_live_sha256")
    s1_live, s1_sha = _load_verified("a2_stage1_live_file", "a2_stage1_live_sha256")
    s1b_live, s1b_sha = _load_verified("a3b_stage1b_live_file", "a3b_stage1b_live_sha256")
    v2_live, v2_sha = _load_verified("a4_v2_live_file", "a4_v2_live_sha256")

    def _from_eval(p8_recs: list[dict[str, Any]], rep_traces: list[dict[str, Any]], arm_key: str) -> tuple[dict[str, list[bool]], list[str]]:
        require_ok(len(p8_recs) == len(record_ids) and len(rep_traces) == len(record_ids), "ERR_V2B1_ALIGN_LEN", f"{arm_key} len mismatch")
        for r, tr, rid in zip(p8_recs, rep_traces, record_ids, strict=True):
            require_ok(str(r["record_id"]) == rid, "ERR_V2B1_ALIGN_ID", f"{arm_key} record_id mismatch: {r['record_id']} != {rid}")
            require_ok(str(tr.get("theorem_name")) == str(r.get("theorem_name")), "ERR_V2B1_ALIGN_NAME", f"{arm_key} theorem_name mismatch")
        p1 = [bool(r["pass_at_1"]) for r in p8_recs]
        p8 = [bool(r["pass_at_k"]) for r in p8_recs]
        zs = [bool(tr.get("solved_turn") == 1) for tr in rep_traces]
        rep = [bool(tr.get("solved") is True) for tr in rep_traces]
        uni = [a or b for a, b in zip(p8, rep, strict=True)]
        tail1 = [str(r["record_id"]) for r in p8_recs if int(r.get("solved_count", 0)) == 1]

        exp = SEALED_BASELINES_4ARM_N200[arm_key]
        require_ok(
            sum(1 for x in p1 if x) == int(exp["pass1_count"])
            and sum(1 for x in zs if x) == int(exp["zero_shot_count"])
            and sum(1 for x in rep if x) == int(exp["repair3_count"])
            and sum(1 for x in p8 if x) == int(exp["pass8_count"])
            and sum(1 for x in uni if x) == int(exp["union_count"]),
            "ERR_V2B1_SEALED_COUNT",
            f"{arm_key} counts mismatch SEALED_BASELINES_4ARM_N200",
        )
        return {"pass1": p1, "pass8": p8, "zero_shot": zs, "repair3": rep, "union": uni}, tail1

    a0_vecs, a0_tail = _from_eval(list(s0_live["stage_result"]["test_pass8_eval"]["records"]), list(s0_live["stage_result"]["traces"]), "A0_base")
    a2_vecs, _ = _from_eval(list(s1_live["stage_result"]["stage1_pass8_eval"]["records"]), list(s1_live["stage_result"]["stage1_repair3_eval"]["traces"]), "A2_plain_sft")
    a3b_vecs, _ = _from_eval(list(s1b_live["stage_result"]["stage1_pass8_eval"]["records"]), list(s1b_live["stage_result"]["stage1_repair3_eval"]["traces"]), "A3B_sop25_sft")
    a4_vecs, _ = _from_eval(list(v2_live["stage_result"]["a4_pass8_eval"]["records"]), list(v2_live["stage_result"]["a4_repair3_eval"]["traces"]), "A4_base_rlvr")

    tb = stage0_rollout_doc["test_eval_baseline"]
    require_ok(
        a0_vecs["pass8"] == [bool(x) for x in tb["a0_pass8_solved"]]
        and a0_vecs["repair3"] == [bool(x) for x in tb["a1_repair3_solved"]],
        "ERR_V2B1_S0_CROSSCHECK",
        "A0 vectors disagree with stage0_verified_pass8_rollouts.json",
    )
    require_ok(len(a0_tail) == 20, "ERR_V2B1_TAIL_COUNT", f"Expected 20 Stage-0 1/8 tail IDs, got {len(a0_tail)}")
    return {
        "a0": a0_vecs,
        "a2": a2_vecs,
        "a3b": a3b_vecs,
        "a4": a4_vecs,
        "a0_tail_1_of_8_record_ids": a0_tail,
        "verified_artifact_shas": {"a0": s0_sha, "a2": s1_sha, "a3b": s1b_sha, "a4": v2_sha},
    }


def evaluate_braid_arm_paired_stats(
    *,
    arm_id: str,
    pass8_records: list[dict[str, Any]],
    repair_traces: list[dict[str, Any]] | None,
    baseline_vectors: dict[str, Any],
    bootstrap_reps: int = 2000,
    seed: int = 20261207,
) -> dict[str, Any]:
    """Compute exact 2-sided McNemar + 2,000-rep paired bootstrap CIs vs A0, A2, A3B, A4 (V2-aligned seed offsets)."""
    n = len(pass8_records)
    require_ok(n > 0, "ERR_V2B1_STATS_EMPTY", f"{arm_id} pass8_records empty")
    cand_p1 = [bool(r.get("pass_at_1")) for r in pass8_records]
    cand_p8 = [bool(r.get("pass_at_k")) for r in pass8_records]
    has_rep = repair_traces is not None and len(repair_traces) == n
    cand_zs = [bool(tr.get("solved_turn") == 1) for tr in repair_traces] if has_rep else None
    cand_rep = [bool(tr.get("solved") is True) for tr in repair_traces] if has_rep else None
    cand_uni = [p or r for p, r in zip(cand_p8, cand_rep, strict=True)] if (has_rep and cand_rep is not None) else None

    def _pair(base: list[bool], cand: list[bool], off: int) -> dict[str, Any]:
        require_ok(len(base) == n and len(cand) == n, "ERR_V2B1_PAIR_LEN", f"Vector length mismatch for {arm_id}")
        mc = compute_exact_mcnemar_test(base, cand)
        ci = _paired_bootstrap_diff_ci(base, cand, n_bootstrap=bootstrap_reps, seed=seed + off)
        b_c = sum(1 for x in base if x)
        c_c = sum(1 for x in cand if x)
        return {
            "baseline_solved": b_c,
            "baseline_pct": _r(100.0 * float(b_c) / float(n), 2),
            "candidate_solved": c_c,
            "candidate_pct": _r(100.0 * float(c_c) / float(n), 2),
            "diff_pp": _r(100.0 * float(c_c - b_c) / float(n), 2),
            "wins": int(mc["n01_treatment_only_wins"]),
            "losses": int(mc["n10_baseline_only_regressions"]),
            "mcnemar_two_sided_p": _no_neg_zero(float(mc["mcnemar_exact_two_sided_p"])),
            "bootstrap_95_ci_pp": [_r(float(ci[0]), 2), _r(float(ci[1]), 2)],
        }

    # Exact V2 seed offsets: pass1=+1, zero_shot=+2, repair3=+3, pass8=+4, union=+5, pass8_vs_a1=+6 (plus 10*base_idx)
    comparisons: dict[str, dict[str, Any]] = {}
    for base_idx, base_key in enumerate(("a0", "a2", "a3b", "a4")):
        bvecs = baseline_vectors[base_key]
        blk: dict[str, Any] = {
            "pass1": _pair(list(bvecs["pass1"]), cand_p1, base_idx * 10 + 1),
            "pass8": _pair(list(bvecs["pass8"]), cand_p8, base_idx * 10 + 4),
        }
        if base_key == "a0":
            blk["pass8_vs_a1_repair3"] = _pair(list(bvecs["repair3"]), cand_p8, 6)
        if has_rep and cand_zs is not None and cand_rep is not None and cand_uni is not None:
            blk["zero_shot"] = _pair(list(bvecs["zero_shot"]), cand_zs, base_idx * 10 + 2)
            blk["repair3"] = _pair(list(bvecs["repair3"]), cand_rep, base_idx * 10 + 3)
            blk["union"] = _pair(list(bvecs["union"]), cand_uni, base_idx * 10 + 5)
        comparisons[f"vs_{base_key}"] = blk

    tail_ids = list(baseline_vectors["a0_tail_1_of_8_record_ids"])
    by_id = {str(r["record_id"]): r for r in pass8_records}
    tail_kept = [rid for rid in tail_ids if rid in by_id and bool(by_id[rid].get("pass_at_k"))]
    fam_buckets: dict[str, dict[str, int]] = {}
    a0_p8 = list(baseline_vectors["a0"]["pass8"])
    a4_p8 = list(baseline_vectors["a4"]["pass8"])
    for idx, rec in enumerate(pass8_records):
        fam = str(rec.get("module_family", rec.get("module", "unknown")))
        fb = fam_buckets.setdefault(fam, {"n": 0, "a0_p8": 0, "a4_p8": 0, "cand_p8": 0, "cand_p1": 0, "cand_rep3": 0})
        fb["n"] += 1
        fb["a0_p8"] += int(a0_p8[idx])
        fb["a4_p8"] += int(a4_p8[idx])
        fb["cand_p8"] += int(cand_p8[idx])
        fb["cand_p1"] += int(cand_p1[idx])
        if cand_rep is not None:
            fb["cand_rep3"] += int(cand_rep[idx])

    return {
        "schema": "sgq4_v2b1_paired_stats.v1",
        "arm_id": arm_id,
        "evaluated_n": n,
        "repair3_included": has_rep,
        "bootstrap_reps": int(bootstrap_reps),
        **comparisons,
        "base_1_of_8_tail_survival": {
            "total_base_1_of_8": len(tail_ids),
            "kept_count": len(tail_kept),
            "kept_pct": _r(100.0 * float(len(tail_kept)) / float(max(1, len(tail_ids))), 2),
        },
        "per_family_breakdown": fam_buckets,
    }


def evaluate_v2b1_kill_gates(
    *,
    arm_summaries: dict[str, dict[str, Any]],
    winner_arm_id: str | None,
    all_4_pass8_complete: bool,
    winner_repair3_complete: bool,
    nvml_all_complete: bool,
    expected_n: int = 200,
    arm_ranking_order: list[str] | None = None,
    stopped_on_oom: bool = False,
) -> dict[str, Any]:
    """Evaluate exact preregistered KG-V2B1 kill gates and Track-2 clean-format braid init eligibility."""
    protocol_complete = bool(all_4_pass8_complete and winner_repair3_complete and (not stopped_on_oom) and winner_arm_id is not None)
    per_arm_gates: dict[str, dict[str, Any]] = {}
    passing_kg_arms: list[str] = []
    passing_track2_init_arms: list[str] = []

    eval_order = list(arm_ranking_order) if arm_ranking_order else sorted(arm_summaries.keys())
    for aid in sorted(arm_summaries.keys()):
        if aid not in eval_order:
            eval_order.append(aid)

    for arm_id in eval_order:
        if arm_id not in arm_summaries:
            continue
        sm = arm_summaries[arm_id]
        n_arm = int(sm["evaluated_n"])
        p8_cnt = int(sm["pass8_count"])
        p1_cnt = int(sm["pass1_count"])
        sm_num = int(sm.get("single_mode_num", 0))
        sm_den = int(sm.get("single_mode_den", 0))
        sm_ok = (sm_num * 1000 <= 300 * sm_den) if sm_den > 0 else (float(sm["single_mode_pct"]) <= 30.0)
        complete_arm = (not bool(sm["pass8_deadline_truncated"])) and n_arm == int(expected_n)
        kg_checks = {
            "arm_pass8_complete": complete_arm,
            "pass8_ge_63_0": n_arm > 0 and (p8_cnt * 1000 >= 630 * n_arm),
            "pass1_ge_37_0": n_arm > 0 and (p1_cnt * 1000 >= 370 * n_arm),
            "single_mode_le_30_0": sm_ok,
            "tampered_le_40": int(sm["tampered_attempts"]) <= 40,
            "accepted_axiom_violations_eq_0": int(sm["accepted_axiom_violations"]) == 0,
            "accepted_tamper_or_sorry_eq_0": int(sm["accepted_tamper_or_sorry_violations"]) == 0,
        }
        arm_kg_pass = all(kg_checks.values())
        t2_checks = {
            "arm_pass8_complete": complete_arm,
            "tampered_le_40": int(sm["tampered_attempts"]) <= 40,
            "single_mode_le_30_0": sm_ok,
            "pass8_ge_a4_59_5": n_arm > 0 and (p8_cnt * 1000 >= 595 * n_arm),
            "accepted_axiom_violations_eq_0": int(sm["accepted_axiom_violations"]) == 0,
            "accepted_tamper_or_sorry_eq_0": int(sm["accepted_tamper_or_sorry_violations"]) == 0,
        }
        arm_t2_pass = all(t2_checks.values())
        if arm_kg_pass:
            passing_kg_arms.append(arm_id)
        if arm_t2_pass:
            passing_track2_init_arms.append(arm_id)
        per_arm_gates[arm_id] = {
            "kg_v2b1_passed": arm_kg_pass,
            "kg_v2b1_checks": kg_checks,
            "track2_clean_format_init_eligible": arm_t2_pass,
            "track2_checks": t2_checks,
        }

    overall_pass = bool(protocol_complete and nvml_all_complete and len(passing_kg_arms) >= 1)
    if not protocol_complete:
        verdict = "FAIL_CLOSED_INCOMPLETE"
    elif not nvml_all_complete:
        verdict = "FAIL_CLOSED_NVML_INCOMPLETE"
    elif overall_pass:
        verdict = "PASS_KG_V2B1"
    else:
        verdict = "FAIL_CLOSED"

    track2_handoff = f"INIT_FROM_CLEAN_FORMAT_BRAID:{passing_track2_init_arms[0]}" if passing_track2_init_arms else "INIT_FROM_RAW_A4_WITH_TAMPER_SHAPING"
    core = {
        "schema": "sgq4_v2b1_kill_gates.v1",
        "study_id": STUDY_ID_V2B1,
        "protocol_complete": protocol_complete,
        "all_4_pass8_complete": bool(all_4_pass8_complete),
        "winner_repair3_complete": bool(winner_repair3_complete),
        "nvml_all_complete": bool(nvml_all_complete),
        "stopped_on_oom": bool(stopped_on_oom),
        "winner_arm_id": winner_arm_id,
        "passing_kg_v2b1_arms": passing_kg_arms,
        "passing_track2_clean_format_init_arms": passing_track2_init_arms,
        "all_kill_gates_passed": overall_pass,
        "verdict": verdict,
        "track2_v2b2_handoff_recommendation": track2_handoff,
        "per_arm": per_arm_gates,
    }
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out


# ---------------------------------------------------------------------------
# 5. Spawn-Isolated vLLM Worker (`pass8_gen` GPU-Only OR `repair3`)
# ---------------------------------------------------------------------------


def _v2b1_vllm_arm_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Spawn-isolated vLLM worker supporting pure GPU `pass8_gen` (exact seed parity) and `repair3`."""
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
    arm_spec = dict(cfg["arm_spec"])
    arm_id = str(arm_spec["arm_id"])
    mode = str(cfg["mode"])
    merged_dir = str(cfg["merged_dir"])
    paired_test_recs = list(cfg["paired_test_records"])
    eval_pol = dict(cfg["eval_policy"])
    deadline_mono = float(cfg["deadline_monotonic"])

    t0 = time.monotonic()
    llm, engram_explicit = _build_vllm_llm(merged_dir)
    load_wall = _r(time.monotonic() - t0, 2)
    print(f"[SGQ4-V2B1][{arm_id}:{mode}][vllm_init] engram_cpu_offload={engram_explicit} load_wall={load_wall}s", flush=True)

    eval_temp = float(eval_pol.get("eval_temperature", 0.7))
    eval_top_p = float(eval_pol.get("eval_top_p", 0.8))
    eval_top_k = int(eval_pol.get("eval_top_k", 20))
    eval_max_toks = int(eval_pol.get("eval_max_tokens", 512))
    seed_base = int(eval_pol.get("eval_seed_base", 20261206))
    k_attempts = int(eval_pol.get("k_attempts", STAGE0_PASSK_ATTEMPTS))
    repair3_seed_offset = int(eval_pol.get("repair3_seed_offset", len(paired_test_recs) * k_attempts))
    tji_jets = int(eval_pol.get("tji_jets", 4))
    max_repair_turns = int(eval_pol.get("max_repair_turns", 3))

    seed_cursor = seed_base if mode == "pass8_gen" else (seed_base + repair3_seed_offset)
    tokens_generated = 0

    try:
        eval_tok = llm.get_tokenizer()

        def _vllm_batch_proposer(prompts: list[str]) -> list[str]:
            nonlocal seed_cursor, tokens_generated
            out_texts: list[str] = []
            for start in range(0, len(prompts), STAGE0_VLLM_BATCH_SIZE):
                sub = prompts[start : start + STAGE0_VLLM_BATCH_SIZE]
                req_inputs: list[Any] = []
                sps: list[Any] = []
                for p_txt in sub:
                    p_ids = _format_qwen4_chat_prompt_ids(eval_tok, p_txt, max_input_tokens=7168)
                    req_inputs.append(TokensPrompt(prompt_token_ids=p_ids) if TokensPrompt is not None else {"prompt_token_ids": p_ids})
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
                    tokens_generated += max(1, len(comp.token_ids))
                    out_texts.append(_extract_candidate_proof(comp.text))
            return out_texts

        candidates_flat: list[str] | None = None
        gen_truncated = False
        repair3_res: dict[str, Any] | None = None

        if mode == "pass8_gen":
            # Build exact same 1,600 TJI prompts & 256-prompt batches as run_pass_at_k_eval_loop
            all_prompts: list[str] = []
            for rec in paired_test_recs:
                tji_spec = build_tji_orthogonal_seed_prompts(rec["statement_signature"], rec["context_prefix"], num_jets=tji_jets)
                for att_idx in range(1, k_attempts + 1):
                    jet = tji_spec["prompts"][(att_idx - 1) % len(tji_spec["prompts"])]
                    all_prompts.append(jet["prompt"])
            candidates_flat = []
            for start in range(0, len(all_prompts), STAGE0_VLLM_BATCH_SIZE):
                if time.monotonic() >= deadline_mono and len(candidates_flat) > 0:
                    gen_truncated = True
                    break
                batch_out = _vllm_batch_proposer(all_prompts[start : start + STAGE0_VLLM_BATCH_SIZE])
                candidates_flat.extend(batch_out)
            if len(candidates_flat) < len(all_prompts):
                gen_truncated = True
            print(
                f"[SGQ4-V2B1][{arm_id}:pass8_gen] generated={len(candidates_flat)}/{len(all_prompts)} "
                f"tokens={tokens_generated} trunc={gen_truncated} wall={time.monotonic() - t0:.1f}s",
                flush=True,
            )

        elif mode == "repair3":
            ro_cache = ReadOnlyOleanPrefixCacheView.from_manifest(dict(cfg["prefix_cache_manifest"]))
            t_r0 = time.monotonic()

            def _on_rep_turn(ts: dict[str, Any]) -> None:
                s_now = sum(1 for x in ts["solved_turns"] if x is not None)
                print(
                    f"[SGQ4-V2B1][{arm_id}:repair3] turn {ts['turns_completed']}/{ts['max_turns']}: "
                    f"solved={s_now}/{len(paired_test_recs)} elapsed={time.monotonic() - t_r0:.1f}s",
                    flush=True,
                )

            repair3_res = run_stage0_baseline_eval_loop(
                paired_test_recs,
                None,
                tji_jets=tji_jets,
                use_costate_allocation=bool(eval_pol.get("use_costate_allocation", True)),
                base_turns_per_problem=max_repair_turns,
                axiom_mode="pure_init",
                use_leanchecker_fresh=True,
                batch_proposer_fn=_vllm_batch_proposer,
                verify_workers=STAGE0_REMOTE_VERIFY_WORKERS,
                deadline_monotonic=deadline_mono,
                prefix_cache=ro_cache,  # type: ignore[arg-type]
                lean_timeout_s=STAGE0_LEAN_TIMEOUT_S,
                leanchecker_timeout_s=STAGE0_LEANCHECKER_TIMEOUT_S,
                on_turn_complete=_on_rep_turn,
            )
        else:
            require_ok(False, "ERR_V2B1_BAD_MODE", f"Unknown subprocess mode {mode!r}")

        out_doc = _sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2b1_subproc_result.v1",
                "arm_id": arm_id,
                "mode": mode,
                "engram_cpu_offload_explicit": engram_explicit,
                "vllm_load_wall_s": load_wall,
                "subproc_wall_s": _r(time.monotonic() - t0, 3),
                "tokens_total": int(tokens_generated),
                "gen_deadline_truncated": gen_truncated,
                "candidates_flat": candidates_flat,
                "repair3_result": repair3_res,
            }
        )
        write_atomic_text_lf(Path(out_json_path), dumps_pretty_json_lf(out_doc))
    finally:
        _cleanup_vllm_engine(llm)


# ---------------------------------------------------------------------------
# 6. Remote H200 Parent Orchestrator (Decoupled GPU Gen + Unified Dedup Verify)
# ---------------------------------------------------------------------------


def _nvml_segment_strict_ok(seg: dict[str, Any] | None, *, min_valid_ratio: float = 0.999) -> bool:
    if not isinstance(seg, dict) or seg.get("telemetry_complete") is not True:
        return False
    samp = int(seg.get("sample_count", 0))
    fail_cnt = int(seg.get("pwr_fail_cnt", samp + 1))
    valid_ratio = float(seg.get("pwr_valid_ratio", 0.0))
    return bool(samp >= 30 and valid_ratio >= float(min_valid_ratio) and fail_cnt <= max(1, samp // 1000))


def execute_v2b1_braid_sweep_remote_h200(
    *,
    plan: dict[str, Any],
    data_dir: Path,
    ckpt_dir: Path,
    t_gpu0: float,
    timeout_s: int,
    commit_ckpt_vol_fn: Callable[[], None],
    subproc_runner: Callable[[str, str], dict[str, Any]] | None = None,
    batch_verifier_fn: Callable[..., tuple[list[dict[str, Any]], bool]] | None = None,
) -> dict[str, Any]:
    """Execute full EXP-SGQ4-V2B-1 4-arm inference-only orthogonal braid sweep on 1x H200."""
    require_ok(
        all(hasattr(ReadOnlyOleanPrefixCacheView, attr) for attr in _RO_PREFIX_IFACE_ATTRS),
        "ERR_V2B1_PFX_VIEW_IFACE",
        "ReadOnlyOleanPrefixCacheView missing SharedOleanPrefixCache interface members",
    )

    prereg = dict(plan["prereg_v2b1"])
    source_cfg = dict(prereg["source_adapters_readonly"])
    ckpt_pol = dict(prereg["checkpoint_policy"])
    eval_pol = dict(prereg["eval_policy"])
    budget_pol = dict(prereg["budget_policy"])
    braid_arms = list(prereg["braid_arms"])
    out_subdir = str(ckpt_pol["output_volume_subdir"])
    validate_v2b1_isolated_output_subdir(out_subdir)

    k_attempts = int(eval_pol.get("k_attempts", STAGE0_PASSK_ATTEMPTS))
    expected_n = int(eval_pol.get("paired_test_pure_init_n", 200))
    out_ckpt_dir = ckpt_dir / out_subdir
    out_ckpt_dir.mkdir(parents=True, exist_ok=True)
    v2b1_fp = str(plan["v2b1_config_fingerprint_sha256"])

    # Step 0: Pre-vLLM Fail-Fast (<= 5s) — Mount-Safe Read, Verify SHAs, & Fail-Closed G_dual Check!
    adapters = load_and_verify_source_adapters_mount_safe(
        ckpt_dir,
        source_cfg,
        fail_on_persisted_g_dual=bool(prereg.get("braid_geometry_and_metric_policy", {}).get("fail_closed_if_g_dual_persisted_unexpectedly", True)),
    )
    state_a2 = adapters["a2"]["state"]
    meta_a2 = adapters["a2"]["modules"]
    state_a4 = adapters["a4"]["state"]
    meta_a4 = adapters["a4"]["modules"]
    print(
        f"[SGQ4-V2B1][preflight] A2={adapters['a2']['weights_sha256'][:12]} A4={adapters['a4']['weights_sha256'][:12]} "
        f"mods={adapters['module_count']} rg={adapters['router_gate_count']} g_dual={adapters['g_dual_files_found']} "
        f"wall={adapters['preflight_wall_s']}s",
        flush=True,
    )

    # Step 1: Exact Per-Module & Global Float64 Braid Geometry Diagnostic
    geometry = compute_braid_geometry(
        state_a2=state_a2,
        meta_a2=meta_a2,
        state_a4=state_a4,
        meta_a4=meta_a4,
        eps_sq=V2B1_ORTH_EPS_SQ,
        eps_norm=V2B1_ORTH_EPS_NORM,
        g_dual_map=None,
        ref_alpha=0.20,
        ref_beta=2.0,
    )
    geometry["g_dual_files_found"] = list(adapters["g_dual_files_found"])
    geometry["a2_weights_sha256"] = adapters["a2"]["weights_sha256"]
    geometry["a4_weights_sha256"] = adapters["a4"]["weights_sha256"]
    write_atomic_text_lf(out_ckpt_dir / "v2b1_braid_geometry.json", dumps_pretty_json_lf(_sanitize_json_neg_zero(geometry)))
    commit_ckpt_vol_fn()
    gs = geometry["summary"]
    print(
        f"[SGQ4-V2B1][geometry] metric={gs['inner_product_metric']} cos(A2,A4)={gs['global_cos_a2_a4']} "
        f"rms_ratio={gs['rms_ratio_a2_over_a4']}x kappa_lin={gs['global_kappa_add_linear_020_200']} "
        f"kappa_orth={gs['global_kappa_add_ortho_020_200']} a4_perp_retained={gs['global_a4_perp_energy_retained_pct']}% "
        f"wall={gs['geometry_wall_s']}s",
        flush=True,
    )

    # Step 2: Prepare HF Base Snapshot Symlink View + Shared RO `.olean` Prefix Cache ONCE in Parent
    tmp_work_dir = Path(tempfile.mkdtemp(prefix="sgq4_v2b1_work_"))
    base_view_dir = tmp_work_dir / "base_hf_view"
    arm_merged_dir = tmp_work_dir / "arm_merged_hf"
    prefix_cache = SharedOleanPrefixCache(axiom_mode="pure_init")

    try:
        if subproc_runner is None:
            hf_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), str(prereg["model_id"]), base_view_dir)
            require_ok(hf_view is not None, "ERR_V2B1_HF_SNAPSHOT_MISSING", f"Warm HF cache missing {prereg['model_id']}")
        else:
            hf_view = base_view_dir
            hf_view.mkdir(parents=True, exist_ok=True)

        mod_sources = load_strict_json_file(data_dir / "module_sources.json")
        test_by_id: dict[str, dict[str, Any]] = {}
        for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines():
            if ln.strip():
                rec = materialize_record(loads_strict_json(ln), mod_sources)
                test_by_id[str(rec["record_id"])] = rec

        tb = plan["stage0_rollout_receipt"]["test_eval_baseline"]
        paired_test_recs: list[dict[str, Any]] = []
        for rid in tb["record_ids"]:
            require_ok(rid in test_by_id, "ERR_V2B1_REC_MISSING", f"Missing paired test_pure_init record_id {rid}")
            paired_test_recs.append(test_by_id[rid])
        require_ok(len(paired_test_recs) == expected_n, "ERR_V2B1_EXPECTED_N", f"Expected {expected_n} test records, got {len(paired_test_recs)}")

        finalize_margin = float(budget_pol.get("finalize_margin_seconds", 45.0))
        rep3_reserve = float(budget_pol.get("winner_repair3_reserve_seconds", 360.0))
        extra_rep3_margin = float(budget_pol.get("extra_arm_repair3_min_margin_seconds", 360.0))
        per_arm_gen_timeout = float(budget_pol.get("per_arm_pass8_gen_timeout_seconds", 480.0))
        rep3_subproc_timeout = float(budget_pol.get("repair3_subproc_timeout_seconds", 540.0))
        nvml_pol = dict(prereg.get("nvml_telemetry_policy", {}))
        nvml_min_ratio = float(nvml_pol.get("valid_sample_ratio_required", 0.999))
        nvml_interval_s = float(nvml_pol.get("sample_interval_s", 0.05))
        nvml_min_samples = int(nvml_pol.get("min_samples_per_segment", 30))

        hard_deadline = t_gpu0 + max(180.0, float(timeout_s) - finalize_margin)
        pass8_and_verify_deadline = max(t_gpu0 + 120.0, hard_deadline - rep3_reserve)

        pfx_stats = prefix_cache.build_from_records(
            paired_test_recs,
            workers=STAGE0_REMOTE_VERIFY_WORKERS if subproc_runner is None else 1,
            lean_timeout_s=max(20.0, float(STAGE0_LEAN_TIMEOUT_S)),
            deadline_monotonic=pass8_and_verify_deadline,
        )
        pfx_manifest = export_prefix_cache_manifest(prefix_cache)
        print(
            f"[SGQ4-V2B1][olean_cache] built {pfx_stats['compiled_ok']}/{pfx_stats['eligible_prefixes']} "
            f"(chained={pfx_stats['compiled_chained']}, wall={pfx_stats['build_wall_s']}s)",
            flush=True,
        )

        ctx = mp.get_context("spawn")
        vram_teardown_checks: list[dict[str, Any]] = []
        all_nvml_segments: list[dict[str, Any]] = []
        arm_nvml_gen: dict[str, dict[str, Any]] = {}
        arm_nvml_rep3: dict[str, dict[str, Any]] = {}
        arm_merge_reports: dict[str, dict[str, Any]] = {}
        raw_pass8_by_arm: dict[str, dict[str, Any]] = {}
        stopped_on_oom = False
        oom_error_detail: str | None = None

        def _run_spawn_phase(
            *,
            arm_spec: dict[str, Any],
            mode: str,
            dl_mono: float,
            join_timeout_s: float,
        ) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
            arm_id = str(arm_spec["arm_id"])
            if subproc_runner is None:
                mrep = merge_braid_adapters_into_safetensors_dir(
                    base_snapshot_dir=hf_view,
                    state_a2=state_a2,
                    meta_a2=meta_a2,
                    state_a4=state_a4,
                    meta_a4=meta_a4,
                    alpha=float(arm_spec["alpha"]),
                    beta=float(arm_spec["beta"]),
                    orthogonalize=bool(arm_spec["orthogonalize"]),
                    geometry=geometry,
                    output_dir=arm_merged_dir,
                )
                require_ok(int(mrep["ple_shards_modified"]) == 0, "ERR_V2B1_PLE_MOD", f"{arm_id} mutated PLE shards")
                print(
                    f"[SGQ4-V2B1][{arm_id}][merge] alpha={arm_spec['alpha']} beta={arm_spec['beta']} "
                    f"orth={arm_spec['orthogonalize']} rewritten={mrep['touched_shards_rewritten']}/{mrep['total_shards']} "
                    f"max_abs={mrep['max_abs_delta']} mean_rms={mrep['mean_rms_delta']} wall={mrep['merge_wall_s']}s",
                    flush=True,
                )
            else:
                mrep = {
                    "schema": "sgq4_v2b1_merge_report.v1",
                    "alpha": float(arm_spec["alpha"]),
                    "beta": float(arm_spec["beta"]),
                    "orthogonalize": bool(arm_spec["orthogonalize"]),
                    "touched_shards_rewritten": 8,
                    "untouched_shards_symlinked": 25,
                    "merged_lora_tensors": len(meta_a2),
                    "ple_shards_modified": 0,
                    "merge_wall_s": 0.0,
                }

            cfg_p = tmp_work_dir / f"cfg_{arm_id}_{mode}.json"
            out_p = tmp_work_dir / f"out_{arm_id}_{mode}.json"
            if out_p.exists():
                out_p.unlink()
            write_atomic_text_lf(
                cfg_p,
                dumps_pretty_json_lf(
                    _sanitize_json_neg_zero(
                        {
                            "arm_spec": arm_spec,
                            "mode": mode,
                            "merged_dir": str(arm_merged_dir),
                            "paired_test_records": paired_test_recs,
                            "eval_policy": eval_pol,
                            "prefix_cache_manifest": pfx_manifest,
                            "deadline_monotonic": dl_mono,
                        }
                    )
                ),
            )

            if subproc_runner is not None:
                sub_out = subproc_runner(str(cfg_p), str(out_p))
                toks_m = max(1, int(sub_out.get("tokens_total", 1000)))
                nvml_seg = {
                    "nvml_available": True,
                    "telemetry_complete": True,
                    "sample_count": 100,
                    "pwr_ok_cnt": 100,
                    "pwr_fail_cnt": 0,
                    "pwr_valid_ratio": 1.0,
                    "duration_s": 10.0,
                    "nvml_avg_power_w": 280.0,
                    "nvml_max_power_w": 650.0,
                    "nvml_mean_temp_c": 44.0,
                    "nvml_max_temp_c": 60.0,
                    "energy_j_run": 2800.0,
                    "energy_wh_run": _r(2800.0 / 3600.0, 6),
                    "total_tokens": toks_m,
                    "energy_j_per_tok": _r(2800.0 / float(toks_m), 6),
                    "energy_tok_per_j": _r(float(toks_m) / 2800.0, 6),
                    "token_metric_unit": "generated_pass8_tokens_incl_vllm_load" if mode == "pass8_gen" else "generated_repair3_tokens_incl_vllm_load",
                }
                if isinstance(sub_out.get("nvml_override"), dict):
                    nvml_seg.update(sub_out["nvml_override"])
                return sub_out, mrep, nvml_seg

            nvml_mon = NvmlEnergyMonitor(device_index=0, sample_interval_s=nvml_interval_s, min_samples=nvml_min_samples)
            nvml_mon.start()
            gen_toks = 0
            sub_out_doc: dict[str, Any] | None = None
            try:
                proc = ctx.Process(target=_v2b1_vllm_arm_subprocess_worker, args=(str(cfg_p), str(out_p)))
                proc.start()
                proc.join(timeout=max(60.0, float(join_timeout_s)))
                if proc.is_alive():
                    proc.terminate()
                    proc.join(timeout=15.0)
                    if proc.is_alive():
                        proc.kill()
                        proc.join(timeout=5.0)
                    require_ok(False, "ERR_V2B1_SUBPROC_TIMEOUT", f"Arm {arm_id} ({mode}) exceeded join timeout {join_timeout_s:.1f}s")
                require_ok(
                    proc.exitcode == 0 and out_p.is_file(),
                    "ERR_V2B1_SUBPROC_FAIL",
                    f"Arm {arm_id} ({mode}) subprocess failed with exitcode={proc.exitcode}",
                )
                td = wait_for_gpu_vram_teardown(max_used_gib=V2B1_VRAM_TEARDOWN_MAX_GIB, require_nvml=True)
                td["phase"] = f"{arm_id}_{mode}"
                vram_teardown_checks.append(td)
                require_ok(
                    td["within_teardown_limit"],
                    "ERR_V2B1_VRAM_LEAK",
                    f"GPU VRAM did not drop <= {V2B1_VRAM_TEARDOWN_MAX_GIB} GiB after {arm_id} ({mode}): {td}",
                )
                sub_out_doc = load_strict_json_file(out_p)
                gen_toks = int(sub_out_doc["tokens_total"])
            finally:
                nvml_seg = nvml_mon.stop_and_summarize(total_tokens=max(1, gen_toks))
                nvml_seg["token_metric_unit"] = "generated_pass8_tokens_incl_vllm_load" if mode == "pass8_gen" else "generated_repair3_tokens_incl_vllm_load"
                if arm_merged_dir.exists():
                    shutil.rmtree(arm_merged_dir, ignore_errors=True)
                commit_ckpt_vol_fn()
            require_ok(sub_out_doc is not None, "ERR_V2B1_NO_SUBOUT", f"Missing subprocess output for {arm_id}")
            return sub_out_doc, mrep, nvml_seg

        # ------------------------------------------------------------------
        # Phase 1: 4 Sequential GPU-Only Pass@8 Generation Subprocesses (B1..B4)
        # ------------------------------------------------------------------
        expected_cands_per_arm = expected_n * k_attempts
        for idx_arm, arm_spec in enumerate(braid_arms):
            arm_id = str(arm_spec["arm_id"])
            raw_ckpt_p = out_ckpt_dir / f"arm_{arm_id}_raw_pass8.json"
            resumed_raw: dict[str, Any] | None = None
            if raw_ckpt_p.is_file():
                try:
                    cand = loads_strict_json(_read_checkpoint_bytes_mount_safe(raw_ckpt_p).decode("utf-8"))
                    if (
                        cand.get("v2b1_config_fingerprint_sha256") == v2b1_fp
                        and cand.get("arm_id") == arm_id
                        and not bool(cand.get("gen_deadline_truncated", True))
                        and len(cand.get("candidates_flat", [])) == expected_cands_per_arm
                        and _nvml_segment_strict_ok(cand.get("nvml_gen"), min_valid_ratio=nvml_min_ratio)
                    ):
                        resumed_raw = cand
                except Exception:
                    resumed_raw = None

            if resumed_raw is not None:
                print(f"[SGQ4-V2B1][{arm_id}] Resumed completed raw Pass@8 checkpoint ({expected_cands_per_arm} cands)", flush=True)
                raw_pass8_by_arm[arm_id] = {
                    "candidates_flat": list(resumed_raw["candidates_flat"]),
                    "gen_deadline_truncated": False,
                    "tokens_total": int(resumed_raw.get("tokens_total", 0)),
                }
                arm_merge_reports[arm_id] = dict(resumed_raw.get("merge_report", {}))
                arm_nvml_gen[arm_id] = dict(resumed_raw["nvml_gen"])
                all_nvml_segments.append(dict(resumed_raw["nvml_gen"]))
                continue

            # Explicit per-arm wall slice protecting both remaining arms and a 500s verify floor before the 360s winner reserve
            arms_left = len(braid_arms) - idx_arm
            now_m = time.monotonic()
            verify_floor = 500.0
            gen_cap_dl = pass8_and_verify_deadline - verify_floor
            if gen_cap_dl <= now_m + 90.0:
                gen_cap_dl = pass8_and_verify_deadline - 120.0
            gen_budget_rem = max(90.0, gen_cap_dl - now_m)
            arm_slice = min(per_arm_gen_timeout, max(120.0, gen_budget_rem / float(arms_left) + 90.0))
            arm_dl = min(gen_cap_dl, now_m + arm_slice)
            try:
                sub_out, mrep, nvml_seg = _run_spawn_phase(
                    arm_spec=arm_spec,
                    mode="pass8_gen",
                    dl_mono=arm_dl,
                    join_timeout_s=min(per_arm_gen_timeout + 60.0, max(120.0, (arm_dl - now_m) + 30.0)),
                )
            except SGQ4Error as exc:
                stopped_on_oom = True
                oom_error_detail = str(exc)
                fail_kg = evaluate_v2b1_kill_gates(
                    arm_summaries={},
                    winner_arm_id=None,
                    all_4_pass8_complete=False,
                    winner_repair3_complete=False,
                    nvml_all_complete=False,
                    expected_n=expected_n,
                    stopped_on_oom=True,
                )
                fail_kg["oom_or_subproc_error"] = oom_error_detail
                write_atomic_text_lf(out_ckpt_dir / "v2b1_kill_gates.json", dumps_pretty_json_lf(_sanitize_json_neg_zero(fail_kg)))
                commit_ckpt_vol_fn()
                raise

            cands_arm = list(sub_out.get("candidates_flat") or [])
            gen_trunc = bool(sub_out.get("gen_deadline_truncated", False)) or (len(cands_arm) < expected_cands_per_arm)
            raw_pass8_by_arm[arm_id] = {
                "candidates_flat": cands_arm,
                "gen_deadline_truncated": gen_trunc,
                "tokens_total": int(sub_out.get("tokens_total", 0)),
            }
            arm_merge_reports[arm_id] = mrep
            arm_nvml_gen[arm_id] = nvml_seg
            all_nvml_segments.append(nvml_seg)
            write_atomic_text_lf(
                raw_ckpt_p,
                dumps_pretty_json_lf(
                    _sanitize_json_neg_zero(
                        {
                            "schema": "sgq4_v2b1_arm_raw_pass8.v1",
                            "v2b1_config_fingerprint_sha256": v2b1_fp,
                            "arm_id": arm_id,
                            "arm_spec": arm_spec,
                            "merge_report": mrep,
                            "nvml_gen": nvml_seg,
                            "tokens_total": int(sub_out.get("tokens_total", 0)),
                            "gen_deadline_truncated": gen_trunc,
                            "candidates_flat": cands_arm,
                        }
                    )
                ),
            )
            commit_ckpt_vol_fn()
            print(
                f"[SGQ4-V2B1][{arm_id}][gen_saved] cands={len(cands_arm)}/{expected_cands_per_arm} "
                f"nvml_avg_w={nvml_seg.get('nvml_avg_power_w')} j_tok={nvml_seg.get('energy_j_per_tok')} "
                f"elapsed_total={time.monotonic() - t_gpu0:.1f}s",
                flush=True,
            )

        # ------------------------------------------------------------------
        # Phase 2: Arm-by-Arm Cross-Arm Memoized `leanchecker --fresh` Verify
        # (100% cross-arm dedup savings + immediate per-arm checkpoint commits, zero all-or-nothing cliff!)
        # ------------------------------------------------------------------
        t_v0 = time.monotonic()
        verifier_callable = batch_verifier_fn if batch_verifier_fn is not None else verify_proofs_batch
        cross_arm_memo: dict[tuple[str, str], dict[str, Any]] = {}
        total_verify_slots = 0
        total_unique_verified = 0
        any_verify_dl_hit = False
        arm_results: dict[str, dict[str, Any]] = {}
        ranked_arms: list[tuple[list[float], int, dict[str, Any]]] = []

        for idx_arm, arm_spec in enumerate(braid_arms):
            aid = str(arm_spec["arm_id"])
            cands = raw_pass8_by_arm[aid]["candidates_flat"]
            n_full_probs = min(len(paired_test_recs), len(cands) // k_attempts)
            n_slots = n_full_probs * k_attempts
            total_verify_slots += n_slots

            unseen_pairs: list[tuple[dict[str, Any], str]] = []
            unseen_keys: list[tuple[str, str]] = []
            unseen_set: set[tuple[str, str]] = set()
            slot_keys: list[tuple[str, str]] = []
            for slot_i in range(n_slots):
                rec = paired_test_recs[slot_i // k_attempts]
                c_txt = str(cands[slot_i])
                key = (str(rec["record_id"]), c_txt)
                slot_keys.append(key)
                if key not in cross_arm_memo and key not in unseen_set:
                    unseen_set.add(key)
                    unseen_keys.append(key)
                    unseen_pairs.append((rec, c_txt))

            t_av0 = time.monotonic()
            if unseen_pairs:
                unseen_vers, arm_dl_hit = verifier_callable(
                    unseen_pairs,
                    axiom_mode="pure_init",
                    submission_mode="auto",
                    unwrap_markdown=True,
                    use_leanchecker_fresh=True,
                    allow_shaped_partial=False,
                    prefix_cache=prefix_cache,
                    verify_workers=STAGE0_REMOTE_VERIFY_WORKERS if subproc_runner is None else 1,
                    lean_threads=2 if subproc_runner is None else 1,
                    lean_timeout_s=STAGE0_LEAN_TIMEOUT_S,
                    leanchecker_timeout_s=STAGE0_LEANCHECKER_TIMEOUT_S,
                    deadline_monotonic=pass8_and_verify_deadline,
                )
                any_verify_dl_hit = any_verify_dl_hit or bool(arm_dl_hit)
                total_unique_verified += len(unseen_pairs)
                unseen_ver_map: dict[tuple[str, str], dict[str, Any]] = {}
                for key, ver in zip(unseen_keys, unseen_vers, strict=True):
                    unseen_ver_map[key] = ver
                    # Never cache timed-out or deadline-aborted verdicts
                    if (not bool(ver.get("timed_out", False))) and str(ver.get("error_code", "")) != "ERR_BATCH_DEADLINE_EXCEEDED":
                        cross_arm_memo[key] = ver
            else:
                unseen_ver_map = {}

            arm_verdicts: list[dict[str, Any]] = []
            for key in slot_keys:
                src_v = cross_arm_memo.get(key) or unseen_ver_map.get(key)
                require_ok(src_v is not None, "ERR_V2B1_MEMO_MISSING", f"Missing verdict for {aid} key={key[0]}")
                copied_v = dict(src_v)  # type: ignore[arg-type]
                copied_v["axioms_used"] = list(copied_v.get("axioms_used", []))
                arm_verdicts.append(copied_v)

            p8_eval = build_pass8_eval_from_verdicts(
                paired_test_records=paired_test_recs,
                candidates_flat=cands[:n_slots],
                verdicts_flat=arm_verdicts,
                k_attempts=k_attempts,
                gen_deadline_truncated=bool(raw_pass8_by_arm[aid]["gen_deadline_truncated"]),
            )
            arm_results[aid] = {"pass8_eval": p8_eval, "repair3_eval": None}
            sm_tmp = compute_arm_summary(arm_spec=arm_spec, pass8_eval=p8_eval, repair3_eval=None)
            ranked_arms.append((compute_arm_rank_tuple(sm_tmp, idx_arm), idx_arm, arm_spec))
            write_atomic_text_lf(
                out_ckpt_dir / f"arm_{aid}_pass8.json",
                dumps_pretty_json_lf(
                    _sanitize_json_neg_zero(
                        {
                            "schema": "sgq4_v2b1_arm_pass8.v1",
                            "v2b1_config_fingerprint_sha256": v2b1_fp,
                            "arm_id": aid,
                            "arm_spec": arm_spec,
                            "merge_report": arm_merge_reports[aid],
                            "nvml_gen": arm_nvml_gen[aid],
                            "summary": sm_tmp,
                            "pass8_eval": p8_eval,
                        }
                    )
                ),
            )
            commit_ckpt_vol_fn()
            print(
                f"[SGQ4-V2B1][{aid}][verified_pass8] unseen={len(unseen_pairs)}/{n_slots} ({time.monotonic() - t_av0:.1f}s) "
                f"P@1={sm_tmp['pass1_pct']}% ({sm_tmp['pass1_count']}/{expected_n}) "
                f"P@8={sm_tmp['pass8_pct']}% ({sm_tmp['pass8_count']}/{expected_n}) 1-mode={sm_tmp['single_mode_pct']}% "
                f"distinct={sm_tmp['distinct_proofs']} tamp={sm_tmp['tampered_attempts']} "
                f"cond_nt={sm_tmp['conditional_non_tampered_solve_pct']}%",
                flush=True,
            )

        verify_wall_s = _r(time.monotonic() - t_v0, 2)
        dedup_savings_pct = _r(100.0 * (1.0 - float(total_unique_verified) / float(max(1, total_verify_slots))), 2)
        cross_arm_verify_stats = {
            "total_slots": total_verify_slots,
            "unique_record_candidate_pairs": total_unique_verified,
            "cross_arm_dedup_savings_pct": dedup_savings_pct,
            "deadline_hit": bool(any_verify_dl_hit),
            "verify_wall_s": verify_wall_s,
        }
        print(
            f"[SGQ4-V2B1][memo_verify_total] slots={total_verify_slots} unique={total_unique_verified} "
            f"(dedup_saved={dedup_savings_pct}%) dl_hit={any_verify_dl_hit} wall={verify_wall_s}s "
            f"elapsed_total={time.monotonic() - t_gpu0:.1f}s",
            flush=True,
        )

        ranked_arms.sort(key=lambda item: item[0], reverse=True)
        winner_arm_id = str(ranked_arms[0][2]["arm_id"])
        print(f"[SGQ4-V2B1][ranking] order={[str(x[2]['arm_id']) for x in ranked_arms]} winner={winner_arm_id}", flush=True)

        # ------------------------------------------------------------------
        # Phase 3: Guaranteed Winner repair3 + Ranked Remaining If >= 360s Margin
        # ------------------------------------------------------------------
        repair3_schedule_log: list[dict[str, Any]] = []
        for rank_pos, (_rk, _idx_arm, arm_spec) in enumerate(ranked_arms):
            aid = str(arm_spec["arm_id"])
            ckpt_rep_p = out_ckpt_dir / f"arm_{aid}_repair3.json"
            resumed_rep: dict[str, Any] | None = None
            if ckpt_rep_p.is_file():
                try:
                    cand_r = loads_strict_json(_read_checkpoint_bytes_mount_safe(ckpt_rep_p).decode("utf-8"))
                    if (
                        cand_r.get("v2b1_config_fingerprint_sha256") == v2b1_fp
                        and cand_r.get("arm_id") == aid
                        and not bool(cand_r.get("repair3_eval", {}).get("deadline_truncated", True))
                        and len(cand_r.get("repair3_eval", {}).get("traces", [])) == expected_n
                        and _nvml_segment_strict_ok(cand_r.get("nvml_repair3"), min_valid_ratio=nvml_min_ratio)
                    ):
                        resumed_rep = cand_r
                except Exception:
                    resumed_rep = None

            if resumed_rep is not None:
                arm_results[aid]["repair3_eval"] = dict(resumed_rep["repair3_eval"])
                arm_nvml_rep3[aid] = dict(resumed_rep["nvml_repair3"])
                all_nvml_segments.append(dict(resumed_rep["nvml_repair3"]))
                repair3_schedule_log.append({"arm_id": aid, "rank": rank_pos + 1, "status": "RESUMED_COMPLETE"})
                continue

            rem_s = hard_deadline - time.monotonic()
            min_needed = rep3_reserve if rank_pos == 0 else extra_rep3_margin
            if rem_s < min_needed:
                repair3_schedule_log.append(
                    {
                        "arm_id": aid,
                        "rank": rank_pos + 1,
                        "status": "SKIPPED_WALL_BUDGET",
                        "remaining_s": _r(rem_s, 1),
                        "required_margin_s": min_needed,
                    }
                )
                print(f"[SGQ4-V2B1][{aid}][repair3] skipped cleanly (rank={rank_pos + 1}, rem={rem_s:.1f}s < {min_needed:.1f}s)", flush=True)
                continue

            try:
                rep_child_dl = min(hard_deadline - 20.0, time.monotonic() + max(120.0, rep3_subproc_timeout - 30.0))
                sub_rep, _mrep_r, nvml_rep = _run_spawn_phase(
                    arm_spec=arm_spec,
                    mode="repair3",
                    dl_mono=rep_child_dl,
                    join_timeout_s=min(rep3_subproc_timeout, max(120.0, rem_s - 5.0)),
                )
            except SGQ4Error as exc:
                if rank_pos == 0:
                    stopped_on_oom = True
                    oom_error_detail = str(exc)
                else:
                    repair3_schedule_log.append(
                        {"arm_id": aid, "rank": rank_pos + 1, "status": "FAILED_OPTIONAL_EXTRA", "error": str(exc)}
                    )
                    print(f"[SGQ4-V2B1][{aid}][repair3] optional extra arm failed cleanly (rank={rank_pos + 1}): {exc}", flush=True)
                break

            rep3_res = dict(sub_rep["repair3_result"])
            arm_results[aid]["repair3_eval"] = rep3_res
            arm_nvml_rep3[aid] = nvml_rep
            all_nvml_segments.append(nvml_rep)
            sm_upd = compute_arm_summary(arm_spec=arm_spec, pass8_eval=arm_results[aid]["pass8_eval"], repair3_eval=rep3_res)
            write_atomic_text_lf(
                ckpt_rep_p,
                dumps_pretty_json_lf(
                    _sanitize_json_neg_zero(
                        {
                            "schema": "sgq4_v2b1_arm_repair3.v1",
                            "v2b1_config_fingerprint_sha256": v2b1_fp,
                            "arm_id": aid,
                            "nvml_repair3": nvml_rep,
                            "summary": sm_upd,
                            "repair3_eval": rep3_res,
                        }
                    )
                ),
            )
            commit_ckpt_vol_fn()
            repair3_schedule_log.append(
                {
                    "arm_id": aid,
                    "rank": rank_pos + 1,
                    "status": "COMPLETE" if not bool(rep3_res.get("deadline_truncated")) else "TRUNCATED",
                    "repair3_pct": sm_upd["repair3_pct"],
                    "union_pct": sm_upd["union_pct"],
                }
            )
            print(
                f"[SGQ4-V2B1][{aid}][done_repair3] ZS={sm_upd['zero_shot_pct']}% repair3={sm_upd['repair3_pct']}% "
                f"Union={sm_upd['union_pct']}% (rep_only=+{sm_upd['repair_only_wins']}) elapsed_total={time.monotonic() - t_gpu0:.1f}s",
                flush=True,
            )

        # ------------------------------------------------------------------
        # Step 4: Final Summaries, 4-Baseline Paired Stats, NVML, Kill Gates, & Proof Export
        # ------------------------------------------------------------------
        arm_summaries: dict[str, dict[str, Any]] = {}
        arm_paired_stats: dict[str, dict[str, Any]] = {}
        arm_nvml_combined: dict[str, dict[str, Any]] = {}
        expected_rids = [str(r["record_id"]) for r in paired_test_recs]
        expected_tnames = [str(r["theorem_name"]) for r in paired_test_recs]

        for arm_spec in braid_arms:
            aid = str(arm_spec["arm_id"])
            p8_ev = arm_results[aid]["pass8_eval"]
            rep_ev = arm_results[aid]["repair3_eval"]
            arm_summaries[aid] = compute_arm_summary(arm_spec=arm_spec, pass8_eval=p8_ev, repair3_eval=rep_ev)
            segs = [arm_nvml_gen[aid]] + ([arm_nvml_rep3[aid]] if aid in arm_nvml_rep3 else [])
            arm_nvml_combined[aid] = aggregate_nvml_phase_summaries(
                segs,
                phase_name=f"v2b1_{aid}_gpu",
                token_metric_unit="generated_tokens_arm_total",
            )
            if (not bool(p8_ev.get("deadline_truncated"))) and len(p8_ev.get("records", [])) == expected_n:
                require_ok([str(r["record_id"]) for r in p8_ev["records"]] == expected_rids, "ERR_V2B1_ARM_ALIGN_ID", f"{aid} Pass@8 misaligned")
                rep_tr = None
                if rep_ev is not None and (not bool(rep_ev.get("deadline_truncated"))) and len(rep_ev.get("traces", [])) == expected_n:
                    require_ok([str(tr.get("theorem_name")) for tr in rep_ev["traces"]] == expected_tnames, "ERR_V2B1_ARM_REPAIR_ALIGN", f"{aid} repair3 misaligned")
                    rep_tr = list(rep_ev["traces"])
                arm_paired_stats[aid] = evaluate_braid_arm_paired_stats(
                    arm_id=aid,
                    pass8_records=list(p8_ev["records"]),
                    repair_traces=rep_tr,
                    baseline_vectors=plan["baseline_vectors"],
                    bootstrap_reps=int(eval_pol.get("bootstrap_reps", 2000)),
                    seed=int(eval_pol.get("bootstrap_seed", 20261207)),
                )

        nvml_pass8_agg = aggregate_nvml_phase_summaries(
            [arm_nvml_gen[str(a["arm_id"])] for a in braid_arms],
            phase_name="v2b1_pass8_gpu_gen_all_arms",
            token_metric_unit="generated_pass8_tokens_incl_vllm_load",
        )
        nvml_sweep_total = aggregate_nvml_phase_summaries(
            all_nvml_segments,
            phase_name="v2b1_braid_sweep_total",
            token_metric_unit="generated_tokens_all_arms",
        )
        core_nvml_segments = [arm_nvml_gen[str(a["arm_id"])] for a in braid_arms] + (
            [arm_nvml_rep3[winner_arm_id]] if winner_arm_id in arm_nvml_rep3 else []
        )
        all_4_pass8_complete = all(
            (not bool(arm_summaries[str(a["arm_id"])]["pass8_deadline_truncated"]))
            and int(arm_summaries[str(a["arm_id"])]["evaluated_n"]) == expected_n
            for a in braid_arms
        )
        winner_repair3_complete = bool(arm_summaries[winner_arm_id]["repair3_evaluated"])
        expected_core_nvml_cnt = len(braid_arms) + (1 if winner_repair3_complete else 0)
        nvml_all_complete = bool(
            len(core_nvml_segments) == expected_core_nvml_cnt
            and all(_nvml_segment_strict_ok(s, min_valid_ratio=nvml_min_ratio) for s in core_nvml_segments)
        )

        arm_rank_ids = [str(x[2]["arm_id"]) for x in ranked_arms]
        kill_gates = evaluate_v2b1_kill_gates(
            arm_summaries=arm_summaries,
            winner_arm_id=winner_arm_id,
            all_4_pass8_complete=all_4_pass8_complete,
            winner_repair3_complete=winner_repair3_complete,
            nvml_all_complete=nvml_all_complete,
            expected_n=expected_n,
            arm_ranking_order=arm_rank_ids,
            stopped_on_oom=stopped_on_oom,
        )
        if oom_error_detail:
            kill_gates["oom_or_subproc_error"] = oom_error_detail
        write_atomic_text_lf(out_ckpt_dir / "v2b1_kill_gates.json", dumps_pretty_json_lf(_sanitize_json_neg_zero(kill_gates)))
        write_atomic_text_lf(
            out_ckpt_dir / "v2b1_nvml_summary.json",
            dumps_pretty_json_lf(
                _sanitize_json_neg_zero(
                    {
                        "pass8_gpu_only": nvml_pass8_agg,
                        "sweep_total": nvml_sweep_total,
                        "per_arm_pass8_gpu_only": arm_nvml_gen,
                        "per_arm_repair3": arm_nvml_rep3,
                        "per_arm_combined": arm_nvml_combined,
                    }
                )
            ),
        )

        # Deduplicated export of 100% of unique accepted test proofs across ALL 4 arms
        proof_map: dict[tuple[str, str], dict[str, Any]] = {}
        for arm_spec in braid_arms:
            aid = str(arm_spec["arm_id"])
            for rec_p8 in arm_results[aid]["pass8_eval"].get("records", []):
                rid = str(rec_p8["record_id"])
                for p_str in rec_p8.get("verified_proofs", []):
                    clean_p = str(p_str).strip()
                    if not clean_p:
                        continue
                    ent = proof_map.setdefault((rid, clean_p), {"record_id": rid, "proof": clean_p, "arm_ids": [], "sources": []})
                    if aid not in ent["arm_ids"]:
                        ent["arm_ids"].append(aid)
                    if "pass8" not in ent["sources"]:
                        ent["sources"].append("pass8")
            rep_ev = arm_results[aid].get("repair3_eval")
            if rep_ev is not None:
                for idx_tr, tr_rec in enumerate(rep_ev.get("traces", [])):
                    if idx_tr >= len(paired_test_recs):
                        break
                    rid = str(paired_test_recs[idx_tr]["record_id"])
                    for h_ent in tr_rec.get("history", []):
                        if h_ent.get("verified") is True and h_ent.get("verified_proof"):
                            clean_p = str(h_ent["verified_proof"]).strip()
                            if not clean_p:
                                continue
                            ent = proof_map.setdefault((rid, clean_p), {"record_id": rid, "proof": clean_p, "arm_ids": [], "sources": []})
                            if aid not in ent["arm_ids"]:
                                ent["arm_ids"].append(aid)
                            if "repair3" not in ent["sources"]:
                                ent["sources"].append("repair3")

        verified_items = [proof_map[k] for k in sorted(proof_map.keys())]
        vproofs_core = _sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2b1_verified_test_proofs.v1",
                "study_id": STUDY_ID_V2B1,
                "a2_weights_sha256": adapters["a2"]["weights_sha256"],
                "a4_weights_sha256": adapters["a4"]["weights_sha256"],
                "winner_arm_id": winner_arm_id,
                "unique_accepted_proofs_count": len(verified_items),
                "items": verified_items,
            }
        )
        vproofs_doc = dict(vproofs_core)
        vproofs_doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(vproofs_core))
        write_atomic_text_lf(out_ckpt_dir / "v2b1_verified_test_proofs.json", dumps_pretty_json_lf(vproofs_doc))

        stage_res = _sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2b1_remote_stage_result.v1",
                "study_id": STUDY_ID_V2B1,
                "v2b1_config_fingerprint_sha256": v2b1_fp,
                "prereg_v2b1_sha256": str(plan["prereg_v2b1_sha256"]),
                "output_volume_subdir": out_subdir,
                "a2_weights_sha256": adapters["a2"]["weights_sha256"],
                "a4_weights_sha256": adapters["a4"]["weights_sha256"],
                "preflight_wall_s": adapters["preflight_wall_s"],
                "g_dual_files_found": list(adapters["g_dual_files_found"]),
                "eval_prefix_cache_stats": pfx_stats,
                "cross_arm_verify_stats": cross_arm_verify_stats,
                "braid_geometry": geometry,
                "arm_merge_reports": arm_merge_reports,
                "arm_summaries": arm_summaries,
                "arm_paired_stats": arm_paired_stats,
                "arm_results": arm_results,
                "winner_arm_id": winner_arm_id,
                "arm_ranking_order": [str(x[2]["arm_id"]) for x in ranked_arms],
                "repair3_schedule_log": repair3_schedule_log,
                "nvml_telemetry": {
                    "all_complete": nvml_all_complete,
                    "pass8_gpu_only": nvml_pass8_agg,
                    "sweep_total": nvml_sweep_total,
                    "per_arm_pass8_gpu_only": arm_nvml_gen,
                    "per_arm_repair3": arm_nvml_rep3,
                    "per_arm_combined": arm_nvml_combined,
                },
                "vram_teardown_checks": vram_teardown_checks,
                "kill_gates": kill_gates,
                "verified_test_proofs_count": len(verified_items),
                "verified_test_proofs_payload_sha256": vproofs_doc["payload_sha256"],
                "verified_test_proofs_doc": vproofs_doc,
            }
        )
        write_atomic_text_lf(
            out_ckpt_dir / "v2b1_final_result.json",
            dumps_pretty_json_lf({k: v for k, v in stage_res.items() if k != "verified_test_proofs_doc"}),
        )
        commit_ckpt_vol_fn()
        return stage_res
    finally:
        if tmp_work_dir.exists():
            shutil.rmtree(tmp_work_dir, ignore_errors=True)
        try:
            prefix_cache.cleanup()
        except Exception:
            pass


def _remote_sgq4_v2b1_h200_entrypoint(plan_json: str) -> str:
    """Modal 1x H200 remote entrypoint for EXP-SGQ4-V2B-1 (zero CUDA context in parent)."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    import modal  # type: ignore[import-not-found]

    t_gpu0 = time.monotonic()
    plan = loads_strict_json(plan_json)
    timeout_s = int(plan["budget_guard"]["timeout_seconds"])
    ckpt_vol_handle = modal.Volume.from_name(str(plan["prereg_v2b1"]["checkpoint_policy"]["volume_name"]))

    gpu_name = "NVIDIA H200"
    gpu_vram_gib = 0.0
    try:
        import pynvml  # type: ignore[import-not-found]
        pynvml.nvmlInit()
        try:
            h = pynvml.nvmlDeviceGetHandleByIndex(0)
            raw_n = pynvml.nvmlDeviceGetName(h)
            gpu_name = raw_n.decode("utf-8", errors="replace") if isinstance(raw_n, (bytes, bytearray)) else str(raw_n)
            mem = pynvml.nvmlDeviceGetMemoryInfo(h)
            gpu_vram_gib = _r(float(mem.total) / float(1024**3), 2)
        finally:
            pynvml.nvmlShutdown()
    except Exception:
        pass

    try:
        stage_res = execute_v2b1_braid_sweep_remote_h200(
            plan=plan,
            data_dir=Path("/root/sgq4/data"),
            ckpt_dir=Path("/checkpoints"),
            t_gpu0=t_gpu0,
            timeout_s=timeout_s,
            commit_ckpt_vol_fn=ckpt_vol_handle.commit,
        )
    except SGQ4Error as exc:
        raise RuntimeError(str(exc)) from None
    total_gpu_s = _r(time.monotonic() - t_gpu0, 3)
    out = _sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b1_h200_remote_envelope.v1",
            "study_id": STUDY_ID_V2B1,
            "gpu_name": gpu_name,
            "gpu_vram_gib": gpu_vram_gib,
            "total_gpu_s": total_gpu_s,
            "stage_result": stage_res,
        }
    )
    return canonical_json_bytes(out).decode("utf-8")


# ---------------------------------------------------------------------------
# 7. Modal App Builder (Exact Cached Base Image!) & Local Plan / Live Runner
# ---------------------------------------------------------------------------


def build_modal_v2b1_h200_app_spec(*, timeout_seconds: int = V2B1_DEFAULT_TIMEOUT_SECONDS) -> tuple[Any, Any]:
    """Construct Modal App + H200 function reusing the exact cached Qwen4 vLLM + Lean 4.36.0 base image."""
    import modal  # type: ignore[import-not-found]

    app = modal.App("exp-sgq4-v2b1-braid-h200")
    hf_vol = modal.Volume.from_name("sgq4-v1-hf-cache", create_if_missing=True)
    ckpt_vol = modal.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=True)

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
        .add_local_file(str(STUDY_DIR / "modal_sgq4_v2b1_braid.py"), remote_path="/root/sgq4/modal_sgq4_v2b1_braid.py")
        .add_local_file(str(PREREG_PATH), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_file(str(PREREG_V2_PATH), remote_path="/root/sgq4/PREREG_SGQ4_V2_BASE_RLVR.json")
        .add_local_file(str(PREREG_V2B1_PATH), remote_path="/root/sgq4/PREREG_SGQ4_V2B1_BRAID.json")
        .add_local_dir(str(STUDY_DIR / "data"), remote_path="/root/sgq4/data")
    )

    if __name__ == "__main__":
        remote_target = importlib.import_module("modal_sgq4_v2b1_braid")._remote_sgq4_v2b1_h200_entrypoint
    else:
        remote_target = _remote_sgq4_v2b1_h200_entrypoint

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


def build_v2b1_dry_run_plan(
    *,
    hard_budget_usd: float = V2B1_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2B1_DEFAULT_TIMEOUT_SECONDS,
    stage0_rollout_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
) -> dict[str, Any]:
    """Assemble and cryptographically verify the $0 dry-run plan for EXP-SGQ4-V2B-1."""
    budget_guard = validate_v2b1_budget_and_timeout(hard_budget_usd=hard_budget_usd, timeout_seconds=timeout_seconds)
    cum_guard = enforce_v2b1_cumulative_spend_guard(
        ledger_path=ledger_path if ledger_path is not None else SPEND_LEDGER_PATH,
        worst_case_all_in_usd=float(budget_guard["worst_case_all_in_settled_usd"]),
        v2b1_hard_cap_usd=float(hard_budget_usd),
    )
    prereg_raw = read_regular_bytes(PREREG_V2B1_PATH, allow_private_0600=True)
    prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    validate_v2b1_isolated_output_subdir(str(prereg_doc["checkpoint_policy"]["output_volume_subdir"]))

    src_adp = dict(prereg_doc["source_adapters_readonly"])
    require_ok(
        HEX64_RE.match(str(src_adp.get("a2_expected_weights_sha256", ""))) is not None
        and HEX64_RE.match(str(src_adp.get("a4_expected_weights_sha256", ""))) is not None,
        "ERR_V2B1_ADAPTER_SHA_FMT",
        "Prereg must pin 64-char hex SHA-256 digests for both A2 and A4 adapters",
    )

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
    baseline_check = extract_aligned_4arm_baseline_vectors(
        list(s0_val["doc"]["test_eval_baseline"]["record_ids"]),
        prereg_v2b1=prereg_doc,
        stage0_rollout_doc=s0_val["doc"],
    )
    runner_sha = sha256_bytes(read_regular_bytes(STUDY_DIR / "modal_sgq4_v2b1_braid.py", allow_private_0600=True))
    v2b1_fp = compute_v2b1_config_fingerprint(
        prereg_v2b1_sha256=prereg_sha,
        dataset_summary_payload_sha256=str(ds_summary["payload_sha256"]),
        stage0_rollouts_sha256=s0_sha,
        a2_weights_sha256=str(src_adp["a2_expected_weights_sha256"]),
        a4_weights_sha256=str(src_adp["a4_expected_weights_sha256"]),
        braid_arms=list(prereg_doc["braid_arms"]),
        eval_policy=dict(prereg_doc["eval_policy"]),
        runner_sha256=runner_sha,
    )

    plan_core = _sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b1_dry_run_plan.v1",
            "study_id": STUDY_ID_V2B1,
            "modal_profile": REQUIRED_MODAL_PROFILE,
            "prereg_v2b1_file": "PREREG_SGQ4_V2B1_BRAID.json",
            "prereg_v2b1_sha256": prereg_sha,
            "v2b1_config_fingerprint_sha256": v2b1_fp,
            "dataset_summary_payload_sha256": str(ds_summary["payload_sha256"]),
            "stage0_rollouts_sha256": s0_sha,
            "stage0_rollouts_payload_sha256": str(s0_val["payload_sha256"]),
            "sealed_baseline_artifact_shas": baseline_check["verified_artifact_shas"],
            "budget_guard": budget_guard,
            "cumulative_spend_guard": cum_guard,
            "prereg_v2b1": prereg_doc,
        }
    )
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def _write_v2b1_spend_receipt_safe(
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
    est_gpu_usd = _r((billed_s / 3600.0) * H200_RATE_USD_PER_HR, 4)
    cons_gpu_usd = _r((billed_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    all_in_bound_usd = _r((billed_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    core = {
        "schema": "sgq4_v2b1_modal_spend_receipt.v1",
        "study_id": STUDY_ID_V2B1,
        "stage": "v2b1_braid",
        "status": status,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "gpu_type": "H200",
        "gpu_name": gpu_name,
        "hard_budget_usd": _r(float(hard_budget_usd), 4),
        "total_gpu_s": _r(float(total_gpu_s), 3),
        "client_wall_s": _r(float(client_wall_s), 3),
        "billed_wall_s": _r(billed_s, 3),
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
        by_stage["v2b1_braid"] = _r(float(by_stage.get("v2b1_braid", 0.0)) + all_in_bound_usd, 4)
        ledger["cumulative_usd_by_stage"] = by_stage
        ledger["cumulative_total_usd"] = _r(sum(float(v) for v in by_stage.values()), 4)
        runs = list(ledger.get("runs", []))
        runs.append(
            {
                "study_id": STUDY_ID_V2B1,
                "stage": "v2b1_braid",
                "status": status,
                "billed_wall_s": _r(billed_s, 3),
                "conservative_usd": all_in_bound_usd,
                "receipt_payload_sha256": rcpt["payload_sha256"],
            }
        )
        ledger["runs"] = runs
        ledger["within_global_ladder_cap"] = float(ledger["cumulative_total_usd"]) <= float(ledger.get("total_ladder_hard_cap_usd", 107.0)) + 1e-9
        write_atomic_text_lf(ledger_path, dumps_pretty_json_lf(ledger))
    return rcpt


def execute_live_v2b1_modal(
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
    """Execute live EXP-SGQ4-V2B-1 on Modal 1x H200 with strict H4, profile, zero-apps, and <= $4.50 cap."""
    budget = plan["budget_guard"]
    bg_live = validate_v2b1_budget_and_timeout(
        hard_budget_usd=float(budget["hard_budget_usd"]),
        timeout_seconds=int(budget["timeout_seconds"]),
    )
    led_out = ledger_path if ledger_path is not None else SPEND_LEDGER_PATH
    enforce_v2b1_cumulative_spend_guard(
        ledger_path=led_out,
        worst_case_all_in_usd=float(bg_live["worst_case_all_in_settled_usd"]),
        v2b1_hard_cap_usd=float(budget["hard_budget_usd"]),
    )
    verify_v2b1_h4_clearance_receipt(
        h4_clearance_sha,
        h4_receipt_path,
        prereg_v2b1_path=PREREG_V2B1_PATH,
        dataset_summary_path=DATASET_SUMMARY_PATH,
    )

    prereg_live = load_strict_json_file(PREREG_V2B1_PATH)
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
    remote_plan["baseline_vectors"] = extract_aligned_4arm_baseline_vectors(
        record_ids,
        prereg_v2b1=prereg_live,
        stage0_rollout_doc=s0_val["doc"],
    )

    if remote_executor is None:
        enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, check_active_cli=True)
        query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    rcpt_out = spend_receipt_path if spend_receipt_path is not None else (ARTIFACTS_DIR / "MODAL_SPEND_RECEIPT_V2B1_BRAID.json")
    t0 = time.monotonic()
    remote_res: dict[str, Any] | None = None
    run_err: str | None = None
    gpu_name = "NVIDIA H200 (pending)"
    total_gpu_s = 0.0
    spend_rcpt: dict[str, Any] | None = None
    active_post: int | None = None

    try:
        plan_json = canonical_json_bytes(_sanitize_json_neg_zero(remote_plan)).decode("utf-8")
        if remote_executor is not None:
            raw_json = remote_executor(plan_json)
        else:
            import modal as _modal_mod  # type: ignore[import-not-found]
            app, remote_fn = build_modal_v2b1_h200_app_spec(timeout_seconds=int(budget["timeout_seconds"]))
            with _modal_mod.enable_output():
                with app.run():
                    raw_json = remote_fn.remote(plan_json)
        remote_res = loads_strict_json(raw_json)
        require_ok(type(remote_res) is dict, "ERR_V2B1_REMOTE_JSON", "Remote H200 result must be JSON dict")
        gpu_name = str(remote_res.get("gpu_name", gpu_name))
        total_gpu_s = float(remote_res.get("total_gpu_s", 0.0))
    except Exception as exc:
        run_err = f"{type(exc).__name__}: {exc}"
        raise
    finally:
        client_wall_s = time.monotonic() - t0
        if remote_executor is None:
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
        try:
            spend_rcpt = _write_v2b1_spend_receipt_safe(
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
        except Exception as rcpt_exc:
            if run_err is None:
                raise
            print(f"[SGQ4-V2B1][warn] spend receipt write failed after primary error: {rcpt_exc}", file=sys.stderr, flush=True)

    require_ok(remote_res is not None and spend_rcpt is not None, "ERR_V2B1_NO_RESULT", "Missing remote result or spend receipt")
    require_ok(active_post == 0, "ERR_V2B1_ACTIVE_APPS_POST", f"Expected 0 active Modal apps post-teardown, got {active_post}")
    stage_res = remote_res["stage_result"]
    vproofs = stage_res.pop("verified_test_proofs_doc", None)
    if vproofs is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2b1_verified_test_proofs.json", dumps_pretty_json_lf(vproofs))
    if stage_res.get("braid_geometry") is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2b1_braid_geometry.json", dumps_pretty_json_lf(stage_res["braid_geometry"]))
    if stage_res.get("kill_gates") is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2b1_kill_gates_receipt.json", dumps_pretty_json_lf(stage_res["kill_gates"]))

    remote_res["spend_receipt"] = spend_rcpt
    write_atomic_text_lf(ARTIFACTS_DIR / "v2b1_live_h200_result.json", dumps_pretty_json_lf(remote_res))
    return remote_res


# ---------------------------------------------------------------------------
# 8. Phase-4 Independent Local Lean 4.36.0 `leanchecker --fresh` Re-Verifier
# ---------------------------------------------------------------------------


def _peak_self_rss_mib() -> float:
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return _r(float(ru.ru_maxrss) / 1024.0, 2)


def run_local_reverify_v2b1(
    *,
    proofs_json_path: Path,
    report_out_path: Path,
    winner_only: bool = False,
    prereg_v2b1_path: Path = PREREG_V2B1_PATH,
    lean_timeout_s: float = 20.0,
    leanchecker_timeout_s: float = 90.0,
) -> dict[str, Any]:
    """Independently re-verify 100% of unique accepted proofs locally via workers=1 leanchecker --fresh."""
    t0 = time.monotonic()
    doc = load_strict_json_file(proofs_json_path)
    recorded_sha = str(doc.get("payload_sha256", ""))
    core_for_sha = {k: v for k, v in doc.items() if k != "payload_sha256"}
    computed_sha = sha256_bytes(canonical_json_bytes(core_for_sha))
    require_ok(
        bool(recorded_sha) and recorded_sha == computed_sha,
        "ERR_V2B1_REVERIFY_SHA",
        f"Input verified proofs payload_sha256 mismatch: {recorded_sha[:16]} != {computed_sha[:16]}",
    )
    prereg_doc = load_strict_json_file(prereg_v2b1_path)
    src_adp = dict(prereg_doc.get("source_adapters_readonly", {}))
    require_ok(
        str(doc.get("a2_weights_sha256", "")) == str(src_adp.get("a2_expected_weights_sha256", ""))
        and str(doc.get("a4_weights_sha256", "")) == str(src_adp.get("a4_expected_weights_sha256", "")),
        "ERR_V2B1_REVERIFY_ADAPTER_SHA",
        "Proofs bundle A2/A4 adapter SHA-256 does not match preregistered source adapters",
    )

    winner_arm_id = str(doc.get("winner_arm_id", ""))
    raw_items = list(doc.get("items", []))
    items = [it for it in raw_items if (not winner_only) or (winner_arm_id in list(it.get("arm_ids", [])))]
    require_ok(len(items) > 0, "ERR_V2B1_REVERIFY_EMPTY", "No accepted proofs selected for re-verification")

    data_dir = STUDY_DIR / "data"
    mod_sources = load_strict_json_file(data_dir / "module_sources.json")
    test_by_id: dict[str, dict[str, Any]] = {}
    for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            rec = materialize_record(loads_strict_json(ln), mod_sources)
            test_by_id[str(rec["record_id"])] = rec

    needed_ids = sorted({str(it["record_id"]) for it in items})
    needed_recs: list[dict[str, Any]] = []
    for rid in needed_ids:
        require_ok(rid in test_by_id, "ERR_V2B1_REVERIFY_REC", f"Record {rid} missing from test_pure_init.jsonl")
        needed_recs.append(test_by_id[rid])

    passed = 0
    failed = 0
    axiom_violations = 0
    per_arm_counts: dict[str, dict[str, int]] = {}
    failures: list[dict[str, Any]] = []

    with SharedOleanPrefixCache(axiom_mode="pure_init") as prefix_cache:
        pfx_stats = prefix_cache.build_from_records(needed_recs, workers=1, lean_timeout_s=max(20.0, float(lean_timeout_s)))
        batch_pairs = [(test_by_id[str(it["record_id"])], str(it["proof"])) for it in items]
        verdicts, dl_stopped = verify_proofs_batch(
            batch_pairs,
            axiom_mode="pure_init",
            submission_mode="auto",
            unwrap_markdown=True,
            use_leanchecker_fresh=True,
            allow_shaped_partial=False,
            prefix_cache=prefix_cache,
            verify_workers=1,
            lean_threads=1,
            lean_timeout_s=float(lean_timeout_s),
            leanchecker_timeout_s=float(leanchecker_timeout_s),
        )
        for idx, (it, ver) in enumerate(zip(items, verdicts, strict=True)):
            rid = str(it["record_id"])
            rec = test_by_id[rid]
            ok = bool(ver.get("verified") is True and ver.get("leanchecker_fresh_ok") is True and ver.get("axiom_ok") is True)
            if ok:
                passed += 1
            else:
                failed += 1
                if ver.get("axiom_ok") is False:
                    axiom_violations += 1
                failures.append(
                    {
                        "index": idx,
                        "record_id": rid,
                        "theorem_name": rec["theorem_name"],
                        "arm_ids": list(it.get("arm_ids", [])),
                        "error_code": ver.get("error_code"),
                        "error_detail": str(ver.get("error_detail", ""))[:200],
                    }
                )
            for aid in list(it.get("arm_ids", [])):
                pa = per_arm_counts.setdefault(str(aid), {"tested": 0, "passed": 0, "failed": 0})
                pa["tested"] += 1
                if ok:
                    pa["passed"] += 1
                else:
                    pa["failed"] += 1

    core = _sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b1_local_reverify_report.v1",
            "study_id": STUDY_ID_V2B1,
            "winner_arm_id": winner_arm_id,
            "winner_only": bool(winner_only),
            "a2_weights_sha256": str(doc["a2_weights_sha256"]),
            "a4_weights_sha256": str(doc["a4_weights_sha256"]),
            "workers": 1,
            "deadline_stopped": bool(dl_stopped),
            "solved_unique_theorems": len(needed_ids),
            "unique_accepted_proofs_tested": len(items),
            "passed_leanchecker_fresh": passed,
            "failed_count": failed,
            "axiom_violations": axiom_violations,
            "per_arm_counts": per_arm_counts,
            "all_passed": (not dl_stopped and failed == 0 and axiom_violations == 0 and passed == len(items)),
            "failures": failures,
            "prefix_cache_stats": pfx_stats,
            "peak_self_rss_mib": _peak_self_rss_mib(),
            "wall_s": _r(time.monotonic() - t0, 2),
        }
    )
    report = dict(core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(report_out_path, dumps_pretty_json_lf(report))
    return report


# ---------------------------------------------------------------------------
# 9. CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V2B-1 Inference-Only Orthogonal Braid Sweep Runner")
    parser.add_argument("--dry-run", action="store_true", help="Build and validate $0 dry-run plan")
    parser.add_argument("--live-modal", action="store_true", help="Execute live 1x H200 sweep on Modal (requires H4 clearance)")
    parser.add_argument("--reverify-local", action="store_true", help="Run workers=1 local leanchecker --fresh re-verification")
    parser.add_argument("--winner-only", action="store_true", help="With --reverify-local, verify winning arm only")
    parser.add_argument("--hard-budget-usd", type=float, default=V2B1_HARD_BUDGET_CAP_USD)
    parser.add_argument("--timeout-seconds", type=int, default=V2B1_DEFAULT_TIMEOUT_SECONDS)
    parser.add_argument("--h4-clearance-sha", type=str, default="")
    parser.add_argument("--h4-receipt", type=str, default="")
    parser.add_argument("--proofs", type=str, default=str(ARTIFACTS_DIR / "v2b1_verified_test_proofs.json"))
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args(argv)

    if args.reverify_local:
        out_p = Path(args.out) if args.out else (ARTIFACTS_DIR / "v2b1_local_reverify_report.json")
        rep = run_local_reverify_v2b1(
            proofs_json_path=Path(args.proofs),
            report_out_path=out_p,
            winner_only=bool(args.winner_only),
        )
        print(dumps_pretty_json_lf(rep))
        return 0 if rep["all_passed"] else 1

    plan = build_v2b1_dry_run_plan(
        hard_budget_usd=float(args.hard_budget_usd),
        timeout_seconds=int(args.timeout_seconds),
    )
    if args.dry_run and not args.live_modal:
        out_p = Path(args.out) if args.out else (ARTIFACTS_DIR / "v2b1_dry_run_plan.json")
        write_atomic_text_lf(out_p, dumps_pretty_json_lf(plan))
        print(dumps_pretty_json_lf({k: v for k, v in plan.items() if k != "prereg_v2b1"}))
        return 0

    if args.live_modal:
        require_ok(bool(args.h4_clearance_sha) and bool(args.h4_receipt), "ERR_V2B1_H4_ARGS", "Pass --h4-clearance-sha and --h4-receipt")
        res = execute_live_v2b1_modal(
            plan=plan,
            h4_clearance_sha=str(args.h4_clearance_sha),
            h4_receipt_path=Path(args.h4_receipt),
        )
        kg = res["stage_result"]["kill_gates"]
        print(
            dumps_pretty_json_lf(
                {
                    "study_id": STUDY_ID_V2B1,
                    "total_gpu_s": res["total_gpu_s"],
                    "winner_arm_id": res["stage_result"]["winner_arm_id"],
                    "verdict": kg["verdict"],
                    "spend_receipt": res["spend_receipt"],
                }
            )
        )
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
