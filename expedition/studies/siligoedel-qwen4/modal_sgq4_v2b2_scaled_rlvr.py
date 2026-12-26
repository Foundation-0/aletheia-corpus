#!/usr/bin/env python3
"""EXP-SGQ4-V2B-2: Modal H200 Runner for Scaled Tamper-Shaped Dr. GRPO + 1/sqrt(c) AST-Dedup from B4 Braid.

Executes full 6/6 macro-iteration Iterated On-Policy Batch-GRPO initialized from the clean
B4 (0.20, 2.0 orth) orthogonal braid (theta_0 + 0.20*dW_A2 + 2.0*dW_A4^perp) across the
expanded zero-leak permissive Apache-2.0 / MIT Pure-Init Lean 4.36.0 prompt pool, followed
by held-out test_pure_init (n=200/200) Pass@1 / Zero-Shot / repair3 / Pass@8 / Union eval.

Strict Governance:
  - Modal profile: --profile ahraz-arifuddin ONLY (NEVER mlabs!)
  - Conservative cap: <= $12.00 all-in settled (timeout=6000s x $6.90/hr = $11.50 worst-case)
  - Strict H4: ZERO Claude on any audit, code, or run
  - Isolated checkpoints ONLY under /checkpoints/v2b2_scaled_rlvr/ (prior adapters RO)
  - Zero CUDA context in parent process; spawn-isolated GPU workers with pynvml teardown <= 2 GiB
  - Cryptographic pre/post uint8 SHA-256 verification of co-packed BF16 PLE tensors on every merge
"""

from __future__ import annotations

import argparse
import gc
import importlib
import json
import multiprocessing as mp
import os
import resource
import shutil
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from modal_sgq4_stage01 import (
    ARTIFACTS_DIR,
    DATASET_SUMMARY_PATH,
    FORBIDDEN_H4_REVIEWERS,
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
    STAGE0_REMOTE_VERIFY_WORKERS,
    STUDY_DIR,
    NvmlEnergyMonitor,
    _read_checkpoint_bytes_mount_safe,
    _verify_candidates_batch_with_deadline,
    enforce_modal_profile_guard,
    load_and_validate_stage0_rollout_receipt,
    query_modal_zero_deployments,
    validate_stage0_rollout_receipt_doc,
)
from sgq4_stage1 import (
    STAGE1_EVAL_DEADLINE_MARGIN_S,
    STAGE1_LORA_META_FILENAME,
    STAGE1_LORA_WEIGHTS_FILENAME,
    prepare_local_hf_snapshot_dir,
)
from modal_sgq4_v2_base_rlvr import (
    H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
    V2_VRAM_TEARDOWN_MAX_GIB,
    _v2_vllm_eval_subprocess_worker,
    _v2_vllm_rollout_subprocess_worker,
    wait_for_gpu_vram_teardown,
)
from modal_sgq4_v2b1_braid import (
    compute_braid_geometry,
    extract_aligned_4arm_baseline_vectors,
    load_and_verify_source_adapters_mount_safe,
    merge_braid_adapters_into_safetensors_dir,
)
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
from sgq4_lean_verifier import (
    SharedOleanPrefixCache,
    verify_proofs_batch,
)
from sgq4_v2_base_rlvr import (
    aggregate_nvml_phase_summaries,
    compute_v2_diversity_metrics,
    compute_v2_iter_lr,
    run_v2_dr_grpo_macro_iter_torch,
)
from sgq4_v2b2_scaled_rlvr import (
    ERIKSSON_SOURCE_JSONL_SHA256,
    OUTCOME_PENALIZED,
    OUTCOME_VALID,
    SEALED_BASELINES_5ARM_N200,
    STUDY_ID_V2B2,
    V2B2_CHECKPOINT_SUBDIR,
    V2B2_FINAL_ADAPTER_SUBDIR,
    build_v2b2_scaled_prompt_pool,
    classify_verdict_outcome,
    compute_tamper_shaped_dr_grpo_group_advantages,
    estimate_v2b2_wall_and_cost,
    evaluate_v2b2_5arm_paired_stats,
    evaluate_v2b2_kill_gates,
    merge_v2b2_lora_onto_b4_base_safetensors_dir,
    prioritize_active_groups_for_iter,
    sanitize_json_neg_zero,
    select_v2b2_macro_iter_prompts,
    validate_v2b2_isolated_checkpoint_dir,
)

DATA_DIR = STUDY_DIR / "data"
PREREG_V2B2_PATH = STUDY_DIR / "PREREG_SGQ4_V2B2_SCALED_RLVR.json"
ERIKSSON_BUNDLE_PATH = ARTIFACTS_DIR / "v2b2_eriksson_mit_pure_init.json"

V2B2_HARD_BUDGET_CAP_USD = 12.0
V2B2_DEFAULT_TIMEOUT_SECONDS = 6000
V2B2_EVAL_RESERVE_SECONDS = 960.0
V2B2_MIN_ITER_MARGIN_SECONDS = 480.0
V2B2_GLOBAL_LADDER_CAP_USD = 107.0

V2B2_H4_BOUND_CODE_FILES: dict[str, str] = {
    "sgq4_common_sha256": "sgq4_common.py",
    "sgq4_dataset_sha256": "sgq4_dataset.py",
    "sgq4_lean_verifier_sha256": "sgq4_lean_verifier.py",
    "modal_sgq4_stage01_sha256": "modal_sgq4_stage01.py",
    "sgq4_stage1_sha256": "sgq4_stage1.py",
    "sgq4_v2_base_rlvr_sha256": "sgq4_v2_base_rlvr.py",
    "modal_sgq4_v2_base_rlvr_sha256": "modal_sgq4_v2_base_rlvr.py",
    "modal_sgq4_v2b1_braid_sha256": "modal_sgq4_v2b1_braid.py",
    "sgq4_v2b2_scaled_rlvr_sha256": "sgq4_v2b2_scaled_rlvr.py",
    "modal_sgq4_v2b2_scaled_rlvr_sha256": "modal_sgq4_v2b2_scaled_rlvr.py",
}


# ---------------------------------------------------------------------------
# 1. Budget, Cumulative Ledger, H4 Clearance & Config Fingerprinting
# ---------------------------------------------------------------------------


def validate_v2b2_budget_and_timeout(
    *,
    hard_budget_usd: float = V2B2_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2B2_DEFAULT_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Fail-closed budget and timeout guard enforcing <= $12.00 all-in conservative bound."""
    require_ok(
        is_strict_finite_number(hard_budget_usd) and 0.5 <= float(hard_budget_usd) <= V2B2_HARD_BUDGET_CAP_USD + 1e-9,
        "ERR_V2B2_BUDGET_CAP",
        f"hard_budget_usd={hard_budget_usd!r} exceeds V2B-2 hard cap ${V2B2_HARD_BUDGET_CAP_USD:.2f}",
    )
    require_ok(
        is_strict_int(timeout_seconds) and 600 <= int(timeout_seconds) <= 6240,
        "ERR_V2B2_TIMEOUT_BOUNDS",
        f"timeout_seconds={timeout_seconds!r} must be in [600, 6240]",
    )
    worst_gpu_usd = round((float(timeout_seconds) / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    worst_all_in_usd = round((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    require_ok(
        worst_all_in_usd <= float(hard_budget_usd) + 1e-9,
        "ERR_V2B2_WORST_CASE_EXCEEDS_CAP",
        f"timeout={timeout_seconds}s -> worst-case all-in ${worst_all_in_usd:.4f} > hard cap ${float(hard_budget_usd):.2f}",
    )
    return {
        "hard_budget_usd": round(float(hard_budget_usd), 4),
        "timeout_seconds": int(timeout_seconds),
        "all_in_rate_bound_usd_per_hr": H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
        "worst_case_gpu_conservative_usd": worst_gpu_usd,
        "worst_case_all_in_settled_usd": worst_all_in_usd,
        "within_hard_cap": True,
    }


def enforce_v2b2_cumulative_spend_guard(
    *,
    ledger_path: Path,
    worst_case_all_in_usd: float,
    v2b2_hard_cap_usd: float = V2B2_HARD_BUDGET_CAP_USD,
    global_ladder_cap_usd: float = V2B2_GLOBAL_LADDER_CAP_USD,
) -> dict[str, Any]:
    """Ensure prior + projected V2B-2 spend never breaches $12.00 stage cap or $107.00 ladder cap."""
    prior_total = 0.0
    prior_v2b2 = 0.0
    if ledger_path.is_file():
        led = load_strict_json_file(ledger_path)
        prior_total = float(led.get("cumulative_total_usd", 0.0))
        by_stage = dict(led.get("cumulative_usd_by_stage", {}))
        prior_v2b2 = float(by_stage.get("v2b2_scaled_rlvr", 0.0))
    proj_v2b2 = round(prior_v2b2 + float(worst_case_all_in_usd), 4)
    proj_total = round(prior_total + float(worst_case_all_in_usd), 4)
    require_ok(
        proj_v2b2 <= float(v2b2_hard_cap_usd) + 1e-9,
        "ERR_V2B2_STAGE_CAP_EXCEEDED",
        f"Projected V2B-2 cumulative ${proj_v2b2:.4f} > cap ${float(v2b2_hard_cap_usd):.2f}",
    )
    require_ok(
        proj_total <= float(global_ladder_cap_usd) + 1e-9,
        "ERR_V2B2_GLOBAL_CAP_EXCEEDED",
        f"Projected global EXP-SGQ4 cumulative ${proj_total:.4f} > cap ${float(global_ladder_cap_usd):.2f}",
    )
    return {
        "prior_global_usd": round(prior_total, 4),
        "prior_v2b2_usd": round(prior_v2b2, 4),
        "projected_v2b2_worst_case_usd": proj_v2b2,
        "projected_global_worst_case_usd": proj_total,
        "v2b2_hard_cap_usd": round(float(v2b2_hard_cap_usd), 4),
        "global_ladder_cap_usd": round(float(global_ladder_cap_usd), 4),
        "within_both_caps": True,
    }


def verify_v2b2_h4_clearance_receipt(
    h4_clearance_sha: str,
    receipt_path: Path,
    *,
    prereg_v2b2_path: Path = PREREG_V2B2_PATH,
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    eriksson_bundle_path: Path = ERIKSSON_BUNDLE_PATH,
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Cryptographically bind live EXP-SGQ4-V2B-2 spend to a blinded H4 (0-Claude) CLEAR_FOR_LIVE_SPEND (0|0) receipt."""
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
    require_ok(doc.get("study_id") == STUDY_ID_V2B2, "ERR_H4_STUDY_ID", f"Expected {STUDY_ID_V2B2!r}, got {doc.get('study_id')!r}")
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

    prereg_raw = read_regular_bytes(prereg_v2b2_path, allow_private_0600=True)
    expected_prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    require_ok(
        doc.get("prereg_v2b2_sha256") == expected_prereg_sha,
        "ERR_H4_PREREG_V2B2_SHA_MISMATCH",
        "H4 receipt prereg_v2b2_sha256 mismatch",
    )
    ds_summary = load_strict_json_file(dataset_summary_path)
    require_ok(
        doc.get("dataset_summary_payload_sha256") == ds_summary["payload_sha256"],
        "ERR_H4_DATASET_SHA_MISMATCH",
        "H4 receipt dataset_summary_payload_sha256 mismatch",
    )
    er_raw = read_regular_bytes(eriksson_bundle_path, allow_private_0600=True)
    er_sha = sha256_bytes(er_raw)
    require_ok(
        doc.get("eriksson_bundle_sha256") == er_sha,
        "ERR_H4_ERIKSSON_SHA_MISMATCH",
        "H4 receipt eriksson_bundle_sha256 mismatch",
    )

    for key_name, rel_file in V2B2_H4_BOUND_CODE_FILES.items():
        fp = study_dir / rel_file
        require_ok(fp.is_file(), "ERR_H4_BOUND_FILE_MISSING", f"Missing runtime module {rel_file}")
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
        ("b4_v2b1_live_sha256", "b4_v2b1_live_file"),
    ):
        rel_f = str(sealed_art.get(file_key, ""))
        exp_sha = str(sealed_art.get(sha_key, ""))
        require_ok(bool(rel_f) and HEX64_RE.match(exp_sha) is not None, "ERR_H4_BASELINE_PREREG_MISSING", f"Missing {sha_key}")
        art_p = study_dir / rel_f
        require_ok(art_p.is_file(), "ERR_H4_BASELINE_FILE_MISSING", f"Missing baseline artifact {rel_f}")
        act_sha = sha256_bytes(read_regular_bytes(art_p, allow_private_0600=True))
        require_ok(act_sha == exp_sha and doc.get(sha_key) == exp_sha, "ERR_H4_BASELINE_SHA_MISMATCH", f"Baseline SHA mismatch for {rel_f}")

    return {
        "clearance_verified": True,
        "h4_clearance_sha256": actual_sha,
        "reviewers": [str(r) for r in reviewers],
        "verdict": "CLEAR_FOR_LIVE_SPEND",
    }


def compute_v2b2_config_fingerprint(
    *,
    dataset_summary_payload_sha256: str,
    stage0_rollouts_sha256: str,
    eriksson_bundle_sha256: str,
    prereg_v2b2_sha256: str,
    code_shas: dict[str, str],
    sealed_baseline_shas: dict[str, str],
    rlvr_hyperparams: dict[str, Any],
) -> str:
    payload = {
        "study_id": STUDY_ID_V2B2,
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "stage0_rollouts_sha256": stage0_rollouts_sha256,
        "eriksson_bundle_sha256": eriksson_bundle_sha256,
        "prereg_v2b2_sha256": prereg_v2b2_sha256,
        "code_shas": dict(sorted(code_shas.items())),
        "sealed_baseline_shas": dict(sorted(sealed_baseline_shas.items())),
        "rlvr_hyperparams": rlvr_hyperparams,
    }
    return sha256_bytes(canonical_json_bytes(payload))


# ---------------------------------------------------------------------------
# 2. Aligned 5-Arm Sealed Baseline Extraction (A0, A2, A3B, A4, B4)
# ---------------------------------------------------------------------------


def extract_aligned_5arm_baseline_vectors(
    record_ids: list[str],
    *,
    prereg_v2b2: dict[str, Any],
    stage0_rollout_doc: dict[str, Any],
    study_dir: Path = STUDY_DIR,
) -> dict[str, Any]:
    """Load & SHA-verify all 5 sealed baseline arms (A0, A2, A3B, A4, B4) aligned to record_ids."""
    four = extract_aligned_4arm_baseline_vectors(
        record_ids,
        prereg_v2b1=prereg_v2b2,
        stage0_rollout_doc=stage0_rollout_doc,
        study_dir=study_dir,
    )
    sealed_art = dict(prereg_v2b2["sealed_baseline_artifacts"])
    b4_rel = str(sealed_art["b4_v2b1_live_file"])
    b4_exp_sha = str(sealed_art["b4_v2b1_live_sha256"])
    b4_path = study_dir / b4_rel
    b4_raw = read_regular_bytes(b4_path, allow_private_0600=True)
    b4_sha = sha256_bytes(b4_raw)
    require_ok(b4_sha == b4_exp_sha, "ERR_V2B2_B4_SHA", f"B4 live artifact SHA mismatch: {b4_sha[:16]} != {b4_exp_sha[:16]}")
    v2b1_live = loads_strict_json(b4_raw.decode("utf-8"))
    b4_arm = v2b1_live["stage_result"]["arm_results"]["B4"]
    p8_recs = list(b4_arm["pass8_eval"]["records"])
    rep_traces = list(b4_arm["repair3_eval"]["traces"])
    require_ok(
        len(p8_recs) == len(record_ids) and len(rep_traces) == len(record_ids),
        "ERR_V2B2_B4_LEN",
        f"B4 baseline length mismatch: p8={len(p8_recs)} rep={len(rep_traces)} expected={len(record_ids)}",
    )
    require_ok(
        [str(r["record_id"]) for r in p8_recs] == record_ids,
        "ERR_V2B2_B4_ALIGN",
        "B4 Pass@8 record_ids misaligned with paired test_pure_init order",
    )
    p1 = [bool(r.get("pass_at_1")) for r in p8_recs]
    p8 = [bool(r.get("pass_at_k")) for r in p8_recs]
    zs = [bool(t.get("solved_turn") == 1) for t in rep_traces]
    rep = [bool(t.get("solved") is True) for t in rep_traces]
    uni = [a or b for a, b in zip(p8, rep, strict=True)]

    exp_b4 = SEALED_BASELINES_5ARM_N200["B4_orth_braid"]
    require_ok(
        sum(p1) == int(exp_b4["pass1_count"])
        and sum(zs) == int(exp_b4["zero_shot_count"])
        and sum(rep) == int(exp_b4["repair3_count"])
        and sum(p8) == int(exp_b4["pass8_count"])
        and sum(uni) == int(exp_b4["union_count"]),
        "ERR_V2B2_B4_COUNTS",
        f"B4 counts mismatch SEALED_BASELINES_5ARM_N200: p1={sum(p1)} zs={sum(zs)} rep={sum(rep)} p8={sum(p8)} uni={sum(uni)}",
    )

    shas = dict(four["verified_artifact_shas"])
    shas["b4"] = b4_sha
    return {
        "a0": four["a0"],
        "a2": four["a2"],
        "a3b": four["a3b"],
        "a4": four["a4"],
        "b4": {"pass1": p1, "pass8": p8, "zero_shot": zs, "repair3": rep, "union": uni},
        "a0_tail_1_of_8_record_ids": four["a0_tail_1_of_8_record_ids"],
        "verified_artifact_shas": shas,
    }


# ---------------------------------------------------------------------------
# 3. Spawn-Isolated PyTorch Dr. GRPO Worker (B4 Anchor, Zero Extra VRAM)
# ---------------------------------------------------------------------------


def _v2b2_grpo_train_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Step B: Spawn-isolated PyTorch BF16 CPU-PLE Tamper-Shaped Dr. GRPO anchored to B4."""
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
    b4_base_model_path = str(cfg["b4_base_model_path"])
    iter_ckpt_dir = Path(str(cfg["iter_ckpt_dir"]))
    prev_adapter_path = str(cfg.get("prev_adapter_path") or "")
    hp = dict(cfg["rlvr_hyperparams"])
    v2b2_fp = str(cfg["v2b2_config_fingerprint_sha256"])
    expected_prereg_sha = str(cfg["expected_prereg_v2b2_sha256"])

    # Defense-in-depth inside training subprocess: verify PREREG SHA-256 & isolated checkpoint dir
    prereg_sub = Path("/root/sgq4/PREREG_SGQ4_V2B2_SCALED_RLVR.json")
    require_ok(
        prereg_sub.is_file() and sha256_bytes(read_regular_bytes(prereg_sub, allow_private_0600=True)) == expected_prereg_sha,
        "ERR_V2B2_PREREG_SUBPROC_SHA",
        "Training subprocess failed PREREG_SGQ4_V2B2_SCALED_RLVR.json SHA-256 check",
    )
    validate_v2b2_isolated_checkpoint_dir(str(cfg["checkpoint_subdir"]))

    active_groups_doc = load_strict_json_file(Path(str(cfg["active_groups_path"])))
    active_groups = list(active_groups_doc["active_groups"])

    t_sub0 = time.monotonic()
    tok = AutoTokenizer.from_pretrained(b4_base_model_path, trust_remote_code=True)
    pad_id = int(tok.pad_token_id) if tok.pad_token_id is not None else (int(tok.eos_token_id) if tok.eos_token_id is not None else 0)

    model_cfg = AutoConfig.from_pretrained(b4_base_model_path, trust_remote_code=True)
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
    experts_impl_active = "eager"
    try:
        model = model_cls.from_pretrained(b4_base_model_path, experts_implementation=experts_pref, **load_kwargs)
        experts_impl_active = experts_pref
    except Exception as _exc:
        print(f"[SGQ4-V2B2][iter {iter_idx}][load] fallback to eager: {_exc}", flush=True)
        model = model_cls.from_pretrained(b4_base_model_path, **load_kwargs)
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
    require_ok(len(ple_devs) > 0 and all(d == "cpu" for d in ple_devs), "ERR_V2B2_PLE_NOT_CPU", f"PLE devs={sorted(ple_devs)}")

    smoke_ids = torch.tensor([[1, 2, 3, 4]], dtype=torch.long, device="cuda:0")
    smoke_mask = torch.ones_like(smoke_ids)
    try:
        with torch.no_grad():
            _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
    except Exception as _smoke_exc:
        if experts_impl_active != "eager":
            print(f"[SGQ4-V2B2][iter {iter_idx}][smoke] grouped_mm smoke failed ({_smoke_exc}); switching to eager", flush=True)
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
        f"[SGQ4-V2B2][iter {iter_idx}][grpo_start] anchor=B4_orth active_groups={len(active_groups)} "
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
        ppo_epochs=int(hp.get("ppo_epochs", 1)),
        prompts_per_opt_step=int(hp.get("prompts_per_opt_step", 2)),
        micro_batch_size=int(hp.get("micro_batch_size", 1)),
        clip_eps=float(hp.get("clip_eps", 0.2)),
        kl_beta=float(hp.get("kl_beta", 0.02)),
        kl_stop_threshold=float(hp.get("kl_stop_threshold", 0.25)),
        kl_base_stop_threshold=float(hp.get("kl_base_stop_threshold", 0.40)),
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

    # Alias KL metric transparently to B4 anchor while retaining original field
    grpo_res["mean_k3_kl_to_b4_last"] = float(grpo_res["mean_k3_kl_to_base_last"])
    grpo_res["kl_to_b4_within_target_015"] = bool(float(grpo_res["mean_k3_kl_to_base_last"]) <= 0.15)
    grpo_res["clip_frac_within_target_005"] = bool(float(grpo_res["clip_fraction_mean"]) <= 0.05)

    lora_state_cpu = grpo_res.pop("lora_state_cpu")
    lora_meta = grpo_res.pop("lora_meta")

    iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
    weights_path = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
    tmp_weights = iter_ckpt_dir / f".{STAGE1_LORA_WEIGHTS_FILENAME}.tmp.{os.getpid()}"
    st_save_file(lora_state_cpu, str(tmp_weights), metadata={"format": "pt", "study_id": STUDY_ID_V2B2, "iter_idx": str(iter_idx)})
    os.replace(tmp_weights, weights_path)
    adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path))
    peak_vram_gib = round(float(torch.cuda.max_memory_allocated(0)) / float(1024**3), 4)

    adapter_cfg_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_lora_adapter_config.v1",
            "study_id": STUDY_ID_V2B2,
            "base_anchor": "B4_orth_0.20_2.0",
            "iter_idx": iter_idx,
            "model_id": model_id,
            "v2b2_config_fingerprint_sha256": v2b2_fp,
            "adapter_weights_filename": STAGE1_LORA_WEIGHTS_FILENAME,
            "adapter_weights_sha256": adapter_sha,
            "lora_rank": int(hp.get("lora_rank", 16)),
            "lora_alpha": int(hp.get("lora_alpha", 32)),
            "router_gate_scale_factor": 0.5,
            "ple_weights_sha256": str(grpo_res["ple_weights_sha256"]),
            "ple_bit_exact_unchanged": bool(grpo_res["ple_bit_exact_unchanged"]),
            "modules": lora_meta,
        }
    )
    adapter_cfg = dict(adapter_cfg_core)
    adapter_cfg["payload_sha256"] = sha256_bytes(canonical_json_bytes(adapter_cfg_core))
    write_atomic_text_lf(iter_ckpt_dir / STAGE1_LORA_META_FILENAME, dumps_pretty_json_lf(adapter_cfg))

    out_bundle_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_train_iter_bundle.v1",
            "study_id": STUDY_ID_V2B2,
            "iter_idx": iter_idx,
            "v2b2_config_fingerprint_sha256": v2b2_fp,
            "experts_implementation_active": experts_impl_active,
            "peak_train_vram_gib": peak_vram_gib,
            "train_wall_s": round(time.monotonic() - t_sub0, 3),
            "adapter_weights_path": str(weights_path),
            "adapter_weights_sha256": adapter_sha,
            "adapter_config_path": str(iter_ckpt_dir / STAGE1_LORA_META_FILENAME),
            "grpo_result": grpo_res,
        }
    )
    out_bundle = dict(out_bundle_core)
    out_bundle["payload_sha256"] = sha256_bytes(canonical_json_bytes(out_bundle_core))
    write_atomic_text_lf(iter_ckpt_dir / f"train_iter_{iter_idx}.json", dumps_pretty_json_lf(out_bundle))
    write_atomic_text_lf(Path(out_json_path), dumps_pretty_json_lf(out_bundle))
    print(
        f"[SGQ4-V2B2][iter {iter_idx}][grpo_done] steps={grpo_res['opt_steps_completed']} "
        f"kl_B4={grpo_res['mean_k3_kl_to_b4_last']} kl_old={grpo_res['mean_approx_kl_to_old_last']} "
        f"clip={grpo_res['clip_fraction_mean']} ent={grpo_res['mean_policy_entropy_last']} "
        f"peak_vram={peak_vram_gib}GiB adapter_sha={adapter_sha[:16]} wall={out_bundle['train_wall_s']}s",
        flush=True,
    )


# ---------------------------------------------------------------------------
# 4. Remote H200 Parent Orchestrator (Zero CUDA Context in Parent!)
# ---------------------------------------------------------------------------


def _join_or_kill_subproc(proc: Any, *, timeout_s: float, label: str) -> int:
    """Bounded subprocess join with explicit terminate -> kill + close cleanup so no GPU worker can hang."""
    proc.join(timeout=max(60.0, float(timeout_s)))
    if proc.is_alive():
        try:
            proc.terminate()
            proc.join(timeout=10.0)
        except Exception:
            pass
        if proc.is_alive():
            try:
                proc.kill()
                proc.join(timeout=5.0)
            except Exception:
                pass
        try:
            proc.close()
        except Exception:
            pass
        raise SGQ4Error("ERR_V2B2_SUBPROC_TIMEOUT", f"{label} exceeded bounded timeout={timeout_s:.1f}s and was terminated")
    rc = int(proc.exitcode) if proc.exitcode is not None else -1
    try:
        proc.close()
    except Exception:
        pass
    return rc


def execute_v2b2_scaled_rlvr_remote_h200(
    *,
    plan: dict[str, Any],
    data_dir: Path,
    ckpt_dir: Path,
    t_gpu0: float,
    timeout_s: int,
    commit_ckpt_vol_fn: Callable[[], None],
) -> dict[str, Any]:
    """Orchestrate EXP-SGQ4-V2B-2 B4-Init Tamper-Shaped Dr. GRPO (6/6 iters) + Held-Out n=200 Eval."""
    from safetensors.torch import load_file as st_load_file  # type: ignore[import-not-found]

    require_ok(
        type(plan.get("baseline_vectors")) is dict and all(k in plan["baseline_vectors"] for k in ("a0", "a2", "a3b", "a4", "b4")),
        "ERR_V2B2_PLAN_MISSING_BASELINES",
        "Remote plan missing required 5-arm baseline_vectors (a0/a2/a3b/a4/b4)",
    )
    root_dir = Path("/root/sgq4")
    prereg_path = root_dir / "PREREG_SGQ4_V2B2_SCALED_RLVR.json"
    require_ok(prereg_path.is_file(), "ERR_V2B2_PREREG_MISSING", "Missing PREREG_SGQ4_V2B2_SCALED_RLVR.json in container")
    prereg_raw = read_regular_bytes(prereg_path, allow_private_0600=True)
    prereg_sha = sha256_bytes(prereg_raw)
    require_ok(
        prereg_sha == str(plan.get("prereg_v2b2_sha256", "")),
        "ERR_V2B2_PREREG_SHA_MISMATCH",
        "Container PREREG_SGQ4_V2B2_SCALED_RLVR.json SHA-256 mismatch",
    )
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))

    # Mount-safe /checkpoints leaf preflight BEFORE any model load
    ckpt_subdir = str(prereg_doc["checkpoint_policy"]["adapter_volume_subdir"])
    validate_v2b2_isolated_checkpoint_dir(ckpt_subdir)
    v2b2_ckpt_dir = ckpt_dir / ckpt_subdir
    v2b2_ckpt_dir.mkdir(parents=True, exist_ok=True)
    preflight_p = v2b2_ckpt_dir / ".v2b2_preflight.tmp"
    write_atomic_text_lf(preflight_p, "ok\n")
    require_ok(_read_checkpoint_bytes_mount_safe(preflight_p) == b"ok\n", "ERR_V2B2_CKPT_PREFLIGHT", "Mount-safe preflight failed")
    preflight_p.unlink(missing_ok=True)

    # Verify dataset summary, Stage-0 rollout receipt, and sealed Eriksson bundle
    ds_summary = load_strict_json_file(data_dir / "dataset_summary.json")
    ds_sha = str(ds_summary["payload_sha256"])
    require_ok(ds_sha == str(plan["dataset_summary_payload_sha256"]), "ERR_V2B2_DS_SHA", "Dataset summary SHA mismatch")

    er_bundle_path = root_dir / "v2b2_eriksson_mit_pure_init.json"
    require_ok(er_bundle_path.is_file(), "ERR_V2B2_ER_MISSING", "Missing v2b2_eriksson_mit_pure_init.json in container")
    er_raw = read_regular_bytes(er_bundle_path, allow_private_0600=True)
    er_sha = sha256_bytes(er_raw)
    require_ok(er_sha == str(plan["eriksson_bundle_sha256"]), "ERR_V2B2_ER_SHA", "Container Eriksson bundle SHA mismatch")
    er_bundle = loads_strict_json(er_raw.decode("utf-8"))

    rollout_doc = plan["stage0_rollout_receipt"]
    expected_s0_sha = str(plan["stage0_rollouts_sha256"])
    val_s0 = validate_stage0_rollout_receipt_doc(
        rollout_doc,
        expected_dataset_sha256=ds_sha,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    require_ok(val_s0["payload_sha256"] == str(plan["stage0_rollouts_payload_sha256"]), "ERR_V2B2_S0_SHA", "Stage-0 payload SHA mismatch")

    hp = dict(prereg_doc["rlvr_hyperparams"])
    eval_pol = dict(prereg_doc["eval_policy"])
    pool_pol = dict(prereg_doc["prompt_pool_policy"])
    src_adp_cfg = dict(prereg_doc["source_adapters_readonly"])
    b4_cfg = dict(prereg_doc["b4_init_config"])
    model_id = str(prereg_doc["model_id"])

    code_shas = {
        k: sha256_bytes(read_regular_bytes(root_dir / rel, allow_private_0600=True))
        for k, rel in V2B2_H4_BOUND_CODE_FILES.items()
    }
    sealed_art = dict(prereg_doc["sealed_baseline_artifacts"])
    sealed_baseline_shas = {
        "a0": str(sealed_art["a0_stage0_live_sha256"]),
        "a2": str(sealed_art["a2_stage1_live_sha256"]),
        "a3b": str(sealed_art["a3b_stage1b_live_sha256"]),
        "a4": str(sealed_art["a4_v2_live_sha256"]),
        "b4": str(sealed_art["b4_v2b1_live_sha256"]),
    }
    v2b2_fp = compute_v2b2_config_fingerprint(
        dataset_summary_payload_sha256=ds_sha,
        stage0_rollouts_sha256=expected_s0_sha,
        eriksson_bundle_sha256=er_sha,
        prereg_v2b2_sha256=prereg_sha,
        code_shas=code_shas,
        sealed_baseline_shas=sealed_baseline_shas,
        rlvr_hyperparams=hp,
    )
    expected_fp = str(plan.get("v2b2_config_fingerprint_sha256", ""))
    if expected_fp:
        require_ok(
            v2b2_fp == expected_fp,
            "ERR_V2B2_FP_MISMATCH",
            f"Container config fingerprint {v2b2_fp[:16]} != plan {expected_fp[:16]}",
        )

    # 1. Mount-safe read-only load of sealed A2 & A4 adapters + exact B4 (0.20, 2.0 orth) merge
    adp_bundle = load_and_verify_source_adapters_mount_safe(
        ckpt_dir=ckpt_dir,
        source_cfg=src_adp_cfg,
        expected_module_count=int(src_adp_cfg.get("expected_lora_modules_count", 290)),
        expected_router_gate_count=int(src_adp_cfg.get("expected_router_gate_count", 40)),
        fail_on_persisted_g_dual=True,
    )
    b4_geom = compute_braid_geometry(
        state_a2=adp_bundle["a2"]["state"],
        meta_a2=adp_bundle["a2"]["modules"],
        state_a4=adp_bundle["a4"]["state"],
        meta_a4=adp_bundle["a4"]["modules"],
    )
    base_view_dir = Path("/tmp/sgq4_v2b2_base_model_view")
    local_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
    require_ok(local_view is not None, "ERR_V2B2_HF_CACHE_MISSING", f"Warm HF cache snapshot missing for {model_id}")

    b4_base_dir = Path("/tmp/sgq4_v2b2_b4_base")
    b4_merge_report = merge_braid_adapters_into_safetensors_dir(
        base_snapshot_dir=local_view,
        state_a2=adp_bundle["a2"]["state"],
        meta_a2=adp_bundle["a2"]["modules"],
        state_a4=adp_bundle["a4"]["state"],
        meta_a4=adp_bundle["a4"]["modules"],
        alpha=float(b4_cfg["alpha"]),
        beta=float(b4_cfg["beta"]),
        orthogonalize=bool(b4_cfg["orthogonalize"]),
        geometry=b4_geom,
        output_dir=b4_base_dir,
    )
    require_ok(int(b4_merge_report["ple_shards_modified"]) == 0, "ERR_V2B2_B4_PLE_MOD", "PLE modified during B4 base merge")
    require_ok(
        int(b4_merge_report["ple_tensors_verified_bit_exact"]) >= 1,
        "ERR_V2B2_B4_PLE_VACUOUS",
        "Expected >= 1 co-packed PLE tensor cryptographically verified in B4 base merge",
    )
    # Free source adapter CPU tensors immediately before training/vLLM
    b4_geom_summary = {k: v for k, v in b4_geom.items() if k != "per_module"}
    del adp_bundle, b4_geom
    gc.collect()
    print(
        f"[SGQ4-V2B2][b4_init_ready] cos={b4_geom_summary.get('global_cos_a2_a4')} "
        f"ple_verified={b4_merge_report['ple_tensors_verified_bit_exact']} "
        f"orth_res={b4_merge_report['max_dense_orth_rel_residual']} wall={b4_merge_report['merge_wall_s']}s",
        flush=True,
    )

    # 2. Materialize zero-leak expanded prompt pool (256 V2 + verified Pure-Init MIT Eriksson)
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

    pool_bundle = build_v2b2_scaled_prompt_pool(
        train_records=train_all_recs,
        val_records=val_all_recs,
        test_records=test_all_recs,
        stage0_rollout_doc=rollout_doc,
        eriksson_bundle=er_bundle,
        v2_base_pool_size=int(pool_pol.get("v2_base_pool_size", 256)),
        min_proof_chars=int(pool_pol.get("min_proof_chars", 25)),
        max_proof_chars=int(pool_pol.get("max_proof_chars", 320)),
        seed=int(hp.get("seed", 20261207)),
    )
    pool_records = pool_bundle["records"]
    expected_pool_size = int(pool_pol.get("actual_combined_pool_size", 416))
    require_ok(
        len(pool_records) == expected_pool_size,
        "ERR_V2B2_POOL_SIZE_MISMATCH",
        f"Combined pool size {len(pool_records)} != prereg expected {expected_pool_size}",
    )
    print(
        f"[SGQ4-V2B2][preflight] fp={v2b2_fp[:16]} pool={len(pool_records)} "
        f"(v2={pool_bundle['manifest']['v2_base_count']} + eriksson={pool_bundle['manifest']['eriksson_verified_pure_init_count']}) "
        f"modules={pool_bundle['manifest']['unique_modules_covered']} zero_leak=True "
        f"elapsed={time.monotonic() - t_gpu0:.2f}s",
        flush=True,
    )

    # 3. Build persistent training `.olean` prefix cache ONCE
    train_prefix_cache = SharedOleanPrefixCache(axiom_mode="pure_init")
    train_prefix_stats = train_prefix_cache.build_from_records(
        pool_records,
        workers=STAGE0_REMOTE_VERIFY_WORKERS,
        lean_timeout_s=max(20.0, float(STAGE0_LEAN_TIMEOUT_S)),
    )
    print(
        f"[SGQ4-V2B2][train_prefix_cache] ok={train_prefix_stats['compiled_ok']}/{train_prefix_stats['eligible_prefixes']} "
        f"wall={train_prefix_stats['build_wall_s']}s",
        flush=True,
    )

    # 4. Macro-iteration execution loop (6/6 completion guarantee inside hard wall budget!)
    num_iters = int(hp.get("num_macro_iters", 6))
    prompts_per_iter = int(hp.get("prompts_per_iter", 64))
    group_size = int(hp.get("group_size", 8))
    tamper_penalty = float(hp.get("tamper_penalty", -0.5))
    max_active_groups = int(hp.get("max_active_groups_per_iter", 24))
    tamper_0_of_8_reserve = int(hp.get("tamper_0_of_8_priority_reserve", 4))
    eval_reserve_s = float(prereg_doc["budget_policy"].get("eval_reserve_seconds", V2B2_EVAL_RESERVE_SECONDS))
    min_iter_margin_s = float(prereg_doc["budget_policy"].get("min_iter_margin_seconds", V2B2_MIN_ITER_MARGIN_SECONDS))
    train_loop_deadline = t_gpu0 + min(
        float(hp.get("max_rlvr_loop_wall_s", 4920.0)),
        max(600.0, float(timeout_s) - eval_reserve_s),
    )

    tmp_work_dir = Path(tempfile.mkdtemp(prefix="sgq4_v2b2_ipc_"))
    iter_merged_dir = Path("/tmp/sgq4_v2b2_iter_merged")
    final_merged_dir = Path("/tmp/sgq4_v2b2_final_merged")
    ctx = mp.get_context("spawn")

    history_solved_by_id: dict[str, list[int]] = {}
    history_tampered_by_id: dict[str, list[int]] = {}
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
            iter_ckpt_dir = v2b2_ckpt_dir / f"iter_{iter_idx}"
            iter_weights_p = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
            iter_meta_p = iter_ckpt_dir / STAGE1_LORA_META_FILENAME
            iter_train_p = iter_ckpt_dir / f"train_iter_{iter_idx}.json"
            iter_roll_p = iter_ckpt_dir / f"rollouts_iter_{iter_idx}.json"

            # Clean resume check bound to exact config fingerprint + adapter SHA
            resumed_iter = False
            if iter_weights_p.is_file() and iter_meta_p.is_file() and iter_train_p.is_file() and iter_roll_p.is_file():
                try:
                    c_meta = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_meta_p).decode("utf-8"))
                    c_tr = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_train_p).decode("utf-8"))
                    c_ro = loads_strict_json(_read_checkpoint_bytes_mount_safe(iter_roll_p).decode("utf-8"))
                    w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(iter_weights_p))
                    if (
                        c_meta.get("v2b2_config_fingerprint_sha256") == v2b2_fp
                        and c_tr.get("v2b2_config_fingerprint_sha256") == v2b2_fp
                        and c_ro.get("v2b2_config_fingerprint_sha256") == v2b2_fp
                        and c_meta.get("adapter_weights_sha256") == w_sha
                    ):
                        for rid, sc in c_ro.get("prompt_solved_counts", {}).items():
                            history_solved_by_id.setdefault(str(rid), []).append(int(sc))
                        for rid, tc in c_ro.get("prompt_penalized_counts", {}).items():
                            history_tampered_by_id.setdefault(str(rid), []).append(int(tc))
                        if "nvml_rollout" in c_ro:
                            nvml_rollout_segments.append(c_ro["nvml_rollout"])
                        if "nvml_train" in c_tr:
                            nvml_train_segments.append(c_tr["nvml_train"])
                        peak_train_vram_max_gib = max(peak_train_vram_max_gib, float(c_tr.get("peak_train_vram_gib", 0.0)))
                        last_adapter_weights_path = iter_weights_p
                        last_adapter_config_path = iter_meta_p
                        last_adapter_sha = w_sha
                        iters_completed = iter_idx + 1
                        resumed_iter_wall = float(c_tr.get("iter_total_wall_s", 0.0) or 0.0)
                        if resumed_iter_wall <= 0.0:
                            r_sum = dict(c_ro.get("summary", {}))
                            resumed_iter_wall = (
                                float(c_tr.get("train_wall_s", 0.0) or 0.0)
                                + float(r_sum.get("vllm_wall_s", 0.0) or 0.0)
                                + float(r_sum.get("verify_wall_s", 0.0) or 0.0)
                                + float(r_sum.get("merge_wall_s", 0.0) or 0.0)
                            )
                        if resumed_iter_wall > 0.0:
                            last_iter_wall_s = round(resumed_iter_wall, 3)
                        if bool(c_tr.get("grpo_result", {}).get("stopped_on_oom")):
                            stopped_on_oom = True
                        if bool(c_tr.get("grpo_result", {}).get("stopped_on_wall_budget")):
                            stopped_on_wall_budget = True
                        iter_summaries.append(
                            {
                                "iter_idx": iter_idx,
                                "resumed": True,
                                "rollout_summary": c_ro.get("summary", {}),
                                "train_summary": {k: v for k, v in c_tr.get("grpo_result", {}).items() if k != "step_metrics"},
                                "peak_train_vram_gib": float(c_tr.get("peak_train_vram_gib", 0.0)),
                                "train_wall_s": float(c_tr.get("train_wall_s", 0.0)),
                                "adapter_weights_sha256": w_sha,
                            }
                        )
                        resumed_iter = True
                        print(f"[SGQ4-V2B2][iter {iter_idx}] resumed cleanly (sha={w_sha[:16]})", flush=True)
                except Exception:
                    resumed_iter = False
            if resumed_iter:
                if stopped_on_oom or stopped_on_wall_budget:
                    break
                continue

            rem_loop_s = train_loop_deadline - time.monotonic()
            req_margin_s = max(min_iter_margin_s, 1.05 * last_iter_wall_s) if last_iter_wall_s > 0.0 else min_iter_margin_s
            if iter_idx > 0 and rem_loop_s < req_margin_s:
                stopped_on_wall_budget = True
                print(
                    f"[SGQ4-V2B2][iter {iter_idx}] remaining RLVR budget {rem_loop_s:.1f}s < margin {req_margin_s:.1f}s; "
                    f"exiting cleanly to Step C eval with iter_{iter_idx - 1} adapter",
                    flush=True,
                )
                break

            iter_prompts = select_v2b2_macro_iter_prompts(
                pool_records=pool_records,
                stage0_solved_by_id=pool_bundle["stage0_solved_by_id"],
                v2_fresh_record_ids=pool_bundle["v2_fresh_record_ids"],
                eriksson_record_ids=pool_bundle["eriksson_record_ids"],
                history_solved_by_id=history_solved_by_id,
                history_tampered_by_id=history_tampered_by_id,
                iter_idx=iter_idx,
                num_iters=num_iters,
                prompts_per_iter=prompts_per_iter,
                seed=int(hp.get("seed", 20261207)),
            )

            # Rollout model dir: exact B4 base at iter 0, Stage-2 delta-merge (B4 + dW_V2B2) at iter >= 1
            if iter_idx == 0:
                rollout_model_dir = str(b4_base_dir)
                merge_wall_s = 0.0
            else:
                require_ok(
                    last_adapter_weights_path is not None and last_adapter_config_path is not None,
                    "ERR_V2B2_PREV_ADAPTER_MISSING",
                    f"Missing prior adapter before iter {iter_idx}",
                )
                prev_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(last_adapter_config_path).decode("utf-8"))
                prev_w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(last_adapter_weights_path))
                require_ok(
                    prev_w_sha == str(prev_cfg.get("adapter_weights_sha256", ""))
                    and (last_adapter_sha is None or prev_w_sha == last_adapter_sha),
                    "ERR_V2B2_PREV_ADAPTER_SHA_DRIFT",
                    f"Prior adapter SHA mismatch before iter {iter_idx} merge: disk={prev_w_sha[:16]} cfg={str(prev_cfg.get('adapter_weights_sha256',''))[:16]}",
                )
                prev_state = st_load_file(str(last_adapter_weights_path.resolve()), device="cpu")
                m_rep = merge_v2b2_lora_onto_b4_base_safetensors_dir(
                    b4_base_dir=b4_base_dir,
                    lora_state=prev_state,
                    lora_meta=dict(prev_cfg["modules"]),
                    output_dir=iter_merged_dir,
                )
                del prev_state
                gc.collect()
                require_ok(int(m_rep["ple_shards_modified"]) == 0, "ERR_V2B2_PLE_ITER_MERGE", "PLE modified during iter merge")
                require_ok(int(m_rep["ple_tensors_verified_bit_exact"]) >= 1, "ERR_V2B2_PLE_ITER_VACUOUS", "Expected >=1 co-packed PLE tensor verified")
                rollout_model_dir = str(iter_merged_dir)
                merge_wall_s = float(m_rep["merge_wall_s"])
                print(
                    f"[SGQ4-V2B2][iter {iter_idx}][merge_onto_B4] rewritten={m_rep['touched_shards_rewritten']}/{m_rep['total_shards']} "
                    f"ple_verified={m_rep['ple_tensors_verified_bit_exact']} max_abs={m_rep['max_abs_delta_from_b4']} wall={merge_wall_s}s",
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
                ro_rc = _join_or_kill_subproc(p_ro, timeout_s=540.0, label=f"iter_{iter_idx}_vllm_rollout")
                require_ok(
                    ro_rc == 0 and ro_out_p.is_file(),
                    "ERR_V2B2_ROLLOUT_SUBPROC_FAIL",
                    f"Iter {iter_idx} vLLM rollout subprocess failed exitcode={ro_rc}",
                )
                ro_batch = load_strict_json_file(ro_out_p)
                ro_gen_tokens = int(ro_batch["generated_tokens"])
            finally:
                nvml_ro_summary = nvml_ro.stop_and_summarize(total_tokens=max(1, ro_gen_tokens))
                nvml_ro_summary["token_metric_unit"] = "rollout_generated_tokens_gpu_only"
            nvml_rollout_segments.append(nvml_ro_summary)

            td_ro = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ro["phase"] = f"iter_{iter_idx}_after_vllm_rollout"
            vram_teardown_checks.append(td_ro)
            require_ok(
                td_ro["within_teardown_limit"],
                "ERR_V2B2_VRAM_LEAK_ROLLOUT",
                f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after iter {iter_idx} rollout: {td_ro}",
            )

            require_ok(ro_batch is not None, "ERR_V2B2_ROLLOUT_BATCH_MISSING", "Missing rollout batch")
            raw_rollouts = list(ro_batch["rollouts"])

            # Step A2: Within-batch deduplicated Lean 4.36.0 verification (exact verdicts, faster wall time!)
            t_ver0 = time.monotonic()
            unique_items: list[tuple[dict[str, Any], str]] = []
            pair_to_uidx: dict[tuple[str, str], int] = {}
            slot_to_uidx: list[int] = []
            for ro in raw_rollouts:
                p_rec = iter_prompts[int(ro["prompt_index"])]
                cand = str(ro["candidate_proof"])
                pk = (str(p_rec["record_id"]), cand)
                uidx = pair_to_uidx.get(pk)
                if uidx is None:
                    uidx = len(unique_items)
                    pair_to_uidx[pk] = uidx
                    unique_items.append((p_rec, cand))
                slot_to_uidx.append(uidx)

            unique_verdicts, verify_dl_hit = _verify_candidates_batch_with_deadline(
                unique_items,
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
                    f"[SGQ4-V2B2][iter {iter_idx}][verify_deadline] Hit train_loop_deadline during rollout verification; "
                    f"aborting iter cleanly to preserve Step C eval reserve",
                    flush=True,
                )
                break
            verdicts = [unique_verdicts[uidx] for uidx in slot_to_uidx]

            # Group by prompt & compute exact tamper-shaped (-0.5 / 0 / +1/sqrt(c)) Dr. GRPO advantages
            by_prompt: list[list[tuple[dict[str, Any], dict[str, Any]]]] = [[] for _ in iter_prompts]
            for ro, ver in zip(raw_rollouts, verdicts, strict=True):
                by_prompt[int(ro["prompt_index"])].append((ro, ver))

            active_groups_all: list[dict[str, Any]] = []
            prompt_solved_counts: dict[str, int] = {}
            prompt_penalized_counts: dict[str, int] = {}
            total_verified = 0
            total_tampered = 0
            total_sorry = 0
            total_disallowed_ax_rej = 0
            total_acc_ax_viol = 0
            total_distinct_ast = 0
            n_zero_of_8 = 0
            n_frontier_1_7 = 0
            n_full_8_of_8 = 0
            n_tamper_active_0_of_8 = 0
            n_multimode_active_8_of_8 = 0
            n_single_mode_ge2 = 0
            n_ge2 = 0
            empty_completion_rollouts_dropped = 0
            n_eriksson_in_batch = sum(1 for r in iter_prompts if r.get("pool_source") == "eriksson_mit_pure_init")

            for p_idx, p_rec in enumerate(iter_prompts):
                pairs_raw = sorted(by_prompt[p_idx], key=lambda x: int(x[0]["attempt_index"]))
                # Filter non-empty prompt & completion tokens BEFORE computing group advantages so
                # run_v2_dr_grpo_macro_iter_torch never drops a rollout post-hoc and breaks sum(A)==0!
                pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
                for ro, ver in pairs_raw:
                    p_ids = ro.get("prompt_token_ids") or []
                    c_ids = ro.get("completion_token_ids") or []
                    if len(p_ids) >= 1 and len(c_ids) >= 1:
                        pairs.append((ro, ver))
                    else:
                        empty_completion_rollouts_dropped += 1

                outcomes: list[str] = []
                proof_txts: list[str] = []
                for ro, ver in pairs:
                    oc = classify_verdict_outcome(ver)
                    outcomes.append(oc)
                    proof_txts.append(str(ro["candidate_proof"]))
                    ec = str(ver.get("error_code", "") or "")
                    if oc == OUTCOME_VALID:
                        total_verified += 1
                    elif ec == "ERR_STATEMENT_TAMPERED":
                        total_tampered += 1
                    elif ec == "ERR_BANNED_SORRY":
                        total_sorry += 1
                    elif ec in ("ERR_DISALLOWED_AXIOM", "ERR_FORBIDDEN_AXIOM", "ERR_BANNED_AXIOM"):
                        total_disallowed_ax_rej += 1
                    if ver.get("verified") is True and ver.get("axiom_ok") is False:
                        total_acc_ax_viol += 1

                rid = str(p_rec["record_id"])
                if len(pairs) < 2:
                    sc = sum(1 for o in outcomes if o == OUTCOME_VALID)
                    pc = sum(1 for o in outcomes if o == OUTCOME_PENALIZED)
                    prompt_solved_counts[rid] = sc
                    prompt_penalized_counts[rid] = pc
                    history_solved_by_id.setdefault(rid, []).append(sc)
                    history_tampered_by_id.setdefault(rid, []).append(pc)
                    if sc == 0:
                        n_zero_of_8 += 1
                    else:
                        n_frontier_1_7 += 1
                    continue

                adv_info = compute_tamper_shaped_dr_grpo_group_advantages(
                    outcomes,
                    proof_txts,
                    statement_signature=str(p_rec["statement_signature"]),
                    tamper_penalty=tamper_penalty,
                )
                sc = int(adv_info["solved_count"])
                pc = int(adv_info["penalized_count"])
                prompt_solved_counts[rid] = sc
                prompt_penalized_counts[rid] = pc
                history_solved_by_id.setdefault(rid, []).append(sc)
                history_tampered_by_id.setdefault(rid, []).append(pc)
                total_distinct_ast += int(adv_info["distinct_valid_ast"])

                if sc == 0:
                    n_zero_of_8 += 1
                elif sc == group_size:
                    n_full_8_of_8 += 1
                else:
                    n_frontier_1_7 += 1

                if sc >= 2:
                    n_ge2 += 1
                    if adv_info["single_mode_in_group"]:
                        n_single_mode_ge2 += 1

                if adv_info["active"]:
                    gkind = str(adv_info["group_kind"])
                    if gkind == "tamper_shaping_0_of_8":
                        n_tamper_active_0_of_8 += 1
                    elif gkind == "multimode_8_of_8":
                        n_multimode_active_8_of_8 += 1
                    active_groups_all.append(
                        {
                            "record_id": rid,
                            "group_kind": gkind,
                            "solved_count": sc,
                            "penalized_count": pc,
                            "distinct_valid_ast": int(adv_info["distinct_valid_ast"]),
                            "mean_shaped_reward": float(adv_info["mean_shaped_reward"]),
                            "rollouts": [
                                {
                                    "attempt_index": int(ro["attempt_index"]),
                                    "jet_index": int(ro["jet_index"]),
                                    "prompt_token_ids": ro["prompt_token_ids"],
                                    "completion_token_ids": ro["completion_token_ids"],
                                    "reward": 1 if oc_j == OUTCOME_VALID else 0,
                                    "outcome": oc_j,
                                    "shaped_reward": float(sr_j),
                                    "multiplicity": int(c_j),
                                    "advantage": float(a_j),
                                }
                                for (ro, _ver), oc_j, sr_j, c_j, a_j in zip(
                                    pairs,
                                    outcomes,
                                    adv_info["shaped_rewards"],
                                    adv_info["multiplicities"],
                                    adv_info["advantages"],
                                    strict=True,
                                )
                            ],
                        }
                    )

            require_ok(total_acc_ax_viol == 0, "ERR_V2B2_ROLLOUT_ACC_AXIOM_VIOL", f"Accepted axiom violation in iter {iter_idx}")
            active_groups_selected, prio_stats = prioritize_active_groups_for_iter(
                active_groups_all,
                max_active_groups=max_active_groups,
                tamper_0_of_8_reserve=tamper_0_of_8_reserve,
                seed=int(hp.get("seed", 20261207)) + iter_idx * 31,
            )

            ro_summary = sanitize_json_neg_zero(
                {
                    "prompts_evaluated": len(iter_prompts),
                    "eriksson_prompts_in_batch": n_eriksson_in_batch,
                    "empty_completion_rollouts_dropped": empty_completion_rollouts_dropped,
                    "rollouts_verified_total": len(raw_rollouts),
                    "unique_pairs_verified": len(unique_items),
                    "verify_dedup_savings_pct": round(100.0 * (1.0 - float(len(unique_items)) / float(max(1, len(raw_rollouts)))), 2),
                    "rollouts_accepted": total_verified,
                    "attempt_accept_pct": round(100.0 * float(total_verified) / float(max(1, len(raw_rollouts))), 2),
                    "pass8_train_batch_pct": round(100.0 * float(n_frontier_1_7 + n_full_8_of_8) / float(max(1, len(iter_prompts))), 2),
                    "zero_of_8_prompts": n_zero_of_8,
                    "active_1_to_7_prompts": n_frontier_1_7,
                    "full_8_of_8_prompts": n_full_8_of_8,
                    "active_tamper_0_of_8_groups": n_tamper_active_0_of_8,
                    "active_multimode_8_of_8_groups": n_multimode_active_8_of_8,
                    "active_groups_all_nondegenerate": len(active_groups_all),
                    "active_groups_selected_for_train": len(active_groups_selected),
                    "active_group_priority_stats": prio_stats,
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
            )
            print(
                f"[SGQ4-V2B2][iter {iter_idx}][verify_done] acc={total_verified}/{len(raw_rollouts)} ({ro_summary['attempt_accept_pct']}%) "
                f"er_in_batch={n_eriksson_in_batch} frontier={n_frontier_1_7} tamp0={n_tamper_active_0_of_8} "
                f"sel_active={len(active_groups_selected)}/{len(active_groups_all)} 1mode={ro_summary['single_mode_ge2_pct']}% "
                f"tamp={total_tampered} sorry={total_sorry} dedup={len(unique_items)}/{len(raw_rollouts)} ver={verify_wall_s}s",
                flush=True,
            )

            iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
            roll_ckpt_doc = {
                "schema": "sgq4_v2b2_rollout_iter_summary.v1",
                "study_id": STUDY_ID_V2B2,
                "iter_idx": iter_idx,
                "v2b2_config_fingerprint_sha256": v2b2_fp,
                "summary": ro_summary,
                "prompt_solved_counts": prompt_solved_counts,
                "prompt_penalized_counts": prompt_penalized_counts,
                "nvml_rollout": nvml_ro_summary,
            }
            write_atomic_text_lf(iter_roll_p, dumps_pretty_json_lf(roll_ckpt_doc))

            if iter_merged_dir.exists():
                shutil.rmtree(iter_merged_dir, ignore_errors=True)

            # Step B: Spawn-isolated PyTorch Tamper-Shaped Dr. GRPO anchored strictly to B4!
            active_ipc_p = tmp_work_dir / f"active_groups_{iter_idx}.json"
            write_atomic_text_lf(
                active_ipc_p,
                json.dumps({"active_groups": active_groups_selected}, separators=(",", ":"), ensure_ascii=False) + "\n",
            )
            tr_cfg_p = tmp_work_dir / f"train_cfg_{iter_idx}.json"
            tr_out_p = tmp_work_dir / f"train_out_{iter_idx}.json"
            iter_lr = compute_v2_iter_lr(
                iter_idx,
                num_iters,
                lr_max=float(hp.get("lr_max", 7.5e-5)),
                lr_min=float(hp.get("lr_min", 2.5e-5)),
            )
            tr_cfg = {
                "iter_idx": iter_idx,
                "model_id": model_id,
                "b4_base_model_path": str(b4_base_dir),
                "iter_ckpt_dir": str(iter_ckpt_dir),
                "checkpoint_subdir": f"{ckpt_subdir}/iter_{iter_idx}",
                "prev_adapter_path": str(last_adapter_weights_path) if last_adapter_weights_path is not None else "",
                "active_groups_path": str(active_ipc_p),
                "rlvr_hyperparams": hp,
                "iter_lr": iter_lr,
                "v2b2_config_fingerprint_sha256": v2b2_fp,
                "expected_prereg_v2b2_sha256": prereg_sha,
                "iter_train_deadline_monotonic": train_loop_deadline,
            }
            write_atomic_text_lf(tr_cfg_p, dumps_pretty_json_lf(tr_cfg))

            nvml_tr = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
            nvml_tr.start()
            tr_tokens = 0
            nvml_tr_summary: dict[str, Any] | None = None
            try:
                p_tr = ctx.Process(target=_v2b2_grpo_train_subprocess_worker, args=(str(tr_cfg_p), str(tr_out_p)))
                p_tr.start()
                tr_join_cap_s = max(600.0, min(1200.0, (train_loop_deadline - time.monotonic()) + 180.0))
                tr_rc = _join_or_kill_subproc(p_tr, timeout_s=tr_join_cap_s, label=f"iter_{iter_idx}_grpo_train")
                require_ok(
                    tr_rc == 0 and tr_out_p.is_file(),
                    "ERR_V2B2_TRAIN_SUBPROC_FAIL",
                    f"Iter {iter_idx} PyTorch Dr. GRPO subprocess failed exitcode={tr_rc}",
                )
                td_tr = wait_for_gpu_vram_teardown(require_nvml=True)
                td_tr["phase"] = f"iter_{iter_idx}_after_grpo_train"
                vram_teardown_checks.append(td_tr)
                require_ok(
                    td_tr["within_teardown_limit"],
                    "ERR_V2B2_VRAM_LEAK_TRAIN",
                    f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after iter {iter_idx} train: {td_tr}",
                )
                tr_bundle = load_strict_json_file(tr_out_p)
                tr_tokens = int(tr_bundle["grpo_result"]["train_tokens_processed"])
            finally:
                nvml_tr_summary = nvml_tr.stop_and_summarize(total_tokens=max(1, tr_tokens))
                nvml_tr_summary["token_metric_unit"] = "grpo_train_tokens_processed"
            nvml_train_segments.append(nvml_tr_summary)

            last_iter_wall_s = round(time.monotonic() - t_iter_start, 3)
            tr_bundle["nvml_train"] = nvml_tr_summary
            tr_bundle["iter_total_wall_s"] = last_iter_wall_s
            write_atomic_text_lf(iter_train_p, dumps_pretty_json_lf(tr_bundle))
            commit_ckpt_vol_fn()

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
            "ERR_V2B2_NO_FINAL_ADAPTER",
            "No trained V2B-2 adapter produced before Step C eval",
        )

        # Persist final adapter cleanly under /checkpoints/v2b2_scaled_rlvr/final_adapter/
        final_adapter_dir = ckpt_dir / V2B2_FINAL_ADAPTER_SUBDIR
        final_adapter_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(last_adapter_weights_path, final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME)
        shutil.copy2(last_adapter_config_path, final_adapter_dir / STAGE1_LORA_META_FILENAME)
        final_adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME))
        require_ok(final_adapter_sha == last_adapter_sha, "ERR_V2B2_FINAL_ADAPTER_SHA", "Final adapter copy SHA mismatch")
        commit_ckpt_vol_fn()

        train_prefix_cache.cleanup()

        # Step C: Final Stage-2 Delta-Merge onto B4 Base + Held-Out test_pure_init n=200/200 Eval
        final_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_META_FILENAME).decode("utf-8"))
        require_ok(
            final_adapter_sha == str(final_cfg.get("adapter_weights_sha256", "")),
            "ERR_V2B2_FINAL_META_SHA",
            "Final adapter weights SHA mismatches adapter_config.json",
        )
        final_state = st_load_file(str((final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME).resolve()), device="cpu")
        final_merge_report = merge_v2b2_lora_onto_b4_base_safetensors_dir(
            b4_base_dir=b4_base_dir,
            lora_state=final_state,
            lora_meta=dict(final_cfg["modules"]),
            output_dir=final_merged_dir,
        )
        del final_state
        gc.collect()
        require_ok(int(final_merge_report["ple_shards_modified"]) == 0, "ERR_V2B2_PLE_FINAL_MERGE", "PLE modified on final merge")
        require_ok(int(final_merge_report["ple_tensors_verified_bit_exact"]) >= 1, "ERR_V2B2_PLE_FINAL_VACUOUS", "Expected >=1 co-packed PLE tensor verified")
        # Free b4_base_dir immediately before Step C vLLM eval to minimize /tmp ephemeral disk usage
        if b4_base_dir.exists():
            shutil.rmtree(b4_base_dir, ignore_errors=True)
        print(
            f"[SGQ4-V2B2][final_merge_onto_B4] rewritten={final_merge_report['touched_shards_rewritten']}/{final_merge_report['total_shards']} "
            f"ple_verified={final_merge_report['ple_tensors_verified_bit_exact']} "
            f"max_abs={final_merge_report['max_abs_delta_from_b4']} rms={final_merge_report['mean_rms_delta_from_b4']} "
            f"wall={final_merge_report['merge_wall_s']}s",
            flush=True,
        )

        test_by_id = {str(r["record_id"]): r for r in test_all_recs}
        tb = rollout_doc["test_eval_baseline"]
        paired_test_recs: list[dict[str, Any]] = []
        for rid in tb["record_ids"]:
            require_ok(rid in test_by_id, "ERR_V2B2_EVAL_REC_MISSING", f"Missing paired test record_id {rid}")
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
                    "v2_config_fingerprint_sha256": v2b2_fp,
                    "adapter_sha256": final_adapter_sha,
                    "eval_policy": eval_pol,
                    "v2_ckpt_dir": str(v2b2_ckpt_dir),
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
            ev_join_cap_s = max(600.0, (eval_deadline_mono - time.monotonic()) + 120.0)
            ev_rc = _join_or_kill_subproc(p_ev, timeout_s=ev_join_cap_s, label="final_vllm_eval")
            require_ok(
                ev_rc == 0 and eval_out_p.is_file(),
                "ERR_V2B2_EVAL_SUBPROC_FAIL",
                f"Final eval subprocess failed exitcode={ev_rc}",
            )
            td_ev = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ev["phase"] = "final_after_vllm_eval"
            vram_teardown_checks.append(td_ev)
            require_ok(
                td_ev["within_teardown_limit"],
                "ERR_V2B2_VRAM_LEAK_EVAL",
                f"GPU VRAM did not drop <= {V2_VRAM_TEARDOWN_MAX_GIB} GiB after final eval: {td_ev}",
            )
            ev_sub = load_strict_json_file(eval_out_p)
            eval_gen_tokens = int(ev_sub["eval_tokens_incremental"])
        finally:
            nvml_eval_summary = nvml_ev.stop_and_summarize(total_tokens=max(1, eval_gen_tokens))
            nvml_eval_summary["token_metric_unit"] = "generated_eval_tokens_incremental"
            commit_ckpt_vol_fn()

        # Step D: Aggregate Separated NVML, 5-Arm Paired Stats (vs A0/A2/A3B/A4/B4), Diversity & KG-V2B2
        nvml_rollout_agg = aggregate_nvml_phase_summaries(
            nvml_rollout_segments,
            phase_name="v2b2_vllm_rollout_gpu_only",
            token_metric_unit="rollout_generated_tokens_gpu_only",
        )
        nvml_train_agg = aggregate_nvml_phase_summaries(
            nvml_train_segments,
            phase_name="v2b2_dr_grpo_train",
            token_metric_unit="grpo_train_tokens_processed",
        )
        # Strict consistent 100% valid-sample NVML check across all 3 phases (matches prereg 1.0)
        eval_nvml_strict_ok = bool(
            isinstance(nvml_eval_summary, dict)
            and nvml_eval_summary.get("telemetry_complete") is True
            and int(nvml_eval_summary.get("pwr_fail_cnt", 1)) == 0
            and float(nvml_eval_summary.get("pwr_valid_ratio", 0.0)) == 1.0
        )
        nvml_all_complete = bool(
            nvml_rollout_agg.get("telemetry_complete") is True
            and int(nvml_rollout_agg.get("pwr_fail_cnt", 1)) == 0
            and float(nvml_rollout_agg.get("pwr_valid_ratio", 0.0)) == 1.0
            and nvml_train_agg.get("telemetry_complete") is True
            and int(nvml_train_agg.get("pwr_fail_cnt", 1)) == 0
            and float(nvml_train_agg.get("pwr_valid_ratio", 0.0)) == 1.0
            and eval_nvml_strict_ok
        )
        write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_nvml_rollout.json", dumps_pretty_json_lf(nvml_rollout_agg))
        write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_nvml_train.json", dumps_pretty_json_lf(nvml_train_agg))
        write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_nvml_eval.json", dumps_pretty_json_lf(nvml_eval_summary))

        ev_inner = ev_sub["eval_result"]
        a5_pass8 = ev_inner["test_pass8"]
        a5_repair = ev_inner["stage_repair"]
        eval_truncated = bool(ev_inner["deadline_truncated"])

        for rec_p8 in a5_pass8.get("records", []):
            src_rec = test_by_id.get(str(rec_p8["record_id"]), {})
            rec_p8["module_family"] = str(src_rec.get("module_family", src_rec.get("module", "unknown")))

        diversity_metrics = compute_v2_diversity_metrics(list(a5_pass8.get("records", [])))
        paired_stats: dict[str, Any] | None = None
        kill_gates: dict[str, Any] | None = None

        if (not eval_truncated) and len(a5_pass8.get("records", [])) == len(paired_test_recs):
            expected_rids = [str(r["record_id"]) for r in paired_test_recs]
            expected_tnames = [str(r["theorem_name"]) for r in paired_test_recs]
            require_ok(
                [str(r["record_id"]) for r in a5_pass8["records"]] == expected_rids,
                "ERR_V2B2_A5_PASS8_ALIGN_ID",
                "A5 Pass@8 records misaligned with paired_test_recs record_ids",
            )
            require_ok(
                [str(tr.get("theorem_name")) for tr in a5_repair.get("traces", [])] == expected_tnames,
                "ERR_V2B2_A5_REPAIR_ALIGN_NAME",
                "A5 repair3 traces misaligned with paired_test_recs theorem_names",
            )
            paired_stats = evaluate_v2b2_5arm_paired_stats(
                a5_pass8_records=list(a5_pass8["records"]),
                a5_repair_traces=list(a5_repair.get("traces", [])),
                baseline_vectors=plan["baseline_vectors"],
                bootstrap_reps=2000,
                seed=int(hp.get("seed", 20261207)),
            )
            kill_gates = evaluate_v2b2_kill_gates(
                diversity_metrics=diversity_metrics,
                paired_stats=paired_stats,
                iters_planned=num_iters,
                iters_completed=iters_completed,
                stopped_on_wall_budget=stopped_on_wall_budget,
                stopped_on_oom=stopped_on_oom,
                eval_deadline_truncated=eval_truncated,
                nvml_all_complete=nvml_all_complete,
            )
            write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_kill_gates.json", dumps_pretty_json_lf(kill_gates))
        else:
            trunc_core = {
                "schema": "sgq4_v2b2_kill_gates.v1",
                "study_id": STUDY_ID_V2B2,
                "protocol_complete": False,
                "KG-V2B2-1_completion_and_safety": {"passed": False, "checks": {"protocol_complete_6_of_6": False}},
                "KG-V2B2-2_diversity_and_single_shot": {"passed": False, "checks": {"eval_complete": False}},
                "KG-V2B2-3_primary_frontier_unlock": {"passed": False, "checks": {"eval_complete": False}},
                "all_kill_gates_passed": False,
                "verdict": "FAIL_CLOSED_EVAL_TRUNCATED",
                "observed": {
                    "eval_deadline_truncated": eval_truncated,
                    "evaluated_records": len(a5_pass8.get("records", [])),
                    "expected_records": len(paired_test_recs),
                },
            }
            kill_gates = dict(trunc_core)
            kill_gates["payload_sha256"] = sha256_bytes(canonical_json_bytes(trunc_core))
            write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_kill_gates.json", dumps_pretty_json_lf(kill_gates))

        # Export 100% of unique accepted test_pure_init proofs for Phase-4 independent local re-verification
        verified_test_items: list[dict[str, Any]] = []
        seen_pairs: set[tuple[str, str]] = set()
        for rec_p8 in a5_pass8.get("records", []):
            rid = str(rec_p8["record_id"])
            for p_str in rec_p8.get("verified_proofs", []):
                clean_p = str(p_str).strip()
                if clean_p and (rid, clean_p) not in seen_pairs:
                    seen_pairs.add((rid, clean_p))
                    verified_test_items.append({"record_id": rid, "source": "pass8", "proof": clean_p})
        for idx_tr, tr_rec in enumerate(a5_repair.get("traces", [])):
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
            "schema": "sgq4_v2b2_verified_test_proofs.v1",
            "study_id": STUDY_ID_V2B2,
            "adapter_weights_sha256": final_adapter_sha,
            "unique_accepted_proofs_count": len(verified_test_items),
            "items": verified_test_items,
        }
        verified_proofs_doc = dict(verified_proofs_core)
        verified_proofs_doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(verified_proofs_core))
        write_atomic_text_lf(v2b2_ckpt_dir / "v2b2_verified_test_proofs.json", dumps_pretty_json_lf(verified_proofs_doc))

        stage_res = sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2b2_remote_stage_result.v1",
                "study_id": STUDY_ID_V2B2,
                "v2b2_config_fingerprint_sha256": v2b2_fp,
                "prereg_v2b2_sha256": prereg_sha,
                "base_anchor": "B4_orth_0.20_2.0",
                "b4_geometry_summary": b4_geom_summary,
                "b4_base_merge_report": b4_merge_report,
                "adapter_volume_subdir": V2B2_FINAL_ADAPTER_SUBDIR,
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
                    "schema": "sgq4_v2b2_separated_nvml.v1",
                    "study_id": STUDY_ID_V2B2,
                    "all_phases_complete": nvml_all_complete,
                    "rollout": nvml_rollout_agg,
                    "train": nvml_train_agg,
                    "eval": nvml_eval_summary,
                },
                "eval_prefix_cache_stats": ev_inner.get("prefix_cache_stats"),
                "a5_pass8_eval": a5_pass8,
                "a5_repair3_eval": a5_repair,
                "a5_diversity_metrics": diversity_metrics,
                "a5_paired_stats": paired_stats,
                "v2b2_kill_gates": kill_gates,
                "verified_test_proofs_count": len(verified_test_items),
                "verified_test_proofs_payload_sha256": verified_proofs_doc["payload_sha256"],
                "verified_test_proofs_doc": verified_proofs_doc,
            }
        )
        write_atomic_text_lf(
            v2b2_ckpt_dir / "v2b2_final_result.json",
            dumps_pretty_json_lf({k: v for k, v in stage_res.items() if k != "verified_test_proofs_doc"}),
        )
        commit_ckpt_vol_fn()
        return stage_res
    finally:
        for d_rm in (tmp_work_dir, base_view_dir, b4_base_dir, iter_merged_dir, final_merged_dir):
            if d_rm.exists():
                shutil.rmtree(d_rm, ignore_errors=True)
        try:
            train_prefix_cache.cleanup()
        except Exception:
            pass


def _remote_sgq4_v2b2_h200_entrypoint(plan_json: str) -> str:
    """Modal H200 remote container entrypoint for EXP-SGQ4-V2B-2."""
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    import modal as _modal_remote  # type: ignore[import-not-found]

    t_gpu0 = time.monotonic()
    plan = loads_strict_json(plan_json)
    timeout_s = int(plan["budget_guard"]["timeout_seconds"])
    ckpt_vol_handle = _modal_remote.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=False)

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
        stage_res = execute_v2b2_scaled_rlvr_remote_h200(
            plan=plan,
            data_dir=Path("/root/sgq4/data"),
            ckpt_dir=Path("/checkpoints"),
            t_gpu0=t_gpu0,
            timeout_s=timeout_s,
            commit_ckpt_vol_fn=ckpt_vol_handle.commit,
        )
    except SGQ4Error as exc:
        raise RuntimeError(str(exc)) from None

    total_gpu_s = round(time.monotonic() - t_gpu0, 3)
    out = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_h200_remote_envelope.v1",
            "study_id": STUDY_ID_V2B2,
            "gpu_name": gpu_name,
            "gpu_vram_gib": gpu_vram_gib,
            "total_gpu_s": total_gpu_s,
            "peak_train_vram_max_gib": float(stage_res["peak_train_vram_max_gib"]),
            "stage_result": stage_res,
        }
    )
    return canonical_json_bytes(out).decode("utf-8")


# ---------------------------------------------------------------------------
# 5. Modal App Builder (Exact Cached Stage-0/1/V2/V2B-1 Base Image!) & Local Executor
# ---------------------------------------------------------------------------


def build_modal_v2b2_h200_app_spec(*, timeout_seconds: int = V2B2_DEFAULT_TIMEOUT_SECONDS) -> tuple[Any, Any]:
    """Construct Modal App + H200 function reusing the exact cached Qwen4 vLLM + Lean 4.36.0 base image."""
    import modal  # type: ignore[import-not-found]

    app = modal.App("exp-sgq4-v2b2-scaled-rlvr-h200")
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
        .add_local_file(str(STUDY_DIR / "modal_sgq4_v2b1_braid.py"), remote_path="/root/sgq4/modal_sgq4_v2b1_braid.py")
        .add_local_file(str(STUDY_DIR / "sgq4_v2b2_scaled_rlvr.py"), remote_path="/root/sgq4/sgq4_v2b2_scaled_rlvr.py")
        .add_local_file(str(STUDY_DIR / "modal_sgq4_v2b2_scaled_rlvr.py"), remote_path="/root/sgq4/modal_sgq4_v2b2_scaled_rlvr.py")
        .add_local_file(str(PREREG_PATH), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_file(str(PREREG_V2B2_PATH), remote_path="/root/sgq4/PREREG_SGQ4_V2B2_SCALED_RLVR.json")
        .add_local_file(str(ERIKSSON_BUNDLE_PATH), remote_path="/root/sgq4/v2b2_eriksson_mit_pure_init.json")
        .add_local_dir(str(STUDY_DIR / "data"), remote_path="/root/sgq4/data")
    )

    if __name__ == "__main__":
        remote_target = importlib.import_module("modal_sgq4_v2b2_scaled_rlvr")._remote_sgq4_v2b2_h200_entrypoint
    else:
        remote_target = _remote_sgq4_v2b2_h200_entrypoint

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


def build_v2b2_dry_run_plan(
    *,
    hard_budget_usd: float = V2B2_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2B2_DEFAULT_TIMEOUT_SECONDS,
    stage0_rollout_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
) -> dict[str, Any]:
    """Build & validate the complete $0 EXP-SGQ4-V2B-2 dry-run plan (zero Modal spend)."""
    budget_guard = validate_v2b2_budget_and_timeout(hard_budget_usd=hard_budget_usd, timeout_seconds=timeout_seconds)
    cum_guard = enforce_v2b2_cumulative_spend_guard(
        ledger_path=ledger_path if ledger_path is not None else SPEND_LEDGER_PATH,
        worst_case_all_in_usd=float(budget_guard["worst_case_all_in_settled_usd"]),
        v2b2_hard_cap_usd=float(hard_budget_usd),
    )
    prereg_raw = read_regular_bytes(PREREG_V2B2_PATH, allow_private_0600=True)
    prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    validate_v2b2_isolated_checkpoint_dir(str(prereg_doc["checkpoint_policy"]["adapter_volume_subdir"]))

    ds_summary = load_strict_json_file(DATASET_SUMMARY_PATH)
    er_raw = read_regular_bytes(ERIKSSON_BUNDLE_PATH, allow_private_0600=True)
    er_sha = sha256_bytes(er_raw)
    er_doc = loads_strict_json(er_raw.decode("utf-8"))
    require_ok(
        str(er_doc.get("source_eriksson_jsonl_sha256", "")) == ERIKSSON_SOURCE_JSONL_SHA256,
        "ERR_V2B2_DRY_ER_SRC_SHA",
        "Eriksson bundle source SHA mismatch",
    )

    s0_path = stage0_rollout_receipt_path if stage0_rollout_receipt_path is not None else (ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    s0_raw = read_regular_bytes(s0_path, allow_private_0600=True)
    s0_sha = sha256_bytes(s0_raw)
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=s0_sha,
        dataset_summary_path=DATASET_SUMMARY_PATH,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    baseline_check = extract_aligned_5arm_baseline_vectors(
        list(s0_val["doc"]["test_eval_baseline"]["record_ids"]),
        prereg_v2b2=prereg_doc,
        stage0_rollout_doc=s0_val["doc"],
    )

    hp = dict(prereg_doc["rlvr_hyperparams"])
    pool_pol = dict(prereg_doc["prompt_pool_policy"])
    est = estimate_v2b2_wall_and_cost(
        num_macro_iters=int(hp.get("num_macro_iters", 6)),
        prompts_per_iter=int(hp.get("prompts_per_iter", 64)),
        group_size=int(hp.get("group_size", 8)),
        ppo_epochs=int(hp.get("ppo_epochs", 1)),
        max_active_groups_per_iter=int(hp.get("max_active_groups_per_iter", 24)),
        pool_size=int(pool_pol.get("v2_base_pool_size", 256)) + int(er_doc.get("verified_pure_init_count", 0)),
        timeout_seconds=int(timeout_seconds),
        hard_budget_cap_usd=float(hard_budget_usd),
    )
    require_ok(est["fits_hard_budget_cap"] and est["fits_timeout_with_6iter_margin"], "ERR_V2B2_EST_EXCEEDS_CAP", f"Wall/cost est fails: {est}")

    code_shas = {
        k: sha256_bytes(read_regular_bytes(STUDY_DIR / rel, allow_private_0600=True))
        for k, rel in V2B2_H4_BOUND_CODE_FILES.items()
    }
    fp = compute_v2b2_config_fingerprint(
        dataset_summary_payload_sha256=str(ds_summary["payload_sha256"]),
        stage0_rollouts_sha256=s0_sha,
        eriksson_bundle_sha256=er_sha,
        prereg_v2b2_sha256=prereg_sha,
        code_shas=code_shas,
        sealed_baseline_shas=baseline_check["verified_artifact_shas"],
        rlvr_hyperparams=hp,
    )

    plan_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_dry_run_plan.v1",
            "study_id": STUDY_ID_V2B2,
            "modal_profile": REQUIRED_MODAL_PROFILE,
            "v2b2_config_fingerprint_sha256": fp,
            "prereg_v2b2_file": "PREREG_SGQ4_V2B2_SCALED_RLVR.json",
            "prereg_v2b2_sha256": prereg_sha,
            "dataset_summary_payload_sha256": str(ds_summary["payload_sha256"]),
            "stage0_rollouts_sha256": s0_sha,
            "stage0_rollouts_payload_sha256": str(s0_val["payload_sha256"]),
            "eriksson_bundle_sha256": er_sha,
            "eriksson_bundle_payload_sha256": str(er_doc["payload_sha256"]),
            "eriksson_verified_pure_init_count": int(er_doc["verified_pure_init_count"]),
            "sealed_baseline_artifact_shas": baseline_check["verified_artifact_shas"],
            "budget_guard": budget_guard,
            "cumulative_spend_guard": cum_guard,
            "wall_budget_estimate": est,
            "b4_init_config": prereg_doc["b4_init_config"],
            "rlvr_hyperparams": hp,
            "prompt_pool_policy": pool_pol,
            "checkpoint_policy": prereg_doc["checkpoint_policy"],
            "eval_policy": prereg_doc["eval_policy"],
        }
    )
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def _write_v2b2_spend_receipt_safe(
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
    core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_modal_spend_receipt.v1",
            "study_id": STUDY_ID_V2B2,
            "stage": "v2b2_scaled_rlvr",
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
    )
    rcpt = dict(core)
    rcpt["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(receipt_path, dumps_pretty_json_lf(rcpt))

    if update_ledger and ledger_path.is_file():
        ledger = load_strict_json_file(ledger_path)
        by_stage = dict(ledger.get("cumulative_usd_by_stage", {}))
        by_stage["v2b2_scaled_rlvr"] = round(float(by_stage.get("v2b2_scaled_rlvr", 0.0)) + all_in_bound_usd, 4)
        ledger["cumulative_usd_by_stage"] = by_stage
        ledger["cumulative_total_usd"] = round(sum(float(v) for v in by_stage.values()), 4)
        runs = list(ledger.get("runs", []))
        runs.append(
            {
                "study_id": STUDY_ID_V2B2,
                "stage": "v2b2_scaled_rlvr",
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


def execute_live_v2b2_modal(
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
    """Execute live EXP-SGQ4-V2B-2 on Modal 1x H200 with strict H4, profile, zero-apps, and <= $12.00 cap."""
    budget = plan["budget_guard"]
    bg_live = validate_v2b2_budget_and_timeout(
        hard_budget_usd=float(budget["hard_budget_usd"]),
        timeout_seconds=int(budget["timeout_seconds"]),
    )
    led_out = ledger_path if ledger_path is not None else SPEND_LEDGER_PATH
    enforce_v2b2_cumulative_spend_guard(
        ledger_path=led_out,
        worst_case_all_in_usd=float(bg_live["worst_case_all_in_settled_usd"]),
        v2b2_hard_cap_usd=float(budget["hard_budget_usd"]),
    )
    verify_v2b2_h4_clearance_receipt(
        h4_clearance_sha,
        h4_receipt_path,
        prereg_v2b2_path=PREREG_V2B2_PATH,
        dataset_summary_path=DATASET_SUMMARY_PATH,
        eriksson_bundle_path=ERIKSSON_BUNDLE_PATH,
    )

    prereg_live = load_strict_json_file(PREREG_V2B2_PATH)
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
    remote_plan["baseline_vectors"] = extract_aligned_5arm_baseline_vectors(
        record_ids,
        prereg_v2b2=prereg_live,
        stage0_rollout_doc=s0_val["doc"],
    )

    if remote_executor is None:
        enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, check_active_cli=True)
        query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    rcpt_out = spend_receipt_path if spend_receipt_path is not None else (ARTIFACTS_DIR / "MODAL_SPEND_RECEIPT_V2B2_SCALED_RLVR.json")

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
            app, remote_fn = build_modal_v2b2_h200_app_spec(timeout_seconds=int(budget["timeout_seconds"]))
            with _modal_mod.enable_output():
                with app.run():
                    raw_json = remote_fn.remote(plan_json)
        remote_res = loads_strict_json(raw_json)
        require_ok(type(remote_res) is dict, "ERR_V2B2_REMOTE_JSON", "Remote H200 result must be JSON dict")
        gpu_name = str(remote_res.get("gpu_name", gpu_name))
        total_gpu_s = float(remote_res.get("total_gpu_s", 0.0))
    except Exception as exc:
        run_err = f"{type(exc).__name__}: {exc}"
        raise
    finally:
        client_wall_s = time.monotonic() - t0
        active_post: int | None = None
        if remote_executor is None:
            for _ in range(8):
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
        spend_rcpt = _write_v2b2_spend_receipt_safe(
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

    require_ok(remote_res is not None, "ERR_V2B2_NO_RESULT", "Missing remote result")
    stage_res = remote_res["stage_result"]
    vproofs = stage_res.pop("verified_test_proofs_doc", None)
    if vproofs is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2b2_verified_test_proofs.json", dumps_pretty_json_lf(vproofs))
    if stage_res.get("v2b2_kill_gates") is not None:
        write_atomic_text_lf(ARTIFACTS_DIR / "v2b2_kill_gates_receipt.json", dumps_pretty_json_lf(stage_res["v2b2_kill_gates"]))

    remote_res["spend_receipt"] = spend_rcpt
    write_atomic_text_lf(ARTIFACTS_DIR / "v2b2_live_h200_result.json", dumps_pretty_json_lf(remote_res))
    return remote_res


# ---------------------------------------------------------------------------
# 6. Phase-4 Independent Local Re-Verification (workers=1, <150 MiB RSS, ORPHAN=0)
# ---------------------------------------------------------------------------


def _peak_self_rss_mib() -> float:
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return round(float(ru.ru_maxrss) / 1024.0, 2)


def run_local_reverify_v2b2(
    *,
    proofs_json_path: Path,
    report_out_path: Path,
    lean_timeout_s: float = 20.0,
    leanchecker_timeout_s: float = 90.0,
) -> dict[str, Any]:
    """Independently re-verify 100% of unique accepted A5 test_pure_init proofs via local leanchecker --fresh."""
    t0 = time.monotonic()
    doc = load_strict_json_file(proofs_json_path)
    recorded_sha = str(doc.get("payload_sha256", ""))
    core_for_sha = {k: v for k, v in doc.items() if k != "payload_sha256"}
    computed_sha = sha256_bytes(canonical_json_bytes(core_for_sha))
    require_ok(
        bool(recorded_sha) and recorded_sha == computed_sha,
        "ERR_REVERIFY_PAYLOAD_SHA",
        f"Verified proofs payload_sha256 mismatch: {recorded_sha[:16]} != {computed_sha[:16]}",
    )
    items = list(doc.get("items", []))
    adapter_sha = str(doc.get("adapter_weights_sha256", ""))
    require_ok(len(items) > 0, "ERR_REVERIFY_EMPTY", "No accepted proofs found to re-verify")
    live_res_p = proofs_json_path.parent / "v2b2_live_h200_result.json"
    if live_res_p.is_file():
        live_doc = load_strict_json_file(live_res_p)
        live_adp_sha = str(live_doc.get("stage_result", {}).get("final_adapter_weights_sha256", ""))
        require_ok(
            bool(live_adp_sha) and adapter_sha == live_adp_sha,
            "ERR_REVERIFY_LIVE_ADAPTER_SHA",
            f"Proofs bundle adapter SHA {adapter_sha[:16]} != live result {live_adp_sha[:16]}",
        )

    mod_sources = load_strict_json_file(DATA_DIR / "module_sources.json")
    test_by_id: dict[str, dict[str, Any]] = {}
    for ln in (DATA_DIR / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            rec = materialize_record(loads_strict_json(ln), mod_sources)
            test_by_id[str(rec["record_id"])] = rec

    needed_ids = sorted({str(it["record_id"]) for it in items})
    needed_recs: list[dict[str, Any]] = []
    for rid in needed_ids:
        require_ok(rid in test_by_id, "ERR_REVERIFY_REC_MISSING", f"Record {rid} missing from test_pure_init.jsonl")
        needed_recs.append(test_by_id[rid])

    passed = 0
    failed = 0
    axiom_violations = 0
    failures: list[dict[str, Any]] = []

    with SharedOleanPrefixCache(axiom_mode="pure_init") as prefix_cache:
        pfx_stats = prefix_cache.build_from_records(
            needed_recs,
            workers=1,
            lean_timeout_s=max(20.0, float(lean_timeout_s)),
        )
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
                        "error_code": ver.get("error_code"),
                        "error_detail": str(ver.get("error_detail", ""))[:200],
                    }
                )

    core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_local_reverify_report.v1",
            "study_id": STUDY_ID_V2B2,
            "adapter_weights_sha256": adapter_sha,
            "workers": 1,
            "deadline_stopped": bool(dl_stopped),
            "solved_union_theorems": len(needed_ids),
            "unique_accepted_proofs_tested": len(items),
            "passed_leanchecker_fresh": passed,
            "failed_count": failed,
            "axiom_violations": axiom_violations,
            "all_passed": (not dl_stopped and failed == 0 and axiom_violations == 0 and passed == len(items)),
            "failures": failures,
            "prefix_cache_stats": pfx_stats,
            "peak_self_rss_mib": _peak_self_rss_mib(),
            "wall_s": round(time.monotonic() - t0, 2),
        }
    )
    report = dict(core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(report_out_path, dumps_pretty_json_lf(report))
    return report


# ---------------------------------------------------------------------------
# 7. CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V2B-2 Scaled Tamper-Shaped Dr. GRPO from B4 Braid H200 Runner")
    parser.add_argument("--dry-run", action="store_true", help="Build and validate $0 dry-run plan")
    parser.add_argument("--live", action="store_true", help="Execute live Modal 1x H200 run (requires H4 clearance)")
    parser.add_argument("--reverify-local", action="store_true", help="Run Phase-4 local 1-worker leanchecker --fresh verification")
    parser.add_argument("--budget-usd", type=float, default=V2B2_HARD_BUDGET_CAP_USD)
    parser.add_argument("--timeout-seconds", type=int, default=V2B2_DEFAULT_TIMEOUT_SECONDS)
    parser.add_argument("--h4-clearance-sha", type=str, default="")
    parser.add_argument("--h4-receipt", type=str, default="")
    parser.add_argument("--plan-out", type=str, default=str(ARTIFACTS_DIR / "v2b2_dry_run_plan.json"))
    parser.add_argument("--proofs-in", type=str, default=str(ARTIFACTS_DIR / "v2b2_verified_test_proofs.json"))
    parser.add_argument("--reverify-out", type=str, default=str(ARTIFACTS_DIR / "v2b2_local_reverify_report.json"))
    args = parser.parse_args(argv)

    if args.reverify_local:
        rep = run_local_reverify_v2b2(
            proofs_json_path=Path(args.proofs_in),
            report_out_path=Path(args.reverify_out),
        )
        print(dumps_pretty_json_lf(rep))
        return 0 if rep["all_passed"] else 1

    plan = build_v2b2_dry_run_plan(
        hard_budget_usd=float(args.budget_usd),
        timeout_seconds=int(args.timeout_seconds),
    )
    if args.dry_run or not args.live:
        write_atomic_text_lf(Path(args.plan_out), dumps_pretty_json_lf(plan))
        print(dumps_pretty_json_lf(plan))
        return 0

    require_ok(bool(args.h4_clearance_sha) and bool(args.h4_receipt), "ERR_H4_ARGS_REQUIRED", "--live requires --h4-clearance-sha and --h4-receipt")
    res = execute_live_v2b2_modal(
        plan=plan,
        h4_clearance_sha=str(args.h4_clearance_sha),
        h4_receipt_path=Path(args.h4_receipt),
    )
    sr = res["stage_result"]
    print(
        json.dumps(
            {
                "study_id": STUDY_ID_V2B2,
                "iters_completed": sr["iters_completed"],
                "iters_planned": sr["iters_planned"],
                "verdict": (sr.get("v2b2_kill_gates") or {}).get("verdict"),
                "spend_receipt": res["spend_receipt"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
