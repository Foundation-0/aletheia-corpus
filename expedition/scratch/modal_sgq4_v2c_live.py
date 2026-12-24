#!/usr/bin/env python3
"""EXP-SGQ4-V2C Live Modal H200 Runner (PI-Greenlit U-1 Execution).

Implements the exact preregistered U-1 EXP-SGQ4-V2C-ASYM-DRGRPO-CASCADE pipeline
(prereg_bundle_sha256: 609ceffff10f, hard spend cap <= $8.00) on Modal 1x H200
under unique app name `sgq4-v2c-dec08` and profile `ahraz-arifuddin` ONLY:
  1. B4_orth_0.20_2.0 base merge (theta_0 + 0.20*dW_A2 + 2.0*dW_A4^perp) with
     cryptographic pre/post uint8 SHA-256 verification of co-packed BF16 PLE tensors.
  2. 256-prompt zero-leak in-domain Pure-Init Lean 4.36.0 pool + 10%/5% epoch anchor
     difficulty filter (`epoch_anchor_difficulty_filter` from `sgq4_v2c_core.py`).
  3. Asymmetric-Clip Dr.GRPO advantages (`compute_asym_clip_dr_grpo_advantages`:
     A_safe = min(0, r - r_bar) for r <= 0; +1/c^0.25 AST dedup, -0.5 tamper, 0 honest
     fail; DetReduce-TSD fixed-point reduction q_bits=30; 0 sign inversions).
  4. Dense Same-SFT Specialist Cascade-2 MOPD bridge (`B4` generalist/safety + frozen
     `A5` whitening/diversity LoRA swapped zero-extra-VRAM on A5-routed groups) with
     truncated IS [0.5, 2.0], Schulman k3 KL to B4 (beta=0.02, bound <= 0.15), and
     DetReduce-TSD r_t == 1 parity verification.
  5. Full held-out test_pure_init (n=200/200, T=0.7, top_p=0.8, top_k=20) Pass@8 +
     repair3 eval with leanchecker --fresh RC=0, 6-arm paired McNemar & 2,000-rep
     bootstrap stats (vs A0/A2/A3B/A4/B4/A5), separated 3-phase real NVML telemetry,
     and independent Phase-4 local leanchecker --fresh re-verification.

Strict Governance:
  - Strict H4: ZERO Claude models/CLIs.
  - Unique Modal app name: `sgq4-v2c-dec08` (NEVER touches or checks sibling apps).
  - Read-only on `studies/siligoedel-qwen4/` and the 7 sealed files in `scratch/sgq4_v2c/`.
  - Isolated checkpoints ONLY under `/checkpoints/v2c_asym_drgrpo_cascade/` (WEIGHTS=0 locally).
  - Zero bare assert statements; zero host-path literals; LF-only; PYTHONDONTWRITEBYTECODE=1.
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import gc
import importlib
import inspect
import json
import math
import multiprocessing as mp
import os
import random
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable

_THIS_DIR = Path(__file__).resolve().parent
_V2C_DIR = _THIS_DIR / "sgq4_v2c"
_STUDY_DIR_LOCAL = _THIS_DIR.parent / "studies" / "siligoedel-qwen4"
_REMOTE_ROOT = Path("/root/sgq4")

for _p in (_THIS_DIR, _V2C_DIR, _STUDY_DIR_LOCAL, _REMOTE_ROOT):
    try:
        if _p.is_dir() and str(_p) not in sys.path:
            sys.path.insert(0, str(_p))
    except OSError:
        pass

from modal_sgq4_stage01 import (
    H200_CONSERVATIVE_RATE_USD_PER_HR,
    H200_CONTAINER_CPUS,
    H200_CONTAINER_RAM_GIB,
    H200_RATE_USD_PER_HR,
    MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    REQUIRED_MODAL_PROFILE,
    STAGE0_LEAN_TIMEOUT_S,
    STAGE0_LEANCHECKER_TIMEOUT_S,
    STAGE0_REMOTE_VERIFY_WORKERS,
    NvmlEnergyMonitor,
    _read_checkpoint_bytes_mount_safe,
    _verify_candidates_batch_with_deadline,
    enforce_modal_profile_guard,
    load_and_validate_stage0_rollout_receipt,
    parse_modal_app_list_json,
    validate_stage0_rollout_receipt_doc,
)
from modal_sgq4_v2_base_rlvr import (
    V2_VRAM_TEARDOWN_MAX_GIB,
    _v2_vllm_eval_subprocess_worker,
    _v2_vllm_rollout_subprocess_worker,
    wait_for_gpu_vram_teardown,
)
from modal_sgq4_v2b1_braid import (
    compute_braid_geometry,
    load_and_verify_source_adapters_mount_safe,
    merge_braid_adapters_into_safetensors_dir,
)
from modal_sgq4_v2b2_scaled_rlvr import (
    _join_or_kill_subproc,
    extract_aligned_5arm_baseline_vectors,
)
from modal_sgq4_v2c_launcher import (
    V2C_HARD_BUDGET_CAP_USD,
    build_v2c_dry_run_plan,
    enforce_v2c_cumulative_spend_guard,
    validate_modal_profile_name,
    validate_v2c_budget_and_timeout,
)
from sgq4_common import (
    SGQ4Error,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from sgq4_lean_verifier import SharedOleanPrefixCache, verify_proofs_batch
from sgq4_stage1 import (
    STAGE1_EVAL_DEADLINE_MARGIN_S,
    STAGE1_LORA_META_FILENAME,
    STAGE1_LORA_WEIGHTS_FILENAME,
    _paired_bootstrap_diff_ci,
    compute_exact_mcnemar_test,
    prepare_local_hf_snapshot_dir,
)
from sgq4_v2_base_rlvr import (
    _compute_sequence_token_logps_nograd,
    aggregate_nvml_phase_summaries,
    build_v2_rl_prompt_pool,
    compute_v2_diversity_metrics,
    compute_v2_iter_lr,
)
from sgq4_v2b2_scaled_rlvr import (
    merge_v2b2_lora_onto_b4_base_safetensors_dir,
    prioritize_active_groups_for_iter,
)
from sgq4_v2c_core import (
    H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
    NVML_REQUIRED_DISCLAIMER,
    OUTCOME_VALID,
    SEALED_6ARM_BASELINES_N200,
    STUDY_ID_V2C,
    V2C_CHECKPOINT_SUBDIR,
    V2C_FINAL_ADAPTER_SUBDIR,
    aggregate_nvml_telemetry_v2c,
    canonical_json_bytes,
    check_batch_variance_guard,
    classify_verdict_outcome,
    compute_asym_clip_dr_grpo_advantages,
    compute_hybrid_drgrpo_mopd_loss_torch,
    compute_mopd_truncated_is_weights,
    detreduce_tsd_sum,
    dumps_pretty_json_lf,
    epoch_anchor_difficulty_filter,
    evaluate_v2c_kill_gates,
    is_strict_finite_number,
    is_strict_int,
    require_ok,
    sanitize_json_neg_zero,
    sha256_bytes,
    validate_v2c_isolated_checkpoint_dir,
)

V2C_MODAL_APP_NAME = "sgq4-v2c-dec08"
V2C_LIVE_DEFAULT_TIMEOUT_SECONDS = 4080  # 68 min x $6.90/hr = $7.8200 <= $8.00 hard cap!
V2C_EVAL_RESERVE_SECONDS = 930.0         # 15.5 min guaranteed for final merge (~16s) + n=200 eval (~745s)
V2C_MIN_ITER_MARGIN_SECONDS = 420.0
V2C_A5_TEACHER_SUBDIR = "v2b2_scaled_rlvr/final_adapter"
V2C_A5_EXPECTED_WEIGHTS_SHA256 = "b3d7af8eba1e092535c8541fbbab81093c7cccbabaf2b5d50e4008d3f2d3a492"
V2C_A5_LIVE_RESULT_SHA256 = "05b9cb9e03d908ab245726a42b5dd17bec7d2b84426559af3a56876c72c61162"

A5_SPECIALIST_REPOS = frozenset({"math0", "bayt-al-hikma"})
A5_SPECIALIST_FAMILIES = frozenset(
    {
        "family:pc_wsc",
        "family:alkashi_birkhoff",
        "family:turan_circcss",
        "family:whitening_orth",
    }
)


# ---------------------------------------------------------------------------
# 1. Own-App-Only Modal Status Check (Sibling-Worker Safe!)
# ---------------------------------------------------------------------------


def query_own_modal_app_status(
    profile: str,
    *,
    app_name: str = V2C_MODAL_APP_NAME,
    require_zero_own_active: bool = False,
) -> dict[str, Any]:
    """Read-only check strictly scoped to `app_name` (never inspects/touches sibling apps)."""
    validate_modal_profile_name(profile)
    enforce_modal_profile_guard(profile, check_active_cli=True)
    try:
        cp = subprocess.run(
            ["modal", "--profile", REQUIRED_MODAL_PROFILE, "app", "list", "--json"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise SGQ4Error("ERR_V2C_MODAL_APP_LIST_EXEC", f"Failed executing modal app list: {exc}") from exc
    require_ok(cp.returncode == 0, "ERR_V2C_MODAL_APP_LIST", f"modal app list failed rc={cp.returncode}: {cp.stderr.strip()}")
    apps = parse_modal_app_list_json(cp.stdout)

    own_apps: list[dict[str, Any]] = []
    own_active: list[dict[str, Any]] = []
    for a in apps:
        desc = str(a.get("Description") if "Description" in a else a.get("description", "")).strip()
        if desc != app_name:
            continue
        own_apps.append(a)
        state = str(a.get("State") if "State" in a else a.get("state", "")).strip().lower()
        if state not in ("stopped", "terminated"):
            own_active.append(a)

    if require_zero_own_active:
        require_ok(
            len(own_active) == 0,
            "ERR_V2C_OWN_APP_ALREADY_ACTIVE",
            f"Own Modal app {app_name!r} already has {len(own_active)} active deployment(s)",
        )
    return {
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "app_name": app_name,
        "own_listed_apps": len(own_apps),
        "own_active_apps": len(own_active),
        "own_app_clean_stopped": len(own_active) == 0,
    }


# ---------------------------------------------------------------------------
# 2. Aligned 6-Arm Sealed Baseline Extraction & Paired Stats (vs A0..A5)
# ---------------------------------------------------------------------------


def extract_aligned_6arm_baseline_vectors(
    record_ids: list[str],
    *,
    prereg_v2b2: dict[str, Any],
    stage0_rollout_doc: dict[str, Any],
    study_dir: Path,
) -> dict[str, Any]:
    """Load & SHA-verify all 6 sealed baseline arms (A0, A2, A3B, A4, B4, A5) aligned to record_ids."""
    five = extract_aligned_5arm_baseline_vectors(
        record_ids,
        prereg_v2b2=prereg_v2b2,
        stage0_rollout_doc=stage0_rollout_doc,
        study_dir=study_dir,
    )
    a5_path = study_dir / "artifacts" / "v2b2_live_h200_result.json"
    a5_raw = read_regular_bytes(a5_path, allow_private_0600=True)
    a5_sha = sha256_bytes(a5_raw)
    require_ok(
        a5_sha == V2C_A5_LIVE_RESULT_SHA256,
        "ERR_V2C_A5_SHA",
        f"A5 live artifact SHA mismatch: {a5_sha[:16]} != {V2C_A5_LIVE_RESULT_SHA256[:16]}",
    )
    a5_doc = loads_strict_json(a5_raw.decode("utf-8"))
    sr = a5_doc["stage_result"]
    p8_recs = list(sr["a5_pass8_eval"]["records"])
    rep_traces = list(sr["a5_repair3_eval"]["traces"])
    require_ok(
        len(p8_recs) == len(record_ids) and len(rep_traces) == len(record_ids),
        "ERR_V2C_A5_LEN",
        f"A5 baseline length mismatch: p8={len(p8_recs)} rep={len(rep_traces)} expected={len(record_ids)}",
    )
    require_ok(
        [str(r["record_id"]) for r in p8_recs] == record_ids,
        "ERR_V2C_A5_ALIGN",
        "A5 Pass@8 record_ids misaligned with paired test_pure_init order",
    )
    p1 = [bool(r.get("pass_at_1")) for r in p8_recs]
    p8 = [bool(r.get("pass_at_k")) for r in p8_recs]
    zs = [bool(t.get("solved_turn") == 1) for t in rep_traces]
    rep = [bool(t.get("solved") is True) for t in rep_traces]
    uni = [a or b for a, b in zip(p8, rep, strict=True)]

    exp_a5 = SEALED_6ARM_BASELINES_N200["A5"]
    require_ok(
        sum(p1) == int(exp_a5["pass1"])
        and sum(zs) == int(exp_a5["zero_shot"])
        and sum(rep) == int(exp_a5["repair3"])
        and sum(p8) == int(exp_a5["pass8"])
        and sum(uni) == int(exp_a5["union"]),
        "ERR_V2C_A5_COUNTS",
        f"A5 counts mismatch SEALED_6ARM_BASELINES_N200: p1={sum(p1)} zs={sum(zs)} rep={sum(rep)} p8={sum(p8)} uni={sum(uni)}",
    )
    shas = dict(five["verified_artifact_shas"])
    shas["a5"] = a5_sha
    return {
        "a0": five["a0"],
        "a2": five["a2"],
        "a3b": five["a3b"],
        "a4": five["a4"],
        "b4": five["b4"],
        "a5": {"pass1": p1, "pass8": p8, "zero_shot": zs, "repair3": rep, "union": uni},
        "a0_tail_1_of_8_record_ids": five["a0_tail_1_of_8_record_ids"],
        "verified_artifact_shas": shas,
    }


def evaluate_v2c_6arm_paired_stats(
    *,
    v2c_pass8_records: list[dict[str, Any]],
    v2c_repair_traces: list[dict[str, Any]],
    baseline_vectors: dict[str, Any],
    bootstrap_reps: int = 2000,
    seed: int = 20261208,
) -> dict[str, Any]:
    """Exact 2-sided McNemar + 2,000-rep paired bootstrap CIs vs all 6 sealed arms (A0..A5)."""
    n = len(v2c_pass8_records)
    require_ok(n > 0 and len(v2c_repair_traces) == n, "ERR_V2C_STATS_LEN", f"Eval length mismatch: p8={n}, rep={len(v2c_repair_traces)}")

    v_p1 = [bool(r.get("pass_at_1")) for r in v2c_pass8_records]
    v_p8 = [bool(r.get("pass_at_k")) for r in v2c_pass8_records]
    v_zs = [bool(tr.get("solved_turn") == 1) for tr in v2c_repair_traces]
    v_rep = [bool(tr.get("solved") is True) for tr in v2c_repair_traces]
    v_uni = [p or r for p, r in zip(v_p8, v_rep, strict=True)]

    def _pair(base: list[bool], cand: list[bool], off: int) -> dict[str, Any]:
        require_ok(len(base) == n and len(cand) == n, "ERR_V2C_PAIR_LEN", "Baseline/candidate length mismatch")
        mc = compute_exact_mcnemar_test(base, cand)
        ci = _paired_bootstrap_diff_ci(base, cand, n_bootstrap=bootstrap_reps, seed=seed + off)
        b_c = sum(1 for x in base if x)
        c_c = sum(1 for x in cand if x)
        return {
            "baseline_solved": b_c,
            "baseline_pct": round(100.0 * float(b_c) / float(n), 2),
            "candidate_solved": c_c,
            "candidate_pct": round(100.0 * float(c_c) / float(n), 2),
            "diff_pp": round(100.0 * float(c_c - b_c) / float(n), 2),
            "wins": int(mc["n01_treatment_only_wins"]),
            "losses": int(mc["n10_baseline_only_regressions"]),
            "mcnemar_two_sided_p": float(mc["mcnemar_exact_two_sided_p"]),
            "bootstrap_95_ci_pp": [round(float(ci[0]), 2), round(float(ci[1]), 2)],
        }

    comparisons: dict[str, dict[str, Any]] = {}
    for base_idx, base_key in enumerate(("a0", "a2", "a3b", "a4", "b4", "a5")):
        bv = baseline_vectors[base_key]
        blk = {
            "pass1": _pair(list(bv["pass1"]), v_p1, base_idx * 10 + 1),
            "zero_shot": _pair(list(bv["zero_shot"]), v_zs, base_idx * 10 + 2),
            "repair3": _pair(list(bv["repair3"]), v_rep, base_idx * 10 + 3),
            "pass8": _pair(list(bv["pass8"]), v_p8, base_idx * 10 + 4),
            "union": _pair(list(bv["union"]), v_uni, base_idx * 10 + 5),
        }
        if base_key == "a0":
            blk["pass8_vs_a1_repair3"] = _pair(list(bv["repair3"]), v_p8, 6)
        comparisons[f"vs_{base_key}"] = blk

    b4_p8 = list(baseline_vectors["b4"]["pass8"])
    b4_uni = list(baseline_vectors["b4"]["union"])
    a5_p8 = list(baseline_vectors["a5"]["pass8"])
    a5_uni = list(baseline_vectors["a5"]["union"])
    b4_union_v2c_p8 = sum(1 for a, b in zip(b4_p8, v_p8, strict=True) if a or b)
    b4_union_v2c_full = sum(1 for a, b in zip(b4_uni, v_uni, strict=True) if a or b)
    a5_union_v2c_p8 = sum(1 for a, b in zip(a5_p8, v_p8, strict=True) if a or b)
    b4_a5_v2c_p8 = sum(1 for a, b, c in zip(b4_p8, a5_p8, v_p8, strict=True) if a or b or c)
    b4_a5_v2c_full = sum(1 for a, b, c in zip(b4_uni, a5_uni, v_uni, strict=True) if a or b or c)

    tail_ids = list(baseline_vectors["a0_tail_1_of_8_record_ids"])
    by_id = {str(r["record_id"]): r for r in v2c_pass8_records}
    tail_kept = [rid for rid in tail_ids if rid in by_id and bool(by_id[rid].get("pass_at_k"))]

    fam_buckets: dict[str, dict[str, int]] = {}
    a0_p8 = list(baseline_vectors["a0"]["pass8"])
    for idx, rec in enumerate(v2c_pass8_records):
        fam = str(rec.get("module_family", rec.get("module", "unknown")))
        fb = fam_buckets.setdefault(
            fam,
            {"n": 0, "a0_p8": 0, "b4_p8": 0, "a5_p8": 0, "v2c_p8": 0, "v2c_p1": 0, "v2c_rep3": 0},
        )
        fb["n"] += 1
        fb["a0_p8"] += int(a0_p8[idx])
        fb["b4_p8"] += int(b4_p8[idx])
        fb["a5_p8"] += int(a5_p8[idx])
        fb["v2c_p8"] += int(v_p8[idx])
        fb["v2c_p1"] += int(v_p1[idx])
        fb["v2c_rep3"] += int(v_rep[idx])

    rep_t1 = sum(1 for tr in v2c_repair_traces if tr.get("solved_turn") == 1)
    rep_t2 = sum(1 for tr in v2c_repair_traces if tr.get("solved_turn") == 2)
    rep_t3 = sum(1 for tr in v2c_repair_traces if tr.get("solved_turn") == 3)
    rep_only = sum(1 for p, r in zip(v_p8, v_rep, strict=True) if (not p) and r)

    return sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_6arm_paired_stats.v1",
            "study_id": STUDY_ID_V2C,
            "evaluated_n": n,
            "bootstrap_reps": int(bootstrap_reps),
            "v2c_summary": {
                "pass1_solved": sum(v_p1),
                "pass1_pct": round(100.0 * float(sum(v_p1)) / float(n), 2),
                "zero_shot_solved": sum(v_zs),
                "zero_shot_pct": round(100.0 * float(sum(v_zs)) / float(n), 2),
                "repair3_solved": sum(v_rep),
                "repair3_pct": round(100.0 * float(sum(v_rep)) / float(n), 2),
                "repair3_turns": {"turn1": rep_t1, "turn2_gain": rep_t2, "turn3_gain": rep_t3},
                "pass8_solved": sum(v_p8),
                "pass8_pct": round(100.0 * float(sum(v_p8)) / float(n), 2),
                "union_solved": sum(v_uni),
                "union_pct": round(100.0 * float(sum(v_uni)) / float(n), 2),
                "repair_only_wins": rep_only,
            },
            "ensemble_complementarity": {
                "b4_union_v2c_pass8": b4_union_v2c_p8,
                "b4_union_v2c_pass8_pct": round(100.0 * float(b4_union_v2c_p8) / float(n), 2),
                "b4_union_v2c_full": b4_union_v2c_full,
                "b4_union_v2c_full_pct": round(100.0 * float(b4_union_v2c_full) / float(n), 2),
                "a5_union_v2c_pass8": a5_union_v2c_p8,
                "b4_a5_v2c_pass8": b4_a5_v2c_p8,
                "b4_a5_v2c_full": b4_a5_v2c_full,
            },
            **comparisons,
            "base_1_of_8_tail_survival": {
                "total_base_1_of_8": len(tail_ids),
                "kept_count": len(tail_kept),
                "kept_pct": round(100.0 * float(len(tail_kept)) / float(max(1, len(tail_ids))), 2),
            },
            "per_family_breakdown": fam_buckets,
        }
    )


# ---------------------------------------------------------------------------
# 3. Cascade-2 MOPD Specialist Router + Chunked Hybrid Loss + PyTorch Trainer
# ---------------------------------------------------------------------------


def select_mopd_specialist_teacher(
    *,
    source_repo: str,
    module_family: str,
    group_kind: str,
    single_mode_in_group: bool,
    distinct_valid_ast: int,
) -> str:
    """Deterministic zero-leak Cascade-2 specialist routing between frozen B4 and frozen A5.

    - `tamper_shaping_0_of_8` ALWAYS routes to `B4` (clean 3/1600 low-tamper anchor).
    - Algebraic/spectral/heritage proof families (`math0`, `bayt-al-hikma`, `pc_wsc`,
      `alkashi_birkhoff`, `turan_circcss`, `whitening_orth`) OR mode-concentrated groups
      (`single_mode_in_group=True` or `multimode_8_of_8` with <= 2 distinct ASTs) route to
      `A5` (`whitening_orth` + diversity specialist, 8.91% 1-mode, 311 distinct).
    - All other generalist `ground0` / `physical_ops` frontier groups route to `B4`.
    """
    if group_kind == "tamper_shaping_0_of_8":
        return "B4"
    if source_repo in A5_SPECIALIST_REPOS or module_family in A5_SPECIALIST_FAMILIES:
        return "A5"
    if single_mode_in_group or (group_kind == "multimode_8_of_8" and distinct_valid_ast <= 2):
        return "A5"
    return "B4"


def compute_chunked_v2c_drgrpo_mopd_loss(
    active_logits: Any,
    active_labels: Any,
    old_logp: Any,
    ref_logp: Any,
    teacher_dom_logp: Any,
    token_advantages: Any,
    *,
    mopd_weight: float = 0.25,
    mopd_adv_clip: float = 2.0,
    is_lo: float = 0.5,
    is_hi: float = 2.0,
    clip_eps: float = 0.2,
    kl_beta: float = 0.02,
    length_norm_constant: float = 128.0,
    num_step_rollouts: int = 1,
    chunk_tokens: int = 128,
    log_ratio_clamp: float = 5.0,
) -> dict[str, Any]:
    """Checkpointed chunked FP32 Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD + Schulman k3 KL loss.

    Bit-aligned to `compute_hybrid_drgrpo_mopd_loss_torch` in `sgq4_v2c_core.py:854-925`
    while chunking over `chunk_tokens` so `(T, vocab_size)` FP32 logits never OOM on H200.
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from torch.utils.checkpoint import checkpoint as _torch_ckpt  # type: ignore[import-not-found]

    require_ok(is_strict_finite_number(clip_eps) and 0.0 < float(clip_eps) <= 0.5, "ERR_V2C_CLIP_EPS", f"Invalid clip_eps={clip_eps!r}")
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_V2C_KL_BETA", f"Invalid kl_beta={kl_beta!r}")
    require_ok(is_strict_finite_number(mopd_weight) and 0.0 <= float(mopd_weight) <= 1.0, "ERR_V2C_MOPD_W", f"Invalid mopd_weight={mopd_weight!r}")
    require_ok(is_strict_finite_number(mopd_adv_clip) and 0.1 <= float(mopd_adv_clip) <= 10.0, "ERR_V2C_MOPD_CLIP", f"Invalid mopd_adv_clip={mopd_adv_clip!r}")
    require_ok(is_strict_finite_number(is_lo) and is_strict_finite_number(is_hi) and 0.0 < float(is_lo) <= 1.0 <= float(is_hi), "ERR_V2C_IS_WIN", "Invalid IS bounds")
    require_ok(is_strict_finite_number(length_norm_constant) and float(length_norm_constant) >= 1.0, "ERR_V2C_LNORM", "Invalid length_norm_constant")
    require_ok(is_strict_int(num_step_rollouts) and num_step_rollouts >= 1, "ERR_V2C_NROLL", "Invalid num_step_rollouts")
    require_ok(is_strict_int(chunk_tokens) and chunk_tokens >= 1, "ERR_V2C_CHUNK", "Invalid chunk_tokens")

    n_tok = int(active_logits.shape[0])
    require_ok(
        active_logits.ndim == 2
        and active_labels.ndim == 1
        and old_logp.ndim == 1
        and ref_logp.ndim == 1
        and teacher_dom_logp.ndim == 1
        and token_advantages.ndim == 1
        and int(active_labels.shape[0]) == n_tok
        and int(old_logp.shape[0]) == n_tok
        and int(ref_logp.shape[0]) == n_tok
        and int(teacher_dom_logp.shape[0]) == n_tok
        and int(token_advantages.shape[0]) == n_tok,
        "ERR_V2C_LOSS_SHAPE",
        f"Shape mismatch in chunked V2C loss: n_tok={n_tok}",
    )
    if n_tok == 0:
        z = torch.zeros((), dtype=torch.float32, device=active_logits.device)
        return {
            "loss": z,
            "pg_sum": 0.0,
            "kl_sum": 0.0,
            "approx_kl_sum": 0.0,
            "entropy_sum": 0.0,
            "abs_mopd_adv_sum": 0.0,
            "clipped_tokens": 0,
            "mopd_is_clipped_tokens": 0,
            "num_tokens": 0,
        }

    eps_f = float(clip_eps)
    beta_f = float(kl_beta)
    clamp_f = float(log_ratio_clamp)
    lam_f = float(mopd_weight)
    mclip_f = float(mopd_adv_clip)
    lo_f = float(is_lo)
    hi_f = float(is_hi)
    use_ckpt = bool(active_logits.requires_grad) and n_tok > chunk_tokens

    def _chunk_fn(pol_c: Any, lbl_c: Any, old_c: Any, ref_c: Any, tch_c: Any, adv_c: Any) -> Any:
        log_p = F.log_softmax(pol_c.float(), dim=-1)
        new_lp = log_p.gather(-1, lbl_c.unsqueeze(-1)).squeeze(-1)
        log_rho = (new_lp - old_c.float()).clamp(-clamp_f, clamp_f)
        rho = torch.exp(log_rho)
        adv_base = adv_c.float()
        if lam_f > 0.0:
            a_mopd = (tch_c.float() - new_lp.detach()).clamp(-mclip_f, mclip_f)
            tok_adv = (1.0 - lam_f) * adv_base + lam_f * a_mopd
            in_win = (rho.detach() >= lo_f) & (rho.detach() <= hi_f)
            is_mask = in_win.float()
        else:
            tok_adv = adv_base
            is_mask = torch.ones_like(rho)
        surr1 = rho * tok_adv
        surr2 = torch.clamp(rho, 1.0 - eps_f, 1.0 + eps_f) * tok_adv
        pg_tok = -torch.minimum(surr1, surr2) * is_mask
        if beta_f > 0.0:
            u = (ref_c.float() - new_lp).clamp(-clamp_f, clamp_f)
            k3_tok = torch.exp(u) - u - 1.0
            return (pg_tok + beta_f * k3_tok).sum()
        return pg_tok.sum()

    total_sum = torch.zeros((), dtype=torch.float32, device=active_logits.device)
    pg_sum_f = 0.0
    kl_sum_f = 0.0
    approx_kl_sum_f = 0.0
    entropy_sum_f = 0.0
    abs_mopd_adv_sum_f = 0.0
    clipped_tok_cnt = 0
    is_clipped_tok_cnt = 0

    for c0 in range(0, n_tok, chunk_tokens):
        c1 = min(n_tok, c0 + chunk_tokens)
        pol_c = active_logits[c0:c1]
        lbl_c = active_labels[c0:c1]
        old_c = old_logp[c0:c1]
        ref_c = ref_logp[c0:c1]
        tch_c = teacher_dom_logp[c0:c1]
        adv_c = token_advantages[c0:c1]

        if use_ckpt:
            c_loss = _torch_ckpt(_chunk_fn, pol_c, lbl_c, old_c, ref_c, tch_c, adv_c, use_reentrant=False)
        else:
            c_loss = _chunk_fn(pol_c, lbl_c, old_c, ref_c, tch_c, adv_c)
        total_sum = total_sum + c_loss

        with torch.no_grad():
            lp_d = F.log_softmax(pol_c.detach().float(), dim=-1)
            p_d = lp_d.exp()
            ent_c = -(p_d * lp_d).sum(dim=-1)
            new_lp_d = lp_d.gather(-1, lbl_c.unsqueeze(-1)).squeeze(-1)
            log_rho_d = (new_lp_d - old_c.detach().float()).clamp(-clamp_f, clamp_f)
            rho_d = torch.exp(log_rho_d)
            adv_d = adv_c.detach().float()
            if lam_f > 0.0:
                a_mopd_d = (tch_c.detach().float() - new_lp_d).clamp(-mclip_f, mclip_f)
                tok_adv_d = (1.0 - lam_f) * adv_d + lam_f * a_mopd_d
                in_win_d = (rho_d >= lo_f) & (rho_d <= hi_f)
                is_mask_d = in_win_d.float()
                abs_mopd_adv_sum_f += float(a_mopd_d.abs().sum().item())
                is_clipped_tok_cnt += int((~in_win_d).sum().item())
            else:
                tok_adv_d = adv_d
                is_mask_d = torch.ones_like(rho_d)
            surr1_d = rho_d * tok_adv_d
            surr2_d = torch.clamp(rho_d, 1.0 - eps_f, 1.0 + eps_f) * tok_adv_d
            pg_d = -torch.minimum(surr1_d, surr2_d) * is_mask_d
            u_ref = (ref_c.detach().float() - new_lp_d).clamp(-clamp_f, clamp_f)
            k3_ref = (torch.exp(u_ref) - u_ref - 1.0).clamp_min(0.0)
            u_old = (old_c.detach().float() - new_lp_d).clamp(-clamp_f, clamp_f)
            k3_old = (torch.exp(u_old) - u_old - 1.0).clamp_min(0.0)
            clipped_mask = ((rho_d > 1.0 + eps_f) & (tok_adv_d > 0.0)) | ((rho_d < 1.0 - eps_f) & (tok_adv_d < 0.0))

            pg_sum_f += float(pg_d.sum().item())
            kl_sum_f += float(k3_ref.sum().item())
            approx_kl_sum_f += float(k3_old.sum().item())
            entropy_sum_f += float(ent_c.sum().item())
            clipped_tok_cnt += int(clipped_mask.sum().item())

    denom = float(num_step_rollouts) * float(length_norm_constant)
    loss_tensor = total_sum / denom
    require_ok(
        bool(torch.isfinite(loss_tensor).item())
        and math.isfinite(pg_sum_f)
        and math.isfinite(kl_sum_f)
        and math.isfinite(approx_kl_sum_f)
        and math.isfinite(entropy_sum_f),
        "ERR_V2C_NONFINITE_LOSS",
        f"Non-finite V2C loss/metrics: pg={pg_sum_f} kl={kl_sum_f} approx_kl={approx_kl_sum_f} ent={entropy_sum_f}",
    )
    return {
        "loss": loss_tensor,
        "pg_sum": pg_sum_f,
        "kl_sum": kl_sum_f,
        "approx_kl_sum": approx_kl_sum_f,
        "entropy_sum": entropy_sum_f,
        "abs_mopd_adv_sum": abs_mopd_adv_sum_f,
        "clipped_tokens": clipped_tok_cnt,
        "mopd_is_clipped_tokens": is_clipped_tok_cnt,
        "num_tokens": n_tok,
    }


def run_v2c_asym_drgrpo_mopd_macro_iter_torch(
    *,
    model: Any,
    active_groups: list[dict[str, Any]],
    init_lora_state: dict[str, Any] | None = None,
    a5_teacher_lora_state: dict[str, Any] | None = None,
    a5_teacher_lora_meta: dict[str, Any] | None = None,
    lora_rank: int = 16,
    lora_alpha: float = 32.0,
    lr: float = 1.5e-5,
    ppo_epochs: int = 1,
    prompts_per_opt_step: int = 2,
    micro_batch_size: int = 1,
    clip_eps: float = 0.2,
    kl_beta: float = 0.02,
    kl_stop_threshold: float = 0.15,
    kl_base_stop_threshold: float = 0.145,
    log_ratio_clamp: float = 5.0,
    mopd_weight: float = 0.25,
    mopd_adv_clip: float = 2.0,
    mopd_is_lo: float = 0.5,
    mopd_is_hi: float = 2.0,
    detreduce_tsd_enabled: bool = True,
    length_norm_constant: float = 128.0,
    kl_chunk_tokens: int = 128,
    max_grad_norm: float = 1.0,
    weight_decay: float = 0.0,
    adam_beta2: float = 0.95,
    seed: int = 20261208,
    device: str = "cpu",
    lora_fp32_master: bool = True,
    pad_token_id: int = 0,
    expected_lora_modules: int | None = None,
    expected_router_gate_modules: int | None = None,
    max_train_wall_s: float | None = None,
    verbose: bool = False,
) -> dict[str, Any]:
    """Run one macro-iteration of Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD + Schulman k3 KL.

    - Strictly freezes ALL base parameters and certifies CPU-PLE bit-exact unchanged SHA-256!
    - Zero-extra-VRAM LoRA-toggle for B4 reference (`ref_logp`), and temporary LoRA-weight swap
      for frozen A5 specialist (`a5_logp`) on A5-routed groups with bit-exact restore check!
    - Verifies DetReduce-TSD r_t == 1 parity on iter-0 zero-init (`old_logp` vs `ref_logp`).
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from modal_sgq4_stage01 import (
        QWEN4_ARCH_SPEC,
        _is_excluded_from_lora,
        freeze_ple_parameters,
    )

    require_ok(is_strict_int(lora_rank) and 2 <= lora_rank <= 64, "ERR_V2C_LORA_RANK", "lora_rank out of bounds")
    require_ok(is_strict_int(ppo_epochs) and 1 <= ppo_epochs <= 8, "ERR_V2C_EPOCHS", "ppo_epochs must be in [1, 8]")
    require_ok(is_strict_int(prompts_per_opt_step) and prompts_per_opt_step >= 1, "ERR_V2C_PSTEP", "prompts_per_opt_step >= 1")
    require_ok(is_strict_int(micro_batch_size) and 1 <= micro_batch_size <= 16, "ERR_V2C_MB", "micro_batch_size in [1, 16]")
    require_ok(is_strict_finite_number(lr) and float(lr) > 0.0, "ERR_V2C_LR", "lr must be > 0")

    for p in model.parameters():
        p.requires_grad = False
    ple_pre = freeze_ple_parameters(model)
    require_ok(ple_pre["frozen_ple_tensors"] >= 1, "ERR_V2C_PLE_NOT_FOUND", "Model missing PLE parameters to freeze")

    class _V2CMoELoRALinear(nn.Module):
        def __init__(self, base_linear: nn.Linear, rank: int, alpha: float, is_router_gate: bool, fp32_master: bool) -> None:
            super().__init__()
            self.base = base_linear
            self.rank = rank
            self.is_router_gate = is_router_gate
            self.in_features = int(base_linear.in_features)
            self.out_features = int(base_linear.out_features)
            self.scale = (alpha / float(rank)) * (0.5 if is_router_gate else 1.0)
            self.lora_enabled = True
            dt = torch.float32 if fp32_master else base_linear.weight.dtype
            dev = base_linear.weight.device
            self.lora_a = nn.Parameter(torch.empty((rank, self.in_features), dtype=dt, device=dev))
            self.lora_b = nn.Parameter(torch.zeros((self.out_features, rank), dtype=dt, device=dev))
            nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5.0))

        def forward(self, x: Any) -> Any:
            base_out = self.base(x)
            if not self.lora_enabled:
                return base_out
            a_w = self.lora_a.to(dtype=x.dtype)
            b_w = self.lora_b.to(dtype=x.dtype)
            return base_out + ((x @ a_w.t()) @ b_w.t()) * self.scale

    class _V2CMoELoRAGate(nn.Module):
        def __init__(self, base_gate: nn.Module, rank: int, alpha: float, fp32_master: bool) -> None:
            super().__init__()
            self.base = base_gate
            self.rank = rank
            self.is_router_gate = True
            self.out_features = int(base_gate.weight.shape[0])
            self.in_features = int(base_gate.weight.shape[1])
            self.scale = (alpha / float(rank)) * 0.5
            self.lora_enabled = True
            dt = torch.float32 if fp32_master else base_gate.weight.dtype
            dev = base_gate.weight.device
            self.lora_a = nn.Parameter(torch.empty((rank, self.in_features), dtype=dt, device=dev))
            self.lora_b = nn.Parameter(torch.zeros((self.out_features, rank), dtype=dt, device=dev))
            nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5.0))

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            if not self.lora_enabled:
                return self.base(hidden_states)
            base_logits, _base_scores, base_indices = self.base(hidden_states)
            h = hidden_states.reshape(-1, self.in_features)
            a_w = self.lora_a.to(dtype=h.dtype)
            b_w = self.lora_b.to(dtype=h.dtype)
            lora_logits = ((h @ a_w.t()) @ b_w.t()) * self.scale
            router_logits = base_logits + lora_logits.to(dtype=base_logits.dtype)
            router_probs = F.softmax(router_logits, dtype=torch.float32, dim=-1)
            top_k = int(base_indices.shape[-1])
            router_top_value, router_indices = torch.topk(router_probs, top_k, dim=-1)
            norm_topk = bool(
                getattr(
                    self.base,
                    "norm_topk_prob",
                    getattr(getattr(self.base, "config", None), "norm_topk_prob", False),
                )
            )
            if norm_topk:
                router_top_value = router_top_value / router_top_value.sum(dim=-1, keepdim=True)
            return router_logits, router_top_value.to(router_logits.dtype), router_indices

    def _is_topk_router_gate(m: Any, m_name: str) -> bool:
        return (
            not isinstance(m, nn.Linear)
            and m_name.endswith("mlp.gate")
            and hasattr(m, "weight")
            and isinstance(getattr(m, "weight"), torch.Tensor)
            and getattr(m, "weight").ndim == 2
            and hasattr(m, "top_k")
        )

    torch.manual_seed(int(seed))
    target_device = torch.device(device)
    target_suffixes = QWEN4_ARCH_SPEC["lora_target_modules"]
    lora_modules: dict[str, Any] = {}
    excluded_lora_candidates = 0
    router_gate_lora_count = 0

    for mod_name, mod in list(model.named_modules()):
        is_lin = isinstance(mod, nn.Linear)
        is_gate_mod = _is_topk_router_gate(mod, mod_name)
        if not ((is_lin or is_gate_mod) and any(mod_name.endswith(sfx) for sfx in target_suffixes)):
            continue
        if _is_excluded_from_lora(mod_name) or mod.weight.device != target_device:
            excluded_lora_candidates += 1
            continue
        parent_name, _, leaf = mod_name.rpartition(".")
        parent = model.get_submodule(parent_name) if parent_name else model
        if is_lin:
            eff_r = min(lora_rank, min(int(mod.in_features), int(mod.out_features)))
            is_rg = mod_name.endswith("mlp.gate")
            wrapped: Any = _V2CMoELoRALinear(
                mod,
                rank=eff_r,
                alpha=float(lora_alpha),
                is_router_gate=is_rg,
                fp32_master=lora_fp32_master,
            )
            if is_rg:
                router_gate_lora_count += 1
        else:
            eff_r = min(lora_rank, min(int(mod.weight.shape[0]), int(mod.weight.shape[1])))
            wrapped = _V2CMoELoRAGate(
                mod,
                rank=eff_r,
                alpha=float(lora_alpha),
                fp32_master=lora_fp32_master,
            )
            router_gate_lora_count += 1
        setattr(parent, leaf, wrapped)
        lora_modules[mod_name] = wrapped

    require_ok(len(lora_modules) > 0, "ERR_V2C_LORA_NO_TARGETS", "No LoRA targets matched")
    if expected_lora_modules is not None:
        require_ok(
            len(lora_modules) == int(expected_lora_modules),
            "ERR_V2C_LORA_COUNT",
            f"Expected {expected_lora_modules} LoRA modules, got {len(lora_modules)}",
        )
    if expected_router_gate_modules is not None:
        require_ok(
            router_gate_lora_count == int(expected_router_gate_modules),
            "ERR_V2C_ROUTER_COUNT",
            f"Expected {expected_router_gate_modules} router-gate LoRA modules, got {router_gate_lora_count}",
        )

    def _load_lora_state_into_modules(state_dict: dict[str, Any], label: str) -> None:
        with torch.no_grad():
            for mod_name, lmod in lora_modules.items():
                ka = f"{mod_name}.lora_a"
                kb = f"{mod_name}.lora_b"
                require_ok(ka in state_dict and kb in state_dict, "ERR_V2C_LORA_STATE_MISSING", f"Missing {label} tensors for {mod_name}")
                lmod.lora_a.copy_(state_dict[ka].to(device=lmod.lora_a.device, dtype=lmod.lora_a.dtype))
                lmod.lora_b.copy_(state_dict[kb].to(device=lmod.lora_b.device, dtype=lmod.lora_b.dtype))

    def _export_lora_state_cpu() -> dict[str, Any]:
        return {
            k: v
            for mod_name in sorted(lora_modules.keys())
            for k, v in (
                (f"{mod_name}.lora_a", lora_modules[mod_name].lora_a.detach().cpu().contiguous()),
                (f"{mod_name}.lora_b", lora_modules[mod_name].lora_b.detach().cpu().contiguous()),
            )
        }

    loaded_prev_adapter = False
    if init_lora_state is not None:
        _load_lora_state_into_modules(init_lora_state, "prev_adapter")
        loaded_prev_adapter = True

    @contextlib.contextmanager
    def _disable_lora_adapters() -> Any:
        was_tr = bool(model.training)
        prev_flags = {mn: bool(lm.lora_enabled) for mn, lm in lora_modules.items()}
        try:
            for lm in lora_modules.values():
                lm.lora_enabled = False
            model.eval()
            yield
        finally:
            for mn, lm in lora_modules.items():
                lm.lora_enabled = prev_flags[mn]
            if was_tr:
                model.train()

    fwd_params = set(inspect.signature(model.forward).parameters.keys())
    accepts_attention_mask = "attention_mask" in fwd_params
    accepts_use_cache = "use_cache" in fwd_params

    def _call_model_forward(input_ids: Any, attention_mask: Any | None = None) -> Any:
        kw: dict[str, Any] = {}
        if accepts_attention_mask and attention_mask is not None:
            kw["attention_mask"] = attention_mask
        if accepts_use_cache:
            kw["use_cache"] = False
        out = model(input_ids, **kw) if kw else model(input_ids)
        return out.logits if hasattr(out, "logits") else out

    flat_items: list[dict[str, Any]] = []
    group_slices: list[tuple[int, int]] = []
    a5_routed_groups = 0
    b4_routed_groups = 0
    for grp in active_groups:
        rollouts = list(grp.get("rollouts", []))
        if not rollouts:
            continue
        teacher_sel = str(grp.get("mopd_teacher", "B4"))
        if teacher_sel not in ("B4", "A5"):
            teacher_sel = "B4"
        if teacher_sel == "A5" and a5_teacher_lora_state is None:
            teacher_sel = "B4"
        start_i = len(flat_items)
        for ro in rollouts:
            p_ids = [int(t) for t in ro.get("prompt_token_ids", [])]
            c_ids = [int(t) for t in ro.get("completion_token_ids", [])]
            if len(p_ids) < 1 or len(c_ids) < 1:
                continue
            flat_items.append(
                {
                    "record_id": str(grp.get("record_id", "")),
                    "prompt_ids": p_ids,
                    "comp_ids": c_ids,
                    "reward": int(ro["reward"]),
                    "advantage": float(ro["advantage"]),
                    "mopd_teacher": teacher_sel,
                }
            )
        if len(flat_items) > start_i:
            group_slices.append((start_i, len(flat_items)))
            if teacher_sel == "A5":
                a5_routed_groups += 1
            else:
                b4_routed_groups += 1

    lora_meta: dict[str, dict[str, Any]] = {}
    trainable_params: list[Any] = []
    for mod_name in sorted(lora_modules.keys()):
        lmod = lora_modules[mod_name]
        trainable_params.extend([lmod.lora_a, lmod.lora_b])
        lora_meta[mod_name] = {
            "in_features": int(lmod.in_features),
            "out_features": int(lmod.out_features),
            "rank": int(lmod.rank),
            "scale": float(lmod.scale),
            "is_router_gate": bool(lmod.is_router_gate),
        }

    if not group_slices:
        ple_post = freeze_ple_parameters(model)
        require_ok(ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"], "ERR_V2C_PLE_MUTATED", "PLE mutated")
        return {
            "schema": "sgq4_v2c_grpo_mopd_iter_result.v1",
            "active_groups_used": 0,
            "active_rollouts_used": 0,
            "a5_routed_groups": 0,
            "b4_routed_groups": 0,
            "opt_steps_completed": 0,
            "ppo_epochs_completed": 0,
            "early_stopped_on_kl": False,
            "stopped_on_wall_budget": False,
            "stopped_on_oom": False,
            "train_tokens_processed": 0,
            "loaded_prev_adapter": loaded_prev_adapter,
            "old_ref_max_abs_diff_init": 0.0,
            "detreduce_tsd_verified": bool(detreduce_tsd_enabled),
            "detreduce_tsd_iter0_ess": 1.0,
            "a5_teacher_restore_max_abs_diff": 0.0,
            "mean_k3_kl_to_base_last": 0.0,
            "mean_k3_kl_to_base_max": 0.0,
            "mean_approx_kl_to_old_last": 0.0,
            "mean_policy_entropy_first": 0.0,
            "mean_policy_entropy_last": 0.0,
            "clip_fraction_mean": 0.0,
            "mopd_is_clipped_frac_mean": 0.0,
            "mean_abs_mopd_adv": 0.0,
            "step_metrics": [],
            "lora_attached_modules": len(lora_modules),
            "lora_router_gate_modules": router_gate_lora_count,
            "lora_excluded_candidates": excluded_lora_candidates,
            "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
            "ple_frozen_tensors": int(ple_post["frozen_ple_tensors"]),
            "ple_weights_sha256": str(ple_post["ple_weights_sha256"]),
            "ple_bit_exact_unchanged": True,
            "lora_state_cpu": _export_lora_state_cpu(),
            "lora_meta": lora_meta,
        }

    # 1. Precompute exact B4 ref_logp (LoRA disabled) & start-of-iter old_logp (LoRA enabled)
    t_train0 = time.monotonic()
    tokens_processed = 0
    nograd_mb = max(1, int(micro_batch_size))
    model.eval()
    with _disable_lora_adapters():
        ref_logps = _compute_sequence_token_logps_nograd(
            call_forward_fn=_call_model_forward,
            items=flat_items,
            pad_token_id=pad_token_id,
            device=target_device,
            micro_batch_size=nograd_mb,
            chunk_tokens=kl_chunk_tokens,
        )
    tokens_processed += sum(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in flat_items)
    if target_device.type == "cuda":
        torch.cuda.empty_cache()

    model.eval()
    old_logps = _compute_sequence_token_logps_nograd(
        call_forward_fn=_call_model_forward,
        items=flat_items,
        pad_token_id=pad_token_id,
        device=target_device,
        micro_batch_size=nograd_mb,
        chunk_tokens=kl_chunk_tokens,
    )
    tokens_processed += sum(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in flat_items)
    if target_device.type == "cuda":
        torch.cuda.empty_cache()

    old_ref_max_diff = max(
        float((o - r).abs().max().item()) if o.numel() > 0 else 0.0
        for o, r in zip(old_logps, ref_logps, strict=True)
    )
    detreduce_iter0_ess = 1.0
    if not loaded_prev_adapter:
        require_ok(
            old_ref_max_diff <= 1e-5,
            "ERR_V2C_ZERO_INIT_MISMATCH",
            f"Iter 0 zero-init pi_theta0 != pi_B4: max|old_logp - ref_logp|={old_ref_max_diff}",
        )
        if detreduce_tsd_enabled and old_logps and old_logps[0].numel() > 0:
            tsd_chk = compute_mopd_truncated_is_weights(
                [float(x) for x in old_logps[0].tolist()],
                [float(x) for x in ref_logps[0].tolist()],
                is_lo=mopd_is_lo,
                is_hi=mopd_is_hi,
                log_ratio_clamp=log_ratio_clamp,
                detreduce_tsd_enabled=True,
                detreduce_tsd_tol=1e-4,
            )
            detreduce_iter0_ess = float(tsd_chk["ess_ratio"])
            require_ok(detreduce_iter0_ess == 1.0, "ERR_V2C_TSD_ESS", f"Expected ESS=1.0, got {detreduce_iter0_ess}")

    # 2. Compute frozen Cascade-2 specialist teacher logp: B4 -> ref_logp (free!), A5 -> zero-VRAM LoRA swap!
    teacher_logps: list[Any] = list(ref_logps)
    a5_item_indices = [idx for idx, it in enumerate(flat_items) if it["mopd_teacher"] == "A5"]
    a5_restore_max_diff = 0.0
    if a5_item_indices and a5_teacher_lora_state is not None and float(mopd_weight) > 0.0:
        if a5_teacher_lora_meta is not None:
            for mn, lmod in lora_modules.items():
                require_ok(mn in a5_teacher_lora_meta, "ERR_V2C_A5_META_MOD", f"A5 meta missing module {mn}")
                require_ok(
                    int(a5_teacher_lora_meta[mn]["rank"]) == int(lmod.rank)
                    and math.isclose(float(a5_teacher_lora_meta[mn]["scale"]), float(lmod.scale), rel_tol=1e-6, abs_tol=1e-8),
                    "ERR_V2C_A5_META_SCALE",
                    f"A5 rank/scale mismatch on {mn}",
                )
        saved_lora_cpu = _export_lora_state_cpu()
        try:
            _load_lora_state_into_modules(a5_teacher_lora_state, "A5_specialist_teacher")
            model.eval()
            a5_sub_items = [flat_items[i] for i in a5_item_indices]
            a5_sub_logps = _compute_sequence_token_logps_nograd(
                call_forward_fn=_call_model_forward,
                items=a5_sub_items,
                pad_token_id=pad_token_id,
                device=target_device,
                micro_batch_size=nograd_mb,
                chunk_tokens=kl_chunk_tokens,
            )
            for idx_orig, lp_a5 in zip(a5_item_indices, a5_sub_logps, strict=True):
                teacher_logps[idx_orig] = lp_a5
            tokens_processed += sum(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in a5_sub_items)
        finally:
            _load_lora_state_into_modules(saved_lora_cpu, "restore_current_policy")
            with torch.no_grad():
                for mn, lmod in lora_modules.items():
                    da = float((lmod.lora_a.detach().cpu() - saved_lora_cpu[f"{mn}.lora_a"]).abs().max().item())
                    db = float((lmod.lora_b.detach().cpu() - saved_lora_cpu[f"{mn}.lora_b"]).abs().max().item())
                    a5_restore_max_diff = max(a5_restore_max_diff, da, db)
            del saved_lora_cpu
            if target_device.type == "cuda":
                torch.cuda.empty_cache()
        require_ok(
            a5_restore_max_diff == 0.0,
            "ERR_V2C_A5_RESTORE_DRIFT",
            f"Non-zero LoRA restore diff after A5 teacher pass: {a5_restore_max_diff}",
        )

    for idx, it in enumerate(flat_items):
        it["old_logp"] = old_logps[idx]
        it["ref_logp"] = ref_logps[idx]
        it["teacher_logp"] = teacher_logps[idx]

    # 3. Hybrid Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD + Schulman k3 Optimization
    opt = torch.optim.AdamW(
        trainable_params,
        lr=float(lr),
        betas=(0.9, float(adam_beta2)),
        weight_decay=float(weight_decay),
    )

    def _collate_v2c_micro_batch(sub_items: list[dict[str, Any]]) -> tuple[Any, Any, Any, Any, Any, Any, Any, int]:
        max_len = max(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in sub_items)
        inp_rows: list[list[int]] = []
        mask_rows: list[list[int]] = []
        lbl_rows: list[list[int]] = []
        old_list: list[Any] = []
        ref_list: list[Any] = []
        tch_list: list[Any] = []
        adv_list: list[float] = []
        tok_cnt = 0
        for it in sub_items:
            p_ids = it["prompt_ids"]
            c_ids = it["comp_ids"]
            seq = p_ids + c_ids
            pad_n = max_len - len(seq)
            inp_rows.append(seq + [pad_token_id] * pad_n)
            mask_rows.append([1] * len(seq) + [0] * pad_n)
            lbl_rows.append([-100] * len(p_ids) + c_ids + [-100] * pad_n)
            old_list.append(it["old_logp"])
            ref_list.append(it["ref_logp"])
            tch_list.append(it["teacher_logp"])
            adv_list.extend([float(it["advantage"])] * len(c_ids))
            tok_cnt += len(seq)
        inp = torch.tensor(inp_rows, dtype=torch.long, device=target_device)
        amask = torch.tensor(mask_rows, dtype=torch.long, device=target_device)
        lbl = torch.tensor(lbl_rows, dtype=torch.long, device=target_device)
        old_cat = torch.cat(old_list, dim=0).to(device=target_device, dtype=torch.float32)
        ref_cat = torch.cat(ref_list, dim=0).to(device=target_device, dtype=torch.float32)
        tch_cat = torch.cat(tch_list, dim=0).to(device=target_device, dtype=torch.float32)
        adv_cat = torch.tensor(adv_list, dtype=torch.float32, device=target_device)
        return inp, amask, lbl, old_cat, ref_cat, tch_cat, adv_cat, tok_cnt

    rng = random.Random(int(seed))
    step_metrics: list[dict[str, Any]] = []
    opt_steps_completed = 0
    ppo_epochs_completed = 0
    early_stopped_on_kl = False
    stopped_on_wall_budget = False
    stopped_on_oom = False
    eff_micro = int(micro_batch_size)
    model.train()

    for ep in range(ppo_epochs):
        if early_stopped_on_kl or stopped_on_wall_budget or stopped_on_oom:
            break
        order_g = list(range(len(group_slices)))
        rng.shuffle(order_g)
        epoch_completed_cleanly = True
        for b0 in range(0, len(order_g), prompts_per_opt_step):
            if max_train_wall_s is not None and opt_steps_completed > 0 and (time.monotonic() - t_train0) >= float(max_train_wall_s):
                stopped_on_wall_budget = True
                epoch_completed_cleanly = False
                break
            batch_g_idxs = order_g[b0 : b0 + prompts_per_opt_step]
            step_items: list[dict[str, Any]] = []
            for gi in batch_g_idxs:
                s0, s1 = group_slices[gi]
                step_items.extend(flat_items[s0:s1])
            if not step_items:
                continue
            if eff_micro > 1:
                step_items = sorted(step_items, key=lambda it: len(it["prompt_ids"]) + len(it["comp_ids"]))

            opt.zero_grad(set_to_none=True)
            n_step_rollouts = len(step_items)
            pg_sum_step = 0.0
            kl_sum_step = 0.0
            approx_kl_sum_step = 0.0
            ent_sum_step = 0.0
            abs_mopd_sum_step = 0.0
            clipped_step = 0
            is_clipped_step = 0
            comp_tok_step = 0
            pos = 0
            oom_abort_step = False

            while pos < n_step_rollouts:
                sub = step_items[pos : pos + eff_micro]
                try:
                    inp, amask, lbl, old_cat, ref_cat, tch_cat, adv_cat, sub_toks = _collate_v2c_micro_batch(sub)
                    shift_labels = lbl[:, 1:]
                    active_mask = shift_labels != -100
                    expected_comp_toks = sum(len(it["comp_ids"]) for it in sub)
                    require_ok(
                        int(active_mask.sum().item()) == expected_comp_toks,
                        "ERR_V2C_MASK_ALIGN",
                        f"Active token count {int(active_mask.sum().item())} != expected {expected_comp_toks}",
                    )
                    logits = _call_model_forward(inp, amask)
                    active_logits = logits[:, :-1, :][active_mask]
                    active_labels = shift_labels[active_mask]
                    del logits

                    loss_out = compute_chunked_v2c_drgrpo_mopd_loss(
                        active_logits=active_logits,
                        active_labels=active_labels,
                        old_logp=old_cat,
                        ref_logp=ref_cat,
                        teacher_dom_logp=tch_cat,
                        token_advantages=adv_cat,
                        mopd_weight=float(mopd_weight),
                        mopd_adv_clip=float(mopd_adv_clip),
                        is_lo=float(mopd_is_lo),
                        is_hi=float(mopd_is_hi),
                        clip_eps=float(clip_eps),
                        kl_beta=float(kl_beta),
                        length_norm_constant=float(length_norm_constant),
                        num_step_rollouts=n_step_rollouts,
                        chunk_tokens=int(kl_chunk_tokens),
                        log_ratio_clamp=float(log_ratio_clamp),
                    )
                    loss_out["loss"].backward()
                    pg_sum_step += float(loss_out["pg_sum"])
                    kl_sum_step += float(loss_out["kl_sum"])
                    approx_kl_sum_step += float(loss_out["approx_kl_sum"])
                    ent_sum_step += float(loss_out["entropy_sum"])
                    abs_mopd_sum_step += float(loss_out["abs_mopd_adv_sum"])
                    clipped_step += int(loss_out["clipped_tokens"])
                    is_clipped_step += int(loss_out["mopd_is_clipped_tokens"])
                    comp_tok_step += int(loss_out["num_tokens"])
                    tokens_processed += sub_toks
                    pos += len(sub)
                    del inp, amask, lbl, old_cat, ref_cat, tch_cat, adv_cat, shift_labels, active_mask, active_logits, active_labels, loss_out
                except RuntimeError as oom_exc:
                    err_low = str(oom_exc).lower()
                    if ("out of memory" in err_low) or ("cublas_status_alloc_failed" in err_low):
                        opt.zero_grad(set_to_none=True)
                        if target_device.type == "cuda":
                            torch.cuda.empty_cache()
                        if eff_micro > 1:
                            eff_micro = 1
                            pos = 0
                            pg_sum_step = 0.0
                            kl_sum_step = 0.0
                            approx_kl_sum_step = 0.0
                            ent_sum_step = 0.0
                            abs_mopd_sum_step = 0.0
                            clipped_step = 0
                            is_clipped_step = 0
                            comp_tok_step = 0
                            continue
                        stopped_on_oom = True
                        oom_abort_step = True
                        epoch_completed_cleanly = False
                        break
                    raise

            if oom_abort_step:
                break

            grad_norm_val = 0.0
            if max_grad_norm > 0.0:
                gn = torch.nn.utils.clip_grad_norm_(trainable_params, max_norm=float(max_grad_norm))
                grad_norm_val = float(gn.detach().cpu().item()) if isinstance(gn, torch.Tensor) else float(gn)
            require_ok(math.isfinite(grad_norm_val), "ERR_V2C_NONFINITE_GRAD", f"Non-finite grad norm: {grad_norm_val}")
            opt.step()
            opt_steps_completed += 1

            inv_comp = 1.0 / float(max(1, comp_tok_step))
            inv_dr = 1.0 / float(n_step_rollouts * float(length_norm_constant))
            mean_kl_ref = kl_sum_step * inv_comp
            mean_approx_kl = approx_kl_sum_step * inv_comp
            mean_ent = ent_sum_step * inv_comp
            mean_abs_mopd = abs_mopd_sum_step * inv_comp
            clip_frac = float(clipped_step) * inv_comp
            is_clip_frac = float(is_clipped_step) * inv_comp
            step_rec = {
                "step": opt_steps_completed,
                "epoch": ep + 1,
                "rollouts": n_step_rollouts,
                "comp_tokens": comp_tok_step,
                "dr_grpo_pg_loss": round(pg_sum_step * inv_dr, 6),
                "dr_grpo_kl_term": round(float(kl_beta) * kl_sum_step * inv_dr, 6),
                "mean_k3_kl_to_base": round(mean_kl_ref, 6),
                "mean_approx_kl_to_old": round(mean_approx_kl, 6),
                "mean_policy_entropy": round(mean_ent, 6),
                "mean_abs_mopd_adv": round(mean_abs_mopd, 6),
                "clip_fraction": round(clip_frac, 6),
                "mopd_is_clipped_frac": round(is_clip_frac, 6),
                "grad_norm": round(grad_norm_val, 6),
                "lr": float(lr),
            }
            step_metrics.append(step_rec)
            if verbose:
                print(
                    f"[SGQ4-V2C][step {opt_steps_completed}] ep={ep + 1}/{ppo_epochs} "
                    f"pg={step_rec['dr_grpo_pg_loss']:.5f} kl_B4={mean_kl_ref:.5f} "
                    f"kl_old={mean_approx_kl:.5f} ent={mean_ent:.4f} |a_mopd|={mean_abs_mopd:.4f} "
                    f"clip={clip_frac:.4f} is_clip={is_clip_frac:.4f} gn={grad_norm_val:.4f}",
                    flush=True,
                )
            hit_old_kl = float(kl_stop_threshold) > 0.0 and opt_steps_completed >= 2 and mean_approx_kl > float(kl_stop_threshold)
            hit_base_kl = float(kl_base_stop_threshold) > 0.0 and opt_steps_completed >= 2 and mean_kl_ref > float(kl_base_stop_threshold)
            if hit_old_kl or hit_base_kl:
                early_stopped_on_kl = True
                if verbose:
                    print(
                        f"[SGQ4-V2C][kl_guard] kl_old={mean_approx_kl:.5f} kl_B4={mean_kl_ref:.5f}; early stopping iter steps",
                        flush=True,
                    )
                break
        if epoch_completed_cleanly:
            ppo_epochs_completed += 1

    ple_post = freeze_ple_parameters(model)
    ple_unchanged = ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"]
    require_ok(ple_unchanged, "ERR_V2C_PLE_MUTATED", "CPU-PLE weights changed during V2C update!")

    max_kl_b4 = max((float(m["mean_k3_kl_to_base"]) for m in step_metrics), default=0.0)
    return {
        "schema": "sgq4_v2c_grpo_mopd_iter_result.v1",
        "active_groups_used": len(group_slices),
        "active_rollouts_used": len(flat_items),
        "a5_routed_groups": a5_routed_groups,
        "b4_routed_groups": b4_routed_groups,
        "opt_steps_completed": opt_steps_completed,
        "ppo_epochs_completed": ppo_epochs_completed,
        "early_stopped_on_kl": early_stopped_on_kl,
        "stopped_on_wall_budget": stopped_on_wall_budget,
        "stopped_on_oom": stopped_on_oom,
        "train_tokens_processed": int(tokens_processed),
        "loaded_prev_adapter": loaded_prev_adapter,
        "old_ref_max_abs_diff_init": round(old_ref_max_diff, 8),
        "detreduce_tsd_verified": bool(detreduce_tsd_enabled),
        "detreduce_tsd_iter0_ess": detreduce_iter0_ess,
        "a5_teacher_restore_max_abs_diff": round(a5_restore_max_diff, 8),
        "mean_k3_kl_to_base_last": step_metrics[-1]["mean_k3_kl_to_base"] if step_metrics else 0.0,
        "mean_k3_kl_to_base_max": round(max_kl_b4, 6),
        "mean_approx_kl_to_old_last": step_metrics[-1]["mean_approx_kl_to_old"] if step_metrics else 0.0,
        "mean_policy_entropy_first": step_metrics[0]["mean_policy_entropy"] if step_metrics else 0.0,
        "mean_policy_entropy_last": step_metrics[-1]["mean_policy_entropy"] if step_metrics else 0.0,
        "clip_fraction_mean": round(
            sum(m["clip_fraction"] for m in step_metrics) / float(len(step_metrics)), 6
        ) if step_metrics else 0.0,
        "mopd_is_clipped_frac_mean": round(
            sum(m["mopd_is_clipped_frac"] for m in step_metrics) / float(len(step_metrics)), 6
        ) if step_metrics else 0.0,
        "mean_abs_mopd_adv": round(
            sum(m["mean_abs_mopd_adv"] for m in step_metrics) / float(len(step_metrics)), 6
        ) if step_metrics else 0.0,
        "step_metrics": step_metrics,
        "lora_attached_modules": len(lora_modules),
        "lora_router_gate_modules": router_gate_lora_count,
        "lora_excluded_candidates": excluded_lora_candidates,
        "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
        "ple_frozen_tensors": int(ple_post["frozen_ple_tensors"]),
        "ple_weights_sha256": str(ple_post["ple_weights_sha256"]),
        "ple_bit_exact_unchanged": ple_unchanged,
        "lora_state_cpu": _export_lora_state_cpu(),
        "lora_meta": lora_meta,
    }


# ---------------------------------------------------------------------------
# 4. Spawn-Isolated PyTorch V2C Training Subprocess Worker
# ---------------------------------------------------------------------------


def _v2c_grpo_train_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Step B: Spawn-isolated PyTorch BF16 CPU-PLE Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD worker."""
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
    a5_teacher_dir_str = str(cfg.get("a5_teacher_dir") or "")
    hp = dict(cfg["rlvr_hyperparams"])
    v2c_fp = str(cfg["v2c_config_fingerprint_sha256"])
    expected_prereg_sha = str(cfg["expected_prereg_v2c_sha256"])

    prereg_sub = Path("/root/sgq4/PREREG_SGQ4_V2C.json")
    require_ok(
        prereg_sub.is_file() and sha256_bytes(read_regular_bytes(prereg_sub, allow_private_0600=True)) == expected_prereg_sha,
        "ERR_V2C_PREREG_SUBPROC_SHA",
        "Training subprocess failed PREREG_SGQ4_V2C.json SHA-256 check",
    )
    validate_v2c_isolated_checkpoint_dir(str(cfg["checkpoint_subdir"]))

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
        print(f"[SGQ4-V2C][iter {iter_idx}][load] fallback to eager: {_exc}", flush=True)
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
    require_ok(len(ple_devs) > 0 and all(d == "cpu" for d in ple_devs), "ERR_V2C_PLE_NOT_CPU", f"PLE devs={sorted(ple_devs)}")

    smoke_ids = torch.tensor([[1, 2, 3, 4]], dtype=torch.long, device="cuda:0")
    smoke_mask = torch.ones_like(smoke_ids)
    try:
        with torch.no_grad():
            _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
    except Exception as _smoke_exc:
        if experts_impl_active != "eager":
            print(f"[SGQ4-V2C][iter {iter_idx}][smoke] grouped_mm smoke failed ({_smoke_exc}); switching to eager", flush=True)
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

    # Load frozen A5 specialist teacher adapter read-only on CPU (verified SHA-256)
    a5_teacher_state: dict[str, Any] | None = None
    a5_teacher_meta: dict[str, Any] | None = None
    if a5_teacher_dir_str and float(hp.get("mopd_weight", 0.25)) > 0.0:
        a5_dir = Path(a5_teacher_dir_str)
        a5_w_p = a5_dir / STAGE1_LORA_WEIGHTS_FILENAME
        a5_m_p = a5_dir / STAGE1_LORA_META_FILENAME
        a5_w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(a5_w_p))
        require_ok(
            a5_w_sha == V2C_A5_EXPECTED_WEIGHTS_SHA256,
            "ERR_V2C_A5_TEACHER_SHA",
            f"A5 teacher weights SHA mismatch: {a5_w_sha[:16]} != {V2C_A5_EXPECTED_WEIGHTS_SHA256[:16]}",
        )
        a5_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(a5_m_p).decode("utf-8"))
        a5_teacher_meta = dict(a5_cfg["modules"])
        a5_teacher_state = st_load_file(str(a5_w_p.resolve()), device="cpu")

    hard_dl = float(cfg.get("iter_train_deadline_monotonic", 0.0))
    max_wall_s = max(90.0, hard_dl - time.monotonic()) if hard_dl > 0.0 else None

    iter_lr = float(cfg["iter_lr"])
    print(
        f"[SGQ4-V2C][iter {iter_idx}][train_start] anchor=B4_orth active_groups={len(active_groups)} "
        f"lr={iter_lr:.2e} mopd_w={hp.get('mopd_weight', 0.25)} a5_teacher={a5_teacher_state is not None} "
        f"prev_adapter={bool(prev_adapter_path)} experts={experts_impl_active} "
        f"vram_loaded={torch.cuda.memory_allocated(0) / (1024**3):.2f}GiB",
        flush=True,
    )

    grpo_res = run_v2c_asym_drgrpo_mopd_macro_iter_torch(
        model=model,
        active_groups=active_groups,
        init_lora_state=init_lora_state,
        a5_teacher_lora_state=a5_teacher_state,
        a5_teacher_lora_meta=a5_teacher_meta,
        lora_rank=int(hp.get("lora_rank", 16)),
        lora_alpha=float(hp.get("lora_alpha", 32.0)),
        lr=iter_lr,
        ppo_epochs=int(hp.get("ppo_epochs", 1)),
        prompts_per_opt_step=int(hp.get("prompts_per_opt_step", 2)),
        micro_batch_size=int(hp.get("micro_batch_size", 1)),
        clip_eps=float(hp.get("clip_eps", 0.2)),
        kl_beta=float(hp.get("kl_beta", 0.02)),
        kl_stop_threshold=float(hp.get("kl_max_bound", 0.15)),
        kl_base_stop_threshold=min(0.145, float(hp.get("kl_max_bound", 0.15))),
        log_ratio_clamp=float(hp.get("log_ratio_clamp", 5.0)),
        mopd_weight=float(hp.get("mopd_weight", 0.25)),
        mopd_adv_clip=float(hp.get("mopd_adv_clip", 2.0)),
        mopd_is_lo=float(hp.get("mopd_is_lo", 0.5)),
        mopd_is_hi=float(hp.get("mopd_is_hi", 2.0)),
        detreduce_tsd_enabled=bool(hp.get("detreduce_tsd_enabled", True)),
        length_norm_constant=float(hp.get("length_norm_constant", 128.0)),
        kl_chunk_tokens=128,
        max_grad_norm=float(hp.get("max_grad_norm", 1.0)),
        weight_decay=0.0,
        adam_beta2=0.95,
        seed=int(hp.get("seed", 20261208)) + iter_idx * 97,
        device="cuda:0",
        lora_fp32_master=True,
        pad_token_id=pad_id,
        expected_lora_modules=290,
        expected_router_gate_modules=40,
        max_train_wall_s=max_wall_s,
        verbose=True,
    )

    grpo_res["mean_k3_kl_to_b4_last"] = float(grpo_res["mean_k3_kl_to_base_last"])
    grpo_res["mean_k3_kl_to_b4_max"] = float(grpo_res["mean_k3_kl_to_base_max"])
    grpo_res["kl_to_b4_within_target_015"] = bool(float(grpo_res["mean_k3_kl_to_base_max"]) <= 0.15)

    lora_state_cpu = grpo_res.pop("lora_state_cpu")
    lora_meta = grpo_res.pop("lora_meta")

    iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
    weights_path = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
    tmp_weights = iter_ckpt_dir / f".{STAGE1_LORA_WEIGHTS_FILENAME}.tmp.{os.getpid()}"
    st_save_file(lora_state_cpu, str(tmp_weights), metadata={"format": "pt", "study_id": STUDY_ID_V2C, "iter_idx": str(iter_idx)})
    os.replace(tmp_weights, weights_path)
    adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path))
    peak_vram_gib = round(float(torch.cuda.max_memory_allocated(0)) / float(1024**3), 4)

    adapter_cfg_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_lora_adapter_config.v1",
            "study_id": STUDY_ID_V2C,
            "base_anchor": "B4_orth_0.20_2.0",
            "iter_idx": iter_idx,
            "model_id": model_id,
            "v2c_config_fingerprint_sha256": v2c_fp,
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
            "schema": "sgq4_v2c_train_iter_bundle.v1",
            "study_id": STUDY_ID_V2C,
            "iter_idx": iter_idx,
            "v2c_config_fingerprint_sha256": v2c_fp,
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
        f"[SGQ4-V2C][iter {iter_idx}][train_done] steps={grpo_res['opt_steps_completed']} "
        f"a5_g={grpo_res['a5_routed_groups']} b4_g={grpo_res['b4_routed_groups']} "
        f"kl_B4_max={grpo_res['mean_k3_kl_to_b4_max']} ent={grpo_res['mean_policy_entropy_last']} "
        f"peak_vram={peak_vram_gib}GiB sha={adapter_sha[:16]} wall={out_bundle['train_wall_s']}s",
        flush=True,
    )


# ---------------------------------------------------------------------------
# 5. Remote H200 Orchestrator (Zero CUDA Context in Parent!)
# ---------------------------------------------------------------------------


def execute_v2c_remote_h200(
    *,
    plan: dict[str, Any],
    data_dir: Path,
    ckpt_dir: Path,
    t_gpu0: float,
    timeout_s: int,
    commit_ckpt_vol_fn: Callable[[], None],
) -> dict[str, Any]:
    """Orchestrate EXP-SGQ4-V2C Asymmetric-Clip Dr.GRPO + 10%/5% Filter + Cascade-2 MOPD + n=200 Eval."""
    from safetensors.torch import load_file as st_load_file  # type: ignore[import-not-found]

    root_dir = Path("/root/sgq4")
    prereg_v2c_p = root_dir / "PREREG_SGQ4_V2C.json"
    prereg_v2b2_p = root_dir / "PREREG_SGQ4_V2B2_SCALED_RLVR.json"
    require_ok(prereg_v2c_p.is_file(), "ERR_V2C_PREREG_MISSING", "Missing PREREG_SGQ4_V2C.json in container")
    prereg_v2c_raw = read_regular_bytes(prereg_v2c_p, allow_private_0600=True)
    prereg_v2c_sha = sha256_bytes(prereg_v2c_raw)
    require_ok(prereg_v2c_sha == str(plan["prereg_sha256"]), "ERR_V2C_PREREG_SHA", "Container PREREG_SGQ4_V2C.json SHA mismatch")
    prereg_v2c = loads_strict_json(prereg_v2c_raw.decode("utf-8"))
    prereg_v2b2 = load_strict_json_file(prereg_v2b2_p)

    # Mount-safe isolated checkpoint preflight
    ckpt_subdir = str(prereg_v2c["checkpoint_policy"]["adapter_volume_subdir"])
    validate_v2c_isolated_checkpoint_dir(ckpt_subdir)
    v2c_ckpt_dir = ckpt_dir / ckpt_subdir
    v2c_ckpt_dir.mkdir(parents=True, exist_ok=True)
    preflight_p = v2c_ckpt_dir / ".v2c_preflight.tmp"
    write_atomic_text_lf(preflight_p, "ok\n")
    require_ok(_read_checkpoint_bytes_mount_safe(preflight_p) == b"ok\n", "ERR_V2C_CKPT_PREFLIGHT", "Mount-safe preflight failed")
    preflight_p.unlink(missing_ok=True)

    # Verify dataset summary & Stage-0 rollout receipt
    ds_summary = load_strict_json_file(data_dir / "dataset_summary.json")
    ds_sha = str(ds_summary["payload_sha256"])
    require_ok(ds_sha == str(plan["dataset_summary_payload_sha256"]), "ERR_V2C_DS_SHA", "Dataset summary SHA mismatch")

    rollout_doc = plan["stage0_rollout_receipt"]
    val_s0 = validate_stage0_rollout_receipt_doc(
        rollout_doc,
        expected_dataset_sha256=ds_sha,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    require_ok(val_s0["payload_sha256"] == str(plan["stage0_rollouts_payload_sha256"]), "ERR_V2C_S0_SHA", "Stage-0 payload SHA mismatch")

    hp = dict(prereg_v2c["rlvr_hyperparams"])
    eval_pol = dict(prereg_v2b2["eval_policy"])
    src_adp_cfg = dict(prereg_v2b2["source_adapters_readonly"])
    b4_cfg = dict(prereg_v2b2["b4_init_config"])
    model_id = str(prereg_v2c["model_id"])
    v2c_fp = str(plan["v2c_config_fingerprint_sha256"])

    # 1. Load & verify A2/A4 adapters RO and build B4_orth_0.20_2.0 base directory
    adp_bundle = load_and_verify_source_adapters_mount_safe(
        ckpt_dir=ckpt_dir,
        source_cfg=src_adp_cfg,
        expected_module_count=290,
        expected_router_gate_count=40,
        fail_on_persisted_g_dual=True,
    )
    b4_geom = compute_braid_geometry(
        state_a2=adp_bundle["a2"]["state"],
        meta_a2=adp_bundle["a2"]["modules"],
        state_a4=adp_bundle["a4"]["state"],
        meta_a4=adp_bundle["a4"]["modules"],
    )
    base_view_dir = Path("/tmp/sgq4_v2c_base_model_view")
    local_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
    require_ok(local_view is not None, "ERR_V2C_HF_CACHE_MISSING", f"Warm HF cache snapshot missing for {model_id}")

    b4_base_dir = Path("/tmp/sgq4_v2c_b4_base")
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
    require_ok(int(b4_merge_report["ple_shards_modified"]) == 0, "ERR_V2C_B4_PLE_MOD", "PLE modified during B4 merge")
    require_ok(int(b4_merge_report["ple_tensors_verified_bit_exact"]) >= 1, "ERR_V2C_B4_PLE_VACUOUS", "Expected >=1 PLE verified")
    b4_geom_summary = {k: v for k, v in b4_geom.items() if k != "per_module"}
    del adp_bundle, b4_geom
    gc.collect()

    # Verify frozen A5 specialist teacher adapter exists and matches expected SHA-256 RO
    a5_teacher_dir = ckpt_dir / V2C_A5_TEACHER_SUBDIR
    a5_w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(a5_teacher_dir / STAGE1_LORA_WEIGHTS_FILENAME))
    require_ok(
        a5_w_sha == V2C_A5_EXPECTED_WEIGHTS_SHA256,
        "ERR_V2C_A5_TEACHER_PREFLIGHT_SHA",
        f"A5 teacher adapter SHA mismatch on volume: {a5_w_sha[:16]}",
    )
    print(
        f"[SGQ4-V2C][init_ready] b4_ple_verified={b4_merge_report['ple_tensors_verified_bit_exact']} "
        f"b4_wall={b4_merge_report['merge_wall_s']}s a5_teacher_sha={a5_w_sha[:16]} elapsed={time.monotonic() - t_gpu0:.1f}s",
        flush=True,
    )

    # 2. Build 256-prompt zero-leak in-domain Pure-Init pool (V2 pool, 0 Eriksson shift!)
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
        target_pool_size=256,
        min_proof_chars=25,
        max_proof_chars=320,
        seed=int(hp.get("seed", 20261208)),
    )
    pool_records = list(pool_bundle["records"])
    pool_by_id = {str(r["record_id"]): r for r in pool_records}
    latest_solved_by_id: dict[str, int | None] = {
        str(r["record_id"]): pool_bundle["stage0_solved_by_id"].get(str(r["record_id"]), None)
        for r in pool_records
    }
    print(
        f"[SGQ4-V2C][pool_ready] size={len(pool_records)} zero_leak={pool_bundle['manifest']['audit']['zero_leak_verified']} "
        f"seeded_from_s0={len(pool_bundle['stage0_solved_by_id'])} elapsed={time.monotonic() - t_gpu0:.1f}s",
        flush=True,
    )

    # 3. Build persistent RO Lean 4.36.0 `.olean` prefix cache ONCE (~34s on 256 in-domain pool!)
    train_prefix_cache = SharedOleanPrefixCache(axiom_mode="pure_init")
    train_prefix_stats = train_prefix_cache.build_from_records(
        pool_records,
        workers=STAGE0_REMOTE_VERIFY_WORKERS,
        lean_timeout_s=max(20.0, float(STAGE0_LEAN_TIMEOUT_S)),
    )
    print(
        f"[SGQ4-V2C][train_prefix_cache] ok={train_prefix_stats['compiled_ok']}/{train_prefix_stats['eligible_prefixes']} "
        f"wall={train_prefix_stats['build_wall_s']}s",
        flush=True,
    )

    # 4. Macro-Iteration Loop (4/4 iters, 48 prompts/iter, 16 active groups, LR 1.5e-5 -> 5e-6)
    num_iters = int(hp.get("num_macro_iters", 4))
    prompts_per_iter = int(hp.get("prompts_per_iter", 48))
    group_size = int(hp.get("group_size", 8))
    tamper_penalty = float(hp.get("tamper_penalty", -0.5))
    dedup_exponent = float(hp.get("dedup_exponent", 0.25))
    max_active_groups = int(hp.get("max_active_groups_per_iter", 16))
    hard_anchor_rate = float(hp.get("hard_anchor_rate", 0.10))
    easy_anchor_rate = float(hp.get("easy_anchor_rate", 0.05))
    use_detreduce = bool(hp.get("detreduce_tsd_enabled", True))
    seed_base = int(hp.get("seed", 20261208))

    train_loop_deadline = t_gpu0 + max(600.0, float(timeout_s) - V2C_EVAL_RESERVE_SECONDS)
    tmp_work_dir = Path(tempfile.mkdtemp(prefix="sgq4_v2c_ipc_"))
    iter_merged_dir = Path("/tmp/sgq4_v2c_iter_merged")
    final_merged_dir = Path("/tmp/sgq4_v2c_final_merged")
    ctx = mp.get_context("spawn")

    nvml_rollout_segments: list[dict[str, Any]] = []
    nvml_train_segments: list[dict[str, Any]] = []
    iter_summaries: list[dict[str, Any]] = []
    vram_teardown_checks: list[dict[str, Any]] = []
    peak_train_vram_max_gib = 0.0
    max_kl_b4_observed = 0.0
    total_naive_inversions_prevented = 0
    total_safe_nonpos_inversions = 0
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
            iter_ckpt_dir = v2c_ckpt_dir / f"iter_{iter_idx}"
            iter_weights_p = iter_ckpt_dir / STAGE1_LORA_WEIGHTS_FILENAME
            iter_meta_p = iter_ckpt_dir / STAGE1_LORA_META_FILENAME
            iter_train_p = iter_ckpt_dir / f"train_iter_{iter_idx}.json"
            iter_roll_p = iter_ckpt_dir / f"rollouts_iter_{iter_idx}.json"

            rem_loop_s = train_loop_deadline - time.monotonic()
            req_margin_s = max(V2C_MIN_ITER_MARGIN_SECONDS, 1.05 * last_iter_wall_s) if last_iter_wall_s > 0.0 else V2C_MIN_ITER_MARGIN_SECONDS
            if iter_idx > 0 and rem_loop_s < req_margin_s:
                stopped_on_wall_budget = True
                print(
                    f"[SGQ4-V2C][iter {iter_idx}] remaining RLVR budget {rem_loop_s:.1f}s < margin {req_margin_s:.1f}s; "
                    f"exiting cleanly to Step C eval",
                    flush=True,
                )
                break

            # Exact preregistered 10%/5% epoch anchor difficulty filter (`sgq4_v2c_core.py`)
            filter_input = [
                {"record_id": str(r["record_id"]), "prev_solved_count": latest_solved_by_id[str(r["record_id"])]}
                for r in pool_records
            ]
            anchor_filter_res = epoch_anchor_difficulty_filter(
                filter_input,
                epoch_idx=iter_idx,
                seed=seed_base,
                group_size=group_size,
                hard_anchor_rate=hard_anchor_rate,
                easy_anchor_rate=easy_anchor_rate,
                max_selected=prompts_per_iter,
                min_anchor_if_nonempty=1,
            )
            iter_prompts = [pool_by_id[rid] for rid in anchor_filter_res["selected_record_ids"]]
            print(
                f"[SGQ4-V2C][iter {iter_idx}][anchor_filter] pool={anchor_filter_res['pool_counts']} "
                f"selected={anchor_filter_res['selected_counts']}",
                flush=True,
            )

            # Rollout model dir: B4 base at iter 0; B4 + dW_V2C at iter >= 1
            if iter_idx == 0:
                rollout_model_dir = str(b4_base_dir)
                merge_wall_s = 0.0
            else:
                require_ok(
                    last_adapter_weights_path is not None and last_adapter_config_path is not None,
                    "ERR_V2C_PREV_ADAPTER_MISSING",
                    f"Missing prior adapter before iter {iter_idx}",
                )
                prev_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(last_adapter_config_path).decode("utf-8"))
                prev_w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(last_adapter_weights_path))
                require_ok(
                    prev_w_sha == str(prev_cfg.get("adapter_weights_sha256", ""))
                    and (last_adapter_sha is None or prev_w_sha == last_adapter_sha),
                    "ERR_V2C_PREV_ADAPTER_SHA_DRIFT",
                    f"Prior adapter SHA mismatch before iter {iter_idx}",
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
                require_ok(int(m_rep["ple_shards_modified"]) == 0, "ERR_V2C_PLE_ITER_MERGE", "PLE modified during iter merge")
                require_ok(int(m_rep["ple_tensors_verified_bit_exact"]) >= 1, "ERR_V2C_PLE_ITER_VACUOUS", "Expected >=1 PLE verified")
                rollout_model_dir = str(iter_merged_dir)
                merge_wall_s = float(m_rep["merge_wall_s"])
                print(
                    f"[SGQ4-V2C][iter {iter_idx}][merge_onto_B4] rewritten={m_rep['touched_shards_rewritten']}/{m_rep['total_shards']} "
                    f"ple_verified={m_rep['ple_tensors_verified_bit_exact']} max_abs={m_rep['max_abs_delta_from_b4']} wall={merge_wall_s}s",
                    flush=True,
                )

            # Step A1: Spawn-isolated vLLM Rollout (pure GPU NVML phase)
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
                    "tji_jets": 4,
                    "temperature": 0.7,
                    "top_p": 0.8,
                    "top_k": 20,
                    "max_prompt_tokens": 2048,
                    "max_completion_tokens": 512,
                    "seed_base": seed_base,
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
                ro_rc = _join_or_kill_subproc(p_ro, timeout_s=540.0, label=f"v2c_iter_{iter_idx}_vllm_rollout")
                require_ok(ro_rc == 0 and ro_out_p.is_file(), "ERR_V2C_ROLLOUT_FAIL", f"Iter {iter_idx} rollout failed rc={ro_rc}")
                ro_batch = load_strict_json_file(ro_out_p)
                ro_gen_tokens = int(ro_batch["generated_tokens"])
            finally:
                nvml_ro_summary = nvml_ro.stop_and_summarize(total_tokens=max(1, ro_gen_tokens))
                nvml_ro_summary["token_metric_unit"] = "rollout_generated_tokens_gpu_only"
            nvml_rollout_segments.append(nvml_ro_summary)

            td_ro = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ro["phase"] = f"iter_{iter_idx}_after_vllm_rollout"
            vram_teardown_checks.append(td_ro)
            require_ok(td_ro["within_teardown_limit"], "ERR_V2C_VRAM_LEAK_ROLLOUT", f"VRAM leak after iter {iter_idx} rollout: {td_ro}")

            require_ok(ro_batch is not None, "ERR_V2C_ROLLOUT_MISSING", "Missing rollout batch")
            raw_rollouts = list(ro_batch["rollouts"])

            # Step A2: Within-batch deduplicated Lean 4.36.0 + leanchecker --fresh verification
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
                print(f"[SGQ4-V2C][iter {iter_idx}] Hit deadline during verify; aborting cleanly to preserve eval", flush=True)
                break
            verdicts = [unique_verdicts[uidx] for uidx in slot_to_uidx]

            # Step A3: Exact Asymmetric-Clip Dr.GRPO advantages (`sgq4_v2c_core.py`) + Specialist Routing
            by_prompt: list[list[tuple[dict[str, Any], dict[str, Any]]]] = [[] for _ in iter_prompts]
            for ro, ver in zip(raw_rollouts, verdicts, strict=True):
                by_prompt[int(ro["prompt_index"])].append((ro, ver))

            active_groups_all: list[dict[str, Any]] = []
            group_adv_infos_all: list[dict[str, Any]] = []
            prompt_solved_counts: dict[str, int] = {}
            total_verified = 0
            total_tampered = 0
            total_sorry = 0
            total_disallowed_ax_rej = 0
            total_acc_ax_viol = 0
            total_distinct_ast = 0
            iter_naive_inversions = 0
            iter_safe_inversions = 0
            n_zero_of_8 = 0
            n_frontier_1_7 = 0
            n_full_8_of_8 = 0
            n_tamper_active_0_of_8 = 0
            n_multimode_active_8_of_8 = 0
            n_single_mode_ge2 = 0
            n_ge2 = 0
            empty_dropped = 0

            for p_idx, p_rec in enumerate(iter_prompts):
                pairs_raw = sorted(by_prompt[p_idx], key=lambda x: int(x[0]["attempt_index"]))
                pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
                for ro, ver in pairs_raw:
                    p_ids = ro.get("prompt_token_ids") or []
                    c_ids = ro.get("completion_token_ids") or []
                    if len(p_ids) >= 1 and len(c_ids) >= 1:
                        pairs.append((ro, ver))
                    else:
                        empty_dropped += 1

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
                    prompt_solved_counts[rid] = sc
                    latest_solved_by_id[rid] = sc
                    if sc == 0:
                        n_zero_of_8 += 1
                    else:
                        n_frontier_1_7 += 1
                    continue

                adv_info = compute_asym_clip_dr_grpo_advantages(
                    outcomes,
                    proof_txts,
                    tamper_penalty=tamper_penalty,
                    dedup_exponent=dedup_exponent,
                    use_detreduce=use_detreduce,
                )
                group_adv_infos_all.append(adv_info)
                iter_naive_inversions += int(adv_info["naive_nonpos_inversions"])
                iter_safe_inversions += int(adv_info["safe_nonpos_inversions"])
                require_ok(int(adv_info["safe_nonpos_inversions"]) == 0, "ERR_V2C_SIGN_INVERSION", f"Non-zero safe inversion on {rid}")

                sc = int(adv_info["solved_count"])
                pc = int(adv_info["penalized_count"])
                prompt_solved_counts[rid] = sc
                latest_solved_by_id[rid] = sc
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
                    teacher_sel = select_mopd_specialist_teacher(
                        source_repo=str(p_rec.get("source_repo", "")),
                        module_family=str(p_rec.get("module_family", p_rec.get("module", ""))),
                        group_kind=gkind,
                        single_mode_in_group=bool(adv_info["single_mode_in_group"]),
                        distinct_valid_ast=int(adv_info["distinct_valid_ast"]),
                    )
                    active_groups_all.append(
                        {
                            "record_id": rid,
                            "group_kind": gkind,
                            "mopd_teacher": teacher_sel,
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

            require_ok(total_acc_ax_viol == 0, "ERR_V2C_ROLLOUT_ACC_AXIOM_VIOL", f"Accepted axiom violation in iter {iter_idx}")
            total_naive_inversions_prevented += iter_naive_inversions
            total_safe_nonpos_inversions += iter_safe_inversions
            var_guard = check_batch_variance_guard(group_adv_infos_all)

            active_groups_selected, prio_stats = prioritize_active_groups_for_iter(
                active_groups_all,
                max_active_groups=max_active_groups,
                tamper_0_of_8_reserve=2,
                seed=seed_base + iter_idx * 31,
            )

            ro_summary = sanitize_json_neg_zero(
                {
                    "prompts_evaluated": len(iter_prompts),
                    "anchor_filter_pool_counts": anchor_filter_res["pool_counts"],
                    "anchor_filter_selected_counts": anchor_filter_res["selected_counts"],
                    "empty_completion_rollouts_dropped": empty_dropped,
                    "rollouts_verified_total": len(raw_rollouts),
                    "unique_pairs_verified": len(unique_items),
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
                    "zero_variance_batch_guard": var_guard,
                    "naive_nonpos_inversions_prevented": iter_naive_inversions,
                    "safe_nonpos_inversions": iter_safe_inversions,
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
                f"[SGQ4-V2C][iter {iter_idx}][verify_done] acc={total_verified}/{len(raw_rollouts)} ({ro_summary['attempt_accept_pct']}%) "
                f"frontier={n_frontier_1_7} full8={n_full_8_of_8} tamp0={n_tamper_active_0_of_8} "
                f"sel_active={len(active_groups_selected)}/{len(active_groups_all)} "
                f"naive_inv_prevented={iter_naive_inversions} safe_inv={iter_safe_inversions} "
                f"tamp={total_tampered} sorry={total_sorry} ver={verify_wall_s}s",
                flush=True,
            )

            iter_ckpt_dir.mkdir(parents=True, exist_ok=True)
            roll_ckpt_doc = {
                "schema": "sgq4_v2c_rollout_iter_summary.v1",
                "study_id": STUDY_ID_V2C,
                "iter_idx": iter_idx,
                "v2c_config_fingerprint_sha256": v2c_fp,
                "summary": ro_summary,
                "prompt_solved_counts": prompt_solved_counts,
                "nvml_rollout": nvml_ro_summary,
            }
            write_atomic_text_lf(iter_roll_p, dumps_pretty_json_lf(roll_ckpt_doc))
            if iter_merged_dir.exists():
                shutil.rmtree(iter_merged_dir, ignore_errors=True)

            # Step B: Spawn-isolated PyTorch Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD worker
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
                lr_max=float(hp.get("lr_max", 1.5e-5)),
                lr_min=float(hp.get("lr_min", 5.0e-6)),
            )
            tr_cfg = {
                "iter_idx": iter_idx,
                "model_id": model_id,
                "b4_base_model_path": str(b4_base_dir),
                "iter_ckpt_dir": str(iter_ckpt_dir),
                "checkpoint_subdir": f"{ckpt_subdir}/iter_{iter_idx}",
                "prev_adapter_path": str(last_adapter_weights_path) if last_adapter_weights_path is not None else "",
                "a5_teacher_dir": str(a5_teacher_dir),
                "active_groups_path": str(active_ipc_p),
                "rlvr_hyperparams": hp,
                "iter_lr": iter_lr,
                "v2c_config_fingerprint_sha256": v2c_fp,
                "expected_prereg_v2c_sha256": prereg_v2c_sha,
                "iter_train_deadline_monotonic": train_loop_deadline,
            }
            write_atomic_text_lf(tr_cfg_p, dumps_pretty_json_lf(tr_cfg))

            nvml_tr = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
            nvml_tr.start()
            tr_tokens = 0
            nvml_tr_summary: dict[str, Any] | None = None
            try:
                p_tr = ctx.Process(target=_v2c_grpo_train_subprocess_worker, args=(str(tr_cfg_p), str(tr_out_p)))
                p_tr.start()
                tr_join_cap_s = max(540.0, min(1000.0, (train_loop_deadline - time.monotonic()) + 180.0))
                tr_rc = _join_or_kill_subproc(p_tr, timeout_s=tr_join_cap_s, label=f"v2c_iter_{iter_idx}_train")
                require_ok(tr_rc == 0 and tr_out_p.is_file(), "ERR_V2C_TRAIN_FAIL", f"Iter {iter_idx} train failed rc={tr_rc}")
                td_tr = wait_for_gpu_vram_teardown(require_nvml=True)
                td_tr["phase"] = f"iter_{iter_idx}_after_v2c_train"
                vram_teardown_checks.append(td_tr)
                require_ok(td_tr["within_teardown_limit"], "ERR_V2C_VRAM_LEAK_TRAIN", f"VRAM leak after iter {iter_idx} train: {td_tr}")
                tr_bundle = load_strict_json_file(tr_out_p)
                tr_tokens = int(tr_bundle["grpo_result"]["train_tokens_processed"])
            finally:
                nvml_tr_summary = nvml_tr.stop_and_summarize(total_tokens=max(1, tr_tokens))
                nvml_tr_summary["token_metric_unit"] = "v2c_asym_drgrpo_mopd_tokens"
            nvml_train_segments.append(nvml_tr_summary)

            last_iter_wall_s = round(time.monotonic() - t_iter_start, 3)
            tr_bundle["nvml_train"] = nvml_tr_summary
            tr_bundle["iter_total_wall_s"] = last_iter_wall_s
            write_atomic_text_lf(iter_train_p, dumps_pretty_json_lf(tr_bundle))
            commit_ckpt_vol_fn()

            for f_rm in (ro_cfg_p, ro_out_p, active_ipc_p, tr_cfg_p, tr_out_p):
                f_rm.unlink(missing_ok=True)

            peak_train_vram_max_gib = max(peak_train_vram_max_gib, float(tr_bundle["peak_train_vram_gib"]))
            max_kl_b4_observed = max(max_kl_b4_observed, float(tr_bundle["grpo_result"].get("mean_k3_kl_to_b4_max", 0.0)))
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
            "ERR_V2C_NO_FINAL_ADAPTER",
            "No trained V2C adapter produced before Step C eval",
        )

        # Persist final adapter cleanly ONLY under /checkpoints/v2c_asym_drgrpo_cascade/final_adapter/
        final_adapter_dir = ckpt_dir / V2C_FINAL_ADAPTER_SUBDIR
        final_adapter_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(last_adapter_weights_path, final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME)
        shutil.copy2(last_adapter_config_path, final_adapter_dir / STAGE1_LORA_META_FILENAME)
        final_adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME))
        require_ok(final_adapter_sha == last_adapter_sha, "ERR_V2C_FINAL_ADAPTER_SHA", "Final adapter copy SHA mismatch")
        commit_ckpt_vol_fn()
        train_prefix_cache.cleanup()

        # Step C: Final Delta-Merge onto B4 Base + Full Held-Out test_pure_init n=200/200 Eval
        final_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(final_adapter_dir / STAGE1_LORA_META_FILENAME).decode("utf-8"))
        require_ok(final_adapter_sha == str(final_cfg.get("adapter_weights_sha256", "")), "ERR_V2C_FINAL_META_SHA", "Final adapter meta SHA mismatch")
        final_state = st_load_file(str((final_adapter_dir / STAGE1_LORA_WEIGHTS_FILENAME).resolve()), device="cpu")
        final_merge_report = merge_v2b2_lora_onto_b4_base_safetensors_dir(
            b4_base_dir=b4_base_dir,
            lora_state=final_state,
            lora_meta=dict(final_cfg["modules"]),
            output_dir=final_merged_dir,
        )
        del final_state
        gc.collect()
        require_ok(int(final_merge_report["ple_shards_modified"]) == 0, "ERR_V2C_PLE_FINAL_MERGE", "PLE modified on final merge")
        require_ok(int(final_merge_report["ple_tensors_verified_bit_exact"]) >= 1, "ERR_V2C_PLE_FINAL_VACUOUS", "Expected >=1 PLE verified")
        if b4_base_dir.exists():
            shutil.rmtree(b4_base_dir, ignore_errors=True)
        print(
            f"[SGQ4-V2C][final_merge_onto_B4] rewritten={final_merge_report['touched_shards_rewritten']}/{final_merge_report['total_shards']} "
            f"ple_verified={final_merge_report['ple_tensors_verified_bit_exact']} "
            f"max_abs={final_merge_report['max_abs_delta_from_b4']} rms={final_merge_report['mean_rms_delta_from_b4']} "
            f"wall={final_merge_report['merge_wall_s']}s",
            flush=True,
        )

        test_by_id = {str(r["record_id"]): r for r in test_all_recs}
        tb = rollout_doc["test_eval_baseline"]
        paired_test_recs: list[dict[str, Any]] = []
        for rid in tb["record_ids"]:
            require_ok(rid in test_by_id, "ERR_V2C_EVAL_REC_MISSING", f"Missing paired test record_id {rid}")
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
                    "v2_config_fingerprint_sha256": v2c_fp,
                    "adapter_sha256": final_adapter_sha,
                    "eval_policy": eval_pol,
                    "v2_ckpt_dir": str(v2c_ckpt_dir),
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
            ev_rc = _join_or_kill_subproc(p_ev, timeout_s=ev_join_cap_s, label="v2c_final_vllm_eval")
            require_ok(ev_rc == 0 and eval_out_p.is_file(), "ERR_V2C_EVAL_SUBPROC_FAIL", f"Final eval failed rc={ev_rc}")
            td_ev = wait_for_gpu_vram_teardown(require_nvml=True)
            td_ev["phase"] = "final_after_vllm_eval"
            vram_teardown_checks.append(td_ev)
            require_ok(td_ev["within_teardown_limit"], "ERR_V2C_VRAM_LEAK_EVAL", f"VRAM leak after final eval: {td_ev}")
            ev_sub = load_strict_json_file(eval_out_p)
            eval_gen_tokens = int(ev_sub["eval_tokens_incremental"])
        finally:
            nvml_eval_summary = nvml_ev.stop_and_summarize(total_tokens=max(1, eval_gen_tokens))
            nvml_eval_summary["token_metric_unit"] = "generated_eval_tokens_incremental"
            commit_ckpt_vol_fn()

        # Step D: Separated 3-Phase NVML, 6-Arm Paired Stats & Preregistered KG-V2C Kill Gates
        nvml_rollout_agg = aggregate_nvml_phase_summaries(
            nvml_rollout_segments,
            phase_name="v2c_vllm_rollout_gpu_only",
            token_metric_unit="rollout_generated_tokens_gpu_only",
        )
        nvml_train_agg = aggregate_nvml_phase_summaries(
            nvml_train_segments,
            phase_name="v2c_asym_drgrpo_mopd_train",
            token_metric_unit="v2c_asym_drgrpo_mopd_tokens",
        )
        nvml_core_agg = aggregate_nvml_telemetry_v2c(
            {
                "v2c_vllm_rollout_gpu_only": [
                    {
                        "valid_samples": int(s.get("pwr_ok_cnt", 0)),
                        "total_samples": int(s.get("sample_count", 0)),
                        "duration_s": float(s.get("duration_s", 0.0)),
                        "energy_j": float(s.get("energy_j_run", 0.0)),
                        "tokens": int(s.get("total_tokens", 0)),
                    }
                    for s in nvml_rollout_segments
                ],
                "v2c_asym_drgrpo_mopd_train": [
                    {
                        "valid_samples": int(s.get("pwr_ok_cnt", 0)),
                        "total_samples": int(s.get("sample_count", 0)),
                        "duration_s": float(s.get("duration_s", 0.0)),
                        "energy_j": float(s.get("energy_j_run", 0.0)),
                        "tokens": int(s.get("total_tokens", 0)),
                    }
                    for s in nvml_train_segments
                ],
                "v2c_eval_test_pure_init": [
                    {
                        "valid_samples": int(nvml_eval_summary.get("pwr_ok_cnt", 0)),
                        "total_samples": int(nvml_eval_summary.get("sample_count", 0)),
                        "duration_s": float(nvml_eval_summary.get("duration_s", 0.0)),
                        "energy_j": float(nvml_eval_summary.get("energy_j_run", 0.0)),
                        "tokens": int(nvml_eval_summary.get("total_tokens", 0)),
                    }
                ],
            }
        )
        eval_nvml_ok = bool(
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
            and eval_nvml_ok
            and bool(nvml_core_agg.get("all_phases_complete"))
        )

        ev_inner = ev_sub["eval_result"]
        v2c_pass8 = ev_inner["test_pass8"]
        v2c_repair = ev_inner["stage_repair"]
        eval_truncated = bool(ev_inner["deadline_truncated"])

        for rec_p8 in v2c_pass8.get("records", []):
            src_rec = test_by_id.get(str(rec_p8["record_id"]), {})
            rec_p8["module_family"] = str(src_rec.get("module_family", src_rec.get("module", "unknown")))

        diversity_metrics = compute_v2_diversity_metrics(list(v2c_pass8.get("records", [])))

        # Collect 100% of unique accepted test_pure_init proofs for Phase-4 independent local leanchecker --fresh
        verified_test_items: list[dict[str, Any]] = []
        seen_pairs: set[tuple[str, str]] = set()
        for rec_p8 in v2c_pass8.get("records", []):
            rid = str(rec_p8["record_id"])
            for p_str in rec_p8.get("verified_proofs", []):
                clean_p = str(p_str).strip()
                if clean_p and (rid, clean_p) not in seen_pairs:
                    seen_pairs.add((rid, clean_p))
                    verified_test_items.append({"record_id": rid, "source": "pass8", "proof": clean_p})
        for idx_tr, tr_rec in enumerate(v2c_repair.get("traces", [])):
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
            "schema": "sgq4_v2c_verified_test_proofs.v1",
            "study_id": STUDY_ID_V2C,
            "adapter_weights_sha256": final_adapter_sha,
            "unique_accepted_proofs_count": len(verified_test_items),
            "items": verified_test_items,
        }
        verified_proofs_doc = dict(verified_proofs_core)
        verified_proofs_doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(verified_proofs_core))
        write_atomic_text_lf(v2c_ckpt_dir / "v2c_verified_test_proofs.json", dumps_pretty_json_lf(verified_proofs_doc))

        paired_stats: dict[str, Any] | None = None
        if (not eval_truncated) and len(v2c_pass8.get("records", [])) == len(paired_test_recs):
            expected_rids = [str(r["record_id"]) for r in paired_test_recs]
            expected_tnames = [str(r["theorem_name"]) for r in paired_test_recs]
            require_ok([str(r["record_id"]) for r in v2c_pass8["records"]] == expected_rids, "ERR_V2C_P8_ALIGN", "Pass@8 IDs misaligned")
            require_ok([str(tr.get("theorem_name")) for tr in v2c_repair.get("traces", [])] == expected_tnames, "ERR_V2C_REP_ALIGN", "Repair3 misaligned")
            paired_stats = evaluate_v2c_6arm_paired_stats(
                v2c_pass8_records=list(v2c_pass8["records"]),
                v2c_repair_traces=list(v2c_repair.get("traces", [])),
                baseline_vectors=plan["baseline_vectors"],
                bootstrap_reps=2000,
                seed=seed_base,
            )

        # Remote kill-gate check (using container leanchecker --fresh counts; re-evaluated after local Phase-4 too!)
        remote_lc_total = len(verified_test_items)
        remote_lc_rc = 0 if (remote_lc_total > 0 and bool(v2c_pass8.get("leanchecker_fresh_required"))) else 1
        kill_gates = evaluate_v2c_kill_gates(
            evaluated_n=len(v2c_pass8.get("records", [])),
            pass8_solved=int(diversity_metrics["solved_theorems"]),
            solved_8_of_8=int(diversity_metrics["bucket_8_of_8"]),
            tampered_errors=int(diversity_metrics["tampered_errors"]),
            leanchecker_fresh_rc=remote_lc_rc,
            leanchecker_passed=remote_lc_total if remote_lc_rc == 0 else 0,
            leanchecker_total=remote_lc_total,
            accepted_axiom_violations=int(diversity_metrics["accepted_axiom_violations"]),
            accepted_tamper_or_sorry_violations=int(diversity_metrics["accepted_tamper_or_sorry_violations"]),
            single_mode_collapse_count=int(diversity_metrics["single_mode_collapse_count"]),
            multi_solved_ge2_count=int(diversity_metrics["multi_solved_ge2_count"]),
            distinct_accepted_proofs=int(diversity_metrics["distinct_accepted_proofs"]),
            iters_planned=num_iters,
            iters_completed=iters_completed,
            stopped_on_oom=stopped_on_oom,
            stopped_on_wall_budget=stopped_on_wall_budget,
            eval_deadline_truncated=eval_truncated,
            nvml_all_complete=nvml_all_complete,
            b4_pass8_solved=122,
            max_kl_b4_observed=max_kl_b4_observed,
        )
        write_atomic_text_lf(v2c_ckpt_dir / "v2c_kill_gates.json", dumps_pretty_json_lf(kill_gates))

        stage_res = sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2c_remote_stage_result.v1",
                "study_id": STUDY_ID_V2C,
                "v2c_config_fingerprint_sha256": v2c_fp,
                "prereg_sha256": prereg_v2c_sha,
                "prereg_bundle_sha256": str(plan["prereg_bundle_sha256"]),
                "base_anchor": "B4_orth_0.20_2.0",
                "a5_teacher_weights_sha256": a5_w_sha,
                "b4_geometry_summary": b4_geom_summary,
                "b4_base_merge_report": b4_merge_report,
                "adapter_volume_subdir": V2C_FINAL_ADAPTER_SUBDIR,
                "final_adapter_weights_sha256": final_adapter_sha,
                "iters_planned": num_iters,
                "iters_completed": iters_completed,
                "stopped_on_wall_budget": stopped_on_wall_budget,
                "stopped_on_oom": stopped_on_oom,
                "eval_deadline_truncated": eval_truncated,
                "peak_train_vram_max_gib": peak_train_vram_max_gib,
                "max_kl_b4_observed": round(max_kl_b4_observed, 6),
                "total_naive_nonpos_inversions_prevented": total_naive_inversions_prevented,
                "total_safe_nonpos_inversions": total_safe_nonpos_inversions,
                "vram_teardown_checks": vram_teardown_checks,
                "prompt_pool_manifest": pool_bundle["manifest"],
                "train_prefix_cache_stats": train_prefix_stats,
                "iter_summaries": iter_summaries,
                "final_merge_report": final_merge_report,
                "nvml_separated": {
                    "schema": "sgq4_v2c_separated_nvml.v1",
                    "study_id": STUDY_ID_V2C,
                    "all_phases_complete": nvml_all_complete,
                    "rollout": nvml_rollout_agg,
                    "train": nvml_train_agg,
                    "eval": nvml_eval_summary,
                    "core_aggregate": nvml_core_agg,
                    "disclaimer": NVML_REQUIRED_DISCLAIMER,
                },
                "eval_prefix_cache_stats": ev_inner.get("prefix_cache_stats"),
                "v2c_pass8_eval": v2c_pass8,
                "v2c_repair3_eval": v2c_repair,
                "v2c_diversity_metrics": diversity_metrics,
                "v2c_paired_stats": paired_stats,
                "v2c_kill_gates_remote": kill_gates,
                "verified_test_proofs_count": len(verified_test_items),
                "verified_test_proofs_payload_sha256": verified_proofs_doc["payload_sha256"],
                "verified_test_proofs_doc": verified_proofs_doc,
            }
        )
        write_atomic_text_lf(
            v2c_ckpt_dir / "v2c_final_result.json",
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


def _remote_sgq4_v2c_h200_entrypoint(plan_json: str) -> str:
    """Modal H200 remote container entrypoint for EXP-SGQ4-V2C."""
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
        stage_res = execute_v2c_remote_h200(
            plan=plan,
            data_dir=Path("/root/sgq4/data"),
            ckpt_dir=Path("/checkpoints"),
            t_gpu0=t_gpu0,
            timeout_s=timeout_s,
            commit_ckpt_vol_fn=ckpt_vol_handle.commit,
        )
    except (SGQ4Error, ValueError) as exc:
        raise RuntimeError(str(exc)) from None

    total_gpu_s = round(time.monotonic() - t_gpu0, 3)
    out = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_h200_remote_envelope.v1",
            "study_id": STUDY_ID_V2C,
            "modal_app_name": V2C_MODAL_APP_NAME,
            "gpu_name": gpu_name,
            "gpu_vram_gib": gpu_vram_gib,
            "total_gpu_s": total_gpu_s,
            "peak_train_vram_max_gib": float(stage_res["peak_train_vram_max_gib"]),
            "stage_result": stage_res,
        }
    )
    return canonical_json_bytes(out).decode("utf-8")


# ---------------------------------------------------------------------------
# 6. Modal App Builder (Exact Cached Base Image + Unique App `sgq4-v2c-dec08`)
# ---------------------------------------------------------------------------


def build_modal_v2c_h200_app_spec(
    *,
    study_dir: Path,
    v2c_dir: Path,
    live_script_path: Path,
    timeout_seconds: int = V2C_LIVE_DEFAULT_TIMEOUT_SECONDS,
) -> tuple[Any, Any]:
    """Build Modal App `sgq4-v2c-dec08` reusing the exact cached Qwen4 + Lean 4.36.0 base image."""
    import modal  # type: ignore[import-not-found]

    app = modal.App(V2C_MODAL_APP_NAME)
    hf_vol = modal.Volume.from_name("sgq4-v1-hf-cache", create_if_missing=False)
    ckpt_vol = modal.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=False)

    # Identical base_image commands to modal_sgq4_stage01.py / modal_sgq4_v2b2_scaled_rlvr.py -> 100% cache hit!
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
        .add_local_file(str(study_dir / "sgq4_common.py"), remote_path="/root/sgq4/sgq4_common.py")
        .add_local_file(str(study_dir / "sgq4_dataset.py"), remote_path="/root/sgq4/sgq4_dataset.py")
        .add_local_file(str(study_dir / "sgq4_lean_verifier.py"), remote_path="/root/sgq4/sgq4_lean_verifier.py")
        .add_local_file(str(study_dir / "modal_sgq4_stage01.py"), remote_path="/root/sgq4/modal_sgq4_stage01.py")
        .add_local_file(str(study_dir / "sgq4_stage1.py"), remote_path="/root/sgq4/sgq4_stage1.py")
        .add_local_file(str(study_dir / "sgq4_v2_base_rlvr.py"), remote_path="/root/sgq4/sgq4_v2_base_rlvr.py")
        .add_local_file(str(study_dir / "modal_sgq4_v2_base_rlvr.py"), remote_path="/root/sgq4/modal_sgq4_v2_base_rlvr.py")
        .add_local_file(str(study_dir / "modal_sgq4_v2b1_braid.py"), remote_path="/root/sgq4/modal_sgq4_v2b1_braid.py")
        .add_local_file(str(study_dir / "sgq4_v2b2_scaled_rlvr.py"), remote_path="/root/sgq4/sgq4_v2b2_scaled_rlvr.py")
        .add_local_file(str(study_dir / "modal_sgq4_v2b2_scaled_rlvr.py"), remote_path="/root/sgq4/modal_sgq4_v2b2_scaled_rlvr.py")
        .add_local_file(str(study_dir / "prereg_sgq4_v1.json"), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_file(str(study_dir / "PREREG_SGQ4_V2B2_SCALED_RLVR.json"), remote_path="/root/sgq4/PREREG_SGQ4_V2B2_SCALED_RLVR.json")
        .add_local_file(str(v2c_dir / "sgq4_v2c_core.py"), remote_path="/root/sgq4/sgq4_v2c_core.py")
        .add_local_file(str(v2c_dir / "modal_sgq4_v2c_launcher.py"), remote_path="/root/sgq4/modal_sgq4_v2c_launcher.py")
        .add_local_file(str(v2c_dir / "PREREG_SGQ4_V2C.json"), remote_path="/root/sgq4/PREREG_SGQ4_V2C.json")
        .add_local_file(str(live_script_path), remote_path="/root/sgq4/modal_sgq4_v2c_live.py")
        .add_local_dir(str(study_dir / "data"), remote_path="/root/sgq4/data")
    )

    if __name__ == "__main__":
        remote_target = importlib.import_module("modal_sgq4_v2c_live")._remote_sgq4_v2c_h200_entrypoint
    else:
        remote_target = _remote_sgq4_v2c_h200_entrypoint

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


# ---------------------------------------------------------------------------
# 7. Phase-4 Local Re-Verification & Live Execution Wrapper
# ---------------------------------------------------------------------------


def _peak_self_rss_mib() -> float:
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return round(float(ru.ru_maxrss) / 1024.0, 2)


def run_local_reverify_v2c(
    *,
    proofs_doc: dict[str, Any],
    study_dir: Path,
    lean_timeout_s: float = 20.0,
    leanchecker_timeout_s: float = 90.0,
) -> dict[str, Any]:
    """Independently re-verify 100% of unique accepted V2C test_pure_init proofs via local leanchecker --fresh."""
    t0 = time.monotonic()
    recorded_sha = str(proofs_doc.get("payload_sha256", ""))
    core_for_sha = {k: v for k, v in proofs_doc.items() if k != "payload_sha256"}
    computed_sha = sha256_bytes(canonical_json_bytes(core_for_sha))
    require_ok(bool(recorded_sha) and recorded_sha == computed_sha, "ERR_V2C_REVERIFY_SHA", "Proofs payload SHA mismatch")

    items = list(proofs_doc.get("items", []))
    adapter_sha = str(proofs_doc.get("adapter_weights_sha256", ""))
    require_ok(len(items) > 0, "ERR_V2C_REVERIFY_EMPTY", "No accepted proofs to re-verify")

    ddir = study_dir / "data"
    mod_sources = load_strict_json_file(ddir / "module_sources.json")
    test_by_id: dict[str, dict[str, Any]] = {}
    for ln in (ddir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            rec = materialize_record(loads_strict_json(ln), mod_sources)
            test_by_id[str(rec["record_id"])] = rec

    needed_ids = sorted({str(it["record_id"]) for it in items})
    needed_recs = [test_by_id[rid] for rid in needed_ids]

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
            "schema": "sgq4_v2c_local_reverify_report.v1",
            "study_id": STUDY_ID_V2C,
            "adapter_weights_sha256": adapter_sha,
            "workers": 1,
            "deadline_stopped": bool(dl_stopped),
            "solved_union_theorems": len(needed_ids),
            "unique_accepted_proofs_tested": len(items),
            "passed_leanchecker_fresh": passed,
            "failed_count": failed,
            "axiom_violations": axiom_violations,
            "leanchecker_fresh_rc": 0 if (not dl_stopped and failed == 0 and axiom_violations == 0 and passed == len(items)) else 1,
            "all_passed": (not dl_stopped and failed == 0 and axiom_violations == 0 and passed == len(items)),
            "failures": failures,
            "prefix_cache_stats": pfx_stats,
            "peak_self_rss_mib": _peak_self_rss_mib(),
            "wall_s": round(time.monotonic() - t0, 2),
        }
    )
    rep = dict(core)
    rep["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return rep


def execute_live_v2c_modal(
    *,
    max_budget_usd: float = V2C_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2C_LIVE_DEFAULT_TIMEOUT_SECONDS,
    results_out: Path,
    proofs_out: Path,
    run_local_reverify: bool = True,
) -> dict[str, Any]:
    """Execute PI-greenlit live Modal H200 EXP-SGQ4-V2C run under `sgq4-v2c-dec08` (cap <= $8.00)."""
    study_dir = _STUDY_DIR_LOCAL
    v2c_dir = _V2C_DIR
    live_script = Path(__file__).resolve()

    # 1. Verify frozen preregistration, budget cap <= $8.00, cumulative cap <= $107.00, and own app clean
    bg = validate_v2c_budget_and_timeout(max_budget_usd=max_budget_usd, timeout_seconds=timeout_seconds)
    enforce_v2c_cumulative_spend_guard(
        ledger_path=study_dir / "artifacts" / "modal_spend_ledger.json",
        worst_case_all_in_usd=float(bg["worst_case_all_in_settled_usd"]),
        stage_hard_cap_usd=float(max_budget_usd),
    )
    dry_plan = build_v2c_dry_run_plan(
        prereg_path=v2c_dir / "PREREG_SGQ4_V2C.json",
        study_ref_dir=study_dir,
        modal_profile=REQUIRED_MODAL_PROFILE,
        max_budget_usd=max_budget_usd,
        timeout_seconds=timeout_seconds,
    )
    pre_app_status = query_own_modal_app_status(
        REQUIRED_MODAL_PROFILE,
        app_name=V2C_MODAL_APP_NAME,
        require_zero_own_active=True,
    )

    prereg_v2b2 = load_strict_json_file(study_dir / "PREREG_SGQ4_V2B2_SCALED_RLVR.json")
    ds_summary = load_strict_json_file(study_dir / "data" / "dataset_summary.json")
    s0_path = study_dir / "artifacts" / "stage0_verified_pass8_rollouts.json"
    s0_sha = sha256_bytes(read_regular_bytes(s0_path, allow_private_0600=True))
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=s0_sha,
        dataset_summary_path=study_dir / "data" / "dataset_summary.json",
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    record_ids = list(s0_val["doc"]["test_eval_baseline"]["record_ids"])
    baselines_6arm = extract_aligned_6arm_baseline_vectors(
        record_ids,
        prereg_v2b2=prereg_v2b2,
        stage0_rollout_doc=s0_val["doc"],
        study_dir=study_dir,
    )
    live_script_sha = sha256_bytes(read_regular_bytes(live_script, allow_private_0600=True))
    v2c_fp = sha256_bytes(
        canonical_json_bytes(
            {
                "prereg_bundle_sha256": dry_plan["prereg_bundle_sha256"],
                "live_script_sha256": live_script_sha,
                "dataset_summary_payload_sha256": ds_summary["payload_sha256"],
                "a5_teacher_weights_sha256": V2C_A5_EXPECTED_WEIGHTS_SHA256,
            }
        )
    )

    remote_plan = {
        "study_id": STUDY_ID_V2C,
        "modal_app_name": V2C_MODAL_APP_NAME,
        "prereg_sha256": dry_plan["prereg_sha256"],
        "prereg_bundle_sha256": dry_plan["prereg_bundle_sha256"],
        "v2c_config_fingerprint_sha256": v2c_fp,
        "dataset_summary_payload_sha256": str(ds_summary["payload_sha256"]),
        "stage0_rollouts_payload_sha256": str(s0_val["payload_sha256"]),
        "stage0_rollout_receipt": s0_val["doc"],
        "baseline_vectors": baselines_6arm,
        "budget_guard": bg,
    }

    t0 = time.monotonic()
    remote_res: dict[str, Any] | None = None
    run_err: str | None = None
    gpu_name = "NVIDIA H200 (pending)"
    total_gpu_s = 0.0

    try:
        import modal as _modal_mod  # type: ignore[import-not-found]
        plan_json = canonical_json_bytes(remote_plan).decode("utf-8")
        app, remote_fn = build_modal_v2c_h200_app_spec(
            study_dir=study_dir,
            v2c_dir=v2c_dir,
            live_script_path=live_script,
            timeout_seconds=timeout_seconds,
        )
        with _modal_mod.enable_output():
            with app.run():
                raw_json = remote_fn.remote(plan_json)
        remote_res = loads_strict_json(raw_json)
        require_ok(isinstance(remote_res, dict), "ERR_V2C_REMOTE_JSON", "Remote result must be JSON object")
        gpu_name = str(remote_res.get("gpu_name", gpu_name))
        total_gpu_s = float(remote_res.get("total_gpu_s", 0.0))
    except Exception as exc:
        run_err = f"{type(exc).__name__}: {exc}"
        raise
    finally:
        client_wall_s = round(time.monotonic() - t0, 3)
        post_app_status: dict[str, Any] | None = None
        for _ in range(8):
            try:
                post_app_status = query_own_modal_app_status(
                    REQUIRED_MODAL_PROFILE,
                    app_name=V2C_MODAL_APP_NAME,
                    require_zero_own_active=False,
                )
                if post_app_status["own_app_clean_stopped"]:
                    break
            except Exception:
                pass
            time.sleep(1.5)

        billed_s = max(float(total_gpu_s), float(client_wall_s), 0.0)
        spend_receipt_core = sanitize_json_neg_zero(
            {
                "schema": "sgq4_v2c_modal_spend_receipt.v1",
                "study_id": STUDY_ID_V2C,
                "modal_app_name": V2C_MODAL_APP_NAME,
                "modal_profile": REQUIRED_MODAL_PROFILE,
                "h4_policy": "STRICT_ZERO_CLAUDE",
                "status": "OK" if run_err is None else "FAILED",
                "gpu_type": "H200",
                "gpu_name": gpu_name,
                "hard_budget_cap_usd": round(float(max_budget_usd), 4),
                "timeout_seconds": int(timeout_seconds),
                "total_gpu_s": round(float(total_gpu_s), 3),
                "client_wall_s": client_wall_s,
                "billed_wall_s": round(billed_s, 3),
                "estimated_gpu_only_usd": round((billed_s / 3600.0) * H200_RATE_USD_PER_HR, 4),
                "conservative_gpu_usd": round((billed_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4),
                "all_in_settled_bound_usd": round((billed_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4),
                "within_hard_cap": round((billed_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4) <= float(max_budget_usd) + 1e-9,
                "pre_app_status": pre_app_status,
                "post_app_status": post_app_status,
                "own_app_stopped_cleanly": bool(post_app_status and post_app_status.get("own_app_clean_stopped")),
                "error": run_err,
            }
        )
        spend_receipt = dict(spend_receipt_core)
        spend_receipt["payload_sha256"] = sha256_bytes(canonical_json_bytes(spend_receipt_core))
        if run_err is not None:
            write_atomic_text_lf(results_out, dumps_pretty_json_lf({"spend_receipt": spend_receipt, "error": run_err}))

    require_ok(remote_res is not None, "ERR_V2C_NO_REMOTE_RES", "Missing remote result")
    stage_res = remote_res["stage_result"]
    vproofs = stage_res.pop("verified_test_proofs_doc", None)
    # Persist remote receipt + proofs immediately before local Phase-4 re-verification!
    write_atomic_text_lf(
        results_out,
        dumps_pretty_json_lf(
            {
                "schema": "sgq4_v2c_modal_live_receipt_prerereverify.v1",
                "study_id": STUDY_ID_V2C,
                "modal_app_name": V2C_MODAL_APP_NAME,
                "spend_receipt": spend_receipt,
                "gpu_name": gpu_name,
                "gpu_vram_gib": remote_res.get("gpu_vram_gib"),
                "total_gpu_s": total_gpu_s,
                "peak_train_vram_max_gib": remote_res.get("peak_train_vram_max_gib"),
                "stage_result": stage_res,
            }
        ),
    )
    local_reverify_rep: dict[str, Any] | None = None
    if vproofs is not None:
        write_atomic_text_lf(proofs_out, dumps_pretty_json_lf(vproofs))
        if run_local_reverify:
            local_reverify_rep = run_local_reverify_v2c(proofs_doc=vproofs, study_dir=study_dir)

    # Final authoritative kill-gate evaluation incorporating local leanchecker --fresh RC
    div = stage_res["v2c_diversity_metrics"]
    if local_reverify_rep is not None:
        lc_rc = int(local_reverify_rep["leanchecker_fresh_rc"])
        lc_passed = int(local_reverify_rep["passed_leanchecker_fresh"])
        lc_total = int(local_reverify_rep["unique_accepted_proofs_tested"])
    else:
        kg_rem = stage_res["v2c_kill_gates_remote"]["observed"]
        lc_rc = int(kg_rem["leanchecker_fresh_rc"])
        lc_passed = int(kg_rem["leanchecker_passed"])
        lc_total = int(kg_rem["leanchecker_total"])

    final_kg = evaluate_v2c_kill_gates(
        evaluated_n=int(div["evaluated_theorems"]),
        pass8_solved=int(div["solved_theorems"]),
        solved_8_of_8=int(div["bucket_8_of_8"]),
        tampered_errors=int(div["tampered_errors"]),
        leanchecker_fresh_rc=lc_rc,
        leanchecker_passed=lc_passed,
        leanchecker_total=lc_total,
        accepted_axiom_violations=int(div["accepted_axiom_violations"]),
        accepted_tamper_or_sorry_violations=int(div["accepted_tamper_or_sorry_violations"]),
        single_mode_collapse_count=int(div["single_mode_collapse_count"]),
        multi_solved_ge2_count=int(div["multi_solved_ge2_count"]),
        distinct_accepted_proofs=int(div["distinct_accepted_proofs"]),
        iters_planned=int(stage_res["iters_planned"]),
        iters_completed=int(stage_res["iters_completed"]),
        stopped_on_oom=bool(stage_res["stopped_on_oom"]),
        stopped_on_wall_budget=bool(stage_res["stopped_on_wall_budget"]),
        eval_deadline_truncated=bool(stage_res["eval_deadline_truncated"]),
        nvml_all_complete=bool(stage_res["nvml_separated"]["all_phases_complete"]),
        b4_pass8_solved=122,
        max_kl_b4_observed=float(stage_res["max_kl_b4_observed"]),
    )

    kg1_ok = bool(final_kg["KG-V2C-1_safety_and_leanchecker"]["passed"])
    kg2_ok = bool(final_kg["KG-V2C-2_frontier_and_core_retention"]["passed"])
    if final_kg["all_kill_gates_passed"]:
        law4_verdict = "PROMOTE_V2C"
    elif kg1_ok and (int(div["solved_theorems"]) > 122 or int(div["bucket_8_of_8"]) >= 48):
        law4_verdict = "PARTIAL / FAIL_CLOSED"
    else:
        law4_verdict = "FALSIFIED / FAIL_CLOSED"

    final_receipt_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_modal_live_receipt.v1",
            "study_id": STUDY_ID_V2C,
            "modal_app_name": V2C_MODAL_APP_NAME,
            "h4_policy": "STRICT_ZERO_CLAUDE",
            "prereg_sha256": dry_plan["prereg_sha256"],
            "prereg_bundle_sha256": dry_plan["prereg_bundle_sha256"],
            "live_script_sha256": live_script_sha,
            "v2c_config_fingerprint_sha256": v2c_fp,
            "law4_verdict": law4_verdict,
            "v2c_kill_gates_final": final_kg,
            "local_leanchecker_reverify": local_reverify_rep,
            "spend_receipt": spend_receipt,
            "gpu_name": gpu_name,
            "gpu_vram_gib": remote_res.get("gpu_vram_gib"),
            "total_gpu_s": total_gpu_s,
            "peak_train_vram_max_gib": remote_res.get("peak_train_vram_max_gib"),
            "stage_result": stage_res,
        }
    )
    final_receipt = dict(final_receipt_core)
    final_receipt["payload_sha256"] = sha256_bytes(canonical_json_bytes(final_receipt_core))
    write_atomic_text_lf(results_out, dumps_pretty_json_lf(final_receipt))
    return final_receipt


# ---------------------------------------------------------------------------
# 8. Pre-Live CPU & Mock-PyTorch Selftests ($0.00 Spend, < 500 MiB RAM)
# ---------------------------------------------------------------------------


def run_cpu_selftest() -> dict[str, Any]:
    """Validate AST hygiene, budget/isolation guards, 6-arm baselines, routing & dry-run plan ($0)."""
    src_p = Path(__file__).resolve()
    raw = src_p.read_bytes()
    require_ok(b"\r" not in raw, "ERR_SELFTEST_CRLF", "CRLF found in modal_sgq4_v2c_live.py")
    text = raw.decode("utf-8")
    host_prefix = "/" + "home" + "/"
    require_ok(host_prefix not in text, "ERR_SELFTEST_HOST_PATH", "Host path literal found in modal_sgq4_v2c_live.py")
    tree = ast.parse(text, filename=src_p.name)
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    require_ok(len(asserts) == 0, "ERR_SELFTEST_ASSERT", f"Bare asserts found: {len(asserts)}")

    # Budget, timeout, checkpoint isolation, routing checks
    bg = validate_v2c_budget_and_timeout(max_budget_usd=8.0, timeout_seconds=V2C_LIVE_DEFAULT_TIMEOUT_SECONDS)
    require_ok(bg["within_hard_cap"] and bg["worst_case_all_in_settled_usd"] <= 8.0, "ERR_SELFTEST_BUDGET", f"Bad budget: {bg}")
    validate_v2c_isolated_checkpoint_dir(V2C_FINAL_ADAPTER_SUBDIR)

    require_ok(
        select_mopd_specialist_teacher(source_repo="math0", module_family="family:math0:ratq", group_kind="tamper_shaping_0_of_8", single_mode_in_group=False, distinct_valid_ast=0) == "B4",
        "ERR_SELFTEST_ROUTE_TAMP",
        "Tamper shaping must always route to B4",
    )
    require_ok(
        select_mopd_specialist_teacher(source_repo="math0", module_family="family:math0:ratq", group_kind="frontier_1_to_7", single_mode_in_group=False, distinct_valid_ast=2) == "A5",
        "ERR_SELFTEST_ROUTE_A5",
        "math0 frontier must route to A5",
    )
    require_ok(
        select_mopd_specialist_teacher(source_repo="ground0", module_family="family:ground0:dagguardcert", group_kind="frontier_1_to_7", single_mode_in_group=False, distinct_valid_ast=3) == "B4",
        "ERR_SELFTEST_ROUTE_B4",
        "ground0 multi-mode frontier must route to B4",
    )
    require_ok(
        select_mopd_specialist_teacher(source_repo="ground0", module_family="family:ground0:dagguardcert", group_kind="frontier_1_to_7", single_mode_in_group=True, distinct_valid_ast=1) == "A5",
        "ERR_SELFTEST_ROUTE_SINGLE",
        "single-mode collapse group must route to A5",
    )

    # Dry-run plan + 6-arm baseline verification against sealed files on disk
    dry = build_v2c_dry_run_plan(
        prereg_path=_V2C_DIR / "PREREG_SGQ4_V2C.json",
        study_ref_dir=_STUDY_DIR_LOCAL,
        modal_profile=REQUIRED_MODAL_PROFILE,
        max_budget_usd=8.0,
        timeout_seconds=V2C_LIVE_DEFAULT_TIMEOUT_SECONDS,
    )
    prereg_v2b2 = load_strict_json_file(_STUDY_DIR_LOCAL / "PREREG_SGQ4_V2B2_SCALED_RLVR.json")
    s0_path = _STUDY_DIR_LOCAL / "artifacts" / "stage0_verified_pass8_rollouts.json"
    s0_sha = sha256_bytes(read_regular_bytes(s0_path, allow_private_0600=True))
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=s0_sha,
        dataset_summary_path=_STUDY_DIR_LOCAL / "data" / "dataset_summary.json",
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    b6 = extract_aligned_6arm_baseline_vectors(
        list(s0_val["doc"]["test_eval_baseline"]["record_ids"]),
        prereg_v2b2=prereg_v2b2,
        stage0_rollout_doc=s0_val["doc"],
        study_dir=_STUDY_DIR_LOCAL,
    )
    return sanitize_json_neg_zero(
        {
            "cpu_selftest": "PASS",
            "prereg_bundle_sha256": dry["prereg_bundle_sha256"],
            "budget_guard": bg,
            "verified_6arm_shas": sorted(b6["verified_artifact_shas"].keys()),
            "peak_rss_mib": _peak_self_rss_mib(),
        }
    )


def run_torch_selftest() -> dict[str, Any]:
    """Verify chunked V2C hybrid loss parity vs sgq4_v2c_core & full mock-model LoRA/A5-swap/PLE invariance on CPU."""
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    torch.manual_seed(20261208)

    # 1. Exact loss & gradient parity between chunked V2C loss and core `compute_hybrid_drgrpo_mopd_loss_torch`
    logits_a = torch.randn((19, 32), dtype=torch.float32, requires_grad=True)
    logits_b = logits_a.detach().clone().requires_grad_(True)
    labels = torch.randint(0, 32, (19,), dtype=torch.long)
    old_lp = torch.randn((19,), dtype=torch.float32) * 0.2 - 3.0
    ref_lp = old_lp + torch.randn((19,), dtype=torch.float32) * 0.05
    tch_lp = old_lp + torch.randn((19,), dtype=torch.float32) * 0.10
    adv = torch.tensor([-0.4375] * 6 + [0.0] * 6 + [0.625] * 7, dtype=torch.float32)

    out_core = compute_hybrid_drgrpo_mopd_loss_torch(
        logits_a, labels, old_lp, ref_lp, adv, teacher_dom_logp=tch_lp,
        mopd_weight=0.25, mopd_adv_clip=2.0, is_lo=0.5, is_hi=2.0,
        clip_eps=0.2, kl_beta=0.02, length_norm_constant=128.0, num_step_rollouts=8, log_ratio_clamp=5.0,
    )
    out_chunk = compute_chunked_v2c_drgrpo_mopd_loss(
        logits_b, labels, old_lp, ref_lp, tch_lp, adv,
        mopd_weight=0.25, mopd_adv_clip=2.0, is_lo=0.5, is_hi=2.0,
        clip_eps=0.2, kl_beta=0.02, length_norm_constant=128.0, num_step_rollouts=8, chunk_tokens=7, log_ratio_clamp=5.0,
    )
    loss_diff = abs(float(out_core["loss"].item()) - float(out_chunk["loss"].item()))
    out_core["loss"].backward()
    out_chunk["loss"].backward()
    grad_diff = float((logits_a.grad - logits_b.grad).abs().max().item())
    require_ok(loss_diff <= 1e-6 and grad_diff <= 1e-6, "ERR_TORCH_SELFTEST_PARITY", f"loss_diff={loss_diff} grad_diff={grad_diff}")

    # 2. End-to-end mock model with CPU PLE + Linear + TopK router gate + A5 swap + bit-exact restore
    class _MockGate(nn.Module):
        def __init__(self, d: int, n_exp: int) -> None:
            super().__init__()
            self.weight = nn.Parameter(torch.randn(n_exp, d) * 0.1)
            self.top_k = 2
            self.norm_topk_prob = True

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            h = hidden_states.reshape(-1, self.weight.shape[1])
            logits = h @ self.weight.t()
            probs = F.softmax(logits, dim=-1)
            topv, topi = torch.topk(probs, self.top_k, dim=-1)
            topv = topv / topv.sum(dim=-1, keepdim=True)
            return logits, topv, topi

    class _MockQwen4(nn.Module):
        def __init__(self, vocab: int = 32, d: int = 16) -> None:
            super().__init__()
            self.embed = nn.Embedding(vocab, d)
            self.ple_embedding = nn.Embedding(vocab, d)
            self.self_attn = nn.Module()
            self.self_attn.q_proj = nn.Linear(d, d, bias=False)
            self.self_attn.o_proj = nn.Linear(d, d, bias=False)
            self.mlp = nn.Module()
            self.mlp.gate = _MockGate(d, 4)
            self.lm_head = nn.Linear(d, vocab, bias=False)

        def forward(self, input_ids: Any, attention_mask: Any | None = None, use_cache: bool = False) -> Any:
            h = self.embed(input_ids) + 0.05 * self.ple_embedding(input_ids)
            h = h + self.self_attn.o_proj(torch.tanh(self.self_attn.q_proj(h)))
            _rl, rv, _ri = self.mlp.gate(h)
            h = h * (1.0 + 0.05 * rv.mean(dim=-1, keepdim=True).reshape(h.shape[0], h.shape[1], 1))
            return self.lm_head(h)

    mock_m = _MockQwen4(vocab=32, d=16)
    mock_groups = [
        {
            "record_id": "mock_a5",
            "group_kind": "frontier_1_to_7",
            "mopd_teacher": "A5",
            "rollouts": [
                {"prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [5, 6, 7], "reward": 1, "advantage": 0.5},
                {"prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [8, 9, 10], "reward": 0, "advantage": -0.5},
            ],
        },
        {
            "record_id": "mock_b4",
            "group_kind": "tamper_shaping_0_of_8",
            "mopd_teacher": "B4",
            "rollouts": [
                {"prompt_token_ids": [2, 3, 4, 5], "completion_token_ids": [11, 12], "reward": 0, "advantage": -0.25},
                {"prompt_token_ids": [2, 3, 4, 5], "completion_token_ids": [13, 14], "reward": 0, "advantage": 0.0},
            ],
        },
    ]

    # Build a synthetic A5 teacher state matching the 3 LoRA targets (q_proj, o_proj, mlp.gate)
    fake_a5_state: dict[str, Any] = {
        "self_attn.q_proj.lora_a": torch.randn((4, 16), dtype=torch.float32) * 0.05,
        "self_attn.q_proj.lora_b": torch.randn((16, 4), dtype=torch.float32) * 0.05,
        "self_attn.o_proj.lora_a": torch.randn((4, 16), dtype=torch.float32) * 0.05,
        "self_attn.o_proj.lora_b": torch.randn((16, 4), dtype=torch.float32) * 0.05,
        "mlp.gate.lora_a": torch.randn((4, 16), dtype=torch.float32) * 0.05,
        "mlp.gate.lora_b": torch.randn((4, 4), dtype=torch.float32) * 0.05,
    }
    fake_a5_meta: dict[str, Any] = {
        "self_attn.q_proj": {"rank": 4, "scale": 2.0},
        "self_attn.o_proj": {"rank": 4, "scale": 2.0},
        "mlp.gate": {"rank": 4, "scale": 1.0},
    }

    res = run_v2c_asym_drgrpo_mopd_macro_iter_torch(
        model=mock_m,
        active_groups=mock_groups,
        init_lora_state=None,
        a5_teacher_lora_state=fake_a5_state,
        a5_teacher_lora_meta=fake_a5_meta,
        lora_rank=4,
        lora_alpha=8.0,
        lr=1.5e-5,
        ppo_epochs=1,
        prompts_per_opt_step=1,
        micro_batch_size=1,
        device="cpu",
        expected_lora_modules=3,
        expected_router_gate_modules=1,
    )
    require_ok(res["ple_bit_exact_unchanged"] is True, "ERR_TORCH_SELFTEST_PLE", "PLE changed")
    require_ok(res["opt_steps_completed"] == 2, "ERR_TORCH_SELFTEST_STEPS", f"Expected 2 steps, got {res['opt_steps_completed']}")
    require_ok(res["a5_routed_groups"] == 1 and res["b4_routed_groups"] == 1, "ERR_TORCH_SELFTEST_ROUTE", "Expected 1 A5 + 1 B4 group")
    require_ok(res["a5_teacher_restore_max_abs_diff"] == 0.0, "ERR_TORCH_SELFTEST_RESTORE", "A5 restore drift")
    require_ok(res["detreduce_tsd_iter0_ess"] == 1.0, "ERR_TORCH_SELFTEST_ESS", "Expected ESS=1.0")
    require_ok(res["mean_abs_mopd_adv"] > 0.0, "ERR_TORCH_SELFTEST_MOPD_ZERO", "Expected non-zero MOPD advantage from A5 teacher")

    return sanitize_json_neg_zero(
        {
            "torch_selftest": "PASS",
            "chunk_vs_core_loss_diff": loss_diff,
            "chunk_vs_core_grad_diff": grad_diff,
            "mock_opt_steps": res["opt_steps_completed"],
            "mock_a5_routed": res["a5_routed_groups"],
            "mock_b4_routed": res["b4_routed_groups"],
            "mock_a5_restore_diff": res["a5_teacher_restore_max_abs_diff"],
            "mock_mean_abs_mopd_adv": res["mean_abs_mopd_adv"],
            "mock_ple_bit_exact": res["ple_bit_exact_unchanged"],
            "peak_rss_mib": _peak_self_rss_mib(),
        }
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V2C Live Modal H200 Runner (sgq4-v2c-dec08)")
    parser.add_argument("--cpu-selftest", action="store_true", help="Run $0 CPU hygiene/prereg/6-arm/routing selftest")
    parser.add_argument("--torch-selftest", action="store_true", help="Run $0 CPU PyTorch loss parity + mock LoRA/A5-swap selftest")
    parser.add_argument("--live", action="store_true", help="Execute PI-greenlit live Modal H200 run (cap <= $8.00)")
    parser.add_argument("--confirm-spend", action="store_true", help="Explicit confirmation flag required with --live")
    parser.add_argument("--max-budget-usd", type=float, default=V2C_HARD_BUDGET_CAP_USD)
    parser.add_argument("--timeout-seconds", type=int, default=V2C_LIVE_DEFAULT_TIMEOUT_SECONDS)
    parser.add_argument("--skip-local-reverify", action="store_true", help="Skip Phase-4 local leanchecker --fresh (for manual invocation)")
    parser.add_argument("--results-out", type=str, default=str(_V2C_DIR / "RESULTS_SGQ4_V2C_MODAL_DEC08.json"))
    parser.add_argument("--proofs-out", type=str, default=str(_V2C_DIR / "v2c_verified_test_proofs_dec08.json"))
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        print(dumps_pretty_json_lf(run_cpu_selftest()))
        return 0
    if args.torch_selftest:
        print(dumps_pretty_json_lf(run_torch_selftest()))
        return 0
    if not args.live:
        print(dumps_pretty_json_lf(run_cpu_selftest()))
        return 0

    require_ok(bool(args.confirm_spend), "ERR_V2C_CONFIRM_SPEND", "Refusing live Modal spend without --confirm-spend")
    receipt = execute_live_v2c_modal(
        max_budget_usd=float(args.max_budget_usd),
        timeout_seconds=int(args.timeout_seconds),
        results_out=Path(args.results_out),
        proofs_out=Path(args.proofs_out),
        run_local_reverify=(not bool(args.skip_local_reverify)),
    )
    sr = receipt["stage_result"]
    print(
        dumps_pretty_json_lf(
            {
                "study_id": STUDY_ID_V2C,
                "modal_app_name": V2C_MODAL_APP_NAME,
                "law4_verdict": receipt["law4_verdict"],
                "iters_completed": sr["iters_completed"],
                "iters_planned": sr["iters_planned"],
                "kill_gates_final": receipt["v2c_kill_gates_final"],
                "spend_receipt": receipt["spend_receipt"],
                "results_out": str(args.results_out),
            }
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
