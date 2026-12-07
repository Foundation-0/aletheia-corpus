#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Real Fail-Closed Modal H200 Runner for Qwen/Qwen4-35B-A3B (Stage 0/1/2/3).

Hard safety & engineering invariants:
  1. Modal profile STRICTLY pinned to `ahraz-arifuddin` on EVERY CLI path; fails closed
     with `SystemExit(2)` if `--profile`, `MODAL_PROFILE`, or live `modal profile current`
     is `mlabs` or anything other than `ahraz-arifuddin`.
  2. Strict fail-closed `modal --profile ahraz-arifuddin app list --json` parser: rejects
     non-zero exit, empty output, banner-prefixed stdout, non-list JSON, malformed items,
     or any non-empty active app list.
  3. Real Modal 1x H200 (141 GiB) deployment spec (`modal.App`, `modal.Image` with Lean
     `4.36.0` + `leanchecker --fresh`, persistent HF Hub + checkpoint `modal.Volume`s,
     explicit `model.language_model.layers.1.ple.ple_embedding` CPU offload + BF16 core
     loading or `vLLM` backend, analytical + runtime VRAM/RAM/KV/disk feasibility checks).
  4. Configurable F1 Hypercar operators:
       - F1 TJI multi-jet orthogonal proof seeding (exact-Q covering radius `ceil(48/M)`)
       - F3 Co-State lambda* discrete KKT water-filling repair-turn allocation (`0` swaps)
  5. Stage-0 zero-shot + multi-turn compiler-feedback repair (`<= $4.00`, `<= 2700s`) and
     Stage-1 adaptive rejection-SFT (`<=6/8`) + router-aware CPU-PLE-frozen MoE LoRA +
     Ledoit-Wolf Dual-Gram `G_dual` anti-forgetting (`<= $18.00`, `<= 10800s`).
  6. Full 4-stage cumulative budget cap (`$4/$18/$65/$20`, global cap `<= $107.00` cross-
     checked against `prereg_sgq4_v1.json`) + cryptographic H4 clearance receipt binding
     + crash-proof `try/finally` spend receipt & cumulative ledger flushing.
  7. Sustained NVML power/energy telemetry (`>= 30` samples, separated power/temp vs
     optional clock-throttle polling, `>= 95%` valid power ratio, zero simulation).
  8. Full zero-spend `--cpu-selftest` exercising the real Stage-0 eval + multi-turn Lean
     `4.36.0` / `leanchecker --fresh` repair + F1 TJI / Co-State + Stage-1 PyTorch LoRA +
     Dual-Gram + frozen CPU-PLE + `try/finally` receipt pipeline on a tiny mock model.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
from fractions import Fraction
import gc
import hashlib
import importlib
import inspect
import math
import os
from pathlib import Path
import random
import re
import stat
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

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
from sgq4_lean_verifier import (
    REWARD_BP_MAX,
    SharedOleanPrefixCache,
    verify_proof,
    verify_proofs_batch,
)

REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"
FORBIDDEN_MODAL_PROFILES = frozenset({"mlabs"})
H200_RATE_USD_PER_HR = 4.54
H200_CONSERVATIVE_RATE_USD_PER_HR = 5.00
# Empirical Stage-1 all-in settled Modal rate (H200 + 16 vCPU + 128 GiB RAM) was $6.7526/hr; bound at $6.90/hr!
H200_ALL_IN_SETTLED_RATE_USD_PER_HR = 6.90
H200_VRAM_GIB = 141.0
H200_CONTAINER_RAM_GIB = 128.0
H200_CONTAINER_CPUS = 16
H200_HF_CACHE_DISK_GIB = 250.0
TOTAL_LADDER_HARD_CAP_USD = 107.0
DEFAULT_MAX_TRAIN_ROLLOUTS = 64
STAGE0_VLLM_BATCH_SIZE = 256
STAGE0_REMOTE_VERIFY_WORKERS = 14
STAGE0_DEADLINE_MARGIN_S = 240.0
STAGE0_LEAN_TIMEOUT_S = 12.0
STAGE0_LEANCHECKER_TIMEOUT_S = 90.0
STAGE0_WARM_RETRY_MAX_USD = 2.35
STAGE0_WARM_RETRY_MAX_TIMEOUT_S = 900
STAGE0_CHECKPOINT_CHUNK_PROBLEMS = 64

PREREG_PATH = STUDY_DIR / "prereg_sgq4_v1.json"
PREREG_AMENDMENT_001_PATH = STUDY_DIR / "PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json"
PREREG_AMENDMENT_002_PATH = STUDY_DIR / "PREREG_AMENDMENT_002_STAGE1.json"
PREREG_AMENDMENT_003_PATH = STUDY_DIR / "PREREG_AMENDMENT_003_STAGE1B_SOP25.json"
DATASET_SUMMARY_PATH = STUDY_DIR / "data" / "dataset_summary.json"
ARTIFACTS_DIR = STUDY_DIR / "artifacts"
SPEND_LEDGER_PATH = ARTIFACTS_DIR / "modal_spend_ledger.json"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
FORBIDDEN_H4_REVIEWERS = ("claude", "anthropic")
IMPLEMENTED_LIVE_STAGES = frozenset({"stage0_baseline", "stage1_sft"})
STAGE1_VARIANTS = frozenset({"stage1_a3", "stage1b_sop25"})
STAGE1B_HARD_BUDGET_CAP_USD = 8.0
DUAL_GRAM_NORM_MODES = frozenset({"legacy_numel", "dimensionless_rank_trace"})
KL_ANCHOR_MODES = frozenset({"none", "forward_kl", "reverse_kl", "symmetric_kl"})
DEFAULT_MAX_EVAL_PROBLEMS = 200
MIN_STAGE1_LIFT_EVAL_PROBLEMS = 200
STAGE0_PASSK_ATTEMPTS = 8

STAGE_LIMITS: dict[str, dict[str, Any]] = {
    "stage0_baseline": {
        "max_budget_usd": 4.0,
        "max_timeout_s": 2700,
        "prereg_budget_key": "stage0_live_baseline_hard_cap_usd",
        "prereg_timeout_key": "stage0_live_timeout_seconds",
    },
    "stage1_sft": {
        "max_budget_usd": 18.0,
        "max_timeout_s": 10800,
        "prereg_budget_key": "stage1_sft_hard_cap_usd",
        "prereg_timeout_key": "stage1_sft_timeout_seconds",
    },
    "stage2_grpo": {
        "max_budget_usd": 65.0,
        "max_timeout_s": 14400,
        "prereg_budget_key": "stage2_grpo_hard_cap_usd",
        "prereg_timeout_key": "stage2_grpo_timeout_seconds",
    },
    "stage3_quant_eval": {
        "max_budget_usd": 20.0,
        "max_timeout_s": 10800,
        "prereg_budget_key": "stage3_quant_eval_hard_cap_usd",
        "prereg_timeout_key": "stage3_quant_timeout_seconds",
    },
}

# Verified Qwen/Qwen4-35B-A3B architecture constants (from config.json / model.safetensors.index.json)
QWEN4_ARCH_SPEC: dict[str, Any] = {
    "architecture": "Qwen4MoeForConditionalGeneration",
    "model_type": "qwen4_moe",
    "num_hidden_layers": 40,
    "num_qsa_layers": 10,
    "num_gdn_layers": 30,
    "hidden_size": 2048,
    "num_attention_heads": 16,
    "num_key_value_heads": 2,
    "head_dim": 256,
    "linear_num_key_heads": 16,
    "linear_key_head_dim": 128,
    "linear_num_value_heads": 32,
    "linear_value_head_dim": 128,
    "num_routed_experts": 256,
    "num_shared_experts": 1,
    "top_k_experts": 8,
    "moe_intermediate_size": 512,
    "ple_module_prefix": "model.language_model.layers.1.ple.ple_embedding",
    "ple_shard_count": 128,
    "ple_bf16_gib": 38.15,
    "bf16_full_gib": 105.84,
    "bf16_cpu_ple_gib": 67.69,
    "fp8_native_gib": 56.02,
    "lora_target_modules": (
        "q_proj",
        "k_proj",
        "v_proj",
        "o_proj",
        "in_proj_qkv",
        "in_proj_z",
        "out_proj",
        "shared_expert.gate_proj",
        "shared_expert.up_proj",
        "shared_expert.down_proj",
        "mlp.gate",
    ),
}

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

# Orthogonal proof-strategy jet catalog for F1 TJI multi-jet seeding
TJI_ORTHOGONAL_STRATEGIES: tuple[dict[str, str], ...] = (
    {"jet_id": "J0_term_exact", "strategy": "term_mode_exact", "directive": "Construct a direct Pure-Init proof term using exact constructors, Nat/Int lemmas, and rfl."},
    {"jet_id": "J1_structural_ind", "strategy": "structural_induction", "directive": "Use structural induction on the primary recursive argument with explicit base and inductive cases."},
    {"jet_id": "J2_algebraic_simp", "strategy": "algebraic_simp", "directive": "Use targeted simp/rw chains over Pure-Init arithmetic identities without classical axioms."},
    {"jet_id": "J3_case_split_omega", "strategy": "case_split_omega", "directive": "Split on decidable/inductive cases or constructors and discharge linear arithmetic goals via omega."},
    {"jet_id": "J4_calc_chain", "strategy": "congruence_calc", "directive": "Decompose equality or inequality step-by-step with a calc block and congrArg/Nat.le_trans."},
    {"jet_id": "J5_contradiction", "strategy": "contradiction_cases", "directive": "Eliminate impossible branches via nomatch / cases / False.elim without Classical.choice."},
    {"jet_id": "J6_helper_have", "strategy": "staged_have_subgoals", "directive": "Introduce intermediate `have` subgoals decomposing the statement into independently provable pieces."},
    {"jet_id": "J7_decide_normal", "strategy": "decision_normal_form", "directive": "Normalize finite decidable goals via `decide` or `rfl` after unfolding local Pure-Init definitions."},
)


# ---------------------------------------------------------------------------
# Profile, App-List & Cumulative Multi-Stage Budget Guards (P0-3, P1-1, P1-6)
# ---------------------------------------------------------------------------


def enforce_modal_profile_guard(
    cli_profile: str,
    *,
    env_profile: str | None = None,
    check_active_cli: bool = True,
) -> str:
    """Fail closed with SystemExit(2) unless ALL Modal profile channels equal `ahraz-arifuddin`."""
    if type(cli_profile) is not str or cli_profile.strip() != REQUIRED_MODAL_PROFILE:
        sys.stderr.write(
            f"[ERR_MODAL_PROFILE_FORBIDDEN] Refusing --profile={cli_profile!r}; "
            f"only {REQUIRED_MODAL_PROFILE!r} is permitted.\n"
        )
        raise SystemExit(2)

    active_env = os.environ.get("MODAL_PROFILE") if env_profile is None else env_profile
    if active_env is not None and active_env != "":
        if active_env.strip() != REQUIRED_MODAL_PROFILE or active_env.strip() in FORBIDDEN_MODAL_PROFILES:
            sys.stderr.write(
                f"[ERR_MODAL_PROFILE_ENV_FORBIDDEN] Refusing MODAL_PROFILE={active_env!r}; "
                f"only {REQUIRED_MODAL_PROFILE!r} is permitted.\n"
            )
            raise SystemExit(2)
    elif env_profile is None and "MODAL_PROFILE" in os.environ and os.environ["MODAL_PROFILE"] == "":
        sys.stderr.write(
            "[ERR_MODAL_PROFILE_ENV_FORBIDDEN] Refusing empty MODAL_PROFILE=''; "
            f"unset it or set strictly to {REQUIRED_MODAL_PROFILE!r}.\n"
        )
        raise SystemExit(2)

    if check_active_cli:
        try:
            cp = subprocess.run(
                ["modal", "profile", "current"],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            sys.stderr.write(f"[ERR_MODAL_CLI_UNAVAILABLE] Failed to query modal profile: {exc}\n")
            raise SystemExit(2)
        if cp.returncode != 0:
            sys.stderr.write(f"[ERR_MODAL_PROFILE_QUERY_FAIL] rc={cp.returncode} err={cp.stderr.strip()}\n")
            raise SystemExit(2)
        current = cp.stdout.strip()
        if current != REQUIRED_MODAL_PROFILE or current in FORBIDDEN_MODAL_PROFILES:
            sys.stderr.write(
                f"[ERR_MODAL_ACTIVE_PROFILE_FORBIDDEN] Active modal profile is {current!r}; "
                f"must be {REQUIRED_MODAL_PROFILE!r}.\n"
            )
            raise SystemExit(2)

    return REQUIRED_MODAL_PROFILE


def parse_modal_app_list_json(raw_stdout: str) -> list[dict[str, Any]]:
    """Strict fail-closed parser for `modal --profile ahraz-arifuddin app list --json`."""
    require_ok(type(raw_stdout) is str, "ERR_MODAL_APP_LIST_TYPE", "modal app list stdout must be str")
    raw = raw_stdout.strip()
    require_ok(raw != "", "ERR_MODAL_APP_LIST_EMPTY", "Empty stdout from modal app list --json (fail-closed)")
    require_ok(
        raw.startswith("[") and raw.endswith("]"),
        "ERR_MODAL_APP_LIST_FMT",
        f"Expected bare JSON list from modal app list --json, got prefix={raw[:48]!r}",
    )
    parsed = loads_strict_json(raw)
    require_ok(type(parsed) is list, "ERR_MODAL_APP_LIST_FMT", "modal app list JSON root is not a list")
    out: list[dict[str, Any]] = []
    for idx, item in enumerate(parsed):
        require_ok(type(item) is dict, "ERR_MODAL_APP_LIST_ITEM", f"App list entry {idx} is not a JSON object")
        state = item.get("State") if "State" in item else item.get("state")
        require_ok(
            type(state) is str and state.strip() != "",
            "ERR_MODAL_APP_LIST_STATE",
            f"App list entry {idx} missing non-empty 'State'/'state' string",
        )
        out.append(item)
    return out


def query_modal_zero_deployments(
    profile: str,
    *,
    require_zero_active: bool = True,
) -> dict[str, Any]:
    """Fail-closed read-only check confirming `modal --profile ahraz-arifuddin app list --json` has 0 active apps."""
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
        raise SGQ4Error("ERR_MODAL_APP_LIST_EXEC", f"Failed executing modal app list: {exc}") from exc
    require_ok(cp.returncode == 0, "ERR_MODAL_APP_LIST", f"modal app list failed rc={cp.returncode}: {cp.stderr.strip()}")
    apps = parse_modal_app_list_json(cp.stdout)
    active = [
        a
        for a in apps
        if str(a.get("State") if "State" in a else a.get("state")).strip().lower() not in ("stopped", "terminated")
    ]
    if require_zero_active:
        require_ok(
            len(active) == 0,
            "ERR_MODAL_ACTIVE_APPS_NONEMPTY",
            f"Refusing to proceed with {len(active)} active Modal app(s) under {REQUIRED_MODAL_PROFILE}",
        )
    return {
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "total_listed_apps": len(apps),
        "active_apps": len(active),
        "zero_deployments_verified": len(active) == 0,
    }


def validate_stage_limits_against_prereg(prereg: dict[str, Any]) -> dict[str, Any]:
    """Cross-check STAGE_LIMITS and global $107 ladder cap fail-closed against `prereg_sgq4_v1.json`."""
    require_ok(type(prereg) is dict and "budget_spec" in prereg, "ERR_PREREG_BUDGET_SPEC", "Missing budget_spec in prereg")
    bs = prereg["budget_spec"]
    require_ok(type(bs) is dict, "ERR_PREREG_BUDGET_SPEC", "budget_spec must be a dict")
    require_ok(
        bs.get("modal_profile") == REQUIRED_MODAL_PROFILE,
        "ERR_PREREG_PROFILE_MISMATCH",
        f"Prereg budget_spec modal_profile mismatch: {bs.get('modal_profile')!r}",
    )
    prereg_total = bs.get("total_ladder_hard_cap_usd")
    require_ok(
        is_strict_finite_number(prereg_total) and abs(float(prereg_total) - TOTAL_LADDER_HARD_CAP_USD) < 1e-9,
        "ERR_PREREG_TOTAL_CAP_MISMATCH",
        f"Prereg total_ladder_hard_cap_usd={prereg_total!r} != {TOTAL_LADDER_HARD_CAP_USD}",
    )
    stage_sum = 0.0
    for stg, lim in STAGE_LIMITS.items():
        pb = bs.get(lim["prereg_budget_key"])
        pt = bs.get(lim["prereg_timeout_key"])
        require_ok(
            is_strict_finite_number(pb) and abs(float(pb) - float(lim["max_budget_usd"])) < 1e-9,
            "ERR_PREREG_STAGE_CAP_MISMATCH",
            f"Stage {stg} prereg budget {pb!r} != code cap {lim['max_budget_usd']}",
        )
        require_ok(
            is_strict_int(pt) and int(pt) == int(lim["max_timeout_s"]),
            "ERR_PREREG_STAGE_TIMEOUT_MISMATCH",
            f"Stage {stg} prereg timeout {pt!r} != code cap {lim['max_timeout_s']}",
        )
        stage_sum += float(lim["max_budget_usd"])
    require_ok(
        abs(stage_sum - TOTAL_LADDER_HARD_CAP_USD) < 1e-9,
        "ERR_PREREG_STAGE_SUM_MISMATCH",
        f"Sum of stage caps ({stage_sum}) != total_ladder_hard_cap_usd ({TOTAL_LADDER_HARD_CAP_USD})",
    )
    return {
        "validated_stages": sorted(STAGE_LIMITS.keys()),
        "total_ladder_hard_cap_usd": TOTAL_LADDER_HARD_CAP_USD,
        "stage_cap_sum_usd": round(stage_sum, 4),
    }


def load_spend_ledger(ledger_path: Path | None = None) -> dict[str, Any]:
    """Read cumulative multi-stage spend ledger (or empty zero-spend ledger if absent)."""
    lp = SPEND_LEDGER_PATH if ledger_path is None else ledger_path
    if not lp.exists():
        return {
            "schema": "sgq4_spend_ledger.v1",
            "study_id": "EXP-SGQ4-V1",
            "modal_profile": REQUIRED_MODAL_PROFILE,
            "total_ladder_hard_cap_usd": TOTAL_LADDER_HARD_CAP_USD,
            "cumulative_usd_by_stage": {s: 0.0 for s in sorted(STAGE_LIMITS.keys())},
            "cumulative_total_usd": 0.0,
            "runs": [],
        }
    data = load_strict_json_file(lp)
    require_ok(type(data) is dict and data.get("schema") == "sgq4_spend_ledger.v1", "ERR_LEDGER_SCHEMA", "Invalid spend ledger schema")
    require_ok(is_strict_finite_number(data.get("cumulative_total_usd")) and float(data["cumulative_total_usd"]) >= 0.0, "ERR_LEDGER_TOTAL", "Invalid cumulative_total_usd")
    by_stage = data.get("cumulative_usd_by_stage")
    require_ok(type(by_stage) is dict, "ERR_LEDGER_BY_STAGE", "Invalid cumulative_usd_by_stage")
    for s in STAGE_LIMITS:
        v = by_stage.get(s, 0.0)
        require_ok(is_strict_finite_number(v) and float(v) >= 0.0, "ERR_LEDGER_STAGE_VAL", f"Invalid stage spend for {s}")
    return data


def enforce_stage_budget_guard(
    stage: str,
    hard_budget_usd: float,
    timeout_seconds: int,
    *,
    stage1_kill_gate_passed: bool = False,
    stage3_parent_verified: bool = False,
    prior_total_spend_usd: float = 0.0,
    prior_stage_spend_usd: float = 0.0,
    prior_stage0_spend_usd: float = 0.0,
    stage0_retry_reallocation_usd: float = 0.0,
    prereg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Fail closed on invalid stage, budget/timeout overflow, ungated Stage-2/3, or cumulative $107 breach."""
    if prereg is not None:
        validate_stage_limits_against_prereg(prereg)
    require_ok(type(stage) is str and stage in STAGE_LIMITS, "ERR_STAGE_INVALID", f"Invalid stage: {stage!r}")
    if stage == "stage2_grpo":
        require_ok(
            stage1_kill_gate_passed is True,
            "ERR_STAGE2_UNGATED",
            "Stage-2 GRPO is strictly gated on Stage-1 clearing Pass@8 lift kill gate KG-SGQ4-3",
        )
    if stage == "stage3_quant_eval":
        require_ok(
            stage3_parent_verified is True,
            "ERR_STAGE3_UNGATED",
            "Stage-3 quant/deploy is strictly gated on a verified Stage-1 or Stage-2 checkpoint",
        )
    lim = STAGE_LIMITS[stage]
    require_ok(
        is_strict_finite_number(hard_budget_usd),
        "ERR_BUDGET_NONFINITE",
        f"Non-finite or bool hard_budget_usd: {hard_budget_usd!r}",
    )
    require_ok(
        is_strict_finite_number(prior_total_spend_usd) and float(prior_total_spend_usd) >= 0.0,
        "ERR_PRIOR_SPEND_INVALID",
        f"Invalid prior_total_spend_usd: {prior_total_spend_usd!r}",
    )
    require_ok(
        is_strict_finite_number(prior_stage_spend_usd) and float(prior_stage_spend_usd) >= 0.0,
        "ERR_PRIOR_STAGE_SPEND_INVALID",
        f"Invalid prior_stage_spend_usd: {prior_stage_spend_usd!r}",
    )
    require_ok(
        is_strict_finite_number(prior_stage0_spend_usd) and float(prior_stage0_spend_usd) >= 0.0,
        "ERR_PRIOR_STAGE0_SPEND_INVALID",
        f"Invalid prior_stage0_spend_usd: {prior_stage0_spend_usd!r}",
    )
    require_ok(
        is_strict_finite_number(stage0_retry_reallocation_usd)
        and 0.0 <= float(stage0_retry_reallocation_usd) <= STAGE0_WARM_RETRY_MAX_USD + 1e-9,
        "ERR_RETRY_REALLOC_INVALID",
        f"stage0_retry_reallocation_usd={stage0_retry_reallocation_usd!r} outside [0.0, {STAGE0_WARM_RETRY_MAX_USD}]",
    )
    b_val = float(hard_budget_usd)
    p_tot = float(prior_total_spend_usd)
    p_stg = float(prior_stage_spend_usd)
    p_s0 = float(prior_stage0_spend_usd)
    realloc = float(stage0_retry_reallocation_usd)
    max_b = float(lim["max_budget_usd"])
    effective_max_b = max_b
    max_t = int(lim["max_timeout_s"])

    if realloc > 0.0:
        require_ok(
            stage == "stage0_baseline",
            "ERR_RETRY_REALLOC_STAGE",
            f"stage0_retry_reallocation_usd is only valid for stage0_baseline, got {stage!r}",
        )
        require_ok(
            0.0 < b_val <= STAGE0_WARM_RETRY_MAX_USD + 1e-9,
            "ERR_RETRY_BUDGET_CAP_EXCEEDED",
            f"Warm-cache Stage-0 retry hard_budget_usd={b_val} exceeds hard cap ${STAGE0_WARM_RETRY_MAX_USD:.2f}",
        )
        require_ok(
            is_strict_int(timeout_seconds) and 60 <= timeout_seconds <= STAGE0_WARM_RETRY_MAX_TIMEOUT_S,
            "ERR_RETRY_TIMEOUT_CAP",
            f"Warm-cache Stage-0 retry timeout_seconds={timeout_seconds!r} outside [60, {STAGE0_WARM_RETRY_MAX_TIMEOUT_S}]",
        )
        if prereg is not None:
            require_ok(
                PREREG_AMENDMENT_001_PATH.is_file(),
                "ERR_PREREG_AMENDMENT_MISSING",
                "Stage-0 retry reallocation requires PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json bound to prereg_sgq4_v1.json",
            )
            amend = load_strict_json_file(PREREG_AMENDMENT_001_PATH)
            expected_p_sha = sha256_bytes(read_regular_bytes(PREREG_PATH, allow_private_0600=True))
            require_ok(
                type(amend) is dict
                and amend.get("schema") == "prereg_sgq4_v1_amendment.v1"
                and amend.get("study_id") == "EXP-SGQ4-V1"
                and amend.get("parent_prereg_sha256") == expected_p_sha
                and amend.get("modal_profile") == REQUIRED_MODAL_PROFILE
                and is_strict_finite_number(amend.get("max_reallocation_usd"))
                and realloc <= float(amend["max_reallocation_usd"]) + 1e-9
                and is_strict_finite_number(amend.get("effective_stage0_cap_usd"))
                and abs(float(amend["effective_stage0_cap_usd"]) - round(max_b + float(amend["max_reallocation_usd"]), 4)) <= 1e-6
                and is_strict_finite_number(amend.get("effective_stage1_cap_usd_min"))
                and abs(float(amend["effective_stage1_cap_usd_min"]) - round(float(STAGE_LIMITS["stage1_sft"]["max_budget_usd"]) - float(amend["max_reallocation_usd"]), 4)) <= 1e-6
                and is_strict_finite_number(amend.get("total_ladder_hard_cap_usd"))
                and abs(float(amend["total_ladder_hard_cap_usd"]) - TOTAL_LADDER_HARD_CAP_USD) <= 1e-6,
                "ERR_PREREG_AMENDMENT_INVALID",
                "PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json failed cryptographic binding or cap verification",
            )
        effective_max_b = round(max_b + realloc, 4)
    elif stage == "stage1_sft":
        s0_base_cap = float(STAGE_LIMITS["stage0_baseline"]["max_budget_usd"])
        s0_overrun = max(0.0, p_s0 - s0_base_cap)
        if s0_overrun > 0.0:
            effective_max_b = round(max(0.0, max_b - s0_overrun), 4)

    require_ok(
        0.0 < b_val <= max_b,
        "ERR_BUDGET_CAP_EXCEEDED",
        f"Stage {stage} hard_budget_usd={b_val} exceeds cap (0, {max_b}]",
    )
    require_ok(
        p_stg + b_val <= effective_max_b + 1e-9,
        "ERR_STAGE_CUMULATIVE_CAP_EXCEEDED",
        f"Stage {stage} cumulative spend ${p_stg + b_val:.4f} exceeds effective stage cap ${effective_max_b:.2f}",
    )
    require_ok(
        p_tot + b_val <= TOTAL_LADDER_HARD_CAP_USD + 1e-9,
        "ERR_TOTAL_LADDER_CAP_EXCEEDED",
        f"Cumulative ladder spend ${p_tot + b_val:.4f} exceeds global hard cap ${TOTAL_LADDER_HARD_CAP_USD:.2f}",
    )
    require_ok(
        is_strict_int(timeout_seconds) and 60 <= timeout_seconds <= max_t,
        "ERR_TIMEOUT_CAP",
        f"Stage {stage} timeout_seconds={timeout_seconds!r} outside [60, {max_t}]",
    )
    worst_case_usd = round((float(timeout_seconds) / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    require_ok(
        worst_case_usd <= b_val,
        "ERR_TIMEOUT_EXCEEDS_BUDGET",
        f"Worst-case single-container cost ${worst_case_usd} > hard_budget_usd ${b_val}",
    )
    return {
        "stage": stage,
        "hard_budget_usd": round(b_val, 4),
        "stage_cap_usd": max_b,
        "effective_stage_cap_usd": round(effective_max_b, 4),
        "stage0_retry_reallocation_usd": round(realloc, 4),
        "prior_stage_spend_usd": round(p_stg, 4),
        "remaining_stage_cap_after_run_usd": round(max(0.0, effective_max_b - (p_stg + b_val)), 4),
        "prior_total_spend_usd": round(p_tot, 4),
        "projected_total_ladder_usd": round(p_tot + b_val, 4),
        "total_ladder_hard_cap_usd": TOTAL_LADDER_HARD_CAP_USD,
        "remaining_ladder_headroom_usd": round(TOTAL_LADDER_HARD_CAP_USD - (p_tot + b_val), 4),
        "timeout_seconds": timeout_seconds,
        "h200_rate_usd_per_hr": H200_RATE_USD_PER_HR,
        "h200_conservative_rate_usd_per_hr": H200_CONSERVATIVE_RATE_USD_PER_HR,
        "worst_case_single_pass_usd": worst_case_usd,
    }


def verify_h4_clearance_receipt(
    h4_clearance_sha: str,
    receipt_path: Path,
    *,
    prereg_path: Path = PREREG_PATH,
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    expected_amendment_003_sha256: str | None = None,
) -> dict[str, Any]:
    """Cryptographically bind live spend execution to a blinded H4 CLEAR_FOR_LIVE_SPEND (0|0) receipt."""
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
    allowed_study_ids = ("EXP-SGQ4-V1", "EXP-SGQ4-V1B") if expected_amendment_003_sha256 is not None else ("EXP-SGQ4-V1",)
    require_ok(doc.get("study_id") in allowed_study_ids, "ERR_H4_STUDY_ID", f"H4 receipt study_id mismatch: {doc.get('study_id')!r}")
    require_ok(doc.get("verdict") == "CLEAR_FOR_LIVE_SPEND", "ERR_H4_VERDICT_NOT_CLEAR", f"H4 verdict is {doc.get('verdict')!r}, not CLEAR_FOR_LIVE_SPEND")
    require_ok(is_strict_int(doc.get("p0_count")) and doc["p0_count"] == 0, "ERR_H4_P0_NONZERO", "H4 p0_count must be 0")
    require_ok(is_strict_int(doc.get("p1_count")) and doc["p1_count"] == 0, "ERR_H4_P1_NONZERO", "H4 p1_count must be 0")

    reviewers = doc.get("reviewers")
    require_ok(type(reviewers) is list and len(reviewers) >= 2, "ERR_H4_REVIEWERS", "Need >=2 blinded non-Claude reviewers")
    for rev in reviewers:
        low = str(rev).lower()
        for bad in FORBIDDEN_H4_REVIEWERS:
            require_ok(bad not in low, "ERR_H4_CLAUDE_FORBIDDEN", f"H4 violation: forbidden reviewer {rev!r}")

    expected_prereg_sha = sha256_bytes(read_regular_bytes(prereg_path, allow_private_0600=True))
    require_ok(
        doc.get("prereg_json_sha256") == expected_prereg_sha,
        "ERR_H4_PREREG_SHA_MISMATCH",
        "H4 receipt prereg_json_sha256 does not match on-disk prereg_sgq4_v1.json",
    )
    ds_summary = load_strict_json_file(dataset_summary_path)
    require_ok(
        doc.get("dataset_summary_payload_sha256") == ds_summary["payload_sha256"],
        "ERR_H4_DATASET_SHA_MISMATCH",
        "H4 receipt dataset_summary_payload_sha256 does not match on-disk dataset_summary.json",
    )
    if expected_amendment_003_sha256 is not None:
        require_ok(
            doc.get("amendment_003_sha256") == expected_amendment_003_sha256,
            "ERR_H4_AMEND3_SHA_MISMATCH",
            "H4 receipt amendment_003_sha256 does not match on-disk PREREG_AMENDMENT_003_STAGE1B_SOP25.json",
        )
    return {
        "clearance_verified": True,
        "h4_clearance_sha256": actual_sha,
        "reviewers": [str(r) for r in reviewers],
        "verdict": "CLEAR_FOR_LIVE_SPEND",
    }


def _write_spend_receipt_safe(
    receipt_path: Path,
    ledger_path: Path,
    *,
    stage: str,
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
    """Crash-proof atomic flush of per-run spend receipt + cumulative multi-stage ledger."""
    billed_s = max(float(total_gpu_s), float(client_wall_s), 0.0)
    est_usd = round((billed_s / 3600.0) * H200_RATE_USD_PER_HR, 4)
    cons_usd = round((billed_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    receipt_core: dict[str, Any] = {
        "schema": "sgq4_modal_spend_receipt.v1",
        "study_id": "EXP-SGQ4-V1",
        "stage": stage,
        "status": status,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "gpu_type": "H200",
        "gpu_name": gpu_name,
        "hard_budget_usd": round(float(hard_budget_usd), 4),
        "total_gpu_s": round(float(total_gpu_s), 3),
        "client_wall_s": round(float(client_wall_s), 3),
        "billed_wall_s": round(billed_s, 3),
        "estimated_usd": est_usd,
        "conservative_usd": cons_usd,
        "within_hard_cap": (est_usd <= hard_budget_usd + 1e-9) and (cons_usd <= hard_budget_usd + 1e-9),
        "active_apps_post_teardown": active_apps_post,
        "teardown_verified_zero": active_apps_post == 0,
        "h4_clearance_sha256": h4_clearance_sha,
        "error": error,
    }
    receipt = dict(receipt_core)
    receipt["payload_sha256"] = sha256_bytes(canonical_json_bytes(receipt_core))
    write_atomic_text_lf(receipt_path, dumps_pretty_json_lf(receipt))

    if update_ledger:
        ledger = load_spend_ledger(ledger_path)
        by_stage = dict(ledger["cumulative_usd_by_stage"])
        by_stage[stage] = round(float(by_stage.get(stage, 0.0)) + cons_usd, 4)
        new_total = round(sum(float(v) for v in by_stage.values()), 4)
        runs = list(ledger.get("runs", []))
        runs.append(
            {
                "stage": stage,
                "status": status,
                "conservative_usd": cons_usd,
                "billed_wall_s": round(billed_s, 3),
                "receipt_payload_sha256": receipt["payload_sha256"],
            }
        )
        new_ledger = {
            "schema": "sgq4_spend_ledger.v1",
            "study_id": "EXP-SGQ4-V1",
            "modal_profile": REQUIRED_MODAL_PROFILE,
            "total_ladder_hard_cap_usd": TOTAL_LADDER_HARD_CAP_USD,
            "cumulative_usd_by_stage": by_stage,
            "cumulative_total_usd": new_total,
            "within_global_ladder_cap": new_total <= TOTAL_LADDER_HARD_CAP_USD + 1e-9,
            "runs": runs,
        }
        write_atomic_text_lf(ledger_path, dumps_pretty_json_lf(new_ledger))

    return receipt


# ---------------------------------------------------------------------------
# Qwen/Qwen4-35B-A3B H200 Memory/KV/RAM/Disk Feasibility & Runtime Config
# ---------------------------------------------------------------------------


def check_h200_memory_feasibility(
    *,
    stage: str,
    precision: str,
    max_seq_len: int = 8192,
    batch_size: int = 4,
    lora_rank: int = 16,
    gpu_vram_gib: float = H200_VRAM_GIB,
    host_ram_gib: float = H200_CONTAINER_RAM_GIB,
    disk_gib: float = H200_HF_CACHE_DISK_GIB,
) -> dict[str, Any]:
    """Analytical VRAM + KV/GDN-state + LoRA-optimizer + CPU-PLE host RAM + disk feasibility guard."""
    require_ok(precision in ("bf16_cpu_ple", "fp8_native", "bf16_full_h200"), "ERR_PRECISION_MODE", f"Unsupported precision: {precision!r}")
    require_ok(is_strict_int(max_seq_len) and 512 <= max_seq_len <= 131072, "ERR_SEQ_LEN", "max_seq_len must be in [512, 131072]")
    require_ok(is_strict_int(batch_size) and 1 <= batch_size <= 64, "ERR_BATCH_SIZE", "batch_size must be in [1, 64]")
    require_ok(is_strict_int(lora_rank) and 4 <= lora_rank <= 64, "ERR_LORA_RANK", "lora_rank must be in [4, 64]")

    weights_vram_gib = {
        "bf16_cpu_ple": float(QWEN4_ARCH_SPEC["bf16_cpu_ple_gib"]),
        "fp8_native": float(QWEN4_ARCH_SPEC["fp8_native_gib"]),
        "bf16_full_h200": float(QWEN4_ARCH_SPEC["bf16_full_gib"]),
    }[precision]

    # Exact Qwen4-35B-A3B KV cache (10 QSA layers, 2 KV heads, head_dim=256, K+V BF16=2B)
    qsa_kv_bytes = (
        int(QWEN4_ARCH_SPEC["num_qsa_layers"])
        * 2
        * int(QWEN4_ARCH_SPEC["num_key_value_heads"])
        * int(QWEN4_ARCH_SPEC["head_dim"])
        * 2
        * max_seq_len
        * batch_size
    )
    # Exact 30 Gated DeltaNet recurrent states (32 V heads * 128 * 128 * 4B FP32 per layer)
    gdn_state_bytes = (
        int(QWEN4_ARCH_SPEC["num_gdn_layers"])
        * int(QWEN4_ARCH_SPEC["linear_num_value_heads"])
        * int(QWEN4_ARCH_SPEC["linear_key_head_dim"])
        * int(QWEN4_ARCH_SPEC["linear_value_head_dim"])
        * 4
        * batch_size
    )
    kv_and_state_gib = round((qsa_kv_bytes + gdn_state_bytes) / float(1024 ** 3), 4)

    # LoRA + FP32 AdamW (master + m + v + grad = 16 B/param across ~11 target linear proj/layer * 40L)
    if stage in ("stage1_sft", "stage2_grpo"):
        # Approximate trainable LoRA params across QSA/GDN/shared_expert/router gate (~2048 dim avg)
        lora_params = 40 * 11 * 2 * int(QWEN4_ARCH_SPEC["hidden_size"]) * lora_rank
        lora_opt_gib = round((lora_params * 16) / float(1024 ** 3), 4)
        act_headroom_gib = 18.0
    else:
        lora_opt_gib = 0.0
        act_headroom_gib = 8.0

    total_vram_gib = round(weights_vram_gib + kv_and_state_gib + lora_opt_gib + act_headroom_gib, 4)
    vram_headroom_gib = round(gpu_vram_gib - total_vram_gib, 4)

    # CPU-offloaded 20.48B PLE table requires >= 38.15 GiB host RAM + 16 GiB OS/Python/Lean headroom
    ple_host_ram_gib = float(QWEN4_ARCH_SPEC["ple_bf16_gib"]) if precision == "bf16_cpu_ple" else 0.0
    required_host_ram_gib = round(ple_host_ram_gib + 16.0, 2)
    required_disk_gib = 65.0 if precision == "fp8_native" else 120.0

    vram_ok = total_vram_gib <= gpu_vram_gib
    ram_ok = required_host_ram_gib <= host_ram_gib
    disk_ok = required_disk_gib <= disk_gib

    require_ok(
        vram_ok,
        "ERR_H200_VRAM_OVERFLOW",
        f"Estimated VRAM {total_vram_gib:.2f} GiB exceeds H200 {gpu_vram_gib:.1f} GiB (stage={stage}, precision={precision})",
    )
    require_ok(
        ram_ok,
        "ERR_H200_HOST_RAM_OVERFLOW",
        f"Required host RAM {required_host_ram_gib:.2f} GiB exceeds container RAM {host_ram_gib:.1f} GiB",
    )
    require_ok(
        disk_ok,
        "ERR_H200_DISK_OVERFLOW",
        f"Required HF cache disk {required_disk_gib:.1f} GiB exceeds volume limit {disk_gib:.1f} GiB",
    )

    return {
        "weights_vram_gib": weights_vram_gib,
        "kv_and_gdn_state_gib": kv_and_state_gib,
        "lora_optimizer_vram_gib": lora_opt_gib,
        "activation_headroom_gib": act_headroom_gib,
        "total_estimated_vram_gib": total_vram_gib,
        "vram_headroom_gib": vram_headroom_gib,
        "ple_cpu_offload_ram_gib": ple_host_ram_gib,
        "required_host_ram_gib": required_host_ram_gib,
        "required_hf_disk_gib": required_disk_gib,
        "feasible": True,
    }


def build_qwen4_h200_config(
    *,
    stage: str,
    model_id: str = "Qwen/Qwen4-35B-A3B",
    precision: str = "bf16_cpu_ple",
    inference_backend: str = "transformers",
    max_repair_turns: int = 3,
    lora_rank: int = 16,
    dual_gram_shrinkage: float = 0.15,
    tji_jets: int = 4,
    costate_allocation: bool = True,
    max_seq_len: int = 8192,
    batch_size: int = 4,
) -> dict[str, Any]:
    """Build verified Stage-0/1/2/3 Qwen4-35B-A3B 1x H200 (141 GiB) runtime & feasibility config."""
    require_ok(type(stage) is str and stage in STAGE_LIMITS, "ERR_STAGE_INVALID", f"Invalid stage: {stage!r}")
    require_ok(
        model_id in ("Qwen/Qwen4-35B-A3B", "Qwen/Qwen4-35B-A3B-FP8"),
        "ERR_MODEL_ID_UNSUPPORTED",
        f"Unsupported model_id: {model_id!r}",
    )
    require_ok(
        precision in ("bf16_cpu_ple", "fp8_native", "bf16_full_h200"),
        "ERR_PRECISION_MODE",
        f"Unsupported precision mode: {precision!r}",
    )
    require_ok(
        inference_backend in ("transformers", "vllm"),
        "ERR_BACKEND_UNSUPPORTED",
        f"Unsupported inference_backend: {inference_backend!r}",
    )
    # P1-3: Fail closed on precision <-> model_id mismatch and unsupported vLLM combinations
    if precision == "fp8_native":
        require_ok(
            model_id == "Qwen/Qwen4-35B-A3B-FP8",
            "ERR_PRECISION_MODEL_MISMATCH",
            f"precision='fp8_native' requires model_id='Qwen/Qwen4-35B-A3B-FP8', got {model_id!r}",
        )
    else:
        require_ok(
            model_id == "Qwen/Qwen4-35B-A3B",
            "ERR_PRECISION_MODEL_MISMATCH",
            f"precision={precision!r} requires BF16 model_id='Qwen/Qwen4-35B-A3B', got {model_id!r}",
        )
    if inference_backend == "vllm":
        require_ok(
            stage not in ("stage1_sft", "stage2_grpo"),
            "ERR_VLLM_TRAIN_UNSUPPORTED",
            f"inference_backend='vllm' is inference-only and cannot execute training stage={stage!r}",
        )
        require_ok(
            precision != "bf16_cpu_ple",
            "ERR_VLLM_CPU_PLE_UNSUPPORTED",
            "vLLM does not support selective layers.1.ple.ple_embedding CPU offload; use "
            "inference_backend='transformers' for precision='bf16_cpu_ple', or pair vLLM with "
            "precision='fp8_native' (Qwen/Qwen4-35B-A3B-FP8) or precision='bf16_full_h200'",
        )
    require_ok(is_strict_int(max_repair_turns) and 1 <= max_repair_turns <= 8, "ERR_REPAIR_TURNS", "max_repair_turns must be in [1, 8]")
    require_ok(is_strict_int(lora_rank) and 4 <= lora_rank <= 64, "ERR_LORA_RANK", "lora_rank must be in [4, 64]")
    require_ok(tji_jets in (1, 2, 4, 8), "ERR_TJI_JETS", "tji_jets must be in {1, 2, 4, 8}")
    require_ok(
        is_strict_finite_number(dual_gram_shrinkage) and 0.0 <= float(dual_gram_shrinkage) <= 0.5,
        "ERR_SHRINKAGE",
        "dual_gram_shrinkage must be in [0.0, 0.5]",
    )

    feasibility = check_h200_memory_feasibility(
        stage=stage,
        precision=precision,
        max_seq_len=max_seq_len,
        batch_size=batch_size,
        lora_rank=lora_rank,
    )

    return {
        "schema": "sgq4_h200_config.v2",
        "stage": stage,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "modal_app_name": "exp-sgq4-v1-qwen4-h200",
        "hf_cache_volume": "sgq4-v1-hf-cache",
        "checkpoint_volume": "sgq4-v1-checkpoints",
        "gpu": "H200",
        "gpu_count": 1,
        "gpu_vram_gib": H200_VRAM_GIB,
        "container_ram_gib": H200_CONTAINER_RAM_GIB,
        "model_id": model_id,
        "architecture": QWEN4_ARCH_SPEC["architecture"],
        "precision_mode": precision,
        "inference_backend": inference_backend,
        "ple_module_prefix": QWEN4_ARCH_SPEC["ple_module_prefix"],
        "ple_20_48b_cpu_offload_frozen": precision == "bf16_cpu_ple",
        "memory_feasibility": feasibility,
        "max_repair_turns": max_repair_turns,
        "f1_hypercar_operators": {
            "tji_multi_jet_seeding": {
                "enabled": tji_jets > 1,
                "num_jets": tji_jets,
                "exact_cover_radius_n96": (48 + tji_jets - 1) // tji_jets,
            },
            "costate_lambda_star_allocation": {
                "enabled": bool(costate_allocation),
                "solver": "exact_q_discrete_kkt_waterfilling",
            },
        },
        "adaptive_difficulty_filter": {
            "attempts_per_problem": 8,
            "min_solved_keep": 1,
            "max_solved_keep": 6,
        },
        "moe_lora_config": {
            "rank": lora_rank,
            "lora_alpha": lora_rank * 2,
            "target_modules": list(QWEN4_ARCH_SPEC["lora_target_modules"]),
            "router_aware_gate_scaling": True,
            "freeze_ple_table": True,
            "dual_gram_anti_forgetting": {
                "enabled": stage == "stage1_sft",
                "lambda_benign": 1.0,
                "lambda_target": 1.0,
                "ledoit_wolf_shrinkage": float(dual_gram_shrinkage),
            },
        },
        "lean_verifier_config": {
            "lean_toolchain": "leanprover/lean4:v4.36.0",
            "axiom_mode": "pure_init",
            "require_leanchecker_fresh": True,
            "allow_shaped_partial": False,
            "reward_basis_points_max": REWARD_BP_MAX,
        },
    }


# ---------------------------------------------------------------------------
# F1 Hypercar Operators: F1 TJI Orthogonal Proof Seeding & F3 Co-State KKT
# ---------------------------------------------------------------------------


def build_tji_orthogonal_seed_prompts(
    statement_signature: str,
    context_prefix: str,
    *,
    num_jets: int = 4,
) -> dict[str, Any]:
    """F1 TJI multi-jet orthogonal proof seeding with exact-Q covering radius certification.

    Places `M in {1, 2, 4, 8}` equidistant jets over the 96-cell strategy ring (`tau_knock=12`)
    and pairs each jet with a mutually orthogonal Lean 4 Pure-Init proof tactic directive.
    """
    require_ok(num_jets in (1, 2, 4, 8), "ERR_TJI_JETS", f"num_jets must be in {{1,2,4,8}}, got {num_jets!r}")
    n_cells = 96
    step = n_cells // num_jets
    jet_positions = [step // 2 + k * step for k in range(num_jets)]
    max_cover_dist = max(min(abs(x - j) for j in jet_positions) for x in range(n_cells))

    # Select M maximally spaced strategies from the 8-element orthogonal catalog
    stride = len(TJI_ORTHOGONAL_STRATEGIES) // num_jets
    prompts: list[dict[str, Any]] = []
    ctx_tail = context_prefix[-1500:] if len(context_prefix) > 1500 else context_prefix
    for idx in range(num_jets):
        spec = TJI_ORTHOGONAL_STRATEGIES[idx * stride]
        prompt_text = (
            "You are a Lean 4.36.0 Pure-Init theorem prover. Zero Mathlib, zero sorry/admit/axiom/"
            "native_decide/set_option/#eval/Classical.\n"
            f"[TJI Jet {idx + 1}/{num_jets}: {spec['strategy']}] {spec['directive']}\n"
            "Return ONLY the proof body starting with `:=` or `|`.\n\n"
            f"Context:\n{ctx_tail}\n\n"
            f"Theorem:\n{statement_signature}\n"
        )
        prompts.append(
            {
                "jet_index": idx,
                "jet_position": jet_positions[idx],
                "jet_id": spec["jet_id"],
                "strategy": spec["strategy"],
                "prompt": prompt_text,
            }
        )
    return {
        "schema": "sgq4_f1_tji_seeds.v1",
        "num_jets": num_jets,
        "jet_positions": jet_positions,
        "max_cover_radius": max_cover_dist,
        "survives_knock_tau12": max_cover_dist <= 12,
        "prompts": prompts,
    }


def allocate_costate_repair_turns(
    sensitivities: list[int],
    total_turn_budget: int,
    *,
    min_turns_per_problem: int = 1,
    max_turns_per_problem: int = 6,
) -> dict[str, Any]:
    """F3 F1 Co-State lambda* exact-Q discrete KKT water-filling repair-turn allocator.

    Allocates `total_turn_budget` compiler-repair turns across `len(sensitivities)` problems
    by strictly diminishing dyadic marginal utility `Fraction(w_i, 1 << k)` per additional
    turn `k`, certifying KKT shadow price `lambda_star` and `improving_swaps == 0`.
    """
    n = len(sensitivities)
    require_ok(n > 0, "ERR_COSTATE_EMPTY", "sensitivities must be non-empty")
    require_ok(
        all(is_strict_int(w) and w > 0 for w in sensitivities),
        "ERR_COSTATE_WEIGHTS",
        "All sensitivities must be positive integers",
    )
    require_ok(
        is_strict_int(min_turns_per_problem)
        and is_strict_int(max_turns_per_problem)
        and 0 <= min_turns_per_problem <= max_turns_per_problem <= 8,
        "ERR_COSTATE_BOUNDS",
        "Invalid min/max turns per problem",
    )
    min_total = n * min_turns_per_problem
    max_total = n * max_turns_per_problem
    require_ok(
        is_strict_int(total_turn_budget) and min_total <= total_turn_budget <= max_total,
        "ERR_COSTATE_BUDGET",
        f"total_turn_budget={total_turn_budget!r} outside [{min_total}, {max_total}]",
    )

    alloc = [min_turns_per_problem for _ in range(n)]
    rem_budget = total_turn_budget - min_total
    extra_slots = max_turns_per_problem - min_turns_per_problem

    quanta_by_prob: list[list[Fraction]] = [
        [Fraction(sensitivities[i], 1 << (min_turns_per_problem + k)) for k in range(extra_slots)]
        for i in range(n)
    ]

    all_items: list[tuple[Fraction, int, int]] = []
    for i in range(n):
        for k in range(extra_slots):
            all_items.append((quanta_by_prob[i][k], i, k))
    all_items.sort(key=lambda item: (-item[0], item[1], item[2]))

    taken = all_items[:rem_budget]
    untaken = all_items[rem_budget:]
    extra_alloc = [0 for _ in range(n)]
    total_utility = Fraction(0, 1)
    for i in range(n):
        for k in range(min_turns_per_problem):
            total_utility += Fraction(sensitivities[i], 1 << k)
    for gain, prob_i, _ in taken:
        extra_alloc[prob_i] += 1
        alloc[prob_i] += 1
        total_utility += gain

    lambda_star = taken[-1][0] if taken else Fraction(0, 1)
    max_untaken = untaken[0][0] if untaken else Fraction(0, 1)
    kkt_holds = all(g >= lambda_star for g, _, _ in taken) and all(g <= lambda_star for g, _, _ in untaken)

    # Exhaustive pairwise swap optimality check (exact-Q)
    improving_swaps = 0
    for i in range(n):
        if extra_alloc[i] <= 0:
            continue
        loss_i = quanta_by_prob[i][extra_alloc[i] - 1]
        for j in range(n):
            if i == j or extra_alloc[j] >= extra_slots:
                continue
            gain_j = quanta_by_prob[j][extra_alloc[j]]
            if gain_j > loss_i:
                improving_swaps += 1

    require_ok(kkt_holds and improving_swaps == 0, "ERR_COSTATE_KKT_FAIL", "Discrete KKT optimality violated")

    return {
        "schema": "sgq4_f3_costate_alloc.v1",
        "num_problems": n,
        "total_turn_budget": total_turn_budget,
        "turns_per_problem": alloc,
        "lambda_star_rational": f"{lambda_star.numerator}/{lambda_star.denominator}",
        "max_untaken_rational": f"{max_untaken.numerator}/{max_untaken.denominator}",
        "total_utility_rational": f"{total_utility.numerator}/{total_utility.denominator}",
        "kkt_threshold_holds": kkt_holds,
        "improving_swaps": improving_swaps,
    }


def filter_adaptive_difficulty(solved_count: int, attempts: int = 8) -> dict[str, Any]:
    """Clean-room `<=6/8` adaptive difficulty filter (strictly exact integer comparison)."""
    require_ok(is_strict_int(attempts) and attempts == 8, "ERR_ATTEMPTS_COUNT", f"Expected attempts=8, got {attempts!r}")
    require_ok(is_strict_int(solved_count) and 0 <= solved_count <= attempts, "ERR_SOLVED_RANGE", f"solved_count={solved_count!r} out of [0, {attempts}]")
    keep = 1 <= solved_count <= 6
    bucket = "too_hard_unsolved" if solved_count == 0 else ("too_easy_saturated" if solved_count > 6 else "target_adaptive_band")
    return {
        "solved_count": solved_count,
        "attempts": attempts,
        "keep_for_sft": keep,
        "difficulty_bucket": bucket,
    }


# ---------------------------------------------------------------------------
# Hardened Real NVML Energy Monitor (P1-5 Fix: Separated Power vs Throttle)
# ---------------------------------------------------------------------------


class NvmlEnergyMonitor:
    """Thread-safe real NVIDIA NVML power/energy/thermal monitor (zero simulation).

    Closes P1-5:
      - Separates power/temp sampling (`_pwr_ok_cnt`, `_pwr_fail_cnt`) from optional
        clock-throttle reason polling (`_thr_ok_cnt`, `_thr_fail_cnt`).
      - Requires `>= min_samples` (default `30` sustained samples), valid power-sample ratio
        `>= 0.95`, physical bounds, `thread_stopped`, and `total_tokens > 0` WITHOUT failing
        on single transient throttle errors or unsupported throttle symbols.
    """

    def __init__(
        self,
        device_index: int = 0,
        sample_interval_s: float = 0.05,
        *,
        min_samples: int = 30,
        min_valid_power_ratio: float = 0.95,
        nvml_module: Any | None = None,
    ) -> None:
        require_ok(is_strict_int(device_index) and device_index >= 0, "ERR_NVML_DEV_IDX", "Invalid device_index")
        require_ok(is_strict_finite_number(sample_interval_s) and 0.01 <= float(sample_interval_s) <= 10.0, "ERR_NVML_INTERVAL", "Invalid sample_interval_s")
        require_ok(is_strict_int(min_samples) and 1 <= min_samples <= 10000, "ERR_NVML_MIN_SAMPLES", "Invalid min_samples")
        require_ok(is_strict_finite_number(min_valid_power_ratio) and 0.5 <= float(min_valid_power_ratio) <= 1.0, "ERR_NVML_RATIO", "Invalid min_valid_power_ratio")
        self._device_index = device_index
        self._interval_s = float(sample_interval_s)
        self._min_samples = min_samples
        self._min_valid_power_ratio = float(min_valid_power_ratio)
        self._injected_nvml = nvml_module
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._nvml: Any = None
        self._handle: Any = None
        self._fn_throttle: Any = None
        self._samples_w: list[float] = []
        self._temps_c: list[float] = []
        self._throttle_masks: list[int] = []
        self._pwr_ok_cnt: int = 0
        self._pwr_fail_cnt: int = 0
        self._thr_ok_cnt: int = 0
        self._thr_fail_cnt: int = 0
        self._t0: float = 0.0
        self._t_stop: float | None = None
        self._stopped: bool = False
        self._shutdown_done: bool = False
        self.available: bool = False

    def start(self) -> None:
        self._t0 = time.monotonic()
        if self._injected_nvml is not None:
            pynvml = self._injected_nvml
        else:
            try:
                import pynvml  # type: ignore[import-not-found]
            except Exception:
                self.available = False
                return
        try:
            pynvml.nvmlInit()
            self._nvml = pynvml
            self._handle = pynvml.nvmlDeviceGetHandleByIndex(self._device_index)
            self._fn_throttle = getattr(pynvml, "nvmlDeviceGetCurrentClocksEventReasons", None)
            if self._fn_throttle is None:
                self._fn_throttle = getattr(pynvml, "nvmlDeviceGetCurrentClocksThrottleReasons", None)
            self.available = True
            self._thread = threading.Thread(target=self._poll_loop, daemon=True)
            self._thread.start()
        except Exception:
            if self._nvml is not None:
                try:
                    self._nvml.nvmlShutdown()
                except Exception:
                    pass
            self._nvml = None
            self.available = False

    def _poll_loop(self) -> None:
        while not self._stop.is_set():
            # 1. Power & temperature (primary energy telemetry channel)
            pwr_ok = False
            p_w = 0.0
            temp_c = 0.0
            try:
                p_mw = int(self._nvml.nvmlDeviceGetPowerUsage(self._handle))
                temp_c = float(self._nvml.nvmlDeviceGetTemperature(self._handle, 0))
                p_w = float(p_mw) / 1000.0
                pwr_ok = math.isfinite(p_w) and math.isfinite(temp_c)
            except Exception:
                pwr_ok = False

            # 2. Optional throttle reasons (isolated so transient/unsupported errors never corrupt power telemetry)
            thr_ok = False
            thr_val: int | None = None
            if self._fn_throttle is not None:
                try:
                    thr_val = int(self._fn_throttle(self._handle)) & 0xFFFFFFFFFFFFFFFF
                    thr_ok = True
                except Exception:
                    thr_ok = False

            with self._lock:
                if pwr_ok:
                    self._samples_w.append(p_w)
                    self._temps_c.append(temp_c)
                    self._pwr_ok_cnt += 1
                else:
                    self._pwr_fail_cnt += 1
                if self._fn_throttle is not None:
                    if thr_ok and thr_val is not None:
                        self._throttle_masks.append(thr_val)
                        self._thr_ok_cnt += 1
                    else:
                        self._thr_fail_cnt += 1
            self._stop.wait(self._interval_s)

    def _summarize_samples(
        self,
        *,
        total_tokens: int,
        dur_s: float,
        thread_stopped: bool,
    ) -> dict[str, Any]:
        with self._lock:
            ws = list(self._samples_w)
            ts = list(self._temps_c)
            masks = list(self._throttle_masks)
            pwr_ok = self._pwr_ok_cnt
            pwr_fail = self._pwr_fail_cnt
            thr_ok = self._thr_ok_cnt
            thr_fail = self._thr_fail_cnt

        if (not self.available) or len(ws) == 0:
            return {
                "nvml_available": False,
                "telemetry_complete": False,
                "sample_count": 0,
                "pwr_ok_cnt": pwr_ok,
                "pwr_fail_cnt": pwr_fail,
                "thr_ok_cnt": thr_ok,
                "thr_fail_cnt": thr_fail,
                "throttle_supported": self._fn_throttle is not None and thr_ok > 0,
                "duration_s": round(dur_s, 4),
                "total_tokens": total_tokens,
                "nvml_avg_power_w": None,
                "energy_j_per_tok": None,
                "energy_tok_per_j": None,
                "energy_wh_run": None,
                "disclaimer": NVML_DISCLAIMER,
            }

        avg_w = sum(ws) / float(len(ws))
        max_w = max(ws)
        mean_t = sum(ts) / float(len(ts)) if ts else 0.0
        max_t = max(ts) if ts else 0.0
        energy_j = avg_w * dur_s
        energy_wh = energy_j / 3600.0
        toks = max(total_tokens, 1)
        j_per_tok = energy_j / float(toks)
        tok_per_j = float(toks) / max(energy_j, 1e-9)

        throttle_union = 0
        for m in masks:
            throttle_union |= m
        total_pwr_polls = pwr_ok + pwr_fail
        pwr_valid_ratio = float(pwr_ok) / float(total_pwr_polls) if total_pwr_polls > 0 else 0.0
        throttle_supported = (self._fn_throttle is not None) and (thr_ok > 0)

        phys_ok = (
            thread_stopped
            and len(ws) >= self._min_samples
            and pwr_valid_ratio >= self._min_valid_power_ratio
            and 1.0 <= avg_w <= 800.0
            and 0.0 < mean_t <= max_t <= 115.0
            and 0.0 < dur_s <= 86400.0
            and total_tokens > 0
        )
        return {
            "nvml_available": True,
            "telemetry_complete": bool(phys_ok),
            "sample_count": len(ws),
            "min_samples_required": self._min_samples,
            "pwr_ok_cnt": pwr_ok,
            "pwr_fail_cnt": pwr_fail,
            "pwr_valid_ratio": round(pwr_valid_ratio, 6),
            "throttle_supported": throttle_supported,
            "thr_ok_cnt": thr_ok,
            "thr_fail_cnt": thr_fail,
            "throttle_mask_u64_hex": f"0x{throttle_union:016x}" if throttle_supported else None,
            "duration_s": round(dur_s, 4),
            "total_tokens": total_tokens,
            "nvml_avg_power_w": round(avg_w, 3),
            "nvml_max_power_w": round(max_w, 3),
            "nvml_mean_temp_c": round(mean_t, 2),
            "nvml_max_temp_c": round(max_t, 2),
            "energy_j_run": round(energy_j, 4),
            "energy_wh_run": round(energy_wh, 6),
            "energy_j_per_tok": round(j_per_tok, 6),
            "energy_tok_per_j": round(tok_per_j, 6),
            "disclaimer": NVML_DISCLAIMER,
        }

    def snapshot(self, total_tokens: int) -> dict[str, Any]:
        """Thread-safe non-destructive NVML power/energy snapshot for per-chunk `/checkpoints` commits."""
        require_ok(is_strict_int(total_tokens) and total_tokens >= 0, "ERR_NVML_TOKENS", "total_tokens must be non-negative int")
        t_ref = self._t_stop if self._t_stop is not None else time.monotonic()
        dur_s = max(t_ref - self._t0, 1e-6) if self._t0 > 0.0 else 0.0
        snap = self._summarize_samples(
            total_tokens=total_tokens,
            dur_s=dur_s,
            thread_stopped=self._stopped,
        )
        snap["is_final"] = bool(self._stopped)
        return snap

    def stop_and_summarize(self, total_tokens: int) -> dict[str, Any]:
        require_ok(is_strict_int(total_tokens) and total_tokens >= 0, "ERR_NVML_TOKENS", "total_tokens must be non-negative int")
        if self._t_stop is None:
            self._t_stop = time.monotonic()
        dur_s = max(self._t_stop - self._t0, 1e-6) if self._t0 > 0.0 else 0.0
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=5.0)
        thread_stopped = self._thread is None or (not self._thread.is_alive())
        self._stopped = thread_stopped
        if self.available and self._nvml is not None and thread_stopped and not self._shutdown_done:
            self._shutdown_done = True
            try:
                self._nvml.nvmlShutdown()
            except Exception:
                pass
        return self._summarize_samples(
            total_tokens=total_tokens,
            dur_s=dur_s,
            thread_stopped=thread_stopped,
        )


# ---------------------------------------------------------------------------
# Multi-Turn Compiler-Feedback Repair & Stage-0 Evaluation Loop
# ---------------------------------------------------------------------------


def run_multiturn_compiler_repair(
    record: dict[str, Any],
    proposer_fn: Callable[[int, str, str], str],
    *,
    max_turns: int = 3,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
    prefix_cache: SharedOleanPrefixCache | None = None,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
) -> dict[str, Any]:
    """Multi-turn compiler-feedback self-repair loop (`draft -> lean err -> patch`).

    Every turn is verified by the exact identical hardened `sgq4_lean_verifier.verify_proof`
    with `allow_shaped_partial=False` (strict binary basis-point reward: 0 or 10000).
    """
    require_ok(is_strict_int(max_turns) and 1 <= max_turns <= 8, "ERR_REPAIR_TURNS", "max_turns must be in [1, 8]")
    history: list[dict[str, Any]] = []
    feedback = ""
    solved_turn: int | None = None
    best_reward_bp = 0
    winning_proof: str | None = None

    for turn in range(1, max_turns + 1):
        cand = proposer_fn(turn, record["statement_signature"], feedback)
        ver = verify_proof(
            context_prefix=record["context_prefix"],
            expected_statement_signature=record["statement_signature"],
            theorem_name=record["theorem_name"],
            qualified_name=record.get("qualified_name"),
            candidate_text=cand,
            axiom_mode=axiom_mode,
            submission_mode="auto",
            unwrap_markdown=True,
            use_leanchecker_fresh=use_leanchecker_fresh,
            allow_shaped_partial=False,
            lean_timeout_s=lean_timeout_s,
            leanchecker_timeout_s=leanchecker_timeout_s,
            prefix_cache=prefix_cache,
        )
        best_reward_bp = max(best_reward_bp, int(ver["reward_bp"]))
        history.append(
            {
                "turn": turn,
                "verified": ver["verified"],
                "error_code": ver["error_code"],
                "reward_bp": ver["reward_bp"],
                "axioms_used": ver["axioms_used"],
                "leanchecker_fresh_ok": ver["leanchecker_fresh_ok"],
                "feedback_len": len(ver["compiler_feedback"]),
            }
        )
        if ver["verified"] is True:
            solved_turn = turn
            winning_proof = cand
            break
        feedback = ver["compiler_feedback"] or f"[{ver['error_code']}] {ver['error_detail']}"

    return {
        "schema": "sgq4_multiturn_repair_trace.v1",
        "theorem_name": record["theorem_name"],
        "max_turns": max_turns,
        "turns_used": len(history),
        "solved": solved_turn is not None,
        "solved_turn": solved_turn,
        "best_reward_bp": best_reward_bp,
        "winning_proof": winning_proof,
        "history": history,
    }


_THINK_BLOCK_RE = re.compile(r"<think>.*?</think>", re.DOTALL | re.IGNORECASE)
_CODE_FENCE_EXTRACT_RE = re.compile(r"```(?:lean4?|lean)?[ \t]*\n(.*?)```", re.DOTALL | re.IGNORECASE)


def _select_stratified_records(records: list[dict[str, Any]], limit: int) -> list[dict[str, Any]]:
    """Deterministically round-robin sample `limit` records across all `module_id` buckets."""
    require_ok(is_strict_int(limit) and limit >= 1, "ERR_STRATIFY_LIMIT", f"limit must be >= 1, got {limit!r}")
    if limit >= len(records):
        return list(records)
    buckets: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        key = str(rec.get("module_id", "__default__"))
        buckets.setdefault(key, []).append(rec)
    keys = sorted(buckets.keys())
    selected: list[dict[str, Any]] = []
    pos = 0
    while len(selected) < limit:
        added_any = False
        for k in keys:
            grp = buckets[k]
            if pos < len(grp):
                selected.append(grp[pos])
                added_any = True
                if len(selected) >= limit:
                    break
        if not added_any:
            break
        pos += 1
    return selected


def _extract_candidate_proof(raw_text: str) -> str:
    """Clean chat/thinking wrapper and markdown fences without bypassing `sgq4_lean_verifier`."""
    text = str(raw_text).replace("\r\n", "\n").replace("\r", "\n")
    text = _THINK_BLOCK_RE.sub("", text)
    if "</think>" in text:
        text = text.rsplit("</think>", 1)[-1]
    elif "<think>" in text:
        text = text.split("<think>", 1)[0]
    m_fence = _CODE_FENCE_EXTRACT_RE.search(text)
    if m_fence is not None:
        text = m_fence.group(1)
    cleaned = text.strip()
    if re.match(r"^by(?:\s|$)", cleaned):
        cleaned = ":= " + cleaned
    return cleaned


def _format_qwen4_chat_prompt_ids(
    tok: Any,
    prompt_text: str,
    *,
    max_input_tokens: int = 7168,
) -> list[int]:
    """Encode prompt with Qwen4 native chat template (`reasoning_effort='off'`) and length clamp."""
    messages = [{"role": "user", "content": prompt_text}]
    ids: list[int] | None = None
    if hasattr(tok, "apply_chat_template"):
        for extra_kwargs in (
            {"reasoning_effort": "off", "enable_thinking": False},
            {"enable_thinking": False},
            {},
        ):
            try:
                out = tok.apply_chat_template(
                    messages,
                    add_generation_prompt=True,
                    tokenize=True,
                    **extra_kwargs,
                )
                if isinstance(out, dict) or hasattr(out, "get"):
                    out = out.get("input_ids", out)
                if hasattr(out, "tolist"):
                    out = out.tolist()
                if isinstance(out, list) and out and isinstance(out[0], list):
                    out = out[0]
                if isinstance(out, list) and all(isinstance(x, int) for x in out):
                    ids = [int(x) for x in out]
                    break
            except (TypeError, ValueError, KeyError, AttributeError):
                continue
    if ids is None:
        enc = tok.encode(prompt_text)
        if hasattr(enc, "tolist"):
            enc = enc.tolist()
        ids = [int(x) for x in enc]
    if len(ids) > max_input_tokens:
        if max_input_tokens >= 128:
            # Preserve chat system/user prefix tokens (first 64) + tail context/theorem
            ids = ids[:64] + ids[-(max_input_tokens - 64) :]
        else:
            ids = ids[-max_input_tokens:]
    return ids


def _verify_candidates_batch_with_deadline(
    items: list[tuple[dict[str, Any], str]],
    *,
    axiom_mode: str,
    use_leanchecker_fresh: bool,
    verify_workers: int = 1,
    lean_threads: int = 2,
    prefix_cache: SharedOleanPrefixCache | None = None,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
    deadline_monotonic: float | None = None,
) -> tuple[list[dict[str, Any]], bool]:
    """Verify `(record, candidate_text)` batch via hardened `verify_proofs_batch` with `.olean` cache & deadline."""
    return verify_proofs_batch(
        items,
        axiom_mode=axiom_mode,
        submission_mode="auto",
        unwrap_markdown=True,
        use_leanchecker_fresh=use_leanchecker_fresh,
        allow_shaped_partial=False,
        prefix_cache=prefix_cache,
        verify_workers=verify_workers,
        lean_threads=lean_threads,
        lean_timeout_s=lean_timeout_s,
        leanchecker_timeout_s=leanchecker_timeout_s,
        deadline_monotonic=deadline_monotonic,
    )


def _verify_candidates_batch(
    items: list[tuple[dict[str, Any], str]],
    *,
    axiom_mode: str,
    use_leanchecker_fresh: bool,
    verify_workers: int = 1,
    lean_threads: int = 2,
    prefix_cache: SharedOleanPrefixCache | None = None,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
    deadline_monotonic: float | None = None,
) -> list[dict[str, Any]]:
    """Verify `(record, candidate_text)` batch via `sgq4_lean_verifier.verify_proofs_batch`."""
    verdicts, _dl = _verify_candidates_batch_with_deadline(
        items,
        axiom_mode=axiom_mode,
        use_leanchecker_fresh=use_leanchecker_fresh,
        verify_workers=verify_workers,
        lean_threads=lean_threads,
        prefix_cache=prefix_cache,
        lean_timeout_s=lean_timeout_s,
        leanchecker_timeout_s=leanchecker_timeout_s,
        deadline_monotonic=deadline_monotonic,
    )
    return verdicts


def compute_stage0_checkpoint_fingerprint(
    *,
    dataset_summary_payload_sha256: str,
    model_id: str,
    precision: str,
    tji_jets: int,
    k_attempts: int,
    base_turns_per_problem: int,
    use_costate_allocation: bool,
    test_record_ids: list[str],
    train_record_ids: list[str],
    verifier_sha256: str = "",
    runner_sha256: str = "",
) -> str:
    """Deterministic SHA-256 binding a Stage-0 progress checkpoint to exact model/dataset/verifier/slice config."""
    fp_obj = {
        "schema": "sgq4_stage0_ckpt_fp.v2",
        "dataset_summary_payload_sha256": str(dataset_summary_payload_sha256),
        "verifier_sha256": str(verifier_sha256),
        "runner_sha256": str(runner_sha256),
        "model_id": str(model_id),
        "precision": str(precision),
        "tji_jets": int(tji_jets),
        "k_attempts": int(k_attempts),
        "base_turns_per_problem": int(base_turns_per_problem),
        "use_costate_allocation": bool(use_costate_allocation),
        "test_record_ids": [str(x) for x in test_record_ids],
        "train_record_ids": [str(x) for x in train_record_ids],
    }
    return sha256_bytes(canonical_json_bytes(fp_obj))


def save_stage0_progress_checkpoint(
    checkpoint_path: Path,
    state: dict[str, Any],
    *,
    commit_fn: Callable[[], None] | None = None,
) -> dict[str, Any]:
    """Atomically persist self-hashed per-chunk Stage-0 progress + live NVML telemetry and commit volume."""
    core = {k: v for k, v in state.items() if k != "payload_sha256"}
    core["schema"] = "sgq4_stage0_progress_checkpoint.v1"
    core["study_id"] = "EXP-SGQ4-V1"
    doc = dict(core)
    doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
    write_atomic_text_lf(checkpoint_path, dumps_pretty_json_lf(doc))
    if commit_fn is not None:
        commit_fn()
    return doc


def _read_checkpoint_bytes_mount_safe(checkpoint_path: Path) -> bytes:
    """Read checkpoint bytes with strict leaf O_NOFOLLOW + S_ISREG, tolerating symlink/FUSE volume mount parents (e.g. Modal /checkpoints)."""
    try:
        st_leaf = os.lstat(checkpoint_path)
    except OSError as exc:
        raise SGQ4Error("ERR_SYMLINK_OR_OPEN", f"Failed lstat on checkpoint {checkpoint_path.name}: {exc}") from exc
    require_ok(
        stat.S_ISREG(st_leaf.st_mode),
        "ERR_SYMLINK_OR_OPEN",
        f"Checkpoint leaf must be a regular non-symlink file: {checkpoint_path.name}",
    )
    try:
        return read_regular_bytes(checkpoint_path, allow_private_0600=True)
    except SGQ4Error as exc:
        if exc.code != "ERR_SYMLINK_OR_OPEN" or not os.path.isdir(checkpoint_path.parent):
            raise
    leaf = checkpoint_path.name
    require_ok(
        leaf not in ("", ".", "..") and "/" not in leaf and "\\" not in leaf,
        "ERR_PATH_LEAF",
        f"Invalid checkpoint leaf name: {leaf!r}",
    )
    resolved_parent = checkpoint_path.parent.resolve(strict=True)
    try:
        return read_regular_bytes(resolved_parent / leaf, allow_private_0600=True)
    except SGQ4Error as exc:
        if exc.code != "ERR_SYMLINK_OR_OPEN":
            raise
    # Fallback ONLY when Modal 9P/FUSE volume mount rejects O_DIRECTORY|O_NOFOLLOW on mount parent;
    # leaf file STILL strictly enforces O_NOFOLLOW + O_NONBLOCK + pre/post fstat S_ISREG!
    try:
        p_fd = os.open(str(resolved_parent), os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    except OSError as exc:
        raise SGQ4Error("ERR_SYMLINK_OR_OPEN", f"Failed opening resolved checkpoint dir: {exc}") from exc
    try:
        f_fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, dir_fd=p_fd)
    except OSError as exc:
        raise SGQ4Error("ERR_SYMLINK_OR_OPEN", f"Refused/failed O_NOFOLLOW leaf open on {leaf}: {exc}") from exc
    finally:
        os.close(p_fd)
    try:
        st_pre = os.fstat(f_fd)
        require_ok(stat.S_ISREG(st_pre.st_mode), "ERR_NOT_REGULAR_FILE", f"Checkpoint not regular file: {leaf}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(f_fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        st_post = os.fstat(f_fd)
        require_ok(stat.S_ISREG(st_post.st_mode), "ERR_NOT_REGULAR_FILE_POST", f"Post-read non-regular: {leaf}")
        return b"".join(chunks)
    finally:
        os.close(f_fd)


def load_stage0_progress_checkpoint(
    checkpoint_path: Path,
    *,
    expected_dataset_sha256: str,
    expected_fingerprint_sha256: str,
    compatible_fingerprints: set[str] | frozenset[str] | None = None,
    strict_tamper: bool = True,
) -> dict[str, Any] | None:
    """Load & cryptographically verify a resumable Stage-0 progress checkpoint (None if absent/stale)."""
    if (not checkpoint_path.exists()) and (not checkpoint_path.is_symlink()):
        return None
    raw = _read_checkpoint_bytes_mount_safe(checkpoint_path)
    doc = loads_strict_json(raw.decode("utf-8"))
    if type(doc) is not dict or doc.get("schema") != "sgq4_stage0_progress_checkpoint.v1":
        if strict_tamper:
            raise SGQ4Error("ERR_CHECKPOINT_SCHEMA", "Invalid Stage-0 progress checkpoint schema")
        return None
    payload_sha = doc.get("payload_sha256")
    core = {k: v for k, v in doc.items() if k != "payload_sha256"}
    recomputed = sha256_bytes(canonical_json_bytes(core))
    if type(payload_sha) is not str or payload_sha != recomputed:
        if strict_tamper:
            raise SGQ4Error("ERR_CHECKPOINT_TAMPERED", "Stage-0 progress checkpoint payload_sha256 mismatch")
        return None
    allowed_fps = {expected_fingerprint_sha256}
    if compatible_fingerprints:
        allowed_fps.update(str(x) for x in compatible_fingerprints)
    if (
        doc.get("dataset_summary_payload_sha256") != expected_dataset_sha256
        or doc.get("config_fingerprint_sha256") not in allowed_fps
    ):
        return None
    return doc


def _validate_resumed_passk_rows(
    initial_rows: list[dict[str, Any]],
    records: list[dict[str, Any]],
    *,
    k_attempts: int,
    use_leanchecker_fresh: bool,
) -> tuple[list[dict[str, Any]], int, int, int]:
    """Validate resumed Pass@k rows fail-closed against `records` order & measured `leanchecker_fresh_ok` counts."""
    require_ok(
        len(initial_rows) <= len(records),
        "ERR_RESUME_ROWS_LEN",
        f"Resumed rows ({len(initial_rows)}) exceed records ({len(records)})",
    )
    validated: list[dict[str, Any]] = []
    pass1_solved = 0
    passk_solved = 0
    axiom_violations = 0
    for idx, row in enumerate(initial_rows):
        rec = records[idx]
        expected_rid = str(rec.get("record_id", rec["theorem_name"]))
        require_ok(
            type(row) is dict and str(row.get("record_id")) == expected_rid,
            "ERR_RESUME_ROW_ORDER",
            f"Resumed row[{idx}] record_id mismatch: {row.get('record_id')!r} != {expected_rid!r}",
        )
        verdicts = row.get("attempt_verdicts")
        require_ok(
            type(verdicts) is list and len(verdicts) == k_attempts,
            "ERR_RESUME_ROW_ATTEMPTS",
            f"Resumed row[{idx}] expected {k_attempts} attempt_verdicts",
        )
        measured = 0
        for v in verdicts:
            require_ok(type(v) is dict, "ERR_RESUME_VERDICT_TYPE", "Invalid resumed attempt_verdict")
            v_ok = bool(v.get("verified") is True and (v.get("leanchecker_fresh_ok") is True if use_leanchecker_fresh else True))
            if v_ok:
                measured += 1
            if v.get("axiom_ok") is False and (
                v.get("lean_compile_ok") is True
                or v.get("error_code") in ("ERR_DISALLOWED_AXIOM", "ERR_FORBIDDEN_AXIOM")
            ):
                axiom_violations += 1
        require_ok(
            is_strict_int(row.get("solved_count")) and int(row["solved_count"]) == measured,
            "ERR_RESUME_COUNT_MISMATCH",
            f"Resumed row[{idx}] solved_count mismatch: {row.get('solved_count')!r} != {measured}",
        )
        p1_ok = bool(
            verdicts[0].get("verified") is True
            and (verdicts[0].get("leanchecker_fresh_ok") is True if use_leanchecker_fresh else True)
        )
        if p1_ok:
            pass1_solved += 1
        if measured >= 1:
            passk_solved += 1
        validated.append(dict(row))
    return validated, pass1_solved, passk_solved, axiom_violations


def run_stage0_baseline_eval_loop(
    records: list[dict[str, Any]],
    proposer_factory: Callable[[dict[str, Any], dict[str, Any]], Callable[[int, str, str], str]] | None = None,
    *,
    tji_jets: int = 4,
    use_costate_allocation: bool = True,
    base_turns_per_problem: int = 3,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
    batch_proposer_fn: Callable[[list[str]], list[str]] | None = None,
    verify_workers: int = 1,
    deadline_monotonic: float | None = None,
    prefix_cache: SharedOleanPrefixCache | None = None,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
    resume_state: dict[str, Any] | None = None,
    on_turn_complete: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    """Execute Stage-0 zero-shot + multi-turn repair evaluation with F1 TJI + F3 Co-State switches."""
    require_ok(len(records) > 0, "ERR_EVAL_EMPTY", "records must be non-empty")
    require_ok(
        proposer_factory is not None or batch_proposer_fn is not None,
        "ERR_PROPOSER_MISSING",
        "Either proposer_factory or batch_proposer_fn must be provided",
    )
    sensitivities = [max(1, min(64, len(r["statement_signature"]) // 8 + 1)) for r in records]
    total_budget = len(records) * base_turns_per_problem
    if use_costate_allocation:
        costate = allocate_costate_repair_turns(
            sensitivities,
            total_budget,
            min_turns_per_problem=1,
            max_turns_per_problem=min(6, max(base_turns_per_problem, 2)),
        )
        turn_allocs = list(costate["turns_per_problem"])
    else:
        costate = None
        turn_allocs = [base_turns_per_problem for _ in records]

    tji_specs = [
        build_tji_orthogonal_seed_prompts(
            rec["statement_signature"],
            rec["context_prefix"],
            num_jets=tji_jets,
        )
        for rec in records
    ]
    deadline_truncated = False

    if batch_proposer_fn is not None:
        max_alloc = max(turn_allocs)
        start_turn = 1
        if resume_state is not None and len(resume_state.get("histories", [])) == len(records):
            histories: list[list[dict[str, Any]]] = [list(h) for h in resume_state["histories"]]
            feedbacks: list[str] = [str(f) for f in resume_state["feedbacks"]]
            solved_turns: list[int | None] = [
                (int(s) if s is not None else None) for s in resume_state["solved_turns"]
            ]
            best_bps: list[int] = [int(b) for b in resume_state["best_bps"]]
            start_turn = max(1, int(resume_state.get("turns_completed", 0)) + 1)
        else:
            histories = [[] for _ in records]
            feedbacks = ["" for _ in records]
            solved_turns = [None for _ in records]
            best_bps = [0 for _ in records]

        turns_completed = start_turn - 1
        for turn in range(start_turn, max_alloc + 1):
            if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                deadline_truncated = True
                break
            active_idxs = [
                i for i, max_t in enumerate(turn_allocs)
                if solved_turns[i] is None and turn <= max_t
            ]
            if not active_idxs:
                turns_completed = max_alloc
                break
            prompts: list[str] = []
            for idx in active_idxs:
                spec = tji_specs[idx]
                jet = spec["prompts"][(turn - 1) % len(spec["prompts"])]
                p_txt = jet["prompt"]
                if feedbacks[idx]:
                    p_txt += f"\nPrevious Lean 4.36.0 compiler error:\n{feedbacks[idx][:800]}\nFix the proof:\n"
                prompts.append(p_txt)
            raw_cands = batch_proposer_fn(prompts)
            require_ok(
                len(raw_cands) == len(active_idxs),
                "ERR_BATCH_PROPOSER_LEN",
                f"batch_proposer_fn returned {len(raw_cands)} outputs for {len(active_idxs)} prompts",
            )
            verdicts, batch_dl_hit = _verify_candidates_batch_with_deadline(
                [(records[idx], cand) for idx, cand in zip(active_idxs, raw_cands, strict=True)],
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                verify_workers=verify_workers,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
                deadline_monotonic=deadline_monotonic,
            )
            for idx, cand, ver in zip(active_idxs, raw_cands, verdicts, strict=True):
                if ver["error_code"] == "ERR_BATCH_DEADLINE_EXCEEDED":
                    continue
                best_bps[idx] = max(best_bps[idx], int(ver["reward_bp"]))
                hist_entry: dict[str, Any] = {
                    "turn": turn,
                    "verified": ver["verified"],
                    "error_code": ver["error_code"],
                    "reward_bp": ver["reward_bp"],
                    "axioms_used": ver["axioms_used"],
                    "leanchecker_fresh_ok": ver["leanchecker_fresh_ok"],
                    "feedback_len": len(ver["compiler_feedback"]),
                }
                if ver["verified"] is True:
                    hist_entry["verified_proof"] = str(cand)
                    solved_turns[idx] = turn
                else:
                    feedbacks[idx] = ver["compiler_feedback"] or f"[{ver['error_code']}] {ver['error_detail']}"
                histories[idx].append(hist_entry)
            if batch_dl_hit:
                deadline_truncated = True
                if on_turn_complete is not None:
                    on_turn_complete(
                        {
                            "turns_completed": turns_completed,
                            "max_turns": max_alloc,
                            "histories": histories,
                            "feedbacks": feedbacks,
                            "solved_turns": solved_turns,
                            "best_bps": best_bps,
                            "deadline_truncated": True,
                        }
                    )
                break
            turns_completed = turn
            if on_turn_complete is not None:
                on_turn_complete(
                    {
                        "turns_completed": turns_completed,
                        "max_turns": max_alloc,
                        "histories": histories,
                        "feedbacks": feedbacks,
                        "solved_turns": solved_turns,
                        "best_bps": best_bps,
                        "deadline_truncated": False,
                    }
                )

        traces: list[dict[str, Any]] = []
        solved_zero_shot = 0
        solved_repair = 0
        for idx, (rec, max_t, tji_spec) in enumerate(zip(records, turn_allocs, tji_specs, strict=True)):
            st = solved_turns[idx]
            if st is not None:
                solved_repair += 1
                if st == 1:
                    solved_zero_shot += 1
            traces.append(
                {
                    "theorem_name": rec["theorem_name"],
                    "allocated_turns": max_t,
                    "turns_used": len(histories[idx]),
                    "solved": st is not None,
                    "solved_turn": st,
                    "best_reward_bp": best_bps[idx],
                    "tji_num_jets": tji_spec["num_jets"],
                    "tji_cover_radius": tji_spec["max_cover_radius"],
                    "history": histories[idx],
                }
            )
    else:
        assert_pf = proposer_factory
        traces = []
        solved_zero_shot = 0
        solved_repair = 0
        for rec, max_t, tji_spec in zip(records, turn_allocs, tji_specs, strict=True):
            if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic and len(traces) > 0:
                deadline_truncated = True
                break
            proposer = assert_pf(rec, tji_spec)  # type: ignore[misc]
            trace = run_multiturn_compiler_repair(
                rec,
                proposer,
                max_turns=max_t,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
            )
            if trace["solved"]:
                solved_repair += 1
                if trace["solved_turn"] == 1:
                    solved_zero_shot += 1
            traces.append(
                {
                    "theorem_name": trace["theorem_name"],
                    "allocated_turns": max_t,
                    "turns_used": trace["turns_used"],
                    "solved": trace["solved"],
                    "solved_turn": trace["solved_turn"],
                    "best_reward_bp": trace["best_reward_bp"],
                    "tji_num_jets": tji_spec["num_jets"],
                    "tji_cover_radius": tji_spec["max_cover_radius"],
                    "history": trace["history"],
                }
            )

    n = len(traces)
    return {
        "schema": "sgq4_stage0_eval_summary.v1",
        "evaluated_count": n,
        "deadline_truncated": deadline_truncated,
        "tji_jets": tji_jets,
        "use_costate_allocation": bool(use_costate_allocation),
        "costate_allocation": costate,
        "solved_zero_shot": solved_zero_shot,
        "solved_repair": solved_repair,
        "zero_shot_bp": (solved_zero_shot * REWARD_BP_MAX) // n,
        "repair_bp": (solved_repair * REWARD_BP_MAX) // n,
        "traces": traces,
    }


def run_pass_at_k_eval_loop(
    records: list[dict[str, Any]],
    proposer_factory: Callable[[dict[str, Any], dict[str, Any]], Callable[[int, str, str], str]] | None = None,
    *,
    k_attempts: int = STAGE0_PASSK_ATTEMPTS,
    tji_jets: int = 4,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
    batch_proposer_fn: Callable[[list[str]], list[str]] | None = None,
    verify_workers: int = 1,
    deadline_monotonic: float | None = None,
    batch_problems_per_chunk: int = STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
    prefix_cache: SharedOleanPrefixCache | None = None,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
    initial_rows: list[dict[str, Any]] | None = None,
    on_chunk_complete: Callable[[list[dict[str, Any]], int, int], None] | None = None,
) -> dict[str, Any]:
    """Execute real k-attempt Pass@k sampling + `verify_proof` verification (0 fabricated counts)."""
    require_ok(len(records) > 0, "ERR_PASSK_EMPTY", "records must be non-empty")
    require_ok(is_strict_int(k_attempts) and 1 <= k_attempts <= 16, "ERR_PASSK_K", f"k_attempts must be in [1, 16], got {k_attempts!r}")
    require_ok(
        proposer_factory is not None or batch_proposer_fn is not None,
        "ERR_PROPOSER_MISSING",
        "Either proposer_factory or batch_proposer_fn must be provided",
    )

    if initial_rows:
        rollout_rows, pass1_solved, passk_solved, axiom_violations = _validate_resumed_passk_rows(
            initial_rows,
            records,
            k_attempts=k_attempts,
            use_leanchecker_fresh=use_leanchecker_fresh,
        )
    else:
        rollout_rows = []
        pass1_solved = 0
        passk_solved = 0
        axiom_violations = 0
    deadline_truncated = False
    prefix_cache_hits = 0

    if batch_proposer_fn is not None:
        chunk_n = max(1, int(batch_problems_per_chunk))
        start_offset = len(rollout_rows)
        total_chunks = max(1, (len(records) + chunk_n - 1) // chunk_n)
        for chunk_idx_0, start in enumerate(range(start_offset, len(records), chunk_n)):
            if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic and len(rollout_rows) > 0:
                deadline_truncated = True
                break
            chunk_recs = records[start : start + chunk_n]
            prompts: list[str] = []
            meta: list[tuple[int, int]] = []
            for local_i, rec in enumerate(chunk_recs):
                tji_spec = build_tji_orthogonal_seed_prompts(
                    rec["statement_signature"],
                    rec["context_prefix"],
                    num_jets=tji_jets,
                )
                for attempt_idx in range(1, k_attempts + 1):
                    jet = tji_spec["prompts"][(attempt_idx - 1) % len(tji_spec["prompts"])]
                    prompts.append(jet["prompt"])
                    meta.append((local_i, attempt_idx))
            raw_cands = batch_proposer_fn(prompts)
            require_ok(
                len(raw_cands) == len(prompts),
                "ERR_BATCH_PROPOSER_LEN",
                f"batch_proposer_fn returned {len(raw_cands)} outputs for {len(prompts)} prompts",
            )
            verdicts, batch_dl_hit = _verify_candidates_batch_with_deadline(
                [(chunk_recs[local_i], cand) for (local_i, _att), cand in zip(meta, raw_cands, strict=True)],
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                verify_workers=verify_workers,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
                deadline_monotonic=deadline_monotonic,
            )
            by_local: list[list[tuple[int, str, dict[str, Any]]]] = [[] for _ in chunk_recs]
            for (local_i, att_idx), cand, ver in zip(meta, raw_cands, verdicts, strict=True):
                if ver.get("prefix_cache_hit") is True:
                    prefix_cache_hits += 1
                by_local[local_i].append((att_idx, cand, ver))

            for rec, triples in zip(chunk_recs, by_local, strict=True):
                has_dl_abort = any(v["error_code"] == "ERR_BATCH_DEADLINE_EXCEEDED" for _a, _c, v in triples)
                if has_dl_abort:
                    # P3-A/P3-B: Never persist unverified deadline-aborted rows or non-prefix gaps!
                    deadline_truncated = True
                    break
                attempt_verdicts: list[dict[str, Any]] = []
                verified_proofs: list[str] = []
                solved_count = 0
                for attempt_idx, cand, ver in triples:
                    if ver["lean_compile_ok"] is True and ver["axiom_ok"] is False:
                        axiom_violations += 1
                    is_verified = (
                        ver["verified"] is True
                        and (ver["leanchecker_fresh_ok"] is True if use_leanchecker_fresh else True)
                    )
                    if is_verified:
                        solved_count += 1
                        verified_proofs.append(cand)
                    attempt_verdicts.append(
                        {
                            "attempt": attempt_idx,
                            "verified": bool(ver["verified"]),
                            "error_code": str(ver["error_code"]),
                            "reward_bp": int(ver["reward_bp"]),
                            "lean_compile_ok": bool(ver["lean_compile_ok"]),
                            "axiom_ok": bool(ver["axiom_ok"]),
                            "leanchecker_fresh_ok": bool(ver["leanchecker_fresh_ok"]),
                            "axioms_used": list(ver["axioms_used"]),
                        }
                    )
                p1_ok = bool(
                    attempt_verdicts[0]["verified"] is True
                    and (attempt_verdicts[0]["leanchecker_fresh_ok"] is True if use_leanchecker_fresh else True)
                )
                if p1_ok:
                    pass1_solved += 1
                if solved_count >= 1:
                    passk_solved += 1
                rollout_rows.append(
                    {
                        "record_id": str(rec.get("record_id", rec["theorem_name"])),
                        "theorem_name": str(rec["theorem_name"]),
                        "qualified_name": str(rec.get("qualified_name", rec["theorem_name"])),
                        "statement_signature": str(rec["statement_signature"]),
                        "attempts": k_attempts,
                        "solved_count": solved_count,
                        "pass_at_1": p1_ok,
                        "pass_at_k": solved_count >= 1,
                        "verified_proofs": verified_proofs,
                        "attempt_verdicts": attempt_verdicts,
                    }
                )
            if on_chunk_complete is not None:
                done_chunks = min(total_chunks, (len(rollout_rows) + chunk_n - 1) // chunk_n)
                on_chunk_complete(rollout_rows, done_chunks, total_chunks)
            if batch_dl_hit:
                deadline_truncated = True
                break
    else:
        chunk_n = max(1, int(batch_problems_per_chunk))
        start_offset = len(rollout_rows)
        total_chunks = max(1, (len(records) + chunk_n - 1) // chunk_n)
        for rec in records[start_offset:]:
            if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic and len(rollout_rows) > 0:
                deadline_truncated = True
                break
            tji_spec = build_tji_orthogonal_seed_prompts(
                rec["statement_signature"],
                rec["context_prefix"],
                num_jets=tji_jets,
            )
            proposer = proposer_factory(rec, tji_spec)  # type: ignore[misc]
            attempt_verdicts = []
            verified_proofs = []
            solved_count = 0

            for attempt_idx in range(1, k_attempts + 1):
                cand = proposer(attempt_idx, rec["statement_signature"], "")
                ver = verify_proof(
                    context_prefix=rec["context_prefix"],
                    expected_statement_signature=rec["statement_signature"],
                    theorem_name=rec["theorem_name"],
                    qualified_name=rec.get("qualified_name"),
                    candidate_text=cand,
                    axiom_mode=axiom_mode,
                    submission_mode="auto",
                    unwrap_markdown=True,
                    use_leanchecker_fresh=use_leanchecker_fresh,
                    allow_shaped_partial=False,
                    lean_timeout_s=lean_timeout_s,
                    leanchecker_timeout_s=leanchecker_timeout_s,
                    prefix_cache=prefix_cache,
                )
                if ver.get("prefix_cache_hit") is True:
                    prefix_cache_hits += 1
                if ver["lean_compile_ok"] is True and ver["axiom_ok"] is False:
                    axiom_violations += 1
                is_verified = (
                    ver["verified"] is True
                    and (ver["leanchecker_fresh_ok"] is True if use_leanchecker_fresh else True)
                )
                if is_verified:
                    solved_count += 1
                    verified_proofs.append(cand)
                attempt_verdicts.append(
                    {
                        "attempt": attempt_idx,
                        "verified": bool(ver["verified"]),
                        "error_code": str(ver["error_code"]),
                        "reward_bp": int(ver["reward_bp"]),
                        "axiom_ok": bool(ver["axiom_ok"]),
                        "leanchecker_fresh_ok": bool(ver["leanchecker_fresh_ok"]),
                        "axioms_used": list(ver["axioms_used"]),
                    }
                )

            p1_ok = bool(
                attempt_verdicts[0]["verified"] is True
                and (attempt_verdicts[0]["leanchecker_fresh_ok"] is True if use_leanchecker_fresh else True)
            )
            if p1_ok:
                pass1_solved += 1
            if solved_count >= 1:
                passk_solved += 1

            rollout_rows.append(
                {
                    "record_id": str(rec.get("record_id", rec["theorem_name"])),
                    "theorem_name": str(rec["theorem_name"]),
                    "qualified_name": str(rec.get("qualified_name", rec["theorem_name"])),
                    "statement_signature": str(rec["statement_signature"]),
                    "attempts": k_attempts,
                    "solved_count": solved_count,
                    "pass_at_1": p1_ok,
                    "pass_at_k": solved_count >= 1,
                    "verified_proofs": verified_proofs,
                    "attempt_verdicts": attempt_verdicts,
                }
            )
            if on_chunk_complete is not None and (len(rollout_rows) % chunk_n == 0 or len(rollout_rows) == len(records)):
                done_chunks = min(total_chunks, (len(rollout_rows) + chunk_n - 1) // chunk_n)
                on_chunk_complete(rollout_rows, done_chunks, total_chunks)

    n = len(rollout_rows)
    return {
        "schema": "sgq4_verified_passk_rollouts.v1",
        "attempts_per_problem": k_attempts,
        "leanchecker_fresh_required": bool(use_leanchecker_fresh),
        "evaluated_count": n,
        "deadline_truncated": deadline_truncated,
        "prefix_cache_hits": prefix_cache_hits,
        "pass1_solved": pass1_solved,
        "passk_solved": passk_solved,
        "pass1_bp": (pass1_solved * REWARD_BP_MAX) // n if n > 0 else 0,
        "passk_bp": (passk_solved * REWARD_BP_MAX) // n if n > 0 else 0,
        "axiom_violations": axiom_violations,
        "records": rollout_rows,
    }


def build_stage0_rollout_receipt(
    *,
    dataset_summary_payload_sha256: str,
    train_pass8: dict[str, Any],
    test_pass8: dict[str, Any],
    test_repair: dict[str, Any],
) -> dict[str, Any]:
    """Assemble a self-hashed Stage-0 verified Pass@8 rollout & baseline receipt for Stage-1 consumption."""
    require_ok(
        type(dataset_summary_payload_sha256) is str and HEX64_RE.match(dataset_summary_payload_sha256) is not None,
        "ERR_STAGE0_ROLLOUTS_DS_SHA",
        "dataset_summary_payload_sha256 must be 64-hex SHA-256",
    )
    require_ok(
        train_pass8.get("attempts_per_problem") == STAGE0_PASSK_ATTEMPTS
        and test_pass8.get("attempts_per_problem") == STAGE0_PASSK_ATTEMPTS,
        "ERR_STAGE0_ROLLOUTS_ATTEMPTS",
        "Stage-0 rollout receipt requires attempts_per_problem == 8",
    )
    require_ok(
        train_pass8.get("leanchecker_fresh_required") is True
        and test_pass8.get("leanchecker_fresh_required") is True,
        "ERR_STAGE0_ROLLOUTS_NO_LEANCHECKER",
        "Stage-0 rollout receipt requires leanchecker_fresh_required=True",
    )
    test_records = list(test_pass8["records"])
    repair_traces = list(test_repair["traces"])
    require_ok(
        len(test_records) == len(repair_traces) and len(test_records) > 0,
        "ERR_STAGE0_TEST_BASELINE_LEN",
        "test_pass8 and test_repair must cover the exact same non-empty test_pure_init slice",
    )
    core: dict[str, Any] = {
        "schema": "sgq4_stage0_rollout_receipt.v1",
        "study_id": "EXP-SGQ4-V1",
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "leanchecker_fresh_required": True,
        "attempts_per_problem": STAGE0_PASSK_ATTEMPTS,
        "train_rollouts": list(train_pass8["records"]),
        "test_eval_baseline": {
            "evaluated_count": len(test_records),
            "record_ids": [str(r["record_id"]) for r in test_records],
            "theorem_names": [str(r["theorem_name"]) for r in test_records],
            "a0_pass8_solved": [bool(r["pass_at_k"]) for r in test_records],
            "a1_repair3_solved": [bool(t["solved"]) for t in repair_traces],
            "a0_pass1_bp": int(test_pass8["pass1_bp"]),
            "a0_pass8_bp": int(test_pass8["passk_bp"]),
            "a1_repair3_bp": int(test_repair["repair_bp"]),
            "axiom_violations": int(test_pass8["axiom_violations"]),
        },
    }
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out


def validate_stage0_rollout_receipt_doc(
    doc: dict[str, Any],
    *,
    expected_dataset_sha256: str = "",
    min_eval_problems: int = MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    allow_small_n_for_selftest: bool = False,
) -> dict[str, Any]:
    """Fail-closed validation of measured Stage-0 Pass@8 rollout counts & Lean verdicts (P0-2)."""
    require_ok(type(doc) is dict, "ERR_STAGE0_ROLLOUTS_SCHEMA", "Stage-0 rollout receipt must be a JSON dict")
    require_ok(doc.get("schema") == "sgq4_stage0_rollout_receipt.v1", "ERR_STAGE0_ROLLOUTS_SCHEMA", f"Unexpected schema: {doc.get('schema')!r}")
    require_ok(doc.get("study_id") == "EXP-SGQ4-V1", "ERR_STAGE0_ROLLOUTS_STUDY_ID", "study_id mismatch")
    require_ok(doc.get("leanchecker_fresh_required") is True, "ERR_STAGE0_ROLLOUTS_NO_LEANCHECKER", "Stage-0 rollouts must require leanchecker --fresh")
    require_ok(is_strict_int(doc.get("attempts_per_problem")) and doc["attempts_per_problem"] == STAGE0_PASSK_ATTEMPTS, "ERR_STAGE0_ROLLOUTS_ATTEMPTS", "Stage-0 rollouts must use attempts_per_problem == 8")

    payload_sha = doc.get("payload_sha256")
    require_ok(type(payload_sha) is str and HEX64_RE.match(payload_sha) is not None, "ERR_STAGE0_ROLLOUTS_PAYLOAD_SHA", "Missing/invalid payload_sha256")
    core = {k: v for k, v in doc.items() if k != "payload_sha256"}
    recomputed_sha = sha256_bytes(canonical_json_bytes(core))
    require_ok(recomputed_sha == payload_sha, "ERR_STAGE0_ROLLOUTS_PAYLOAD_SHA", f"Stage-0 rollout payload_sha256 mismatch: {payload_sha[:16]} != {recomputed_sha[:16]}")

    ds_sha = doc.get("dataset_summary_payload_sha256")
    require_ok(type(ds_sha) is str and HEX64_RE.match(ds_sha) is not None, "ERR_STAGE0_ROLLOUTS_DS_SHA", "Invalid dataset_summary_payload_sha256")
    if expected_dataset_sha256:
        require_ok(ds_sha == expected_dataset_sha256, "ERR_STAGE0_ROLLOUTS_DATASET_MISMATCH", "Stage-0 rollout dataset_summary_payload_sha256 does not match on-disk dataset_summary.json")

    train_rollouts = doc.get("train_rollouts")
    require_ok(type(train_rollouts) is list and len(train_rollouts) > 0, "ERR_STAGE0_ROLLOUTS_EMPTY", "Stage-0 train_rollouts must be a non-empty list")

    kept_count = 0
    for idx, row in enumerate(train_rollouts):
        require_ok(type(row) is dict, "ERR_STAGE0_ROLLOUTS_ROW", f"train_rollouts[{idx}] must be dict")
        att = row.get("attempts")
        sc = row.get("solved_count")
        require_ok(is_strict_int(att) and att == STAGE0_PASSK_ATTEMPTS, "ERR_STAGE0_ROLLOUTS_ATTEMPTS", f"train_rollouts[{idx}] attempts != 8")
        require_ok(is_strict_int(sc) and 0 <= sc <= att, "ERR_STAGE0_ROLLOUTS_SOLVED", f"train_rollouts[{idx}] solved_count out of range")
        verdicts = row.get("attempt_verdicts")
        require_ok(type(verdicts) is list and len(verdicts) == att, "ERR_STAGE0_ROLLOUTS_VERDICTS", f"train_rollouts[{idx}] must contain exactly 8 attempt_verdicts")
        measured_verified = 0
        for v_idx, v in enumerate(verdicts):
            require_ok(type(v) is dict, "ERR_STAGE0_ROLLOUTS_VERDICT_ITEM", f"train_rollouts[{idx}].attempt_verdicts[{v_idx}] must be dict")
            require_ok(type(v.get("verified")) is bool and type(v.get("leanchecker_fresh_ok")) is bool, "ERR_STAGE0_ROLLOUTS_VERDICT_BOOL", f"Invalid bool verdict at [{idx}][{v_idx}]")
            if v["verified"] is True and v["leanchecker_fresh_ok"] is True:
                measured_verified += 1
        require_ok(
            measured_verified == sc,
            "ERR_STAGE0_ROLLOUTS_COUNT_MISMATCH",
            f"train_rollouts[{idx}] solved_count={sc} != measured leanchecker-verified count={measured_verified} (fabricated counts forbidden)",
        )
        filt = filter_adaptive_difficulty(sc, att)
        if filt["keep_for_sft"]:
            vproofs = row.get("verified_proofs")
            require_ok(
                type(vproofs) is list and len(vproofs) >= 1 and all(type(p) is str and bool(p.strip()) for p in vproofs),
                "ERR_STAGE0_ROLLOUTS_NO_PROOF",
                f"train_rollouts[{idx}] kept by <=6/8 filter has no non-empty verified_proofs",
            )
            require_ok(
                type(row.get("statement_signature")) is str and bool(row["statement_signature"].strip()),
                "ERR_STAGE0_ROLLOUTS_NO_SIG",
                f"train_rollouts[{idx}] missing statement_signature",
            )
            kept_count += 1

    require_ok(kept_count > 0, "ERR_STAGE0_ROLLOUTS_NO_KEPT", "Stage-0 rollouts yielded 0 adaptive <=6/8 trajectories")

    tb = doc.get("test_eval_baseline")
    require_ok(type(tb) is dict, "ERR_STAGE0_TEST_BASELINE", "Missing test_eval_baseline dict")
    n_test = tb.get("evaluated_count")
    require_ok(is_strict_int(n_test) and n_test > 0, "ERR_STAGE0_TEST_BASELINE", "Invalid test_eval_baseline.evaluated_count")
    if not allow_small_n_for_selftest:
        require_ok(
            n_test >= min_eval_problems,
            "ERR_STAGE0_TEST_UNDERPOWERED",
            f"Stage-0 test_eval_baseline has n={n_test} < required min_eval_problems={min_eval_problems}",
        )
    rec_ids = tb.get("record_ids")
    a0_vec = tb.get("a0_pass8_solved")
    a1_vec = tb.get("a1_repair3_solved")
    require_ok(
        type(rec_ids) is list and type(a0_vec) is list and type(a1_vec) is list
        and len(rec_ids) == n_test and len(a0_vec) == n_test and len(a1_vec) == n_test,
        "ERR_STAGE0_TEST_BASELINE_LEN",
        "test_eval_baseline vectors must all have length evaluated_count",
    )
    require_ok(
        all(type(x) is bool for x in a0_vec) and all(type(x) is bool for x in a1_vec),
        "ERR_STAGE0_TEST_BASELINE_BOOL",
        "test_eval_baseline a0/a1 verdicts must be strict bools",
    )
    require_ok(is_strict_int(tb.get("axiom_violations")) and tb["axiom_violations"] == 0, "ERR_STAGE0_AXIOM_VIOLATIONS", "Stage-0 baseline has non-zero axiom violations")

    return {
        "rollout_receipt_verified": True,
        "payload_sha256": payload_sha,
        "dataset_summary_payload_sha256": ds_sha,
        "train_rollout_count": len(train_rollouts),
        "kept_adaptive_6_of_8_count": kept_count,
        "test_baseline_evaluated_count": n_test,
        "doc": doc,
    }


def load_and_validate_stage0_rollout_receipt(
    receipt_path: Path | None,
    *,
    expected_sha256: str = "",
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    min_eval_problems: int = MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    allow_small_n_for_selftest: bool = False,
) -> dict[str, Any]:
    """Load and cryptographically validate a Stage-0 verified Pass@8 rollout receipt from disk (P0-2)."""
    require_ok(receipt_path is not None and receipt_path.is_file(), "ERR_STAGE0_ROLLOUTS_MISSING", "Stage-1 SFT requires a verified Stage-0 Pass@8 rollout receipt (--stage0-rollouts-receipt)")
    if receipt_path is None:
        raise SGQ4Error("ERR_STAGE0_ROLLOUTS_MISSING", "Stage-1 SFT requires a verified Stage-0 Pass@8 rollout receipt")
    raw = read_regular_bytes(receipt_path, allow_private_0600=True)
    file_sha = sha256_bytes(raw)
    if expected_sha256:
        require_ok(
            HEX64_RE.match(expected_sha256) is not None and file_sha == expected_sha256,
            "ERR_STAGE0_ROLLOUTS_SHA_MISMATCH",
            f"Stage-0 rollout receipt SHA mismatch: expected={expected_sha256[:16]} actual={file_sha[:16]}",
        )
    doc = loads_strict_json(raw.decode("utf-8"))
    ds_sha = str(load_strict_json_file(dataset_summary_path)["payload_sha256"]) if dataset_summary_path is not None else ""
    res = validate_stage0_rollout_receipt_doc(
        doc,
        expected_dataset_sha256=ds_sha,
        min_eval_problems=min_eval_problems,
        allow_small_n_for_selftest=allow_small_n_for_selftest,
    )
    res["file_sha256"] = file_sha
    return res


def resolve_stage0_checkpoint_fingerprints(
    *,
    dataset_summary_payload_sha256: str,
    model_id: str,
    precision: str,
    tji_jets: int,
    k_attempts: int,
    base_turns_per_problem: int,
    use_costate_allocation: bool,
    test_records: list[dict[str, Any]],
    train_rollout_records: list[dict[str, Any]],
) -> tuple[str, set[str]]:
    """Compute current Stage-0 checkpoint fingerprint + PREREG-AMEND-001 Shot-1 compatible fingerprint (iff verifier SHA unchanged)."""
    test_ids = [str(r.get("record_id", r["theorem_name"])) for r in test_records]
    train_ids = [str(r.get("record_id", r["theorem_name"])) for r in train_rollout_records]
    verifier_file = STUDY_DIR / "sgq4_lean_verifier.py"
    runner_file = STUDY_DIR / "modal_sgq4_stage01.py"
    verifier_sha = sha256_bytes(read_regular_bytes(verifier_file, allow_private_0600=True)) if verifier_file.is_file() else ""
    runner_sha = sha256_bytes(read_regular_bytes(runner_file, allow_private_0600=True)) if runner_file.is_file() else ""
    config_fp = compute_stage0_checkpoint_fingerprint(
        dataset_summary_payload_sha256=dataset_summary_payload_sha256,
        model_id=model_id,
        precision=precision,
        tji_jets=tji_jets,
        k_attempts=k_attempts,
        base_turns_per_problem=base_turns_per_problem,
        use_costate_allocation=use_costate_allocation,
        test_record_ids=test_ids,
        train_record_ids=train_ids,
        verifier_sha256=verifier_sha,
        runner_sha256=runner_sha,
    )
    compat_fps: set[str] = {config_fp}
    if PREREG_AMENDMENT_001_PATH.is_file():
        try:
            _am_doc = load_strict_json_file(PREREG_AMENDMENT_001_PATH)
            _p_run = str(_am_doc.get("prior_shot1_runner_sha256", ""))
            _p_ver = str(_am_doc.get("prior_shot1_verifier_sha256", ""))
            if (
                HEX64_RE.match(_p_run) is not None
                and HEX64_RE.match(_p_ver) is not None
                and verifier_sha == _p_ver
            ):
                compat_fps.add(
                    compute_stage0_checkpoint_fingerprint(
                        dataset_summary_payload_sha256=dataset_summary_payload_sha256,
                        model_id=model_id,
                        precision=precision,
                        tji_jets=tji_jets,
                        k_attempts=k_attempts,
                        base_turns_per_problem=base_turns_per_problem,
                        use_costate_allocation=use_costate_allocation,
                        test_record_ids=test_ids,
                        train_record_ids=train_ids,
                        verifier_sha256=verifier_sha,
                        runner_sha256=_p_run,
                    )
                )
        except SGQ4Error:
            pass
    return config_fp, compat_fps


def execute_stage0_eval_with_checkpoints(
    *,
    dataset_summary_payload_sha256: str,
    model_id: str,
    precision: str,
    test_records: list[dict[str, Any]],
    train_rollout_records: list[dict[str, Any]],
    tji_jets: int,
    use_costate_allocation: bool,
    base_turns_per_problem: int,
    k_attempts: int = STAGE0_PASSK_ATTEMPTS,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
    batch_proposer_fn: Callable[[list[str]], list[str]] | None = None,
    proposer_factory: Callable[[dict[str, Any], dict[str, Any]], Callable[[int, str, str], str]] | None = None,
    verify_workers: int = 1,
    batch_problems_per_chunk: int = STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
    lean_timeout_s: float = STAGE0_LEAN_TIMEOUT_S,
    leanchecker_timeout_s: float = STAGE0_LEANCHECKER_TIMEOUT_S,
    deadline_monotonic: float | None = None,
    checkpoint_dir: Path | None = None,
    commit_fn: Callable[[], None] | None = None,
    nvml_snapshot_fn: Callable[[], dict[str, Any]] | None = None,
    get_total_tokens_fn: Callable[[], int] | None = None,
    set_total_tokens_fn: Callable[[int], None] | None = None,
    verbose: bool = False,
) -> dict[str, Any]:
    """Orchestrate Stage-0 Pass@8 + Repair + Train<=6/8 with RO `.olean` cache & per-chunk checkpoints."""
    t_start = time.monotonic()
    config_fp, compat_fps = resolve_stage0_checkpoint_fingerprints(
        dataset_summary_payload_sha256=dataset_summary_payload_sha256,
        model_id=model_id,
        precision=precision,
        tji_jets=tji_jets,
        k_attempts=k_attempts,
        base_turns_per_problem=base_turns_per_problem,
        use_costate_allocation=use_costate_allocation,
        test_records=test_records,
        train_rollout_records=train_rollout_records,
    )

    ckpt_path = (checkpoint_dir / "stage0_progress_checkpoint.json") if checkpoint_dir is not None else None
    resumed_doc: dict[str, Any] | None = None
    if ckpt_path is not None:
        resumed_doc = load_stage0_progress_checkpoint(
            ckpt_path,
            expected_dataset_sha256=dataset_summary_payload_sha256,
            expected_fingerprint_sha256=config_fp,
            compatible_fingerprints=compat_fps,
            strict_tamper=True,
        )

    resumed_from_checkpoint = resumed_doc is not None
    state_test_rows: list[dict[str, Any]] = list(resumed_doc.get("test_pass8_rows", [])) if resumed_doc is not None else []
    state_train_rows: list[dict[str, Any]] = list(resumed_doc.get("train_pass8_rows", [])) if resumed_doc is not None else []
    state_repair: dict[str, Any] | None = (
        dict(resumed_doc["stage_repair_state"])
        if (resumed_doc is not None and type(resumed_doc.get("stage_repair_state")) is dict)
        else None
    )
    if resumed_doc is not None and set_total_tokens_fn is not None:
        prior_toks = resumed_doc.get("total_gen_tokens", 0)
        if is_strict_int(prior_toks) and prior_toks > 0:
            set_total_tokens_fn(int(prior_toks))

    checkpoint_commits_count = 0

    def _flush_ckpt(phase: str, *, extra_meta: dict[str, Any] | None = None) -> None:
        nonlocal checkpoint_commits_count
        if ckpt_path is None:
            return
        cur_toks = int(get_total_tokens_fn()) if get_total_tokens_fn is not None else 0
        nvml_snap = nvml_snapshot_fn() if nvml_snapshot_fn is not None else None
        payload: dict[str, Any] = {
            "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
            "config_fingerprint_sha256": config_fp,
            "phase": phase,
            "test_pass8_completed_count": len(state_test_rows),
            "test_pass8_total_count": len(test_records),
            "test_pass8_rows": state_test_rows,
            "train_pass8_completed_count": len(state_train_rows),
            "train_pass8_total_count": len(train_rollout_records),
            "train_pass8_rows": state_train_rows,
            "stage_repair_state": state_repair,
            "total_gen_tokens": cur_toks,
            "nvml_snapshot": nvml_snap,
        }
        if extra_meta:
            payload["meta"] = extra_meta
        save_stage0_progress_checkpoint(ckpt_path, payload, commit_fn=commit_fn)
        checkpoint_commits_count += 1

    with SharedOleanPrefixCache(axiom_mode=axiom_mode) as prefix_cache:
        # P2-3: Only precompile `.olean` prefixes for remaining uncompleted records on resume!
        rem_test_recs = list(test_records[len(state_test_rows) :])
        rem_train_recs = list(train_rollout_records[len(state_train_rows) :])
        rem_repair_recs: list[dict[str, Any]] = []
        if state_repair is None:
            rem_repair_recs = list(test_records)
        else:
            rep_done = int(state_repair.get("turns_completed", 0))
            rep_max = int(state_repair.get("max_turns", base_turns_per_problem))
            if rep_done < rep_max:
                rep_solved = list(state_repair.get("solved_turns", []))
                for idx, rec in enumerate(test_records):
                    if idx >= len(rep_solved) or rep_solved[idx] is None:
                        rem_repair_recs.append(rec)
        cache_target_recs = rem_test_recs + rem_train_recs + rem_repair_recs
        prefix_cache_stats = prefix_cache.build_from_records(
            cache_target_recs,
            workers=verify_workers,
            lean_timeout_s=max(20.0, float(lean_timeout_s)),
            deadline_monotonic=deadline_monotonic,
        )
        if verbose:
            print(
                f"[SGQ4][olean_cache] built {prefix_cache_stats['compiled_ok']}/{prefix_cache_stats['eligible_prefixes']} "
                f"(chained={prefix_cache_stats['compiled_chained']}, skipped={prefix_cache_stats['skipped_ineligible']}, "
                f"wall={prefix_cache_stats['build_wall_s']}s, ro={prefix_cache_stats['sealed_readonly']})",
                flush=True,
            )

        def _on_test_chunk(rows: list[dict[str, Any]], done_c: int, tot_c: int) -> None:
            nonlocal state_test_rows
            state_test_rows = list(rows)
            _flush_ckpt("test_pass8", extra_meta={"chunk": done_c, "total_chunks": tot_c})
            if verbose:
                p1 = sum(1 for r in rows if r["pass_at_1"])
                pk = sum(1 for r in rows if r["pass_at_k"])
                print(
                    f"[SGQ4][test_pass8] chunk {done_c}/{tot_c}: n={len(rows)}/{len(test_records)} "
                    f"p1={p1} p8={pk} elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )

        test_pass8 = run_pass_at_k_eval_loop(
            test_records,
            proposer_factory,
            k_attempts=k_attempts,
            tji_jets=tji_jets,
            axiom_mode=axiom_mode,
            use_leanchecker_fresh=use_leanchecker_fresh,
            batch_proposer_fn=batch_proposer_fn,
            verify_workers=verify_workers,
            deadline_monotonic=deadline_monotonic,
            batch_problems_per_chunk=batch_problems_per_chunk,
            prefix_cache=prefix_cache,
            lean_timeout_s=lean_timeout_s,
            leanchecker_timeout_s=leanchecker_timeout_s,
            initial_rows=state_test_rows if state_test_rows else None,
            on_chunk_complete=_on_test_chunk,
        )
        state_test_rows = list(test_pass8["records"])

        def _on_train_chunk(rows: list[dict[str, Any]], done_c: int, tot_c: int) -> None:
            nonlocal state_train_rows
            state_train_rows = list(rows)
            _flush_ckpt("train_pass8", extra_meta={"chunk": done_c, "total_chunks": tot_c})
            if verbose:
                kept = sum(1 for r in rows if 1 <= int(r["solved_count"]) <= 6)
                print(
                    f"[SGQ4][train_pass8] chunk {done_c}/{tot_c}: n={len(rows)}/{len(train_rollout_records)} "
                    f"kept_6_of_8={kept} elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )

        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic and not state_train_rows:
            train_pass8: dict[str, Any] = {
                "schema": "sgq4_verified_passk_rollouts.v1",
                "attempts_per_problem": k_attempts,
                "leanchecker_fresh_required": bool(use_leanchecker_fresh),
                "evaluated_count": 0,
                "deadline_truncated": True,
                "prefix_cache_hits": 0,
                "pass1_solved": 0,
                "passk_solved": 0,
                "pass1_bp": 0,
                "passk_bp": 0,
                "axiom_violations": 0,
                "records": [],
            }
        else:
            train_pass8 = run_pass_at_k_eval_loop(
                train_rollout_records,
                proposer_factory,
                k_attempts=k_attempts,
                tji_jets=tji_jets,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                batch_proposer_fn=batch_proposer_fn,
                verify_workers=verify_workers,
                deadline_monotonic=deadline_monotonic,
                batch_problems_per_chunk=batch_problems_per_chunk,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
                initial_rows=state_train_rows if state_train_rows else None,
                on_chunk_complete=_on_train_chunk,
            )
        state_train_rows = list(train_pass8["records"])

        aligned_test_records = test_records[: len(test_pass8["records"])]

        def _on_repair_turn(turn_st: dict[str, Any]) -> None:
            nonlocal state_repair
            state_repair = dict(turn_st)
            _flush_ckpt(
                "stage_repair",
                extra_meta={
                    "turns_completed": int(turn_st["turns_completed"]),
                    "max_turns": int(turn_st["max_turns"]),
                },
            )
            if verbose:
                solved_now = sum(1 for x in turn_st["solved_turns"] if x is not None)
                print(
                    f"[SGQ4][stage_repair] turn {turn_st['turns_completed']}/{turn_st['max_turns']}: "
                    f"solved={solved_now}/{len(aligned_test_records)} elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )

        if not aligned_test_records:
            stage_repair: dict[str, Any] = {
                "schema": "sgq4_stage0_eval_summary.v1",
                "evaluated_count": 0,
                "deadline_truncated": True,
                "tji_jets": tji_jets,
                "use_costate_allocation": bool(use_costate_allocation),
                "costate_allocation": None,
                "solved_zero_shot": 0,
                "solved_repair": 0,
                "zero_shot_bp": 0,
                "repair_bp": 0,
                "traces": [],
            }
        else:
            stage_repair = run_stage0_baseline_eval_loop(
                aligned_test_records,
                proposer_factory,
                tji_jets=tji_jets,
                use_costate_allocation=use_costate_allocation,
                base_turns_per_problem=base_turns_per_problem,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                batch_proposer_fn=batch_proposer_fn,
                verify_workers=verify_workers,
                deadline_monotonic=deadline_monotonic,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
                resume_state=state_repair,
                on_turn_complete=_on_repair_turn,
            )

        _flush_ckpt(
            "complete"
            if not (
                test_pass8.get("deadline_truncated")
                or train_pass8.get("deadline_truncated")
                or stage_repair.get("deadline_truncated")
            )
            else "deadline_truncated"
        )

    any_truncated = bool(
        test_pass8.get("deadline_truncated")
        or train_pass8.get("deadline_truncated")
        or stage_repair.get("deadline_truncated")
        or len(test_pass8["records"]) < len(test_records)
        or len(train_pass8["records"]) < len(train_rollout_records)
    )
    kept_6_of_8_count = sum(1 for r in train_pass8["records"] if 1 <= int(r["solved_count"]) <= 6)
    s0_rcpt: dict[str, Any] | None = None
    rcpt_validated = False
    rcpt_validation_error: str | None = None
    if (
        use_leanchecker_fresh
        and (not any_truncated)
        and len(test_pass8["records"]) == len(test_records)
        and len(train_pass8["records"]) == len(train_rollout_records)
        and len(stage_repair["traces"]) == len(test_pass8["records"])
    ):
        s0_rcpt = build_stage0_rollout_receipt(
            dataset_summary_payload_sha256=dataset_summary_payload_sha256,
            train_pass8=train_pass8,
            test_pass8=test_pass8,
            test_repair=stage_repair,
        )
        try:
            validate_stage0_rollout_receipt_doc(
                s0_rcpt,
                expected_dataset_sha256=dataset_summary_payload_sha256,
                min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
            )
            rcpt_validated = True
        except SGQ4Error as vexc:
            rcpt_validation_error = f"[{vexc.code}] {vexc.message}"
    elif not use_leanchecker_fresh:
        rcpt_validation_error = "[ERR_STAGE0_ROLLOUTS_NO_LEANCHECKER] Stage-0 rollout receipt requires leanchecker_fresh_required=True"
    else:
        rcpt_validation_error = "[ERR_STAGE0_DEADLINE_TRUNCATED] Partial/truncated Stage-0 run withheld from stage0_verified_pass8_rollouts.json (prevents A1 repair undercounting / KG-SGQ4-3 lift inflation); progress committed to stage0_progress_checkpoint.json"

    return {
        "test_pass8": test_pass8,
        "train_pass8": train_pass8,
        "stage_repair": stage_repair,
        "s0_rcpt": s0_rcpt,
        "rcpt_validated": rcpt_validated,
        "rcpt_validation_error": rcpt_validation_error,
        "kept_6_of_8_count": kept_6_of_8_count,
        "prefix_cache_stats": prefix_cache_stats,
        "checkpoint_commits_count": checkpoint_commits_count,
        "resumed_from_checkpoint": resumed_from_checkpoint,
        "config_fingerprint_sha256": config_fp,
    }


def evaluate_kg_sgq4_3_lift(
    *,
    a0_pass8_solved: list[bool],
    a1_repair3_solved: list[bool],
    a3_pass8_solved: list[bool],
    axiom_violations: int,
    dataset_summary_payload_sha256: str,
    stage0_rollouts_sha256: str,
    checkpoint_sha256: str,
    leanchecker_fresh_required: bool = True,
    prereg: dict[str, Any] | None = None,
    seed: int = 20261206,
    n_bootstrap: int = 2000,
    min_eval_problems: int = MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    allow_small_n_for_selftest: bool = False,
    rejected_disallowed_axiom_attempts: int | None = None,
    steps_planned: int | None = None,
    steps_completed: int | None = None,
    stopped_on_wall_budget: bool | None = None,
    stopped_on_oom: bool | None = None,
) -> dict[str, Any]:
    """Compute Stage-1 KG-SGQ4-3 Pass@8 lift vs A0/A1 with deterministic paired bootstrap CI (P1-4)."""
    require_ok(
        type(a0_pass8_solved) is list and type(a1_repair3_solved) is list and type(a3_pass8_solved) is list,
        "ERR_STAGE1_EVAL_LISTS",
        "A0/A1/A3 verdict vectors must be lists",
    )
    n = len(a3_pass8_solved)
    require_ok(
        n > 0 and len(a0_pass8_solved) == n and len(a1_repair3_solved) == n,
        "ERR_STAGE1_EVAL_LEN",
        f"Mismatched A0/A1/A3 eval vector lengths: {len(a0_pass8_solved)}/{len(a1_repair3_solved)}/{n}",
    )
    if not allow_small_n_for_selftest:
        require_ok(
            n >= min_eval_problems,
            "ERR_STAGE1_UNDERPOWERED",
            f"KG-SGQ4-3 evaluation requires n >= {min_eval_problems} problems, got n={n}",
        )
    require_ok(
        all(type(x) is bool for x in a0_pass8_solved)
        and all(type(x) is bool for x in a1_repair3_solved)
        and all(type(x) is bool for x in a3_pass8_solved),
        "ERR_STAGE1_EVAL_BOOL",
        "A0/A1/A3 verdict entries must be strict bools",
    )
    require_ok(is_strict_int(axiom_violations) and axiom_violations >= 0, "ERR_STAGE1_AXIOM_CNT", "Invalid axiom_violations count")
    require_ok(HEX64_RE.match(dataset_summary_payload_sha256) is not None, "ERR_STAGE1_DS_SHA", "Invalid dataset_summary_payload_sha256")
    require_ok(HEX64_RE.match(stage0_rollouts_sha256) is not None, "ERR_STAGE1_S0_SHA", "Invalid stage0_rollouts_sha256")
    require_ok(HEX64_RE.match(checkpoint_sha256) is not None, "ERR_STAGE1_CKPT_SHA", "Invalid checkpoint_sha256")
    require_ok(is_strict_int(n_bootstrap) and 200 <= n_bootstrap <= 20000, "ERR_STAGE1_NBOOT", "n_bootstrap out of range")

    prereg_doc = load_strict_json_file(PREREG_PATH) if prereg is None else prereg
    th = prereg_doc["thresholds"]
    min_lift_a0 = float(th["stage1_min_pass8_lift_over_base_zero_pp"])
    min_lift_a1 = float(th["stage1_min_pass8_lift_over_base_repair3_pp"])

    a0_hits = sum(1 for x in a0_pass8_solved if x)
    a1_hits = sum(1 for x in a1_repair3_solved if x)
    a3_hits = sum(1 for x in a3_pass8_solved if x)
    p_a0 = 100.0 * float(a0_hits) / float(n)
    p_a1 = 100.0 * float(a1_hits) / float(n)
    p_a3 = 100.0 * float(a3_hits) / float(n)
    lift_a0 = p_a3 - p_a0
    lift_a1 = p_a3 - p_a1

    # Seeded deterministic paired bootstrap 95% CI over problem indices
    diff_a0 = [int(a3_pass8_solved[i]) - int(a0_pass8_solved[i]) for i in range(n)]
    diff_a1 = [int(a3_pass8_solved[i]) - int(a1_repair3_solved[i]) for i in range(n)]
    rng = random.Random(int(seed))
    boot_a0: list[float] = []
    boot_a1: list[float] = []
    scale = 100.0 / float(n)
    for _ in range(n_bootstrap):
        s0 = 0
        s1 = 0
        for _j in range(n):
            idx = rng.randrange(n)
            s0 += diff_a0[idx]
            s1 += diff_a1[idx]
        boot_a0.append(s0 * scale)
        boot_a1.append(s1 * scale)
    boot_a0.sort()
    boot_a1.sort()
    lo_idx = int(0.025 * (n_bootstrap - 1))
    hi_idx = int(0.975 * (n_bootstrap - 1))

    powered_ok = n >= MIN_STAGE1_LIFT_EVAL_PROBLEMS
    protocol_checked = (
        steps_planned is not None
        or steps_completed is not None
        or stopped_on_wall_budget is not None
        or stopped_on_oom is not None
    )
    protocol_complete = True
    if protocol_checked:
        protocol_complete = (
            is_strict_int(steps_planned)
            and is_strict_int(steps_completed)
            and int(steps_planned) >= 1
            and int(steps_completed) == int(steps_planned)
            and stopped_on_wall_budget is False
            and stopped_on_oom is False
        )
    passed = (
        (powered_ok or allow_small_n_for_selftest)
        and (leanchecker_fresh_required is True)
        and (axiom_violations == 0)
        and (protocol_complete is True)
        and (lift_a0 >= min_lift_a0 - 1e-9)
        and (lift_a1 >= min_lift_a1 - 1e-9)
    )

    core: dict[str, Any] = {
        "schema": "sgq4_stage1_lift_receipt.v1",
        "study_id": "EXP-SGQ4-V1",
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "stage0_rollouts_sha256": stage0_rollouts_sha256,
        "checkpoint_sha256": checkpoint_sha256,
        "leanchecker_fresh_required": bool(leanchecker_fresh_required),
        "evaluated_count": n,
        "powered_n_ge_200": powered_ok,
        "bootstrap_seed": int(seed),
        "bootstrap_replicates": int(n_bootstrap),
        "a0_pass8_solved": a0_hits,
        "a1_repair3_solved": a1_hits,
        "a3_pass8_solved": a3_hits,
        "pass8_a0_pp": round(p_a0, 4),
        "pass8_a1_pp": round(p_a1, 4),
        "pass8_a3_pp": round(p_a3, 4),
        "lift_vs_a0_pp": round(lift_a0, 4),
        "lift_vs_a1_pp": round(lift_a1, 4),
        "lift_vs_a0_ci95_pp": [round(boot_a0[lo_idx], 4), round(boot_a0[hi_idx], 4)],
        "lift_vs_a1_ci95_pp": [round(boot_a1[lo_idx], 4), round(boot_a1[hi_idx], 4)],
        "min_lift_vs_a0_pp": min_lift_a0,
        "min_lift_vs_a1_pp": min_lift_a1,
        "axiom_violations": int(axiom_violations),
        "kg_sgq4_3_passed": bool(passed),
    }
    if rejected_disallowed_axiom_attempts is not None:
        core["rejected_disallowed_axiom_attempts"] = int(rejected_disallowed_axiom_attempts)
    if protocol_checked:
        core["steps_planned"] = int(steps_planned) if is_strict_int(steps_planned) else 0
        core["steps_completed"] = int(steps_completed) if is_strict_int(steps_completed) else 0
        core["stopped_on_wall_budget"] = bool(stopped_on_wall_budget)
        core["stopped_on_oom"] = bool(stopped_on_oom)
        core["protocol_complete"] = bool(protocol_complete)
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out


def verify_stage1_lift_receipt(
    receipt_path: Path | None,
    *,
    expected_sha256: str = "",
    dataset_summary_path: Path = DATASET_SUMMARY_PATH,
    prereg_path: Path = PREREG_PATH,
) -> dict[str, Any]:
    """Cryptographically verify a Stage-1 KG-SGQ4-3 lift receipt before Stage-2/3 gating (P1-5)."""
    require_ok(
        receipt_path is not None and receipt_path.is_file(),
        "ERR_STAGE1_LIFT_RECEIPT_MISSING",
        "Stage-2/3 strictly require a verified Stage-1 KG-SGQ4-3 lift receipt (--stage1-lift-receipt)",
    )
    if receipt_path is None:
        raise SGQ4Error("ERR_STAGE1_LIFT_RECEIPT_MISSING", "Missing Stage-1 lift receipt")
    raw = read_regular_bytes(receipt_path, allow_private_0600=True)
    file_sha = sha256_bytes(raw)
    if expected_sha256:
        require_ok(
            HEX64_RE.match(expected_sha256) is not None and file_sha == expected_sha256,
            "ERR_STAGE1_LIFT_SHA_MISMATCH",
            f"Stage-1 lift receipt SHA mismatch: expected={expected_sha256[:16]} actual={file_sha[:16]}",
        )
    doc = loads_strict_json(raw.decode("utf-8"))
    require_ok(type(doc) is dict and doc.get("schema") == "sgq4_stage1_lift_receipt.v1", "ERR_STAGE1_LIFT_RECEIPT_INVALID", "Invalid Stage-1 lift receipt schema")
    require_ok(doc.get("study_id") == "EXP-SGQ4-V1", "ERR_STAGE1_LIFT_RECEIPT_INVALID", "Stage-1 lift receipt study_id mismatch")
    payload_sha = doc.get("payload_sha256")
    require_ok(type(payload_sha) is str and HEX64_RE.match(payload_sha) is not None, "ERR_STAGE1_LIFT_RECEIPT_INVALID", "Invalid payload_sha256")
    core = {k: v for k, v in doc.items() if k != "payload_sha256"}
    require_ok(sha256_bytes(canonical_json_bytes(core)) == payload_sha, "ERR_STAGE1_LIFT_RECEIPT_INVALID", "Stage-1 lift receipt payload_sha256 mismatch")

    ds_sha = str(load_strict_json_file(dataset_summary_path)["payload_sha256"])
    require_ok(doc.get("dataset_summary_payload_sha256") == ds_sha, "ERR_STAGE1_LIFT_DATASET_MISMATCH", "Stage-1 lift receipt dataset_summary_payload_sha256 mismatch")
    require_ok(type(doc.get("checkpoint_sha256")) is str and HEX64_RE.match(doc["checkpoint_sha256"]) is not None, "ERR_STAGE1_CKPT_SHA", "Invalid Stage-1 checkpoint_sha256")
    require_ok(doc.get("leanchecker_fresh_required") is True, "ERR_STAGE1_NO_LEANCHECKER", "Stage-1 lift receipt requires leanchecker_fresh_required=True")
    require_ok(is_strict_int(doc.get("evaluated_count")) and doc["evaluated_count"] >= MIN_STAGE1_LIFT_EVAL_PROBLEMS, "ERR_STAGE1_UNDERPOWERED", f"Stage-1 lift receipt requires evaluated_count >= {MIN_STAGE1_LIFT_EVAL_PROBLEMS}")
    require_ok(is_strict_int(doc.get("axiom_violations")) and doc["axiom_violations"] == 0, "ERR_STAGE1_AXIOM_VIOLATIONS", "Stage-1 lift receipt has non-zero axiom violations")
    if "protocol_complete" in doc or "steps_planned" in doc:
        require_ok(
            doc.get("protocol_complete") is True
            and doc.get("stopped_on_wall_budget") is False
            and doc.get("stopped_on_oom") is False
            and is_strict_int(doc.get("steps_planned"))
            and is_strict_int(doc.get("steps_completed"))
            and int(doc["steps_completed"]) == int(doc["steps_planned"]),
            "ERR_STAGE1_PROTOCOL_INCOMPLETE",
            "Stage-1 lift receipt indicates incomplete or aborted training protocol",
        )

    prereg = load_strict_json_file(prereg_path)
    min_a0 = float(prereg["thresholds"]["stage1_min_pass8_lift_over_base_zero_pp"])
    min_a1 = float(prereg["thresholds"]["stage1_min_pass8_lift_over_base_repair3_pp"])
    lift_a0 = doc.get("lift_vs_a0_pp")
    lift_a1 = doc.get("lift_vs_a1_pp")
    require_ok(
        is_strict_finite_number(lift_a0) and is_strict_finite_number(lift_a1),
        "ERR_STAGE1_LIFT_RECEIPT_INVALID",
        "Non-finite lift_vs_a0_pp / lift_vs_a1_pp",
    )
    require_ok(
        doc.get("kg_sgq4_3_passed") is True
        and float(lift_a0) >= min_a0 - 1e-9
        and float(lift_a1) >= min_a1 - 1e-9,
        "ERR_STAGE1_KG_SGQ4_3_FAILED",
        f"Stage-1 lift receipt failed KG-SGQ4-3 (lift_vs_a0={lift_a0}pp < {min_a0}pp or lift_vs_a1={lift_a1}pp < {min_a1}pp)",
    )
    return {
        "stage1_lift_verified": True,
        "file_sha256": file_sha,
        "payload_sha256": payload_sha,
        "checkpoint_sha256": str(doc["checkpoint_sha256"]),
        "evaluated_count": int(doc["evaluated_count"]),
        "lift_vs_a0_pp": float(lift_a0),
        "lift_vs_a1_pp": float(lift_a1),
    }


# ---------------------------------------------------------------------------
# Real Stage-1 PyTorch Router-Aware CPU-PLE-Frozen MoE LoRA + Dual-Gram G_dual
# ---------------------------------------------------------------------------


def _is_cpu_offload_module_name(mod_name: str) -> bool:
    """Return True if a module belongs to CPU-offloaded PLE table or vision encoder."""
    return (
        mod_name == "model.visual"
        or mod_name.startswith("model.visual.")
        or mod_name == "visual"
        or mod_name.startswith("visual.")
        or mod_name.endswith(".ple_embedding")
        or ".ple_embedding." in mod_name
        or mod_name == "ple_embedding"
        or mod_name.startswith("ple_embedding.")
    )


def verify_device_map_coverage(model: Any, device_map: dict[str, str]) -> dict[str, Any]:
    """Verify every parameter of `model` is covered by `device_map` with PLE & visual pinned on CPU (P1-2)."""
    require_ok(type(device_map) is dict and len(device_map) > 0, "ERR_DEVICE_MAP_EMPTY", "device_map must be non-empty")
    named_mods = dict(model.named_modules())
    unknown_keys = [k for k in device_map if k not in named_mods]
    require_ok(len(unknown_keys) == 0, "ERR_DEVICE_MAP_UNKNOWN_KEY", f"device_map contains nonexistent modules: {unknown_keys[:4]}")

    # Match each parameter to its longest covering module prefix in device_map
    sorted_keys = sorted(device_map.keys(), key=len, reverse=True)
    uncovered: list[str] = []
    ple_non_cpu: list[str] = []
    visual_non_cpu: list[str] = []
    total_params = 0
    cpu_params = 0
    gpu_params = 0

    for pname, _p in model.named_parameters():
        total_params += 1
        assigned: str | None = None
        for k in sorted_keys:
            if k == "" or pname == k or pname.startswith(k + "."):
                assigned = str(device_map[k])
                break
        if assigned is None:
            uncovered.append(pname)
            continue
        if assigned == "cpu":
            cpu_params += 1
        else:
            gpu_params += 1
        if (".ple_embedding." in pname or pname.endswith(".ple_embedding")) and assigned != "cpu":
            ple_non_cpu.append(f"{pname}->{assigned}")
        if (pname.startswith("model.visual.") or pname.startswith("visual.") or ".visual." in pname) and assigned != "cpu":
            visual_non_cpu.append(f"{pname}->{assigned}")

    require_ok(len(uncovered) == 0, "ERR_DEVICE_MAP_UNCOVERED_PARAM", f"Uncovered parameters in device_map: {uncovered[:6]}")
    require_ok(len(ple_non_cpu) == 0, "ERR_DEVICE_MAP_PLE_NOT_CPU", f"PLE parameters not pinned to CPU: {ple_non_cpu[:4]}")
    require_ok(len(visual_non_cpu) == 0, "ERR_DEVICE_MAP_VISUAL_NOT_CPU", f"Visual parameters not pinned to CPU: {visual_non_cpu[:4]}")
    return {
        "total_parameter_tensors": total_params,
        "cpu_parameter_tensors": cpu_params,
        "gpu_parameter_tensors": gpu_params,
        "uncovered_count": 0,
        "device_map_entries": len(device_map),
    }


def build_qwen4_cpu_ple_device_map(
    num_layers: int = 40,
    *,
    model: Any | None = None,
    gpu_device: str = "cuda:0",
) -> dict[str, str]:
    """Build explicit full-coverage Accelerate `device_map` pinning PLE table & visual on CPU (P1-2).

    When `model` is provided (e.g. a 0-byte `accelerate.init_empty_weights()` meta skeleton or mock),
    derives an exact minimal 100%-covering device map directly from the actual module tree and verifies
    zero uncovered parameters and zero unknown keys.
    """
    if model is not None:
        all_mod_names = [n for n, _m in model.named_modules() if n]
        cpu_targets = [n for n in all_mod_names if _is_cpu_offload_module_name(n)]
        require_ok(
            any("ple_embedding" in n for n in cpu_targets),
            "ERR_DEVICE_MAP_NO_PLE",
            "Model tree contains no ple_embedding module to pin to CPU",
        )

        def _has_cpu_descendant(prefix: str) -> bool:
            if not prefix:
                return len(cpu_targets) > 0
            dot = prefix + "."
            return any(t == prefix or t.startswith(dot) for t in cpu_targets)

        dmap_dyn: dict[str, str] = {}

        def _assign(mod: Any, prefix: str) -> None:
            if prefix and _is_cpu_offload_module_name(prefix):
                dmap_dyn[prefix] = "cpu"
                return
            if not _has_cpu_descendant(prefix):
                if prefix:
                    dmap_dyn[prefix] = gpu_device
                return
            # Ancestor of a CPU target: recurse into every direct child module
            direct_params = list(mod.named_parameters(recurse=False))
            require_ok(
                len(direct_params) == 0,
                "ERR_DEVICE_MAP_DIRECT_PARAM_ON_CONTAINER",
                f"Container module {prefix!r} holds direct parameters alongside CPU-offloaded children",
            )
            for child_name, child_mod in mod.named_children():
                full_child = f"{prefix}.{child_name}" if prefix else child_name
                _assign(child_mod, full_child)

        _assign(model, "")
        verify_device_map_coverage(model, dmap_dyn)
        return dict(sorted(dmap_dyn.items()))

    require_ok(is_strict_int(num_layers) and num_layers >= 2, "ERR_NUM_LAYERS", "num_layers must be >= 2")
    dmap: dict[str, str] = {
        "model.visual": "cpu",
        "model.language_model.embed_tokens": gpu_device,
        "model.language_model.rotary_emb": gpu_device,
        "model.language_model.norm": gpu_device,
        "lm_head": gpu_device,
        "mtp": gpu_device,
    }
    for idx in range(num_layers):
        if idx == 1:
            dmap["model.language_model.layers.1.input_layernorm"] = gpu_device
            dmap["model.language_model.layers.1.post_attention_layernorm"] = gpu_device
            dmap["model.language_model.layers.1.attn_hyper_connection"] = gpu_device
            dmap["model.language_model.layers.1.linear_attn"] = gpu_device
            dmap["model.language_model.layers.1.mlp"] = gpu_device
            dmap["model.language_model.layers.1.mlp_hyper_connection"] = gpu_device
            dmap["model.language_model.layers.1.ple.conv1d"] = gpu_device
            dmap["model.language_model.layers.1.ple.key_proj"] = gpu_device
            dmap["model.language_model.layers.1.ple.norm_conv"] = gpu_device
            dmap["model.language_model.layers.1.ple.norm_key"] = gpu_device
            dmap["model.language_model.layers.1.ple.norm_query"] = gpu_device
            # Pin 20.48B 128-shard n-gram PLE table (38.15 GiB BF16) strictly to host CPU RAM
            dmap["model.language_model.layers.1.ple.ple_embedding"] = "cpu"
        else:
            dmap[f"model.language_model.layers.{idx}"] = gpu_device
    return dmap


def _stream_tensor_to_sha256(hasher: Any, tensor: Any, *, chunk_bytes: int = 8 * 1024 * 1024) -> None:
    """Stream raw tensor bytes into SHA-256 in bounded chunks (BF16-safe, zero full-tensor copy; P0-1)."""
    import torch  # type: ignore[import-not-found]

    require_ok(is_strict_int(chunk_bytes) and chunk_bytes >= 1, "ERR_CHUNK_BYTES", "chunk_bytes must be >= 1")
    t = tensor.detach()
    numel = int(t.numel())
    if numel == 0:
        return
    elem_size = max(1, int(t.element_size()))
    chunk_elems = max(1, int(chunk_bytes) // elem_size)

    def _hash_contiguous_1d(flat_1d: Any) -> None:
        n = int(flat_1d.numel())
        for off in range(0, n, chunk_elems):
            chunk = flat_1d[off : off + chunk_elems]
            chunk_cpu = chunk if chunk.device.type == "cpu" else chunk.cpu()
            # Reinterpret bfloat16 as uint16 -> uint8 (and all other dtypes as uint8) with ZERO `.tobytes()` copy
            if chunk_cpu.dtype == torch.bfloat16:
                raw_u8 = chunk_cpu.view(torch.uint16).view(torch.uint8)
            else:
                raw_u8 = chunk_cpu.view(torch.uint8)
            hasher.update(memoryview(raw_u8.numpy()))

    if t.is_contiguous():
        _hash_contiguous_1d(t.view(-1))
        return

    if t.ndim == 0:
        _hash_contiguous_1d(t.cpu().contiguous().view(-1))
        return

    row_elems = max(1, numel // max(1, int(t.shape[0])))
    rows_per_chunk = max(1, chunk_elems // row_elems)
    for r0 in range(0, int(t.shape[0]), rows_per_chunk):
        sub = t[r0 : r0 + rows_per_chunk].contiguous().view(-1)
        _hash_contiguous_1d(sub)


def freeze_ple_parameters(model: Any, *, chunk_bytes: int = 8 * 1024 * 1024) -> dict[str, Any]:
    """Freeze all `ple` / `ple_embedding` parameters (`requires_grad=False`) and stream-digest them (P0-1)."""
    frozen_count = 0
    frozen_elems = 0
    dtypes_seen: set[str] = set()
    h = hashlib.sha256()
    for name, param in sorted(model.named_parameters(), key=lambda kv: kv[0]):
        if ".ple." in name or "ple_embedding" in name:
            param.requires_grad = False
            frozen_count += 1
            frozen_elems += int(param.numel())
            dtypes_seen.add(str(param.dtype))
            h.update(name.encode("utf-8"))
            h.update(b"\x00")
            h.update(str(param.dtype).encode("utf-8"))
            h.update(b"\x00")
            h.update(str(tuple(param.shape)).encode("utf-8"))
            h.update(b"\x00")
            _stream_tensor_to_sha256(h, param, chunk_bytes=chunk_bytes)
    return {
        "frozen_ple_tensors": frozen_count,
        "frozen_ple_elements": frozen_elems,
        "frozen_ple_dtypes": sorted(dtypes_seen),
        "ple_weights_sha256": h.hexdigest(),
    }


def _is_excluded_from_lora(mod_name: str) -> bool:
    """Exclude PLE, vision encoder (`model.visual`), `mtp`, and sparse attention `.indexer.` from Stage-1 LoRA."""
    return (
        ".ple." in mod_name
        or "ple_embedding" in mod_name
        or mod_name == "model.visual"
        or mod_name.startswith("model.visual.")
        or mod_name == "visual"
        or mod_name.startswith("visual.")
        or ".visual." in mod_name
        or mod_name == "mtp"
        or mod_name.startswith("mtp.")
        or ".mtp." in mod_name
        or ".indexer." in mod_name
    )


def shrink_gram_support_preserving(g_raw: Any, shrinkage: float) -> Any:
    """Apply Ledoit-Wolf shrinkage strictly over active diagonal support so zero-padded coords remain zero.

    On any full-support empirical Gram matrix (all diagonals > 1e-12 * max_diag), this is bit-identical
    to `(1 - s) * G + s * (tr(G) / d_in) * I`. On zero-padded matrices `diag(G_0, 0_p)`, zero-padded
    coordinates stay identically zero so `input_zero_padding_invariance` holds THROUGH shrinkage.
    """
    import torch  # type: ignore[import-not-found]

    require_ok(
        is_strict_finite_number(shrinkage) and 0.0 <= float(shrinkage) <= 0.5,
        "ERR_SHRINKAGE",
        f"Invalid shrinkage={shrinkage!r}",
    )
    g = g_raw.float()
    require_ok(
        g.ndim == 2 and g.shape[0] == g.shape[1] and g.shape[0] >= 1 and bool(torch.isfinite(g).all().item()),
        "ERR_GDUAL_SHAPE",
        f"Gram matrix must be finite non-empty square, got {tuple(g.shape)}",
    )
    s = float(shrinkage)
    if s == 0.0:
        return g
    diag = torch.diagonal(g)
    max_diag = float(diag.max().item())
    if max_diag <= 0.0:
        return torch.zeros_like(g)
    mask = (diag > (1e-12 * max_diag)).to(dtype=g.dtype)
    d_supp = max(1.0, float(mask.sum().item()))
    mean_eig = float(torch.trace(g).item()) / d_supp
    return (1.0 - s) * g + s * mean_eig * torch.diag(mask)


def normalize_dual_gram_scale_invariant(
    g_ben_s: Any,
    g_tgt_s: Any,
    *,
    lambda_benign: float = 1.0,
    lambda_target: float = 1.0,
    eps: float = 1e-8,
) -> Any:
    """Build Law-5 scale-invariant & padding-invariant unit-mean-eigenvalue Dual-Gram matrix.

    For each symmetric PSD Gram matrix G_s:
      d_supp(G_s) = max(1, |{i : (G_s)_ii > 1e-12 * max_j (G_s)_jj}|)
      G_tilde = G_s / max(tr(G_s) / d_supp(G_s), eps)
      G_tilde_dual = (lambda_benign * G_tilde_ben + lambda_target * G_tilde_tgt)
                     / max(lambda_benign + lambda_target, eps)

    On any full-support shrunk Gram matrix, d_supp == d_in identically, so tr(G_tilde)/d_in == 1.
    Invariant to:
      1. Positive rescaling G_ben -> c1 * G_ben and/or G_tgt -> c2 * G_tgt
      2. Input zero-padding diag(G, 0_p)
      3. Input isotropic-variance padding diag(G, mean_eig * I_p)
    """
    import torch  # type: ignore[import-not-found]

    require_ok(
        is_strict_finite_number(lambda_benign) and float(lambda_benign) >= 0.0
        and is_strict_finite_number(lambda_target) and float(lambda_target) >= 0.0
        and (float(lambda_benign) + float(lambda_target)) > 0.0,
        "ERR_GDUAL_LAMBDA",
        "lambda_benign and lambda_target must be non-negative with positive sum",
    )
    require_ok(
        is_strict_finite_number(eps) and float(eps) > 0.0,
        "ERR_GDUAL_EPS",
        "dual_gram eps must be strictly positive",
    )
    gb = g_ben_s.float()
    gt = g_tgt_s.float()
    require_ok(
        gb.ndim == 2 and gt.ndim == 2 and gb.shape == gt.shape and gb.shape[0] == gb.shape[1] and gb.shape[0] >= 1,
        "ERR_GDUAL_SHAPE",
        f"Dual-Gram matrices must be non-empty square with matching shape, got {tuple(gb.shape)} vs {tuple(gt.shape)}",
    )
    require_ok(
        bool(torch.isfinite(gb).all().item()) and bool(torch.isfinite(gt).all().item()),
        "ERR_GDUAL_NONFINITE",
        "Non-finite entries in empirical Gram matrices",
    )

    def _unit_mean_eig(g: Any) -> Any:
        diag = torch.diagonal(g)
        max_diag = float(diag.max().item())
        if max_diag <= 0.0:
            return torch.zeros_like(g)
        d_supp = max(1, int((diag > (1e-12 * max_diag)).sum().item()))
        mean_eig = max(float(torch.trace(g).item()) / float(d_supp), float(eps))
        return g / mean_eig

    lb = float(lambda_benign)
    lt = float(lambda_target)
    denom = max(lb + lt, float(eps))
    parts: list[Any] = []
    if lb > 0.0:
        parts.append((lb / denom) * _unit_mean_eig(gb))
    if lt > 0.0:
        parts.append((lt / denom) * _unit_mean_eig(gt))
    return parts[0] if len(parts) == 1 else (parts[0] + parts[1])


def compute_dimensionless_dual_gram_module_penalty(
    lora_a: Any,
    lora_b: Any,
    gram_norm: Any,
    *,
    scale: float,
    rank: int,
) -> Any:
    """Exact low-rank dimensionless Dual-Gram penalty `(s^2 / r) * tr((B^T B)(A G_tilde A^T))`.

    Equals `(1 / r) * tr((s B A) G_tilde (s B A)^T)` without materializing `d_out x d_in`.
    Invariant to positive Gram rescaling, output zero-padding, input zero-padding, and
    input isotropic-variance padding.
    """
    import torch  # type: ignore[import-not-found]

    require_ok(is_strict_int(rank) and rank >= 1, "ERR_GDUAL_RANK", f"Invalid rank={rank!r}")
    require_ok(is_strict_finite_number(scale) and float(scale) >= 0.0, "ERR_GDUAL_SCALE", f"Invalid scale={scale!r}")
    a_f = lora_a.float()
    b_f = lora_b.float()
    g_f = gram_norm.float()
    btb = b_f.t() @ b_f
    aga = (a_f @ g_f) @ a_f.t()
    return (float(scale) * float(scale) / float(rank)) * torch.sum(btb * aga)


def compute_chunked_ce_and_kl(
    active_logits: Any,
    ref_active_logits: Any,
    active_labels: Any,
    *,
    kl_mode: str = "forward_kl",
    kl_beta: float = 0.0,
    chunk_tokens: int = 128,
) -> tuple[Any, float, float, float, float]:
    """Compute exact FP32 completion-token CE + KL anchor with low-VRAM checkpointed chunking.

    Returns `(combined_loss_tensor, ce_mean, kl_active_mean, kl_forward_mean, kl_reverse_mean)`.
    When `active_logits.requires_grad` and `N > chunk_tokens`, each chunk runs under
    `torch.utils.checkpoint.checkpoint(..., use_reentrant=False)` so peak FP32 log-softmax
    temporaries over 248,320 vocab stay under ~0.5 GiB (transient BF16 ref logits ~2.7 GiB max
    freed before policy forward; total H200 VRAM <= 88 GiB / 141 GiB).
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from torch.utils.checkpoint import checkpoint as _torch_ckpt  # type: ignore[import-not-found]

    require_ok(kl_mode in KL_ANCHOR_MODES, "ERR_KL_MODE", f"Unsupported kl_mode={kl_mode!r}")
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_KL_BETA", f"Invalid kl_beta={kl_beta!r}")
    require_ok(is_strict_int(chunk_tokens) and chunk_tokens >= 1, "ERR_KL_CHUNK", f"Invalid chunk_tokens={chunk_tokens!r}")
    require_ok(
        active_logits.ndim == 2
        and ref_active_logits.ndim == 2
        and active_labels.ndim == 1
        and active_logits.shape == ref_active_logits.shape
        and active_logits.shape[0] == active_labels.shape[0],
        "ERR_KL_SHAPE",
        f"Shape mismatch: pol={tuple(active_logits.shape)} ref={tuple(ref_active_logits.shape)} lbl={tuple(active_labels.shape)}",
    )
    n_tok = int(active_logits.shape[0])
    if n_tok == 0:
        z = torch.zeros((), dtype=torch.float32, device=active_logits.device)
        return z, 0.0, 0.0, 0.0, 0.0

    beta = float(kl_beta)
    eff_mode = "none" if beta <= 0.0 else kl_mode
    use_ckpt = bool(active_logits.requires_grad) and n_tok > chunk_tokens

    def _chunk_loss_only(pol_c: Any, ref_c: Any, lbl_c: Any) -> Any:
        log_p = F.log_softmax(pol_c.float(), dim=-1)
        ce_s = F.nll_loss(log_p, lbl_c, reduction="sum")
        if eff_mode == "none":
            return ce_s
        with torch.no_grad():
            ref_log_p = F.log_softmax(ref_c.detach().float(), dim=-1)
            ref_p = ref_log_p.exp()
            ref_neg_ent = (ref_p * ref_log_p).sum(dim=-1)
        if eff_mode == "forward_kl":
            kl_s = (ref_neg_ent - (ref_p * log_p).sum(dim=-1)).sum()
        elif eff_mode == "reverse_kl":
            p = log_p.exp()
            kl_s = (p * (log_p - ref_log_p)).sum()
        else:  # symmetric_kl
            p = log_p.exp()
            kl_fwd_s = (ref_neg_ent - (ref_p * log_p).sum(dim=-1)).sum()
            kl_rev_s = (p * (log_p - ref_log_p)).sum()
            kl_s = 0.5 * (kl_fwd_s + kl_rev_s)
        return ce_s + beta * kl_s

    total_sum = torch.zeros((), dtype=torch.float32, device=active_logits.device)
    ce_sum_f = 0.0
    kl_fwd_sum_f = 0.0
    kl_rev_sum_f = 0.0

    for c0 in range(0, n_tok, chunk_tokens):
        c1 = min(n_tok, c0 + chunk_tokens)
        pol_c = active_logits[c0:c1]
        ref_c = ref_active_logits[c0:c1]
        lbl_c = active_labels[c0:c1]

        if use_ckpt:
            c_loss = _torch_ckpt(_chunk_loss_only, pol_c, ref_c, lbl_c, use_reentrant=False)
        else:
            c_loss = _chunk_loss_only(pol_c, ref_c, lbl_c)
        total_sum = total_sum + c_loss

        # Detached exact FP32 monitoring of CE + both Forward and Reverse KL (zero graph overhead)
        with torch.no_grad():
            lp_d = F.log_softmax(pol_c.detach().float(), dim=-1)
            p_d = lp_d.exp()
            rlp_d = F.log_softmax(ref_c.detach().float(), dim=-1)
            rp_d = rlp_d.exp()
            ce_sum_f += float(F.nll_loss(lp_d, lbl_c, reduction="sum").item())
            kf_tok = (rp_d * (rlp_d - lp_d)).sum(dim=-1).clamp_min(0.0)
            kr_tok = (p_d * (lp_d - rlp_d)).sum(dim=-1).clamp_min(0.0)
            kl_fwd_sum_f += float(kf_tok.sum().item())
            kl_rev_sum_f += float(kr_tok.sum().item())

    inv_n = 1.0 / float(n_tok)
    combined_loss = total_sum * inv_n
    ce_mean = ce_sum_f * inv_n
    kl_fwd_mean = kl_fwd_sum_f * inv_n
    kl_rev_mean = kl_rev_sum_f * inv_n
    if eff_mode == "forward_kl":
        kl_act_mean = kl_fwd_mean
    elif eff_mode == "reverse_kl":
        kl_act_mean = kl_rev_mean
    elif eff_mode == "symmetric_kl":
        kl_act_mean = 0.5 * (kl_fwd_mean + kl_rev_mean)
    else:
        kl_act_mean = 0.0

    require_ok(
        math.isfinite(ce_mean) and math.isfinite(kl_fwd_mean) and math.isfinite(kl_rev_mean)
        and bool(torch.isfinite(combined_loss).item()),
        "ERR_KL_NONFINITE",
        f"Non-finite CE/KL loss: ce={ce_mean} kl_fwd={kl_fwd_mean} kl_rev={kl_rev_mean}",
    )
    return combined_loss, ce_mean, kl_act_mean, kl_fwd_mean, kl_rev_mean


def run_stage1_rejection_sft_torch(
    *,
    model: Any,
    trajectories: list[dict[str, Any]],
    benign_token_ids: list[list[int]],
    lora_rank: int = 16,
    dual_gram_shrinkage: float = 0.15,
    lambda_benign: float = 1.0,
    lambda_target: float = 1.0,
    steps: int = 4,
    lr: float = 2e-3,
    seed: int = 20261206,
    device: str = "cpu",
    dual_gram_weight: float = 0.05,
    dual_gram_norm_mode: str = "legacy_numel",
    dual_gram_eps: float = 1e-8,
    kl_beta: float = 0.0,
    kl_mode: str = "forward_kl",
    kl_chunk_tokens: int = 128,
    include_ground_truth: bool = False,
    target_calib_token_ids: list[list[int]] | None = None,
    val_trajectories: list[dict[str, Any]] | None = None,
    trajectories_per_step: int | None = None,
    micro_batch_size: int = 1,
    warmup_ratio: float = 0.0,
    use_cosine_schedule: bool = False,
    max_grad_norm: float = 1.0,
    weight_decay: float = 0.0,
    val_eval_every: int = 0,
    select_best_val_checkpoint: bool = False,
    max_train_wall_s: float | None = None,
    lora_fp32_master: bool = True,
    pad_token_id: int = 0,
    expected_lora_modules: int | None = None,
    expected_router_gate_modules: int | None = None,
    return_lora_meta: bool = False,
    verbose: bool = False,
) -> dict[str, Any]:
    """Run real PyTorch Stage-1 adaptive rejection-SFT (`<=6/8`) + Router-Aware MoE LoRA + empirical Dual-Gram `G_dual`.

    Supports both `nn.Linear` projections and Qwen4 `Qwen4MoeTextTopKRouter` (`mlp.gate`) modules,
    FP32 master LoRA adapters over BF16 frozen base weights, completion-only loss masking
    (`labels = -100` on prompt/pad tokens), exact algebraic low-rank Dual-Gram penalty
    (`dimensionless_rank_trace`: `(s^2 / r) * tr((B^T B)(A G_tilde A^T))`, or legacy `1 / (d_out * d_in)`),
    optional zero-extra-VRAM LoRA-toggle completion-token Forward/Reverse/Symmetric KL anchor,
    per-micro-batch gradient accumulation, warmup + cosine LR decay, periodic held-out `val.jsonl`
    checkpoint selection, and BF16-safe chunked CPU-PLE freeze verification.
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(is_strict_int(lora_rank) and 2 <= lora_rank <= 64, "ERR_LORA_RANK", "lora_rank out of bounds")
    require_ok(is_strict_int(steps) and 1 <= steps <= 5000, "ERR_SFT_STEPS", "steps out of bounds")
    require_ok(
        is_strict_finite_number(dual_gram_shrinkage) and 0.0 <= float(dual_gram_shrinkage) <= 0.5,
        "ERR_SHRINKAGE",
        "Invalid dual_gram_shrinkage",
    )
    require_ok(
        is_strict_finite_number(dual_gram_weight) and float(dual_gram_weight) >= 0.0,
        "ERR_GDUAL_WEIGHT",
        "Invalid dual_gram_weight",
    )
    require_ok(
        dual_gram_norm_mode in DUAL_GRAM_NORM_MODES,
        "ERR_GDUAL_NORM_MODE",
        f"Unsupported dual_gram_norm_mode={dual_gram_norm_mode!r}",
    )
    require_ok(
        is_strict_finite_number(dual_gram_eps) and float(dual_gram_eps) > 0.0,
        "ERR_GDUAL_EPS",
        "Invalid dual_gram_eps",
    )
    require_ok(
        is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0,
        "ERR_KL_BETA",
        "Invalid kl_beta",
    )
    require_ok(
        kl_mode in KL_ANCHOR_MODES,
        "ERR_KL_MODE",
        f"Unsupported kl_mode={kl_mode!r}",
    )
    require_ok(
        is_strict_int(kl_chunk_tokens) and kl_chunk_tokens >= 1,
        "ERR_KL_CHUNK",
        "kl_chunk_tokens must be >= 1",
    )
    require_ok(
        is_strict_int(micro_batch_size) and 1 <= micro_batch_size <= 32,
        "ERR_MICRO_BATCH",
        "micro_batch_size must be in [1, 32]",
    )
    require_ok(
        type(benign_token_ids) is list
        and len(benign_token_ids) > 0
        and all(type(seq) is list and len(seq) >= 2 for seq in benign_token_ids),
        "ERR_GDUAL_BENIGN_MISSING",
        "Stage-1 Dual-Gram G_dual requires non-empty real benign_token_ids calibration sequences (0 synthetic noise)",
    )

    # 1. Adaptive `<=6/8` difficulty filtering (strictly drops 7..8/8 trivial problems always!)
    kept: list[dict[str, Any]] = []
    kept_adaptive_6_of_8 = 0
    kept_hard_gt = 0
    kept_clean_gt = 0
    excluded_trivial_7_8 = 0
    for traj in trajectories:
        bucket = str(traj.get("bucket", ""))
        sc_raw = traj.get("solved_count")
        att = int(traj.get("attempts", 8))
        if sc_raw is None:
            if include_ground_truth:
                require_ok(
                    type(traj.get("token_ids")) is list and len(traj["token_ids"]) >= 2,
                    "ERR_SFT_BAD_TOKENS",
                    "Kept trajectory must have >= 2 token_ids",
                )
                kept.append(traj)
                kept_clean_gt += 1
            continue
        sc = int(sc_raw)
        filt = filter_adaptive_difficulty(sc, att)
        if filt["keep_for_sft"]:
            require_ok(
                type(traj.get("token_ids")) is list and len(traj["token_ids"]) >= 2,
                "ERR_SFT_BAD_TOKENS",
                "Kept trajectory must have >= 2 token_ids",
            )
            kept.append(traj)
            kept_adaptive_6_of_8 += 1
        elif sc >= 7:
            excluded_trivial_7_8 += 1
        elif sc == 0 and include_ground_truth and bucket == "hard_0_of_8_ground_truth":
            require_ok(
                type(traj.get("token_ids")) is list and len(traj["token_ids"]) >= 2,
                "ERR_SFT_BAD_TOKENS",
                "Kept hard ground-truth trajectory must have >= 2 token_ids",
            )
            kept.append(traj)
            kept_hard_gt += 1
    require_ok(len(kept) > 0, "ERR_SFT_NO_KEPT_TRAJ", "Adaptive <=6/8 filter retained 0 trajectories")

    # 2. Freeze ALL base parameters & verify BF16-safe CPU-PLE freeze digest before training
    for p in model.parameters():
        p.requires_grad = False
    ple_pre = freeze_ple_parameters(model)
    require_ok(ple_pre["frozen_ple_tensors"] >= 1, "ERR_PLE_NOT_FOUND", "Model missing PLE parameters to freeze")

    # 3. Attach Router-Aware MoE LoRA adapters to on-device LM linear & TopKRouter modules ONLY
    class _RouterAwareMoELoRALinear(nn.Module):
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

        def delta_weight(self) -> Any:
            return (self.lora_b.float() @ self.lora_a.float()) * self.scale

        def forward(self, x: Any) -> Any:
            base_out = self.base(x)
            if not self.lora_enabled:
                return base_out
            a_w = self.lora_a.to(dtype=x.dtype)
            b_w = self.lora_b.to(dtype=x.dtype)
            lora_out = ((x @ a_w.t()) @ b_w.t()) * self.scale
            return base_out + lora_out

    class _RouterAwareMoELoRAGate(nn.Module):
        """Router-aware LoRA wrapper for Qwen4MoeTextTopKRouter (`mlp.gate`) returning `(logits, scores, indices)`."""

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

        def delta_weight(self) -> Any:
            return (self.lora_b.float() @ self.lora_a.float()) * self.scale

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            if not self.lora_enabled:
                return self.base(hidden_states)
            h = hidden_states.reshape(-1, self.in_features)
            base_logits = F.linear(h, self.base.weight)
            a_w = self.lora_a.to(dtype=h.dtype)
            b_w = self.lora_b.to(dtype=h.dtype)
            lora_logits = ((h @ a_w.t()) @ b_w.t()) * self.scale
            router_logits = base_logits + lora_logits
            router_probs = F.softmax(router_logits, dtype=torch.float32, dim=-1)
            top_k = int(getattr(self.base, "top_k", 8))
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
            router_scores = router_top_value.to(router_logits.dtype)
            return router_logits, router_scores, router_indices

    def _is_topk_router_gate(m: Any, m_name: str) -> bool:
        return (
            not isinstance(m, nn.Linear)
            and m_name.endswith("mlp.gate")
            and hasattr(m, "weight")
            and isinstance(getattr(m, "weight"), torch.Tensor)
            and getattr(m, "weight").ndim == 2
            and hasattr(m, "top_k")
        )

    torch.manual_seed(seed)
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
            wrapped: Any = _RouterAwareMoELoRALinear(
                mod,
                rank=eff_r,
                alpha=float(lora_rank * 2),
                is_router_gate=is_rg,
                fp32_master=lora_fp32_master,
            )
            if is_rg:
                router_gate_lora_count += 1
        else:
            eff_r = min(lora_rank, min(int(mod.weight.shape[0]), int(mod.weight.shape[1])))
            wrapped = _RouterAwareMoELoRAGate(
                mod,
                rank=eff_r,
                alpha=float(lora_rank * 2),
                fp32_master=lora_fp32_master,
            )
            router_gate_lora_count += 1
        setattr(parent, leaf, wrapped)
        lora_modules[mod_name] = wrapped

    require_ok(len(lora_modules) > 0, "ERR_LORA_NO_TARGETS", "No on-device Qwen4 QSA/GDN/MoE LoRA target modules matched")
    if expected_lora_modules is not None:
        require_ok(
            len(lora_modules) == int(expected_lora_modules),
            "ERR_LORA_COUNT_MISMATCH",
            f"Expected exactly {int(expected_lora_modules)} LoRA target modules, attached {len(lora_modules)}",
        )
    if expected_router_gate_modules is not None:
        require_ok(
            router_gate_lora_count == int(expected_router_gate_modules),
            "ERR_LORA_ROUTER_COUNT_MISMATCH",
            f"Expected exactly {int(expected_router_gate_modules)} router-gate LoRA modules, attached {router_gate_lora_count}",
        )

    @contextlib.contextmanager
    def _disable_lora_adapters() -> Any:
        """Zero-extra-VRAM toggle evaluating exact frozen base policy pi_0 in eval/no-grad mode."""
        was_training_ref = bool(model.training)
        prev_flags = {mn: bool(lm.lora_enabled) for mn, lm in lora_modules.items()}
        try:
            for lm in lora_modules.values():
                lm.lora_enabled = False
            model.eval()
            yield
        finally:
            for mn, lm in lora_modules.items():
                lm.lora_enabled = prev_flags[mn]
            if was_training_ref:
                model.train()

    # Inspect model.forward signature once so attention_mask & use_cache are passed only when supported
    fwd_params = set(inspect.signature(model.forward).parameters.keys())
    accepts_attention_mask = "attention_mask" in fwd_params
    accepts_use_cache = "use_cache" in fwd_params

    def _call_model_forward(input_ids: Any, attention_mask: Any | None = None) -> Any:
        kw: dict[str, Any] = {}
        if accepts_attention_mask and attention_mask is not None:
            kw["attention_mask"] = attention_mask
        if accepts_use_cache:
            kw["use_cache"] = False
        if kw:
            out = model(input_ids, **kw)
        else:
            out = model(input_ids)
        return out.logits if hasattr(out, "logits") else out

    # 4. Build per-module Ledoit-Wolf shrunk Dual-Gram matrices G_dual from REAL forward activations
    #    ZERO torch.randn! Measure empirical X^T X / N on benign calibration sequences AND kept target sequences.
    def _collect_empirical_input_grams(token_batches: list[list[int]]) -> tuple[dict[str, Any], int]:
        sums: dict[str, Any] = {}
        counts: dict[str, int] = {}
        hooks: list[Any] = []
        for m_name, lmod in lora_modules.items():
            d_in = int(lmod.in_features)
            dev = lmod.lora_a.device
            sums[m_name] = torch.zeros((d_in, d_in), dtype=torch.float32, device=dev)
            counts[m_name] = 0

            def _make_pre_hook(name_key: str, expected_d: int) -> Callable[[Any, Any], None]:
                def _hook(_module: Any, inputs: Any) -> None:
                    if not inputs:
                        return
                    x = inputs[0]
                    if not isinstance(x, torch.Tensor):
                        return
                    x2d = x.detach().reshape(-1, expected_d).float()
                    sums[name_key].add_(x2d.t() @ x2d)
                    counts[name_key] += int(x2d.shape[0])

                return _hook

            # Hook the LoRA wrapper directly so both _RouterAwareMoELoRALinear and _RouterAwareMoELoRAGate fire!
            hooks.append(lmod.register_forward_pre_hook(_make_pre_hook(m_name, d_in)))

        was_training = bool(model.training)
        model.eval()
        try:
            with torch.no_grad():
                for seq in token_batches:
                    inp = torch.tensor([seq], dtype=torch.long, device=target_device)
                    amask = torch.ones_like(inp)
                    _ = _call_model_forward(inp, amask)
        finally:
            for hk in hooks:
                hk.remove()
            if was_training:
                model.train()

        grams_cpu: dict[str, Any] = {}
        min_toks = -1
        for m_name in list(lora_modules.keys()):
            cnt = counts[m_name]
            require_ok(
                cnt > 0,
                "ERR_GDUAL_ZERO_ACTIVATIONS",
                f"LoRA module {m_name!r} received 0 activations during G_dual calibration",
            )
            # Offload finished Gram matrix to CPU so GPU holds at most ONE calibration pass (~5.9 GiB, never 17.5 GiB!)
            grams_cpu[m_name] = (sums.pop(m_name) / float(cnt)).detach().cpu()
            min_toks = cnt if min_toks < 0 else min(min_toks, cnt)
        del sums
        if target_device.type == "cuda":
            torch.cuda.empty_cache()
        return grams_cpu, max(0, min_toks)

    g_ben_by_mod, min_ben_toks = _collect_empirical_input_grams(benign_token_ids)
    tgt_seqs = (
        list(target_calib_token_ids)
        if (target_calib_token_ids is not None and len(target_calib_token_ids) > 0)
        else [list(t["token_ids"]) for t in kept[:32]]
    )
    g_tgt_by_mod, min_tgt_toks = _collect_empirical_input_grams(tgt_seqs)

    gram_by_module: dict[str, Any] = {}
    fro_diffs: list[float] = []
    s = float(dual_gram_shrinkage)
    for m_name, lmod in lora_modules.items():
        d_in = int(lmod.in_features)
        dev = lmod.lora_a.device
        g_b = g_ben_by_mod.pop(m_name)
        g_t = g_tgt_by_mod.pop(m_name)
        fro_diffs.append(float(torch.linalg.norm(g_b - g_t, ord="fro").item()))
        if dual_gram_norm_mode == "dimensionless_rank_trace":
            g_b_s = shrink_gram_support_preserving(g_b, s)
            g_t_s = shrink_gram_support_preserving(g_t, s)
            g_comb = normalize_dual_gram_scale_invariant(
                g_b_s,
                g_t_s,
                lambda_benign=float(lambda_benign),
                lambda_target=float(lambda_target),
                eps=float(dual_gram_eps),
            )
            gram_by_module[m_name] = g_comb.to(device=dev)
            del g_comb, g_b, g_t, g_b_s, g_t_s
        else:
            eye = torch.eye(d_in, dtype=torch.float32, device="cpu")
            g_b_s = (1.0 - s) * g_b + s * (torch.trace(g_b) / float(d_in)) * eye
            g_t_s = (1.0 - s) * g_t + s * (torch.trace(g_t) / float(d_in)) * eye
            gram_by_module[m_name] = (float(lambda_benign) * g_b_s + float(lambda_target) * g_t_s).to(device=dev)
            del g_b, g_t, g_b_s, g_t_s, eye
    del g_ben_by_mod, g_tgt_by_mod
    gc.collect()
    if target_device.type == "cuda":
        torch.cuda.empty_cache()

    def _compute_dual_gram_penalty() -> Any:
        # Exact low-rank trace identity: tr((s B A) G (s B A)^T) = s^2 * sum((B^T B) * (A G A^T))
        g_pen_loc = torch.zeros((), dtype=torch.float32, device=target_device)
        for m_name, lmod in lora_modules.items():
            gd = gram_by_module[m_name]
            if dual_gram_norm_mode == "dimensionless_rank_trace":
                g_pen_loc = g_pen_loc + compute_dimensionless_dual_gram_module_penalty(
                    lmod.lora_a,
                    lmod.lora_b,
                    gd,
                    scale=float(lmod.scale),
                    rank=int(lmod.rank),
                )
            else:
                a_f = lmod.lora_a.float()
                b_f = lmod.lora_b.float()
                btb = b_f.t() @ b_f
                aga = (a_f @ gd) @ a_f.t()
                numel_f = float(lmod.out_features * lmod.in_features)
                g_pen_loc = g_pen_loc + (lmod.scale * lmod.scale) * torch.sum(btb * aga) / numel_f
        return g_pen_loc / float(len(lora_modules))

    def _collate_micro_batch(sub_trajs: list[dict[str, Any]]) -> tuple[Any, Any, Any, int]:
        max_len = max(len(t["token_ids"]) for t in sub_trajs)
        bsz = len(sub_trajs)
        inp = torch.full((bsz, max_len), int(pad_token_id), dtype=torch.long, device=target_device)
        amask = torch.zeros((bsz, max_len), dtype=torch.long, device=target_device)
        lbl = torch.full((bsz, max_len), -100, dtype=torch.long, device=target_device)
        tok_count = 0
        for row_i, tr in enumerate(sub_trajs):
            ids = tr["token_ids"]
            seq_l = len(ids)
            tok_count += seq_l
            inp[row_i, :seq_l] = torch.tensor(ids, dtype=torch.long, device=target_device)
            amask[row_i, :seq_l] = 1
            p_len = int(tr.get("prompt_len", 0))
            if 0 < p_len < seq_l:
                lbl[row_i, p_len:seq_l] = inp[row_i, p_len:seq_l]
            else:
                lbl[row_i, :seq_l] = inp[row_i, :seq_l]
        return inp, amask, lbl, tok_count

    def _masked_ce_loss(logits: Any, labels: Any) -> Any:
        shift_logits = logits[:, :-1, :]
        shift_labels = labels[:, 1:]
        active_mask = shift_labels != -100
        if not bool(active_mask.any().item()):
            return torch.zeros((), dtype=torch.float32, device=target_device)
        active_logits = shift_logits[active_mask].float()
        active_labels = shift_labels[active_mask]
        return F.cross_entropy(active_logits, active_labels)

    def _eval_val_loss() -> float | None:
        if not val_trajectories:
            return None
        was_tr = bool(model.training)
        model.eval()
        val_sum = 0.0
        val_n = 0
        try:
            with torch.no_grad():
                for vtr in val_trajectories:
                    inp, amask, lbl, _ = _collate_micro_batch([vtr])
                    v_logits = _call_model_forward(inp, amask)
                    v_loss = _masked_ce_loss(v_logits, lbl)
                    val_sum += float(v_loss.detach().cpu().item())
                    val_n += 1
        finally:
            if was_tr:
                model.train()
        return round(val_sum / float(val_n), 6) if val_n > 0 else None

    trainable_params = [p for m in lora_modules.values() for p in (m.lora_a, m.lora_b)]
    opt = torch.optim.AdamW(
        trainable_params,
        lr=float(lr),
        betas=(0.9, 0.95),
        weight_decay=float(weight_decay),
    )

    def _lr_for_step(step_i: int) -> float:
        base_lr = float(lr)
        if not use_cosine_schedule and warmup_ratio <= 0.0:
            return base_lr
        warm_steps = max(1, int(round(float(steps) * float(warmup_ratio)))) if warmup_ratio > 0.0 else 0
        if warm_steps > 0 and step_i < warm_steps:
            return base_lr * float(step_i + 1) / float(warm_steps)
        if not use_cosine_schedule:
            return base_lr
        denom = max(1, steps - warm_steps)
        progress = min(1.0, max(0.0, float(step_i - warm_steps) / float(denom)))
        min_lr = base_lr * 0.1
        return min_lr + 0.5 * (base_lr - min_lr) * (1.0 + math.cos(math.pi * progress))

    eff_step_batch = (
        int(trajectories_per_step)
        if trajectories_per_step is not None
        else (len(kept) if len(kept) <= 8 else 4)
    )
    eff_micro = max(1, min(int(micro_batch_size), eff_step_batch))

    losses: list[float] = []
    ce_losses: list[float] = []
    kl_active_losses: list[float] = []
    kl_fwd_losses: list[float] = []
    kl_rev_losses: list[float] = []
    g_dual_penalties: list[float] = []
    weighted_g_dual_penalties: list[float] = []
    val_loss_history: list[dict[str, Any]] = []
    val_loss_step0: float | None = None
    best_val_loss: float | None = None
    best_val_step = 0
    best_lora_snapshot: dict[str, tuple[Any, Any]] | None = None

    if val_eval_every > 0 and val_trajectories:
        v0 = _eval_val_loss()
        if v0 is not None:
            val_loss_step0 = v0
            val_loss_history.append({"step": 0, "val_ce_loss": v0})
            if verbose:
                print(f"[SGQ4][stage1_val] step=0/{steps} val_ce={v0:.5f} (baseline ref)", flush=True)

    train_tokens_processed = 0
    steps_completed = 0
    stopped_on_wall_budget = False
    stopped_on_oom = False
    t_train0 = time.monotonic()
    model.train()

    for step_idx in range(steps):
        if max_train_wall_s is not None and step_idx > 0 and (time.monotonic() - t_train0) >= float(max_train_wall_s):
            stopped_on_wall_budget = True
            if verbose:
                print(
                    f"[SGQ4][stage1_train] wall budget {max_train_wall_s:.0f}s reached at step {step_idx}/{steps}; finishing cleanly",
                    flush=True,
                )
            break

        cur_lr = _lr_for_step(step_idx)
        for pg in opt.param_groups:
            pg["lr"] = cur_lr
        opt.zero_grad(set_to_none=True)

        if trajectories_per_step is None and len(kept) <= 8:
            step_trajs = list(kept)
        else:
            step_trajs = [kept[(step_idx * eff_step_batch + b) % len(kept)] for b in range(eff_step_batch)]
        # Length-sort within step when batching >1 to minimize padding overhead
        if eff_micro > 1:
            step_trajs = sorted(step_trajs, key=lambda tr: len(tr["token_ids"]))

        total_step_items = float(len(step_trajs))
        ce_step_val = 0.0
        kl_act_step_val = 0.0
        kl_fwd_step_val = 0.0
        kl_rev_step_val = 0.0
        use_kl_anchor = float(kl_beta) > 0.0 and kl_mode != "none"
        pos = 0
        oom_abort_step = False
        while pos < len(step_trajs):
            sub = step_trajs[pos : pos + eff_micro]
            try:
                inp, amask, lbl, sub_toks = _collate_micro_batch(sub)
                weight_frac = float(len(sub)) / total_step_items
                if use_kl_anchor:
                    shift_labels = lbl[:, 1:]
                    active_mask = shift_labels != -100
                    if bool(active_mask.any().item()):
                        with _disable_lora_adapters(), torch.no_grad():
                            ref_logits_full = _call_model_forward(inp, amask)
                            ref_active = ref_logits_full[:, :-1, :][active_mask].detach()
                            del ref_logits_full
                        logits = _call_model_forward(inp, amask)
                        active_logits = logits[:, :-1, :][active_mask]
                        active_labels = shift_labels[active_mask]
                        del logits
                        sub_loss, ce_m, kl_act_m, kl_fwd_m, kl_rev_m = compute_chunked_ce_and_kl(
                            active_logits,
                            ref_active,
                            active_labels,
                            kl_mode=kl_mode,
                            kl_beta=float(kl_beta),
                            chunk_tokens=int(kl_chunk_tokens),
                        )
                        (sub_loss * weight_frac).backward()
                        ce_step_val += ce_m * weight_frac
                        kl_act_step_val += kl_act_m * weight_frac
                        kl_fwd_step_val += kl_fwd_m * weight_frac
                        kl_rev_step_val += kl_rev_m * weight_frac
                        del ref_active, active_logits, active_labels, sub_loss
                    del shift_labels, active_mask
                    train_tokens_processed += sub_toks
                    pos += len(sub)
                    del inp, amask, lbl
                else:
                    logits = _call_model_forward(inp, amask)
                    ce_sub = _masked_ce_loss(logits, lbl)
                    (ce_sub * weight_frac).backward()
                    ce_step_val += float(ce_sub.detach().cpu().item()) * weight_frac
                    train_tokens_processed += sub_toks
                    pos += len(sub)
                    del inp, amask, lbl, logits, ce_sub
            except RuntimeError as oom_exc:
                if "out of memory" in str(oom_exc).lower():
                    if target_device.type == "cuda":
                        torch.cuda.empty_cache()
                    if eff_micro > 1:
                        eff_micro = 1
                        if verbose:
                            print(f"[SGQ4][stage1_train] OOM at micro_batch>1 on step {step_idx + 1}; falling back to micro_batch=1", flush=True)
                        continue
                    if steps_completed >= 10:
                        opt.zero_grad(set_to_none=True)
                        stopped_on_oom = True
                        oom_abort_step = True
                        if verbose:
                            print(f"[SGQ4][stage1_train] OOM at micro_batch=1 on step {step_idx + 1} after {steps_completed} steps; graceful exit", flush=True)
                        break
                raise
        if oom_abort_step:
            break

        g_pen = _compute_dual_gram_penalty()
        if float(dual_gram_weight) > 0.0:
            (float(dual_gram_weight) * g_pen).backward()
        g_pen_val = float(g_pen.detach().cpu().item())
        del g_pen

        if max_grad_norm > 0.0:
            torch.nn.utils.clip_grad_norm_(trainable_params, max_norm=float(max_grad_norm))
        opt.step()

        w_g_pen_val = float(dual_gram_weight) * g_pen_val
        w_kl_val = float(kl_beta) * kl_act_step_val if use_kl_anchor else 0.0
        total_step_loss = ce_step_val + w_kl_val + w_g_pen_val
        losses.append(round(total_step_loss, 6))
        ce_losses.append(round(ce_step_val, 6))
        kl_active_losses.append(round(kl_act_step_val, 6))
        kl_fwd_losses.append(round(kl_fwd_step_val, 6))
        kl_rev_losses.append(round(kl_rev_step_val, 6))
        g_dual_penalties.append(round(g_pen_val, 6))
        weighted_g_dual_penalties.append(round(w_g_pen_val, 6))
        steps_completed = step_idx + 1

        if verbose and (steps_completed == 1 or steps_completed % 10 == 0 or steps_completed == steps):
            el_s = time.monotonic() - t_train0
            tok_s = float(train_tokens_processed) / max(0.001, el_s)
            print(
                f"[SGQ4][stage1_train] step={steps_completed}/{steps} ce={ce_step_val:.5f} "
                f"kl_fwd={kl_fwd_step_val:.5f} kl_rev={kl_rev_step_val:.5f} "
                f"g_pen={g_pen_val:.6f} lam*g={w_g_pen_val:.6f} lr={cur_lr:.2e} tok/s={tok_s:.0f} elapsed={el_s:.1f}s",
                flush=True,
            )

        if val_eval_every > 0 and val_trajectories and (steps_completed % val_eval_every == 0 or steps_completed == steps):
            v_cur = _eval_val_loss()
            if v_cur is not None:
                val_loss_history.append({"step": steps_completed, "val_ce_loss": v_cur})
                if verbose:
                    print(f"[SGQ4][stage1_val] step={steps_completed}/{steps} val_ce={v_cur:.5f}", flush=True)
                if best_val_loss is None or v_cur < best_val_loss:
                    best_val_loss = v_cur
                    best_val_step = steps_completed
                    if select_best_val_checkpoint:
                        best_lora_snapshot = {
                            mn: (lm.lora_a.detach().cpu().clone(), lm.lora_b.detach().cpu().clone())
                            for mn, lm in lora_modules.items()
                        }

    # Evaluate final val loss if stopped early on wall budget/OOM and not just evaluated
    if (stopped_on_wall_budget or stopped_on_oom) and val_eval_every > 0 and val_trajectories:
        if not val_loss_history or val_loss_history[-1]["step"] != steps_completed:
            v_end = _eval_val_loss()
            if v_end is not None:
                val_loss_history.append({"step": steps_completed, "val_ce_loss": v_end})
                if best_val_loss is None or v_end < best_val_loss:
                    best_val_loss = v_end
                    best_val_step = steps_completed
                    if select_best_val_checkpoint:
                        best_lora_snapshot = {
                            mn: (lm.lora_a.detach().cpu().clone(), lm.lora_b.detach().cpu().clone())
                            for mn, lm in lora_modules.items()
                        }

    restored_best_val_step: int | None = None
    if select_best_val_checkpoint and best_lora_snapshot is not None and best_val_step != steps_completed:
        with torch.no_grad():
            for mn, (a_cpu, b_cpu) in best_lora_snapshot.items():
                lora_modules[mn].lora_a.copy_(a_cpu.to(device=lora_modules[mn].lora_a.device, dtype=lora_modules[mn].lora_a.dtype))
                lora_modules[mn].lora_b.copy_(b_cpu.to(device=lora_modules[mn].lora_b.device, dtype=lora_modules[mn].lora_b.dtype))
        restored_best_val_step = best_val_step
    # Always recompute exact Dual-Gram penalty on the final saved adapter (eliminates 1-step lag & restore lag!)
    with torch.no_grad():
        final_adapter_g_pen = round(float(_compute_dual_gram_penalty().detach().cpu().item()), 6)
    if restored_best_val_step is not None and verbose:
        print(
            f"[SGQ4][stage1_val] restored best trained val checkpoint from step={best_val_step} "
            f"(val_ce={best_val_loss:.5f}, final_g_pen={final_adapter_g_pen:.6f})",
            flush=True,
        )

    # Compute exact KL metrics directly on the final saved adapter over held-out val slice (<=8 seqs) when KL active
    final_adapter_kl_act = kl_active_losses[-1]
    final_adapter_kl_fwd = kl_fwd_losses[-1]
    final_adapter_kl_rev = kl_rev_losses[-1]
    if float(kl_beta) > 0.0 and kl_mode != "none":
        probe_trajs = list(val_trajectories[:8]) if val_trajectories else list(kept[:4])
        if probe_trajs:
            was_tr_fin = bool(model.training)
            model.eval()
            f_act_s, f_fwd_s, f_rev_s, f_cnt = 0.0, 0.0, 0.0, 0
            try:
                with torch.no_grad():
                    for ptr in probe_trajs:
                        inp_p, amask_p, lbl_p, _ = _collate_micro_batch([ptr])
                        sl_p = lbl_p[:, 1:]
                        am_p = sl_p != -100
                        if bool(am_p.any().item()):
                            with _disable_lora_adapters():
                                rlog_p = _call_model_forward(inp_p, amask_p)[:, :-1, :][am_p].detach()
                            plog_p = _call_model_forward(inp_p, amask_p)[:, :-1, :][am_p].detach()
                            albl_p = sl_p[am_p]
                            _, _, ka_p, kf_p, kr_p = compute_chunked_ce_and_kl(
                                plog_p,
                                rlog_p,
                                albl_p,
                                kl_mode=kl_mode,
                                kl_beta=float(kl_beta),
                                chunk_tokens=int(kl_chunk_tokens),
                            )
                            f_act_s += ka_p
                            f_fwd_s += kf_p
                            f_rev_s += kr_p
                            f_cnt += 1
                            del rlog_p, plog_p, albl_p
                        del inp_p, amask_p, lbl_p, sl_p, am_p
            finally:
                if was_tr_fin:
                    model.train()
            if f_cnt > 0:
                final_adapter_kl_act = round(f_act_s / float(f_cnt), 6)
                final_adapter_kl_fwd = round(f_fwd_s / float(f_cnt), 6)
                final_adapter_kl_rev = round(f_rev_s / float(f_cnt), 6)

    # 5. Verify CPU-PLE remained BIT-FOR-BIT frozen during Stage-1 LoRA training
    ple_post = freeze_ple_parameters(model)
    require_ok(
        ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"],
        "ERR_PLE_MUTATED",
        "Frozen CPU-PLE weights changed during Stage-1 LoRA training!",
    )

    mean_fro_diff = round(sum(fro_diffs) / float(len(fro_diffs)), 6) if fro_diffs else 0.0
    res: dict[str, Any] = {
        "schema": "sgq4_stage1_sft_result.v2",
        "trajectories_input": len(trajectories),
        "trajectories_kept_adaptive_6_of_8": kept_adaptive_6_of_8,
        "trajectories_kept_hard_gt": kept_hard_gt,
        "trajectories_kept_clean_gt": kept_clean_gt,
        "trajectories_excluded_trivial_7_8": excluded_trivial_7_8,
        "trajectories_total_kept": len(kept),
        "lora_attached_modules": len(lora_modules),
        "lora_router_gate_modules": router_gate_lora_count,
        "lora_excluded_candidates": excluded_lora_candidates,
        "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
        "g_dual_source": "real_model_forward_activations",
        "g_dual_modules_calibrated": len(gram_by_module),
        "g_dual_benign_min_tokens": min_ben_toks,
        "g_dual_target_min_tokens": min_tgt_toks,
        "g_dual_benign_target_fro_diff": mean_fro_diff,
        "steps_planned": int(steps),
        "steps_completed": steps_completed,
        "stopped_on_wall_budget": stopped_on_wall_budget,
        "stopped_on_oom": stopped_on_oom,
        "train_tokens_processed": train_tokens_processed,
        "loss_first": losses[0],
        "loss_last": losses[-1],
        "ce_loss_first": ce_losses[0],
        "ce_loss_last": ce_losses[-1],
        "loss_decreased": losses[-1] < losses[0],
        "ce_loss_decreased": ce_losses[-1] < ce_losses[0],
        "dual_gram_norm_mode": dual_gram_norm_mode,
        "dual_gram_weight": float(dual_gram_weight),
        "dual_gram_penalty_last": final_adapter_g_pen,
        "dual_gram_penalty_last_step": g_dual_penalties[-1],
        "weighted_dual_gram_penalty_last": round(float(dual_gram_weight) * final_adapter_g_pen, 6),
        "dual_gram_penalty_max": max(g_dual_penalties),
        "dual_gram_penalty_history": g_dual_penalties,
        "kl_mode": kl_mode if float(kl_beta) > 0.0 else "none",
        "kl_beta": float(kl_beta),
        "kl_to_base_last": final_adapter_kl_act,
        "kl_to_base_last_train_step": kl_active_losses[-1],
        "weighted_kl_to_base_last": round(float(kl_beta) * final_adapter_kl_act, 6) if float(kl_beta) > 0.0 else 0.0,
        "kl_forward_to_base_last": final_adapter_kl_fwd,
        "kl_reverse_to_base_last": final_adapter_kl_rev,
        "kl_forward_to_base_last_train_step": kl_fwd_losses[-1],
        "kl_reverse_to_base_last_train_step": kl_rev_losses[-1],
        "kl_forward_history": kl_fwd_losses,
        "kl_reverse_history": kl_rev_losses,
        "ce_loss_history": ce_losses,
        "total_loss_history": losses,
        "val_loss_step0": val_loss_step0,
        "val_loss_history": val_loss_history,
        "best_val_loss": best_val_loss,
        "best_val_step": best_val_step,
        "restored_best_val_step": restored_best_val_step,
        "ple_frozen_tensors": ple_post["frozen_ple_tensors"],
        "ple_frozen_dtypes": ple_post["frozen_ple_dtypes"],
        "ple_bit_exact_unchanged": True,
        "ple_weights_sha256": ple_post["ple_weights_sha256"],
    }
    if return_lora_meta:
        res["lora_meta"] = {
            mn: {
                "rank": int(lm.rank),
                "scale": float(lm.scale),
                "in_features": int(lm.in_features),
                "out_features": int(lm.out_features),
                "is_router_gate": bool(lm.is_router_gate),
            }
            for mn, lm in sorted(lora_modules.items())
        }
    return res


# ---------------------------------------------------------------------------
# Real Modal H200 App Spec & Live Stage-0/1 Executor (P0-1)
# ---------------------------------------------------------------------------


def _remote_sgq4_h200_entrypoint(plan_json: str) -> str:
    """Global-scope remote H200 execution entrypoint for Modal `@app.function`."""
    import os as _os
    from pathlib import Path as _Path
    import sys as _sys
    import time as _time
    import torch as _torch

    _os.environ["HF_HOME"] = "/hf_cache"
    _os.environ["TOKENIZERS_PARALLELISM"] = "false"
    _sys.path.insert(0, "/root/sgq4")

    from sgq4_common import (
        SGQ4Error as _SGQ4Error,
        canonical_json_bytes as _cjson,
        dumps_pretty_json_lf as _djson,
        load_strict_json_file as _ljson,
        loads_strict_json as _lstr,
        require_ok as _req,
        sha256_bytes as _sha256b,
        write_atomic_text_lf as _watom,
    )
    from sgq4_dataset import materialize_record as _mat
    from modal_sgq4_stage01 import (
        DEFAULT_MAX_TRAIN_ROLLOUTS as _DEF_TRAIN_N,
        IMPLEMENTED_LIVE_STAGES as _IMPL_STAGES,
        MIN_STAGE1_LIFT_EVAL_PROBLEMS as _MIN_LIFT_N,
        STAGE0_CHECKPOINT_CHUNK_PROBLEMS as _CHUNK_N,
        STAGE0_DEADLINE_MARGIN_S as _DEADLINE_MARGIN_S,
        STAGE0_LEAN_TIMEOUT_S as _LEAN_TIMEOUT_S,
        STAGE0_LEANCHECKER_TIMEOUT_S as _LC_TIMEOUT_S,
        STAGE0_PASSK_ATTEMPTS as _PASSK_ATTEMPTS,
        STAGE0_REMOTE_VERIFY_WORKERS as _VERIFY_WORKERS,
        STAGE0_VLLM_BATCH_SIZE as _VLLM_BATCH_SZ,
        NvmlEnergyMonitor as _NvmlMon,
        _extract_candidate_proof as _extract_proof,
        _format_qwen4_chat_prompt_ids as _fmt_chat_ids,
        _read_checkpoint_bytes_mount_safe as _read_ckpt_bytes,
        _select_stratified_records as _stratify,
        _validate_resumed_passk_rows as _val_resumed,
        build_qwen4_cpu_ple_device_map as _dmap,
        evaluate_kg_sgq4_3_lift as _eval_lift,
        execute_stage0_eval_with_checkpoints as _exec_s0_ckpt,
        freeze_ple_parameters as _freeze_ple,
        load_stage0_progress_checkpoint as _load_ckpt,
        resolve_stage0_checkpoint_fingerprints as _resolve_ckpt_fps,
        run_pass_at_k_eval_loop as _run_passk,
        run_stage1_rejection_sft_torch as _run_s1,
        validate_stage0_rollout_receipt_doc as _val_s0_doc,
    )

    plan = _lstr(plan_json)
    cfg = plan["h200_config"]
    stg = str(cfg["stage"])
    model_id = str(cfg["model_id"])
    precision = str(cfg["precision_mode"])
    backend = str(cfg["inference_backend"])
    max_eval = int(plan.get("max_eval_problems", _MIN_LIFT_N))
    max_train_rollouts = int(plan.get("max_train_rollouts", _DEF_TRAIN_N))
    timeout_s = int(plan.get("budget_guard", {}).get("timeout_seconds", 2700))

    _req(stg in _IMPL_STAGES, "ERR_STAGE_REMOTE_UNIMPLEMENTED", f"Remote H200 execution not wired for stage={stg!r}")
    if stg != "stage1_sft":
        _req(_torch.cuda.is_available(), "ERR_REMOTE_NO_CUDA", "CUDA device unavailable inside H200 container")
        props = _torch.cuda.get_device_properties(0)
        gpu_vram_gib = float(props.total_memory) / float(1024 ** 3)
        _req(gpu_vram_gib >= 130.0, "ERR_REMOTE_NOT_H200", f"Expected H200 >=130 GiB VRAM, got {gpu_vram_gib:.2f} GiB")
    else:
        # Query H200 hardware via NVML BEFORE spawn so parent initializes ZERO CUDA context pre-Phase A!
        import pynvml as _pynvml  # type: ignore[import-not-found]
        _pynvml.nvmlInit()
        try:
            _h_gpu = _pynvml.nvmlDeviceGetHandleByIndex(0)
            _raw_name = _pynvml.nvmlDeviceGetName(_h_gpu)
            gpu_name_s1 = _raw_name.decode("utf-8", errors="replace") if isinstance(_raw_name, bytes) else str(_raw_name)
            _mem_info = _pynvml.nvmlDeviceGetMemoryInfo(_h_gpu)
            gpu_vram_gib = float(_mem_info.total) / float(1024 ** 3)
        finally:
            _pynvml.nvmlShutdown()
        _req(gpu_vram_gib >= 130.0, "ERR_REMOTE_NOT_H200", f"Expected H200 >=130 GiB VRAM, got {gpu_vram_gib:.2f} GiB")

    data_dir = _Path("/root/sgq4/data")
    ds_summary = _ljson(data_dir / "dataset_summary.json")
    ds_sha = str(ds_summary["payload_sha256"])
    mod_sources = _ljson(data_dir / "module_sources.json")
    test_all_recs = [
        _mat(_lstr(ln), mod_sources)
        for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    train_all_recs = [
        _mat(_lstr(ln), mod_sources)
        for ln in (data_dir / "train.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    val_all_recs = [
        _mat(_lstr(ln), mod_sources)
        for ln in (data_dir / "val.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    test_records = _stratify(test_all_recs, max_eval)
    train_rollout_records = _stratify(train_all_recs, max_train_rollouts)

    t_gpu0 = _time.monotonic()
    ckpt_dir = _Path("/checkpoints")
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    def _commit_ckpt_vol() -> None:
        try:
            import modal as _modal  # type: ignore[import-not-found]
            _modal.Volume.from_name("sgq4-v1-checkpoints").commit()
        except Exception as _exc:
            raise _SGQ4Error("ERR_VOLUME_COMMIT_FAIL", f"Failed to commit /checkpoints volume: {_exc}") from _exc

    if stg == "stage1_sft":
        from sgq4_stage1 import execute_stage1_remote_h200 as _exec_s1_h200
        try:
            stage_payload = _exec_s1_h200(
                plan=plan,
                data_dir=data_dir,
                ckpt_dir=ckpt_dir,
                ds_sha=ds_sha,
                test_all_recs=test_all_recs,
                t_gpu0=t_gpu0,
                timeout_s=timeout_s,
                commit_ckpt_vol_fn=_commit_ckpt_vol,
            )
        finally:
            try:
                import modal as _modal  # type: ignore[import-not-found]
                _modal.Volume.from_name("sgq4-v1-checkpoints").commit()
            except Exception:
                pass
            try:
                import modal as _modal  # type: ignore[import-not-found]
                _modal.Volume.from_name("sgq4-v1-hf-cache").commit()
            except Exception:
                pass
            _torch.cuda.empty_cache()

        gpu_wall_s = round(_time.monotonic() - t_gpu0, 3)
        peak_train_v = float(stage_payload.get("train_bundle", {}).get("peak_train_vram_gib", 0.0))
        peak_eval_v = (
            round(float(_torch.cuda.max_memory_allocated(0)) / float(1024 ** 3), 4)
            if _torch.cuda.is_initialized()
            else 0.0
        )
        out_s1 = {
            "schema": "sgq4_remote_h200_result.v1",
            "stage": stg,
            "gpu_name": gpu_name_s1,
            "gpu_vram_gib": round(gpu_vram_gib, 2),
            "peak_vram_allocated_gib": round(max(peak_train_v, peak_eval_v), 4),
            "total_gpu_s": gpu_wall_s,
            "nvml_telemetry": stage_payload.get("nvml_separated"),
            "stage_result": stage_payload,
        }
        return _cjson(out_s1).decode("utf-8")

    deadline_margin_s = (
        min(float(_DEADLINE_MARGIN_S), max(90.0, float(timeout_s) * 0.15))
        if timeout_s <= 1200
        else float(_DEADLINE_MARGIN_S)
    )
    deadline_mono = t_gpu0 + max(120.0, float(timeout_s) - deadline_margin_s)
    nvml = _NvmlMon(device_index=0, sample_interval_s=0.05, min_samples=30)
    nvml.start()
    total_gen_tokens = 0
    nvml_summary: dict[str, Any] | None = None

    def _get_tokens() -> int:
        return total_gen_tokens

    def _set_tokens(val: int) -> None:
        nonlocal total_gen_tokens
        total_gen_tokens = max(total_gen_tokens, int(val))

    try:
        if backend == "vllm" and stg == "stage0_baseline":
            _req(
                precision != "bf16_cpu_ple",
                "ERR_VLLM_CPU_PLE_UNSUPPORTED",
                "vLLM cannot selectively offload layers.1.ple.ple_embedding; use transformers for bf16_cpu_ple",
            )
            # Fail-fast pre-vLLM checkpoint preflight (~1s vs ~235s vLLM init!)
            _tji_pre = int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"])
            _costate_pre = bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"])
            _turns_pre = int(cfg["max_repair_turns"])
            _pre_fp, _pre_compat = _resolve_ckpt_fps(
                dataset_summary_payload_sha256=ds_sha,
                model_id=model_id,
                precision=precision,
                tji_jets=_tji_pre,
                k_attempts=_PASSK_ATTEMPTS,
                base_turns_per_problem=_turns_pre,
                use_costate_allocation=_costate_pre,
                test_records=test_records,
                train_rollout_records=train_rollout_records,
            )
            _ckpt_file = ckpt_dir / "stage0_progress_checkpoint.json"
            _pre_ckpt = _load_ckpt(
                _ckpt_file,
                expected_dataset_sha256=ds_sha,
                expected_fingerprint_sha256=_pre_fp,
                compatible_fingerprints=_pre_compat,
                strict_tamper=True,
            )
            if _pre_ckpt is None and (_ckpt_file.exists() or _ckpt_file.is_symlink()):
                raise _SGQ4Error(
                    "ERR_CHECKPOINT_FINGERPRINT_MISMATCH",
                    "Existing /checkpoints/stage0_progress_checkpoint.json did not match expected or Shot-1 compatible fingerprint; aborting pre-vLLM",
                )
            if _pre_ckpt is not None:
                _val_resumed(
                    list(_pre_ckpt.get("test_pass8_rows", [])),
                    test_records,
                    k_attempts=_PASSK_ATTEMPTS,
                    use_leanchecker_fresh=True,
                )
                _val_resumed(
                    list(_pre_ckpt.get("train_pass8_rows", [])),
                    train_rollout_records,
                    k_attempts=_PASSK_ATTEMPTS,
                    use_leanchecker_fresh=True,
                )
            print(
                f"[SGQ4][preflight_ckpt] resumed={_pre_ckpt is not None} "
                f"test={len(_pre_ckpt.get('test_pass8_rows', [])) if _pre_ckpt else 0}/{len(test_records)} "
                f"train={len(_pre_ckpt.get('train_pass8_rows', [])) if _pre_ckpt else 0}/{len(train_rollout_records)} "
                f"elapsed={_time.monotonic() - t_gpu0:.2f}s",
                flush=True,
            )

            from vllm import LLM, SamplingParams  # type: ignore[import-not-found]
            try:
                from vllm import TokensPrompt  # type: ignore[import-not-found]
            except Exception:
                TokensPrompt = None

            llm_kwargs: dict[str, Any] = {
                "model": model_id,
                "trust_remote_code": True,
                "download_dir": "/hf_cache",
                "dtype": "auto" if precision == "fp8_native" else "bfloat16",
                "tensor_parallel_size": 1,
                "gpu_memory_utilization": 0.88,
                "max_model_len": 8192,
                "enable_prefix_caching": True,
            }
            try:
                from vllm.engine.arg_utils import EngineArgs  # type: ignore[import-not-found]
                ea_fields = set(getattr(EngineArgs, "__dataclass_fields__", {}).keys())
                if "language_model_only" in ea_fields:
                    llm_kwargs["language_model_only"] = True
                if "disable_flashinfer_autotune" in ea_fields:
                    llm_kwargs["disable_flashinfer_autotune"] = True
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
                if "kernel_config" in llm_kwargs and "kernel_config" in str(_llm_te):
                    llm_kwargs.pop("kernel_config", None)
                    llm = LLM(**llm_kwargs)
                else:
                    raise
            tok = llm.get_tokenizer()
            seed_cursor = 20261206

            def _vllm_batch_proposer(prompts: list[str]) -> list[str]:
                nonlocal total_gen_tokens, seed_cursor
                out_texts: list[str] = []
                for start in range(0, len(prompts), _VLLM_BATCH_SZ):
                    sub = prompts[start : start + _VLLM_BATCH_SZ]
                    req_inputs: list[Any] = []
                    sps: list[Any] = []
                    for p_txt in sub:
                        p_ids = _fmt_chat_ids(tok, p_txt, max_input_tokens=7168)
                        req_inputs.append(
                            TokensPrompt(prompt_token_ids=p_ids)
                            if TokensPrompt is not None
                            else {"prompt_token_ids": p_ids}
                        )
                        sps.append(
                            SamplingParams(
                                temperature=0.7,
                                top_p=0.8,
                                top_k=20,
                                max_tokens=512,
                                seed=seed_cursor,
                            )
                        )
                        seed_cursor += 1
                    outs = llm.generate(req_inputs, sps, use_tqdm=False)
                    for req_out in outs:
                        comp = req_out.outputs[0]
                        total_gen_tokens += max(1, len(comp.token_ids))
                        out_texts.append(_extract_proof(comp.text))
                return out_texts

            tji_k = int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"])
            s0_out = _exec_s0_ckpt(
                dataset_summary_payload_sha256=ds_sha,
                model_id=model_id,
                precision=precision,
                test_records=test_records,
                train_rollout_records=train_rollout_records,
                tji_jets=tji_k,
                use_costate_allocation=bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"]),
                base_turns_per_problem=int(cfg["max_repair_turns"]),
                k_attempts=_PASSK_ATTEMPTS,
                axiom_mode="pure_init",
                use_leanchecker_fresh=True,
                batch_proposer_fn=_vllm_batch_proposer,
                verify_workers=_VERIFY_WORKERS,
                batch_problems_per_chunk=_CHUNK_N,
                lean_timeout_s=_LEAN_TIMEOUT_S,
                leanchecker_timeout_s=_LC_TIMEOUT_S,
                deadline_monotonic=deadline_mono,
                checkpoint_dir=ckpt_dir,
                commit_fn=_commit_ckpt_vol,
                nvml_snapshot_fn=lambda: nvml.snapshot(total_tokens=total_gen_tokens),
                get_total_tokens_fn=_get_tokens,
                set_total_tokens_fn=_set_tokens,
                verbose=True,
            )
            test_pass8 = s0_out["test_pass8"]
            train_pass8 = s0_out["train_pass8"]
            stage_repair = s0_out["stage_repair"]
            s0_rcpt = s0_out["s0_rcpt"]
            rcpt_validated = bool(s0_out["rcpt_validated"])
            rcpt_validation_error = s0_out["rcpt_validation_error"]
            kept_6_of_8_count = int(s0_out["kept_6_of_8_count"])

            # Clean NVML teardown BEFORE final `/checkpoints` commit & function exit!
            nvml_summary = nvml.stop_and_summarize(total_tokens=total_gen_tokens)
            nvml_path = ckpt_dir / "stage0_nvml_telemetry.json"
            _watom(nvml_path, _djson(nvml_summary))
            rcpt_path = ckpt_dir / "stage0_verified_pass8_rollouts.json"
            if s0_rcpt is not None:
                _watom(rcpt_path, _djson(s0_rcpt))
            _commit_ckpt_vol()

            stage_payload = dict(stage_repair)
            stage_payload["test_pass8_eval"] = test_pass8
            stage_payload["train_pass8_rollouts_count"] = len(train_pass8["records"])
            stage_payload["train_pass8_pass1_bp"] = int(train_pass8["pass1_bp"])
            stage_payload["train_pass8_pass8_bp"] = int(train_pass8["passk_bp"])
            stage_payload["train_kept_adaptive_6_of_8_count"] = kept_6_of_8_count
            stage_payload["prefix_cache_stats"] = s0_out["prefix_cache_stats"]
            stage_payload["checkpoint_commits_count"] = int(s0_out["checkpoint_commits_count"])
            stage_payload["resumed_from_checkpoint"] = bool(s0_out["resumed_from_checkpoint"])
            stage_payload["stage0_nvml_telemetry_path"] = str(nvml_path)
            stage_payload["stage0_rollout_receipt_validated"] = rcpt_validated
            stage_payload["stage0_rollout_receipt_validation_error"] = rcpt_validation_error
            stage_payload["stage0_rollout_receipt_path"] = str(rcpt_path) if s0_rcpt is not None else None
            stage_payload["stage0_rollout_receipt_sha256"] = (
                _sha256b(_read_ckpt_bytes(rcpt_path)) if s0_rcpt is not None else None
            )
            stage_payload["stage0_rollout_receipt_payload_sha256"] = s0_rcpt["payload_sha256"] if s0_rcpt is not None else None
            stage_payload["stage0_rollout_receipt"] = s0_rcpt
        else:
            from accelerate import init_empty_weights as _init_empty  # type: ignore[import-not-found]
            from accelerate.utils import check_device_map as _check_dmap  # type: ignore[import-not-found]
            from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

            try:
                from transformers import AutoModelForImageTextToText  # type: ignore[import-not-found]
                model_cls = AutoModelForImageTextToText
            except Exception:
                model_cls = AutoModelForCausalLM

            tok = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True, cache_dir="/hf_cache")
            load_kwargs: dict[str, Any] = {
                "trust_remote_code": True,
                "cache_dir": "/hf_cache",
                "low_cpu_mem_usage": True,
                "dtype": "auto" if precision == "fp8_native" else _torch.bfloat16,
            }
            if precision == "bf16_cpu_ple":
                # P1-2: Build exact 100%-covering device_map directly from 0-byte meta model tree
                model_cfg = AutoConfig.from_pretrained(model_id, trust_remote_code=True, cache_dir="/hf_cache")
                with _init_empty():
                    meta_model = model_cls.from_config(model_cfg, trust_remote_code=True)
                verified_dmap = _dmap(model=meta_model, gpu_device="cuda:0")
                _check_dmap(meta_model, verified_dmap)
                del meta_model
                load_kwargs["device_map"] = verified_dmap
            else:
                load_kwargs["device_map"] = "cuda:0"
            try:
                model = model_cls.from_pretrained(model_id, **load_kwargs)
            except TypeError:
                load_kwargs["torch_dtype"] = load_kwargs.pop("dtype")
                model = model_cls.from_pretrained(model_id, **load_kwargs)
            if precision == "bf16_cpu_ple":
                ple_info = _freeze_ple(model)
                _req(ple_info["frozen_ple_tensors"] >= 1, "ERR_PLE_NOT_FOUND", "Loaded bf16_cpu_ple model missing PLE tensors")
            else:
                ple_info = {"frozen_ple_tensors": 0}

            def _hf_proposer_factory(rec: dict[str, Any], tji_spec: dict[str, Any]) -> Callable[[int, str, str], str]:
                def _propose(turn: int, _stmt: str, fb: str) -> str:
                    nonlocal total_gen_tokens
                    jet = tji_spec["prompts"][(turn - 1) % len(tji_spec["prompts"])]
                    prompt = jet["prompt"]
                    if fb:
                        prompt += f"\nPrevious Lean 4.36.0 compiler error:\n{fb[:800]}\nFix the proof:\n"
                    p_ids = _fmt_chat_ids(tok, prompt, max_input_tokens=7168)
                    input_tensor = _torch.tensor([p_ids], dtype=_torch.long, device="cuda:0")
                    attn_mask = _torch.ones_like(input_tensor)
                    with _torch.no_grad():
                        out_ids = model.generate(
                            input_ids=input_tensor,
                            attention_mask=attn_mask,
                            max_new_tokens=512,
                            do_sample=True,
                            temperature=0.7,
                            top_p=0.8,
                        )
                    gen_ids = out_ids[0, input_tensor.shape[1] :]
                    total_gen_tokens += max(1, int(gen_ids.numel()))
                    return _extract_proof(tok.decode(gen_ids, skip_special_tokens=True))

                return _propose

            if stg == "stage0_baseline":
                model.eval()
                tji_k = int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"])
                s0_out = _exec_s0_ckpt(
                    dataset_summary_payload_sha256=ds_sha,
                    model_id=model_id,
                    precision=precision,
                    test_records=test_records,
                    train_rollout_records=train_rollout_records,
                    tji_jets=tji_k,
                    use_costate_allocation=bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"]),
                    base_turns_per_problem=int(cfg["max_repair_turns"]),
                    k_attempts=_PASSK_ATTEMPTS,
                    axiom_mode="pure_init",
                    use_leanchecker_fresh=True,
                    proposer_factory=_hf_proposer_factory,
                    verify_workers=_VERIFY_WORKERS,
                    batch_problems_per_chunk=_CHUNK_N,
                    lean_timeout_s=_LEAN_TIMEOUT_S,
                    leanchecker_timeout_s=_LC_TIMEOUT_S,
                    deadline_monotonic=deadline_mono,
                    checkpoint_dir=ckpt_dir,
                    commit_fn=_commit_ckpt_vol,
                    nvml_snapshot_fn=lambda: nvml.snapshot(total_tokens=total_gen_tokens),
                    get_total_tokens_fn=_get_tokens,
                    set_total_tokens_fn=_set_tokens,
                    verbose=True,
                )
                test_pass8 = s0_out["test_pass8"]
                train_pass8 = s0_out["train_pass8"]
                stage_repair = s0_out["stage_repair"]
                s0_rcpt = s0_out["s0_rcpt"]
                rcpt_validated = bool(s0_out["rcpt_validated"])
                rcpt_validation_error = s0_out["rcpt_validation_error"]
                kept_6_of_8_count = int(s0_out["kept_6_of_8_count"])

                nvml_summary = nvml.stop_and_summarize(total_tokens=total_gen_tokens)
                nvml_path = ckpt_dir / "stage0_nvml_telemetry.json"
                _watom(nvml_path, _djson(nvml_summary))
                rcpt_path = ckpt_dir / "stage0_verified_pass8_rollouts.json"
                if s0_rcpt is not None:
                    _watom(rcpt_path, _djson(s0_rcpt))
                _commit_ckpt_vol()

                stage_payload = dict(stage_repair)
                stage_payload["ple_freeze_info"] = ple_info
                stage_payload["test_pass8_eval"] = test_pass8
                stage_payload["train_pass8_rollouts_count"] = len(train_pass8["records"])
                stage_payload["train_pass8_pass1_bp"] = int(train_pass8["pass1_bp"])
                stage_payload["train_pass8_pass8_bp"] = int(train_pass8["passk_bp"])
                stage_payload["train_kept_adaptive_6_of_8_count"] = kept_6_of_8_count
                stage_payload["prefix_cache_stats"] = s0_out["prefix_cache_stats"]
                stage_payload["checkpoint_commits_count"] = int(s0_out["checkpoint_commits_count"])
                stage_payload["resumed_from_checkpoint"] = bool(s0_out["resumed_from_checkpoint"])
                stage_payload["stage0_nvml_telemetry_path"] = str(nvml_path)
                stage_payload["stage0_rollout_receipt_validated"] = rcpt_validated
                stage_payload["stage0_rollout_receipt_validation_error"] = rcpt_validation_error
                stage_payload["stage0_rollout_receipt_path"] = str(rcpt_path) if s0_rcpt is not None else None
                stage_payload["stage0_rollout_receipt_sha256"] = (
                    _sha256b(_read_ckpt_bytes(rcpt_path)) if s0_rcpt is not None else None
                )
                stage_payload["stage0_rollout_receipt_payload_sha256"] = s0_rcpt["payload_sha256"] if s0_rcpt is not None else None
                stage_payload["stage0_rollout_receipt"] = s0_rcpt
            else:
                raise _SGQ4Error("ERR_STAGE_REMOTE_UNIMPLEMENTED", f"Remote H200 execution not wired for stage={stg!r}")
    finally:
        if nvml_summary is None:
            nvml_summary = nvml.stop_and_summarize(total_tokens=total_gen_tokens)
            try:
                _watom(ckpt_dir / "stage0_nvml_telemetry.json", _djson(nvml_summary))
            except Exception:
                pass
        try:
            import modal as _modal  # type: ignore[import-not-found]
            _modal.Volume.from_name("sgq4-v1-checkpoints").commit()
        except Exception:
            pass
        try:
            import modal as _modal  # type: ignore[import-not-found]
            _modal.Volume.from_name("sgq4-v1-hf-cache").commit()
        except Exception:
            pass
        _torch.cuda.empty_cache()

    gpu_wall_s = round(_time.monotonic() - t_gpu0, 3)
    out = {
        "schema": "sgq4_remote_h200_result.v1",
        "stage": stg,
        "gpu_name": str(props.name),
        "gpu_vram_gib": round(gpu_vram_gib, 2),
        "peak_vram_allocated_gib": round(float(_torch.cuda.max_memory_allocated(0)) / float(1024 ** 3), 4),
        "total_gpu_s": gpu_wall_s,
        "nvml_telemetry": nvml_summary,
        "stage_result": stage_payload,
    }
    return _cjson(out).decode("utf-8")


def build_modal_h200_app_spec(
    *,
    stage: str,
    timeout_seconds: int,
    inference_backend: str = "transformers",
) -> tuple[Any, Any]:
    """Construct real `modal.App` + `@app.function(gpu='H200', ...)` with Lean 4.36.0 & HF cache Volume.

    Does NOT deploy or execute anything on construction — safe for local import/inspection.
    """
    import modal  # type: ignore[import-not-found]

    app = modal.App("exp-sgq4-v1-qwen4-h200")
    hf_vol = modal.Volume.from_name("sgq4-v1-hf-cache", create_if_missing=True)
    ckpt_vol = modal.Volume.from_name("sgq4-v1-checkpoints", create_if_missing=True)

    lean_install_cmd = (
        "curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst "
        "| tar --zstd -xf - -C /usr/local --strip-components=1"
    )
    lean_verify_cmd = "lean --version && test -x /usr/local/bin/leanchecker && command -v prlimit"

    if inference_backend == "vllm" or stage == "stage1_sft":
        # Official vllm/vllm-openai:qwen4 ships Python 3.14 + CUDA 13.2 + Qwen4 vLLM/torch/transformers;
        # clear ENTRYPOINT and expose `python` on PATH during base setup so Modal detects Python cleanly.
        extra_stage1_cmds: list[str] = []
        if stage == "stage1_sft":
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
    else:
        pip_pkgs = [
            "torch>=2.10.0",
            "transformers>=5.26.0",
            "tiktoken",
            "accelerate",
            "peft",
            "safetensors",
            "numpy",
            "nvidia-ml-py",
        ]
        base_image = (
            modal.Image.debian_slim(python_version="3.12")
            .apt_install("curl", "zstd", "tar", "git", "util-linux", "ca-certificates")
            .run_commands(lean_install_cmd, lean_verify_cmd)
            .pip_install(*pip_pkgs)
        )

    image = (
        base_image
        .env({"PYTHONPATH": "/root/sgq4", "PYTHONDONTWRITEBYTECODE": "1"})
        .add_local_file(str(STUDY_DIR / "sgq4_common.py"), remote_path="/root/sgq4/sgq4_common.py")
        .add_local_file(str(STUDY_DIR / "sgq4_dataset.py"), remote_path="/root/sgq4/sgq4_dataset.py")
        .add_local_file(str(STUDY_DIR / "sgq4_lean_verifier.py"), remote_path="/root/sgq4/sgq4_lean_verifier.py")
        .add_local_file(str(STUDY_DIR / "modal_sgq4_stage01.py"), remote_path="/root/sgq4/modal_sgq4_stage01.py")
        .add_local_file(str(STUDY_DIR / "sgq4_stage1.py"), remote_path="/root/sgq4/sgq4_stage1.py")
        .add_local_file(str(STUDY_DIR / "prereg_sgq4_v1.json"), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_file(
            str(STUDY_DIR / "PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json"),
            remote_path="/root/sgq4/PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json",
        )
        .add_local_file(
            str(STUDY_DIR / "PREREG_AMENDMENT_002_STAGE1.json"),
            remote_path="/root/sgq4/PREREG_AMENDMENT_002_STAGE1.json",
        )
        .add_local_file(
            str(STUDY_DIR / "PREREG_AMENDMENT_003_STAGE1B_SOP25.json"),
            remote_path="/root/sgq4/PREREG_AMENDMENT_003_STAGE1B_SOP25.json",
        )
        .add_local_dir(str(STUDY_DIR / "data"), remote_path="/root/sgq4/data")
    )

    if __name__ == "__main__":
        remote_target = importlib.import_module("modal_sgq4_stage01")._remote_sgq4_h200_entrypoint
    else:
        remote_target = _remote_sgq4_h200_entrypoint

    run_remote_sgq4_h200 = app.function(
        image=image,
        gpu="H200",
        cpu=H200_CONTAINER_CPUS,
        memory=int(H200_CONTAINER_RAM_GIB * 1024),
        timeout=int(timeout_seconds),
        volumes={"/hf_cache": hf_vol, "/checkpoints": ckpt_vol},
        serialized=False,
    )(remote_target)

    return app, run_remote_sgq4_h200


def execute_live_modal_stage(
    *,
    plan: dict[str, Any],
    h4_clearance_sha: str,
    h4_receipt_path: Path,
    spend_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
    stage0_rollout_receipt_path: Path | None = None,
    remote_executor: Callable[[str], str] | None = None,
    update_ledger: bool = True,
) -> dict[str, Any]:
    """Execute live Modal H200 Stage-0/1 with cryptographic H4 clearance + crash-proof `try/finally` receipt."""
    budget = plan["budget_guard"]
    stage = str(budget["stage"])
    # P1-5: Reject unimplemented remote stages BEFORE any H4 check or Modal App construction!
    require_ok(
        stage in IMPLEMENTED_LIVE_STAGES,
        "ERR_STAGE_REMOTE_UNIMPLEMENTED",
        f"Live Modal H200 execution is not implemented for stage={stage!r}; only {sorted(IMPLEMENTED_LIVE_STAGES)} are executable",
    )
    # P0-2: Stage-1 MUST carry a verified Stage-0 Pass@8 rollout receipt before Modal dispatch!
    remote_plan = dict(plan)
    if stage == "stage1_sft":
        expected_s0_sha = str(plan.get("stage0_rollouts_sha256", ""))
        require_ok(
            bool(expected_s0_sha) and HEX64_RE.match(expected_s0_sha) is not None,
            "ERR_STAGE0_ROLLOUTS_MISSING",
            "Stage-1 live execution requires verified stage0_rollouts_sha256 in plan",
        )
        if "stage0_rollout_receipt" not in remote_plan and stage0_rollout_receipt_path is not None:
            s0_val = load_and_validate_stage0_rollout_receipt(
                stage0_rollout_receipt_path,
                expected_sha256=expected_s0_sha,
                dataset_summary_path=DATASET_SUMMARY_PATH,
                min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
            )
            remote_plan["stage0_rollout_receipt"] = s0_val["doc"]
            # Attach exact paired Stage-0 A0 Pass@1 solved vector from stage0_live_h200_result.json when aligned
            s0_live_p = ARTIFACTS_DIR / "stage0_live_h200_result.json"
            if s0_live_p.is_file():
                s0_live_doc = load_strict_json_file(s0_live_p)
                s0_p8_recs = s0_live_doc.get("stage_result", {}).get("test_pass8_eval", {}).get("records", [])
                tb_rids = list(s0_val["doc"]["test_eval_baseline"]["record_ids"])
                if len(s0_p8_recs) == len(tb_rids) and all(
                    str(r.get("record_id")) == rid for r, rid in zip(s0_p8_recs, tb_rids)
                ):
                    remote_plan["stage0_a0_pass1_solved"] = [bool(r.get("pass_at_1")) for r in s0_p8_recs]

    s1_variant = str(plan.get("stage1_variant", "stage1_a3"))
    require_ok(s1_variant in STAGE1_VARIANTS, "ERR_STAGE1_VARIANT", f"Invalid stage1_variant={s1_variant!r}")
    if stage == "stage1_sft" and s1_variant == "stage1_a3" and remote_executor is None:
        require_ok(
            not (ARTIFACTS_DIR / "stage1_lift_receipt.json").is_file(),
            "ERR_STAGE1_SEALED_OVERWRITE",
            "Refusing to run legacy stage1_a3 live over sealed artifacts/stage1_lift_receipt.json; pass --stage1-variant stage1b_sop25",
        )
    expected_amend3_sha: str | None = None
    if stage == "stage1_sft" and s1_variant == "stage1b_sop25":
        expected_amend3_sha = str(plan.get("prereg_amendment_003_sha256", ""))
        require_ok(
            bool(expected_amend3_sha) and HEX64_RE.match(expected_amend3_sha) is not None,
            "ERR_PREREG_AMEND3_MISSING",
            "stage1b_sop25 live execution requires prereg_amendment_003_sha256 in plan",
        )

    clearance = verify_h4_clearance_receipt(
        h4_clearance_sha,
        h4_receipt_path,
        prereg_path=PREREG_PATH,
        dataset_summary_path=DATASET_SUMMARY_PATH,
        expected_amendment_003_sha256=expected_amend3_sha,
    )
    hard_budget_usd = float(budget["hard_budget_usd"])
    timeout_seconds = int(budget["timeout_seconds"])
    backend = str(plan["h200_config"]["inference_backend"])
    if stage == "stage1_sft" and s1_variant == "stage1b_sop25":
        require_ok(
            hard_budget_usd <= STAGE1B_HARD_BUDGET_CAP_USD + 1e-9,
            "ERR_STAGE1B_BUDGET_CAP",
            f"EXP-SGQ4-V1B hard_budget_usd=${hard_budget_usd:.4f} exceeds conservative cap ${STAGE1B_HARD_BUDGET_CAP_USD:.2f}",
        )
        worst_all_in_live = round((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
        require_ok(
            worst_all_in_live <= hard_budget_usd + 1e-9 and worst_all_in_live <= STAGE1B_HARD_BUDGET_CAP_USD + 1e-9,
            "ERR_STAGE1B_SETTLED_TIMEOUT_CAP",
            f"EXP-SGQ4-V1B worst-case all-in settled cost ${worst_all_in_live:.4f} (timeout={timeout_seconds}s x ${H200_ALL_IN_SETTLED_RATE_USD_PER_HR:.2f}/hr) exceeds cap ${min(hard_budget_usd, STAGE1B_HARD_BUDGET_CAP_USD):.2f}",
        )

    if remote_executor is None:
        enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, check_active_cli=True)
        query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    default_rcpt_name = (
        "MODAL_SPEND_RECEIPT_STAGE1B.json"
        if (stage == "stage1_sft" and s1_variant == "stage1b_sop25")
        else "MODAL_SPEND_RECEIPT.json"
    )
    receipt_out = spend_receipt_path if spend_receipt_path is not None else (ARTIFACTS_DIR / default_rcpt_name)
    ledger_out = ledger_path if ledger_path is not None else SPEND_LEDGER_PATH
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
            app, remote_fn = build_modal_h200_app_spec(
                stage=stage,
                timeout_seconds=timeout_seconds,
                inference_backend=backend,
            )
            with _modal_mod.enable_output():
                with app.run():
                    raw_json = remote_fn.remote(plan_json)
        remote_res = loads_strict_json(raw_json)
        require_ok(type(remote_res) is dict, "ERR_REMOTE_JSON_TYPE", "Remote H200 result must be JSON dict")
        gpu_name = str(remote_res.get("gpu_name", gpu_name))
        total_gpu_s = float(remote_res.get("total_gpu_s", 0.0))
    except Exception as exc:
        run_err = f"{type(exc).__name__}: {exc}"
        raise
    finally:
        client_wall_s = max(0.0, time.monotonic() - t0)
        active_post: int | None = None
        if remote_executor is None:
            try:
                for _poll_i in range(4):
                    dep = query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=False)
                    active_post = int(dep["active_apps"])
                    if active_post == 0 or _poll_i == 3:
                        break
                    time.sleep(1.5)
            except Exception:
                active_post = None
        else:
            active_post = 0
        receipt_status = "FAILED"
        if run_err is None:
            receipt_status = "OK"
            if stage == "stage0_baseline" and isinstance(remote_res, dict):
                sr_chk = remote_res.get("stage_result")
                if isinstance(sr_chk, dict):
                    tp8_chk = sr_chk.get("test_pass8_eval") if isinstance(sr_chk.get("test_pass8_eval"), dict) else {}
                    is_trunc = bool(
                        sr_chk.get("deadline_truncated")
                        or tp8_chk.get("deadline_truncated")
                        or (sr_chk.get("stage0_rollout_receipt") is None and sr_chk.get("stage0_rollout_receipt_path") is None)
                    )
                    if is_trunc:
                        receipt_status = "PARTIAL_TRUNCATED"
                    elif sr_chk.get("stage0_rollout_receipt_validated") is False:
                        receipt_status = "VALIDATION_FAILED"
            elif stage == "stage1_sft" and isinstance(remote_res, dict):
                sr_chk = remote_res.get("stage_result")
                if isinstance(sr_chk, dict):
                    s1_p8_chk = sr_chk.get("stage1_pass8_eval") if isinstance(sr_chk.get("stage1_pass8_eval"), dict) else {}
                    is_s1_trunc = bool(
                        sr_chk.get("deadline_truncated")
                        or s1_p8_chk.get("deadline_truncated")
                        or sr_chk.get("stage1_lift_receipt") is None
                    )
                    if is_s1_trunc:
                        receipt_status = "PARTIAL_TRUNCATED"
        spend_receipt = _write_spend_receipt_safe(
            receipt_out,
            ledger_out,
            stage=stage,
            status=receipt_status,
            gpu_name=gpu_name,
            hard_budget_usd=hard_budget_usd,
            total_gpu_s=total_gpu_s,
            client_wall_s=client_wall_s,
            h4_clearance_sha=clearance["h4_clearance_sha256"],
            active_apps_post=active_post,
            error=run_err,
            update_ledger=update_ledger,
        )
        if remote_res is not None:
            remote_res["spend_receipt"] = spend_receipt
            if remote_executor is None and stage == "stage0_baseline":
                sr = remote_res.get("stage_result")
                if (
                    isinstance(sr, dict)
                    and sr.get("stage0_rollout_receipt_validated") is True
                    and isinstance(sr.get("stage0_rollout_receipt"), dict)
                ):
                    local_rcpt_path = ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json"
                    rcpt_doc = sr.pop("stage0_rollout_receipt")
                    write_atomic_text_lf(local_rcpt_path, dumps_pretty_json_lf(rcpt_doc))
                    local_rcpt_sha = sha256_bytes(read_regular_bytes(local_rcpt_path, allow_private_0600=True))
                    sr["local_stage0_rollout_receipt_path"] = str(local_rcpt_path.relative_to(STUDY_DIR))
                    sr["local_stage0_rollout_receipt_sha256"] = local_rcpt_sha
                write_atomic_text_lf(
                    ARTIFACTS_DIR / "stage0_live_h200_result.json",
                    dumps_pretty_json_lf(remote_res),
                )
            elif remote_executor is None and stage == "stage1_sft":
                sr = remote_res.get("stage_result")
                art_pfx = "stage1b" if s1_variant == "stage1b_sop25" else "stage1"
                if isinstance(sr, dict):
                    if isinstance(sr.get("stage1_lift_receipt"), dict):
                        local_lift_p = ARTIFACTS_DIR / f"{art_pfx}_lift_receipt.json"
                        write_atomic_text_lf(local_lift_p, dumps_pretty_json_lf(sr["stage1_lift_receipt"]))
                        sr["local_stage1_lift_receipt_path"] = str(local_lift_p.relative_to(STUDY_DIR))
                        sr["local_stage1_lift_receipt_sha256"] = sha256_bytes(
                            read_regular_bytes(local_lift_p, allow_private_0600=True)
                        )
                    if isinstance(sr.get("stage1_verified_test_proofs"), dict):
                        local_proofs_p = ARTIFACTS_DIR / f"{art_pfx}_verified_test_proofs.json"
                        proofs_doc = sr.pop("stage1_verified_test_proofs")
                        write_atomic_text_lf(local_proofs_p, dumps_pretty_json_lf(proofs_doc))
                        sr["local_stage1_verified_test_proofs_path"] = str(local_proofs_p.relative_to(STUDY_DIR))
                        sr["local_stage1_verified_test_proofs_sha256"] = sha256_bytes(
                            read_regular_bytes(local_proofs_p, allow_private_0600=True)
                        )
                write_atomic_text_lf(
                    ARTIFACTS_DIR / f"{art_pfx}_live_h200_result.json",
                    dumps_pretty_json_lf(remote_res),
                )

    return remote_res


# ---------------------------------------------------------------------------
# Dry-Run Staging Plan & Complete Zero-Spend CPU Selftest (Tiny Mock Model)
# ---------------------------------------------------------------------------


def run_dry_run_plan(
    *,
    profile: str,
    stage: str,
    hard_budget_usd: float,
    timeout_seconds: int,
    model_id: str,
    precision: str,
    inference_backend: str = "transformers",
    tji_jets: int = 4,
    costate_allocation: bool = True,
    max_eval_problems: int = DEFAULT_MAX_EVAL_PROBLEMS,
    max_train_rollouts: int = DEFAULT_MAX_TRAIN_ROLLOUTS,
    stage1_kill_gate_passed: bool = False,
    stage3_parent_verified: bool = False,
    stage0_rollouts_receipt_path: Path | None = None,
    stage0_rollouts_sha: str = "",
    stage1_lift_receipt_path: Path | None = None,
    stage1_lift_sha: str = "",
    stage0_retry_reallocation_usd: float = 0.0,
    stage1_variant: str = "stage1_a3",
    check_active_cli: bool = True,
    ledger_path: Path | None = None,
) -> dict[str, Any]:
    """Validate profile, prereg, cumulative $107 budget, dataset summary, stage receipts, and H200 feasibility ($0.00)."""
    enforce_modal_profile_guard(profile, check_active_cli=check_active_cli)
    require_ok(stage1_variant in STAGE1_VARIANTS, "ERR_STAGE1_VARIANT", f"Invalid stage1_variant={stage1_variant!r}")
    if stage == "stage1_sft" and stage1_variant == "stage1b_sop25":
        require_ok(
            float(hard_budget_usd) <= STAGE1B_HARD_BUDGET_CAP_USD + 1e-9,
            "ERR_STAGE1B_BUDGET_CAP",
            f"EXP-SGQ4-V1B hard_budget_usd=${float(hard_budget_usd):.4f} exceeds conservative cap ${STAGE1B_HARD_BUDGET_CAP_USD:.2f}",
        )
        worst_all_in_plan = round((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
        require_ok(
            worst_all_in_plan <= float(hard_budget_usd) + 1e-9 and worst_all_in_plan <= STAGE1B_HARD_BUDGET_CAP_USD + 1e-9,
            "ERR_STAGE1B_SETTLED_TIMEOUT_CAP",
            f"EXP-SGQ4-V1B worst-case all-in settled cost ${worst_all_in_plan:.4f} (timeout={timeout_seconds}s x ${H200_ALL_IN_SETTLED_RATE_USD_PER_HR:.2f}/hr) exceeds cap ${min(float(hard_budget_usd), STAGE1B_HARD_BUDGET_CAP_USD):.2f}",
        )
        require_ok(
            PREREG_AMENDMENT_003_PATH.is_file(),
            "ERR_PREREG_AMEND3_MISSING",
            "Missing PREREG_AMENDMENT_003_STAGE1B_SOP25.json for stage1b_sop25",
        )
    require_ok(
        is_strict_int(max_eval_problems) and 1 <= max_eval_problems <= 788,
        "ERR_MAX_EVAL_PROBLEMS",
        f"max_eval_problems must be in [1, 788], got {max_eval_problems!r}",
    )
    require_ok(
        is_strict_int(max_train_rollouts) and 1 <= max_train_rollouts <= 512,
        "ERR_MAX_TRAIN_ROLLOUTS",
        f"max_train_rollouts must be in [1, 512], got {max_train_rollouts!r}",
    )
    prereg = load_strict_json_file(PREREG_PATH)
    require_ok(prereg["study_id"] == "EXP-SGQ4-V1", "ERR_PREREG_STUDY_ID", "Unexpected prereg study_id")
    require_ok(
        prereg["immutable_anchors"]["required_modal_profile"] == REQUIRED_MODAL_PROFILE,
        "ERR_PREREG_PROFILE_MISMATCH",
        "Prereg modal profile mismatch",
    )
    ledger = load_spend_ledger(ledger_path)
    prior_total = float(ledger["cumulative_total_usd"])
    prior_stage = float(ledger["cumulative_usd_by_stage"].get(stage, 0.0))
    prior_stage0 = float(ledger["cumulative_usd_by_stage"].get("stage0_baseline", 0.0))

    budget = enforce_stage_budget_guard(
        stage,
        hard_budget_usd,
        timeout_seconds,
        stage1_kill_gate_passed=stage1_kill_gate_passed,
        stage3_parent_verified=stage3_parent_verified,
        prior_total_spend_usd=prior_total,
        prior_stage_spend_usd=prior_stage,
        prior_stage0_spend_usd=prior_stage0,
        stage0_retry_reallocation_usd=stage0_retry_reallocation_usd,
        prereg=prereg,
    )

    # P1-5: Gate Stage-2 & Stage-3 explicitly behind a cryptographically verified Stage-1 KG-SGQ4-3 lift receipt,
    # AND reject unimplemented remote stages BEFORE any Modal App/Image/H200 is constructed!
    if stage in ("stage2_grpo", "stage3_quant_eval"):
        verify_stage1_lift_receipt(
            stage1_lift_receipt_path,
            expected_sha256=stage1_lift_sha,
            dataset_summary_path=DATASET_SUMMARY_PATH,
            prereg_path=PREREG_PATH,
        )
    require_ok(
        stage in IMPLEMENTED_LIVE_STAGES,
        "ERR_STAGE_REMOTE_UNIMPLEMENTED",
        f"Remote H200 execution is not implemented for stage={stage!r}; only {sorted(IMPLEMENTED_LIVE_STAGES)} are supported",
    )

    ds_summary = load_strict_json_file(DATASET_SUMMARY_PATH)
    require_ok(
        ds_summary["quarantine_policy"]["meta_or_private_taint_admitted"] == 0,
        "ERR_DATASET_TAINTED",
        "Dataset summary indicates Meta/private taint",
    )
    require_ok(
        ds_summary["split_invariants"]["cross_split_statement_overlap"] == 0,
        "ERR_DATASET_LEAK",
        "Dataset summary indicates cross-split statement overlap",
    )
    require_ok(
        ds_summary["split_invariants"].get("cross_split_alpha_overlap", 0) == 0,
        "ERR_DATASET_ALPHA_LEAK",
        "Dataset summary indicates cross-split alpha-renaming overlap",
    )

    # P0-2 + P1-4: Stage-1 SFT strictly requires verified Stage-0 Pass@8 rollout receipt & powered n >= 200 eval
    s0_meta: dict[str, Any] | None = None
    if stage == "stage1_sft":
        require_ok(
            max_eval_problems >= MIN_STAGE1_LIFT_EVAL_PROBLEMS,
            "ERR_STAGE1_UNDERPOWERED",
            f"Stage-1 KG-SGQ4-3 evaluation requires max_eval_problems >= {MIN_STAGE1_LIFT_EVAL_PROBLEMS}, got {max_eval_problems}",
        )
        s0_meta = load_and_validate_stage0_rollout_receipt(
            stage0_rollouts_receipt_path,
            expected_sha256=stage0_rollouts_sha,
            dataset_summary_path=DATASET_SUMMARY_PATH,
            min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
        )

    h200_cfg = build_qwen4_h200_config(
        stage=stage,
        model_id=model_id,
        precision=precision,
        inference_backend=inference_backend,
        tji_jets=tji_jets,
        costate_allocation=costate_allocation,
    )
    plan_core: dict[str, Any] = {
        "schema": "sgq4_stage01_dry_run.v3",
        "study_id": "EXP-SGQ4-V1",
        "mode": "dry_run_zero_spend",
        "live_spend_usd": 0.0,
        "modal_deployments": 0,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "max_eval_problems": max_eval_problems,
        "max_train_rollouts": max_train_rollouts,
        "budget_guard": budget,
        "h200_config": h200_cfg,
        "dataset_summary_payload_sha256": ds_summary["payload_sha256"],
        "dataset_split_counts": ds_summary["split_invariants"]["split_counts"],
    }
    if s0_meta is not None:
        plan_core["stage0_rollouts_sha256"] = s0_meta["file_sha256"]
        plan_core["stage0_rollouts_payload_sha256"] = s0_meta["payload_sha256"]
        plan_core["stage0_rollouts_kept_adaptive_6_of_8"] = s0_meta["kept_adaptive_6_of_8_count"]
        plan_core["stage0_test_baseline_evaluated_count"] = s0_meta["test_baseline_evaluated_count"]
        plan_core["stage1_variant"] = stage1_variant
        if stage1_variant == "stage1b_sop25":
            plan_core["budget_guard"] = dict(budget)
            plan_core["budget_guard"]["all_in_settled_rate_bound_usd_per_hr"] = H200_ALL_IN_SETTLED_RATE_USD_PER_HR
            plan_core["budget_guard"]["worst_case_all_in_settled_usd"] = round(
                (float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4
            )
            plan_core["prereg_amendment_003_sha256"] = sha256_bytes(
                read_regular_bytes(PREREG_AMENDMENT_003_PATH, allow_private_0600=True)
            )
        elif PREREG_AMENDMENT_002_PATH.is_file():
            plan_core["prereg_amendment_002_sha256"] = sha256_bytes(
                read_regular_bytes(PREREG_AMENDMENT_002_PATH, allow_private_0600=True)
            )
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def _build_tiny_qwen4_mock_model(
    vocab_size: int = 64,
    hidden_size: int = 16,
    *,
    ple_dtype: Any = None,
) -> Any:
    """Build deterministic tiny PyTorch model mirroring Qwen4-35B-A3B layout (BF16 CPU-PLE + visual + norms + mtp)."""
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]

    eff_ple_dtype = torch.bfloat16 if ple_dtype is None else ple_dtype

    class _TinyPLEEmbedding(nn.Module):
        def __init__(self, dim: int, dt: Any) -> None:
            super().__init__()
            self.shard_0 = nn.Embedding(32, dim, dtype=dt)

        def forward(self, ids: Any) -> Any:
            return self.shard_0(ids % 32)

    class _TinyPLE(nn.Module):
        def __init__(self, dim: int, dt: Any) -> None:
            super().__init__()
            self.ple_embedding = _TinyPLEEmbedding(dim, dt)

    class _TinySharedExpert(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.gate_proj = nn.Linear(dim, dim, bias=False)
            self.up_proj = nn.Linear(dim, dim, bias=False)
            self.down_proj = nn.Linear(dim, dim, bias=False)

        def forward(self, x: Any) -> Any:
            return self.down_proj(torch.nn.functional.silu(self.gate_proj(x)) * self.up_proj(x))

    class _TinyMLP(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.gate = nn.Linear(dim, 4, bias=False)
            self.shared_expert = _TinySharedExpert(dim)

        def forward(self, x: Any) -> Any:
            r = torch.softmax(self.gate(x), dim=-1).mean(dim=-1, keepdim=True)
            return self.shared_expert(x) * (1.0 + 0.1 * r)

    class _TinyAttn(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.q_proj = nn.Linear(dim, dim, bias=False)
            self.o_proj = nn.Linear(dim, dim, bias=False)

        def forward(self, x: Any) -> Any:
            return self.o_proj(torch.tanh(self.q_proj(x)))

    class _TinyVisual(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.q_proj = nn.Linear(dim, dim, bias=False)
            self.k_proj = nn.Linear(dim, dim, bias=False)
            self.v_proj = nn.Linear(dim, dim, bias=False)
            self.o_proj = nn.Linear(dim, dim, bias=False)

    class _TinyMTP(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.q_proj = nn.Linear(dim, dim, bias=False)

    class _TinyRotary(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.register_buffer("inv_freq", torch.ones(4, dtype=torch.float32), persistent=False)

    class _TinyLayer(nn.Module):
        def __init__(self, dim: int, with_ple: bool, dt: Any) -> None:
            super().__init__()
            self.input_layernorm = nn.LayerNorm(dim)
            self.self_attn = _TinyAttn(dim)
            self.post_attention_layernorm = nn.LayerNorm(dim)
            self.mlp = _TinyMLP(dim)
            if with_ple:
                self.ple = _TinyPLE(dim, dt)
            else:
                self.ple = None

        def forward(self, x: Any, ids: Any) -> Any:
            if self.ple is not None:
                x = x + 0.1 * self.ple.ple_embedding(ids).to(dtype=x.dtype)
            x = x + self.self_attn(self.input_layernorm(x))
            x = x + self.mlp(self.post_attention_layernorm(x))
            return x

    class _TinyLangModel(nn.Module):
        def __init__(self, vocab: int, dim: int, dt: Any) -> None:
            super().__init__()
            self.embed_tokens = nn.Embedding(vocab, dim)
            self.rotary_emb = _TinyRotary()
            self.layers = nn.ModuleList([_TinyLayer(dim, with_ple=False, dt=dt), _TinyLayer(dim, with_ple=True, dt=dt)])
            self.norm = nn.LayerNorm(dim)

        def forward(self, ids: Any) -> Any:
            x = self.embed_tokens(ids)
            for layer in self.layers:
                x = layer(x, ids)
            return self.norm(x)

    class _TinyQwen4Wrapper(nn.Module):
        def __init__(self, vocab: int, dim: int, dt: Any) -> None:
            super().__init__()
            self.visual = _TinyVisual(dim)
            self.language_model = _TinyLangModel(vocab, dim, dt)

        def forward(self, ids: Any) -> Any:
            return self.language_model(ids)

    class _TinyRoot(nn.Module):
        def __init__(self, vocab: int, dim: int, dt: Any) -> None:
            super().__init__()
            self.model = _TinyQwen4Wrapper(vocab, dim, dt)
            self.lm_head = nn.Linear(dim, vocab, bias=False)
            self.mtp = _TinyMTP(dim)

        def forward(self, ids: Any) -> Any:
            return self.lm_head(self.model(ids))

    torch.manual_seed(20261206)
    return _TinyRoot(vocab_size, hidden_size, eff_ple_dtype)


def run_cpu_selftest(
    *,
    profile: str,
    stage: str,
    hard_budget_usd: float,
    timeout_seconds: int,
    use_leanchecker_fresh: bool = True,
    write_receipt: bool = True,
    check_active_cli: bool = True,
) -> dict[str, Any]:
    """Zero-spend local CPU selftest exercising REAL Stage-0 Pass@8 + Stage-1 BF16 PLE + real-activation G_dual."""
    import torch  # type: ignore[import-not-found]

    torch.set_num_threads(1)
    torch.manual_seed(20261206)

    tmp_ledger_dir = tempfile.mkdtemp(prefix="sgq4_selftest_ledger_")
    try:
        plan = run_dry_run_plan(
            profile=profile,
            stage=stage,
            hard_budget_usd=hard_budget_usd,
            timeout_seconds=timeout_seconds,
            model_id="Qwen/Qwen4-35B-A3B",
            precision="bf16_cpu_ple",
            check_active_cli=check_active_cli,
            ledger_path=Path(tmp_ledger_dir) / "empty_spend_ledger.json",
        )
    finally:
        import shutil as _shutil_st
        _shutil_st.rmtree(tmp_ledger_dir, ignore_errors=True)

    # 1. Stage-0 repair loop AND real 8-attempt Pass@8 rollout verification (live Lean 4.36.0 + leanchecker --fresh)
    selftest_records = [
        {
            "record_id": "selftest_rec_0",
            "context_prefix": "",
            "statement_signature": "theorem sgq4_selftest_add_zero (n : Nat) : n + 0 = n",
            "theorem_name": "sgq4_selftest_add_zero",
            "qualified_name": "sgq4_selftest_add_zero",
        },
        {
            "record_id": "selftest_rec_1",
            "context_prefix": "",
            "statement_signature": "theorem sgq4_selftest_add_comm (a b : Nat) : a + b = b + a",
            "theorem_name": "sgq4_selftest_add_comm",
            "qualified_name": "sgq4_selftest_add_comm",
        },
    ]

    def _mock_proposer_factory(rec: dict[str, Any], tji_spec: dict[str, Any]) -> Callable[[int, str, str], str]:
        require_ok(tji_spec["num_jets"] == 4 and tji_spec["survives_knock_tau12"] is True, "ERR_SELFTEST_TJI", "F1 TJI covering check failed")
        thm = rec["theorem_name"]

        def _propose(turn: int, _stmt: str, feedback: str) -> str:
            if thm == "sgq4_selftest_add_zero":
                if turn == 1:
                    return ":= by exact Nat.add_comm n 1"
                require_ok(len(feedback) > 0, "ERR_SELFTEST_NO_FEEDBACK", "Expected compiler feedback on turn 2")
                return ":= Nat.add_zero n"
            return ":= Nat.add_comm a b"

        return _propose

    stage0_eval = run_stage0_baseline_eval_loop(
        selftest_records,
        _mock_proposer_factory,
        tji_jets=4,
        use_costate_allocation=True,
        base_turns_per_problem=3,
        axiom_mode="pure_init_strict",
        use_leanchecker_fresh=use_leanchecker_fresh,
    )

    t0_trace = stage0_eval["traces"][0]
    t1_trace = stage0_eval["traces"][1]
    stage0_pass8_selftest: dict[str, Any] | None = None
    if use_leanchecker_fresh:
        require_ok(stage0_eval["solved_repair"] == 2, "ERR_SELFTEST_REPAIR_FAIL", "Stage-0 selftest repair count != 2")
        require_ok(stage0_eval["solved_zero_shot"] == 1, "ERR_SELFTEST_ZERO_SHOT", "Stage-0 selftest zero-shot count != 1")
        require_ok(t0_trace["solved_turn"] == 2 and t0_trace["history"][0]["reward_bp"] == 0, "ERR_SELFTEST_T1_ZERO", "Broken turn-1 proof must score 0bp")
        require_ok(t0_trace["history"][1]["leanchecker_fresh_ok"] is True and t1_trace["history"][0]["leanchecker_fresh_ok"] is True, "ERR_SELFTEST_LC", "leanchecker --fresh failed")

        # Real 8-attempt Pass@8 rollout measurement: add_zero solves 1/8 (kept <=6/8), add_comm solves 0/8 (dropped!)
        def _pass8_proposer_factory(rec: dict[str, Any], _tji_spec: dict[str, Any]) -> Callable[[int, str, str], str]:
            thm = rec["theorem_name"]

            def _propose(attempt: int, _stmt: str, _fb: str) -> str:
                if thm == "sgq4_selftest_add_zero":
                    return ":= Nat.add_zero n" if attempt == 1 else ":= by sorry"
                return ":= by sorry"

            return _propose

        stage0_pass8_selftest = run_pass_at_k_eval_loop(
            selftest_records,
            _pass8_proposer_factory,
            k_attempts=STAGE0_PASSK_ATTEMPTS,
            tji_jets=4,
            axiom_mode="pure_init_strict",
            use_leanchecker_fresh=True,
        )
        require_ok(stage0_pass8_selftest["records"][0]["solved_count"] == 1, "ERR_SELFTEST_PASS8_S0", "Expected measured 1/8 on add_zero")
        require_ok(stage0_pass8_selftest["records"][1]["solved_count"] == 0, "ERR_SELFTEST_PASS8_S1", "Expected measured 0/8 on add_comm")
        ds_sha_local = str(load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"])
        s0_receipt = build_stage0_rollout_receipt(
            dataset_summary_payload_sha256=ds_sha_local,
            train_pass8=stage0_pass8_selftest,
            test_pass8=stage0_pass8_selftest,
            test_repair=stage0_eval,
        )
        s0_valid = validate_stage0_rollout_receipt_doc(
            s0_receipt,
            expected_dataset_sha256=ds_sha_local,
            allow_small_n_for_selftest=True,
        )
        require_ok(s0_valid["kept_adaptive_6_of_8_count"] == 1, "ERR_SELFTEST_ROLLOUT_VALID", "Expected 1 kept rollout from measured 1/8 & 0/8")
        verification_mode = "live_leanchecker_fresh"
        lean_only_passed = True
        full_leanchecker_passed = True
    else:
        require_ok(stage0_eval["solved_repair"] == 0, "ERR_SELFTEST_SKIP_MUST_NOT_SOLVE", "Skipped leanchecker must never mark solved=True")
        require_ok(t0_trace["history"][1]["error_code"] == "ERR_LEANCHECKER_SKIPPED", "ERR_SELFTEST_T2_SKIP", "Expected ERR_LEANCHECKER_SKIPPED")
        verification_mode = "lean_only_no_leanchecker"
        lean_only_passed = True
        full_leanchecker_passed = False

    # 2. Stage-1 real PyTorch rejection-SFT (<=6/8) on REAL BF16 PLE + full-coverage device_map + visual/mtp exclusion + empirical G_dual
    mock_model = _build_tiny_qwen4_mock_model(vocab_size=64, hidden_size=16, ple_dtype=torch.bfloat16)
    dyn_dmap = build_qwen4_cpu_ple_device_map(model=mock_model, gpu_device="cuda:0")
    dmap_cov = verify_device_map_coverage(mock_model, dyn_dmap)
    require_ok(
        dyn_dmap.get("model.visual") == "cpu"
        and dyn_dmap.get("model.language_model.layers.1.ple.ple_embedding") == "cpu"
        and dyn_dmap.get("model.language_model.layers.1.input_layernorm") == "cuda:0"
        and dyn_dmap.get("model.language_model.layers.1.post_attention_layernorm") == "cuda:0"
        and dyn_dmap.get("mtp") == "cuda:0"
        and dmap_cov["uncovered_count"] == 0,
        "ERR_SELFTEST_DMAP",
        f"Dynamic device_map check failed: {dyn_dmap}",
    )

    measured_sc0 = int(stage0_pass8_selftest["records"][0]["solved_count"]) if stage0_pass8_selftest is not None else 1
    measured_sc1 = int(stage0_pass8_selftest["records"][1]["solved_count"]) if stage0_pass8_selftest is not None else 0
    mock_trajs = [
        {"theorem_name": "measured_add_comm", "token_ids": [1, 2, 3, 4, 5, 6], "solved_count": measured_sc1, "attempts": 8},
        {"theorem_name": "measured_add_zero", "token_ids": [3, 7, 11, 15, 19, 23, 27, 31], "solved_count": measured_sc0, "attempts": 8},
        {"theorem_name": "band_5", "token_ids": [4, 8, 12, 16, 20, 24, 28, 32], "solved_count": 5, "attempts": 8},
        {"theorem_name": "easy_8", "token_ids": [5, 6, 7, 8, 9, 10], "solved_count": 8, "attempts": 8},
    ]
    benign_calib_seqs = [
        [2, 5, 9, 13, 17, 21, 25, 29],
        [6, 10, 14, 18, 22, 26, 30, 34],
        [1, 12, 23, 35, 41, 47, 53, 59],
    ]
    stage1_sft = run_stage1_rejection_sft_torch(
        model=mock_model,
        trajectories=mock_trajs,
        benign_token_ids=benign_calib_seqs,
        lora_rank=4,
        dual_gram_shrinkage=0.15,
        steps=8,
        lr=2e-2,
        seed=20261206,
        device="cpu",
    )
    require_ok(stage1_sft["trajectories_kept_adaptive_6_of_8"] == 2, "ERR_SELFTEST_SFT_KEEP", "Expected 2 kept trajectories")
    require_ok(stage1_sft["ple_frozen_dtypes"] == ["torch.bfloat16"], "ERR_SELFTEST_BF16_PLE", f"Expected BF16 PLE, got {stage1_sft['ple_frozen_dtypes']}")
    require_ok(stage1_sft["ple_bit_exact_unchanged"] is True, "ERR_SELFTEST_PLE_FREEZE", "CPU-PLE BF16 weights mutated")
    require_ok(stage1_sft["g_dual_source"] == "real_model_forward_activations", "ERR_SELFTEST_GDUAL_SRC", "G_dual must use real activations")
    require_ok(stage1_sft["g_dual_benign_target_fro_diff"] > 0.0, "ERR_SELFTEST_GDUAL_DIFF", "Benign & target empirical Grams unexpectedly identical")
    require_ok(stage1_sft["lora_excluded_candidates"] >= 5, "ERR_SELFTEST_VISUAL_EXCL", f"Expected visual/mtp excluded, got {stage1_sft['lora_excluded_candidates']}")
    require_ok(stage1_sft["loss_decreased"] is True, "ERR_SELFTEST_SFT_LOSS", "Stage-1 LoRA loss did not decrease")

    # 3. Verify <=6/8 adaptive difficulty filter & Stage-1 KG-SGQ4-3 paired bootstrap lift evaluator
    adaptive_checks = {
        "k0_drop": filter_adaptive_difficulty(0, 8)["keep_for_sft"] is False,
        "k1_keep": filter_adaptive_difficulty(1, 8)["keep_for_sft"] is True,
        "k6_keep": filter_adaptive_difficulty(6, 8)["keep_for_sft"] is True,
        "k7_drop": filter_adaptive_difficulty(7, 8)["keep_for_sft"] is False,
        "k8_drop": filter_adaptive_difficulty(8, 8)["keep_for_sft"] is False,
    }
    require_ok(all(adaptive_checks.values()), "ERR_ADAPTIVE_FILTER_SELFTEST", "Adaptive filter boundary mismatch")
    ds_sha_for_lift = str(load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"])
    lift_selftest = evaluate_kg_sgq4_3_lift(
        a0_pass8_solved=[i < 60 for i in range(200)],
        a1_repair3_solved=[i < 70 for i in range(200)],
        a3_pass8_solved=[i < 90 for i in range(200)],
        axiom_violations=0,
        dataset_summary_payload_sha256=ds_sha_for_lift,
        stage0_rollouts_sha256="0" * 64,
        checkpoint_sha256="1" * 64,
        leanchecker_fresh_required=True,
        seed=20261206,
        n_bootstrap=400,
    )
    require_ok(
        lift_selftest["kg_sgq4_3_passed"] is True
        and lift_selftest["lift_vs_a0_pp"] == 15.0
        and lift_selftest["lift_vs_a1_pp"] == 10.0,
        "ERR_SELFTEST_LIFT_EVAL",
        f"Stage-1 lift selftest mismatch: {lift_selftest}",
    )

    # 4. Exercise crash-proof try/finally receipt flush & cumulative ledger in isolated temp dir ($0.00 live spend)
    tmp_dir = tempfile.mkdtemp(prefix="sgq4_receipt_selftest_")
    try:
        rcpt_p = Path(tmp_dir) / "MODAL_SPEND_RECEIPT.json"
        ledg_p = Path(tmp_dir) / "modal_spend_ledger.json"
        h4_p = Path(tmp_dir) / "h4_clearance.json"
        prereg_sha = sha256_bytes(read_regular_bytes(PREREG_PATH, allow_private_0600=True))
        ds_sha = load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"]
        h4_doc = {
            "study_id": "EXP-SGQ4-V1",
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "p0_count": 0,
            "p1_count": 0,
            "reviewers": ["qwen4-max", "mistral-large-4-0"],
            "prereg_json_sha256": prereg_sha,
            "dataset_summary_payload_sha256": ds_sha,
        }
        h4_bytes = canonical_json_bytes(h4_doc) + b"\n"
        h4_p.write_bytes(h4_bytes)
        h4_sha = sha256_bytes(h4_bytes)

        # Simulate remote crash to verify try/finally ALWAYS writes receipt + updates ledger
        crashed = False
        try:
            execute_live_modal_stage(
                plan=plan,
                h4_clearance_sha=h4_sha,
                h4_receipt_path=h4_p,
                spend_receipt_path=rcpt_p,
                ledger_path=ledg_p,
                remote_executor=lambda _pj: (_ for _ in ()).throw(RuntimeError("simulated_remote_oom")),
                update_ledger=True,
            )
        except RuntimeError:
            crashed = True
        require_ok(crashed is True and rcpt_p.is_file() and ledg_p.is_file(), "ERR_SELFTEST_FINALLY_RECEIPT", "Crash-proof try/finally receipt failed")
        flushed = load_strict_json_file(rcpt_p)
        require_ok(flushed["status"] == "FAILED" and "simulated_remote_oom" in str(flushed["error"]), "ERR_SELFTEST_RECEIPT_CONTENT", "Bad flushed receipt")
        crash_receipt_ok = True
    finally:
        import shutil
        shutil.rmtree(tmp_dir, ignore_errors=True)

    # 5. Exercise NVML telemetry class cleanly (zero simulation; inactive CPU guard)
    nvml_mon = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
    nvml_summary = nvml_mon.stop_and_summarize(total_tokens=0)
    require_ok(nvml_summary["telemetry_complete"] is False, "ERR_NVML_FAKE", "NVML must never fabricate complete telemetry when inactive")
    require_ok(nvml_summary["disclaimer"] == NVML_DISCLAIMER, "ERR_NVML_DISCLAIMER", "NVML disclaimer mismatch")

    out_core: dict[str, Any] = {
        "schema": "sgq4_stage01_cpu_selftest.v3",
        "study_id": "EXP-SGQ4-V1",
        "live_spend_usd": 0.0,
        "modal_deployments": 0,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "verification_mode": verification_mode,
        "dry_run_payload_sha256": plan["payload_sha256"],
        "device_map_coverage_selftest": dmap_cov,
        "stage0_eval_selftest": stage0_eval,
        "stage0_pass8_selftest_summary": (
            {
                "evaluated_count": stage0_pass8_selftest["evaluated_count"],
                "solved_counts": [r["solved_count"] for r in stage0_pass8_selftest["records"]],
                "pass1_bp": stage0_pass8_selftest["pass1_bp"],
                "passk_bp": stage0_pass8_selftest["passk_bp"],
            }
            if stage0_pass8_selftest is not None
            else None
        ),
        "stage1_sft_torch_selftest": stage1_sft,
        "stage1_lift_eval_selftest": {
            "evaluated_count": lift_selftest["evaluated_count"],
            "lift_vs_a0_pp": lift_selftest["lift_vs_a0_pp"],
            "lift_vs_a1_pp": lift_selftest["lift_vs_a1_pp"],
            "lift_vs_a0_ci95_pp": lift_selftest["lift_vs_a0_ci95_pp"],
            "kg_sgq4_3_passed": lift_selftest["kg_sgq4_3_passed"],
        },
        "adaptive_difficulty_checks": adaptive_checks,
        "crash_proof_finally_receipt_ok": crash_receipt_ok,
        "nvml_inactive_guard_ok": (nvml_summary["telemetry_complete"] is False and nvml_summary["nvml_avg_power_w"] is None),
        "lean_only_passed": lean_only_passed,
        "full_leanchecker_passed": full_leanchecker_passed,
    }
    out = dict(out_core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(out_core))

    if write_receipt:
        ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
        write_atomic_text_lf(ARTIFACTS_DIR / "stage0_runner_selftest.json", dumps_pretty_json_lf(out))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V1 Real Fail-Closed Modal H200 Stage-0/1 Runner")
    parser.add_argument("--profile", type=str, required=True, help="Modal profile (MUST be ahraz-arifuddin; fails closed RC=2 otherwise)")
    parser.add_argument("--stage", type=str, default="stage0_baseline", choices=sorted(STAGE_LIMITS.keys()))
    parser.add_argument("--hard-budget-usd", type=float, default=4.0, help="Hard USD budget cap for this stage")
    parser.add_argument("--timeout-seconds", type=int, default=2700, help="Hard container wall-clock timeout in seconds")
    parser.add_argument("--model-id", type=str, default="Qwen/Qwen4-35B-A3B")
    parser.add_argument("--precision", type=str, default="bf16_cpu_ple", choices=("bf16_cpu_ple", "fp8_native", "bf16_full_h200"))
    parser.add_argument("--inference-backend", type=str, default="transformers", choices=("transformers", "vllm"))
    parser.add_argument("--tji-jets", type=int, default=4, choices=(1, 2, 4, 8), help="F1 TJI orthogonal proof seeding jets")
    parser.add_argument("--max-eval-problems", type=int, default=DEFAULT_MAX_EVAL_PROBLEMS, help="Number of test_pure_init problems to evaluate (default 200; >=200 required for Stage-1)")
    parser.add_argument("--max-train-rollouts", type=int, default=DEFAULT_MAX_TRAIN_ROLLOUTS, help="Number of train.jsonl problems for Stage-0 Pass@8 <=6/8 difficulty labeling (default 64)")
    parser.add_argument("--no-costate-allocation", action="store_true", help="Disable F3 Co-State lambda* repair-turn allocation (uniform ablation)")
    parser.add_argument("--stage1-kill-gate-passed", action="store_true", help="Declare Stage-1 KG-SGQ4-3 PASS (MUST also pass --stage1-lift-receipt)")
    parser.add_argument("--stage3-parent-verified", action="store_true", help="Declare verified Stage-1/2 parent (MUST also pass --stage1-lift-receipt)")
    parser.add_argument("--stage0-rollouts-receipt", type=str, default="", help="Path to Stage-0 verified Pass@8 rollout receipt JSON (required for stage1_sft)")
    parser.add_argument("--stage0-rollouts-sha", type=str, default="", help="Optional expected 64-hex SHA-256 of Stage-0 rollout receipt")
    parser.add_argument("--stage1-lift-receipt", type=str, default="", help="Path to verified Stage-1 KG-SGQ4-3 lift receipt JSON (required for stage2/stage3)")
    parser.add_argument("--stage1-lift-sha", type=str, default="", help="Optional expected 64-hex SHA-256 of Stage-1 lift receipt")
    parser.add_argument("--stage0-retry-reallocation-usd", type=float, default=0.0, help="PI-authorized Stage-0 warm-cache retry budget reallocation (<= $2.35, deducted from Stage-1 headroom preserving $107 cap)")
    parser.add_argument("--stage1-variant", type=str, default="", choices=("", *sorted(STAGE1_VARIANTS)), help="Stage-1 protocol variant: REQUIRED for --stage stage1_sft --execute-live (stage1_a3 or stage1b_sop25)")
    parser.add_argument("--dry-run", action="store_true", help="Validate prereg, profile, cumulative budget, feasibility, and dataset ($0.00)")
    parser.add_argument("--cpu-selftest", action="store_true", help="Run zero-spend CPU selftest exercising real Stage-0/1 + Lean + BF16 PLE + G_dual")
    parser.add_argument("--skip-leanchecker", action="store_true", help="Skip leanchecker --fresh inside --cpu-selftest (always exits RC=1 fail-closed)")
    parser.add_argument("--check-profile-guard", action="store_true", help="Verify active modal CLI profile and 0 active deployments (read-only)")
    parser.add_argument("--execute-live", action="store_true", help="Execute live Modal 1x H200 run (requires verified H4 CLEAR_FOR_LIVE_SPEND receipt)")
    parser.add_argument("--h4-clearance-sha", type=str, default="", help="Expected 64-hex SHA-256 of blinded H4 clearance receipt")
    parser.add_argument("--h4-receipt", type=str, default="", help="Path to blinded H4 CLEAR_FOR_LIVE_SPEND JSON receipt")
    args = parser.parse_args(argv)

    # HARD INVARIANT (P1-1): Active profile guard enforced on EVERY CLI path BEFORE anything else!
    enforce_modal_profile_guard(args.profile, check_active_cli=True)

    s0_rcpt_path = Path(args.stage0_rollouts_receipt) if args.stage0_rollouts_receipt else None
    s1_lift_path = Path(args.stage1_lift_receipt) if args.stage1_lift_receipt else None

    try:
        if args.check_profile_guard:
            dep_info = query_modal_zero_deployments(args.profile, require_zero_active=True)
            sys.stdout.write(dumps_pretty_json_lf(dep_info))
            return 0 if dep_info["zero_deployments_verified"] is True else 2

        if args.cpu_selftest:
            res = run_cpu_selftest(
                profile=args.profile,
                stage=args.stage,
                hard_budget_usd=args.hard_budget_usd,
                timeout_seconds=args.timeout_seconds,
                use_leanchecker_fresh=not args.skip_leanchecker,
                write_receipt=not args.dry_run,
                check_active_cli=True,
            )
            sys.stdout.write(dumps_pretty_json_lf(res))
            # P2-7: NEVER exit 0 when full_leanchecker_passed is False!
            return 0 if res["full_leanchecker_passed"] is True else 1

        if args.dry_run:
            eff_variant = args.stage1_variant if args.stage1_variant else "stage1_a3"
            plan = run_dry_run_plan(
                profile=args.profile,
                stage=args.stage,
                hard_budget_usd=args.hard_budget_usd,
                timeout_seconds=args.timeout_seconds,
                model_id=args.model_id,
                precision=args.precision,
                inference_backend=args.inference_backend,
                tji_jets=args.tji_jets,
                costate_allocation=not args.no_costate_allocation,
                max_eval_problems=args.max_eval_problems,
                max_train_rollouts=args.max_train_rollouts,
                stage1_kill_gate_passed=args.stage1_kill_gate_passed,
                stage3_parent_verified=args.stage3_parent_verified,
                stage0_rollouts_receipt_path=s0_rcpt_path,
                stage0_rollouts_sha=args.stage0_rollouts_sha,
                stage1_lift_receipt_path=s1_lift_path,
                stage1_lift_sha=args.stage1_lift_sha,
                stage0_retry_reallocation_usd=args.stage0_retry_reallocation_usd,
                stage1_variant=eff_variant,
                check_active_cli=True,
            )
            sys.stdout.write(dumps_pretty_json_lf(plan))
            return 0

        if args.execute_live:
            if args.stage == "stage1_sft":
                require_ok(
                    args.stage1_variant in STAGE1_VARIANTS,
                    "ERR_STAGE1_VARIANT_REQUIRED",
                    "Live stage1_sft execution MUST explicitly pass --stage1-variant stage1b_sop25 (or stage1_a3) to prevent sealed artifact overwrite",
                )
            eff_variant_live = args.stage1_variant if args.stage1_variant else "stage1_a3"
            require_ok(
                bool(args.h4_clearance_sha) and bool(args.h4_receipt),
                "ERR_H4_CLEARANCE_REQUIRED",
                "Live Modal H200 spend requires --h4-clearance-sha and --h4-receipt binding a CLEAR_FOR_LIVE_SPEND (0|0) audit",
            )
            plan = run_dry_run_plan(
                profile=args.profile,
                stage=args.stage,
                hard_budget_usd=args.hard_budget_usd,
                timeout_seconds=args.timeout_seconds,
                model_id=args.model_id,
                precision=args.precision,
                inference_backend=args.inference_backend,
                tji_jets=args.tji_jets,
                costate_allocation=not args.no_costate_allocation,
                max_eval_problems=args.max_eval_problems,
                max_train_rollouts=args.max_train_rollouts,
                stage1_kill_gate_passed=args.stage1_kill_gate_passed,
                stage3_parent_verified=args.stage3_parent_verified,
                stage0_rollouts_receipt_path=s0_rcpt_path,
                stage0_rollouts_sha=args.stage0_rollouts_sha,
                stage1_lift_receipt_path=s1_lift_path,
                stage1_lift_sha=args.stage1_lift_sha,
                stage0_retry_reallocation_usd=args.stage0_retry_reallocation_usd,
                stage1_variant=eff_variant_live,
                check_active_cli=True,
            )
            live_res = execute_live_modal_stage(
                plan=plan,
                h4_clearance_sha=args.h4_clearance_sha,
                h4_receipt_path=Path(args.h4_receipt),
                stage0_rollout_receipt_path=s0_rcpt_path,
            )
            sys.stdout.write(dumps_pretty_json_lf(live_res))
            return 0

        sys.stderr.write(
            "[ERR_MODE_REQUIRED] Specify one of --dry-run, --cpu-selftest, --check-profile-guard, "
            "or --execute-live (with --h4-clearance-sha and --h4-receipt).\n"
        )
        return 2
    except SGQ4Error as exc:
        sys.stderr.write(f"[{exc.code}] {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
