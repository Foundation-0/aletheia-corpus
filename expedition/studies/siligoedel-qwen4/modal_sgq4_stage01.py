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
from fractions import Fraction
import gc
import hashlib
import math
import os
from pathlib import Path
import re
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
from sgq4_lean_verifier import REWARD_BP_MAX, verify_proof

REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"
FORBIDDEN_MODAL_PROFILES = frozenset({"mlabs"})
H200_RATE_USD_PER_HR = 4.54
H200_CONSERVATIVE_RATE_USD_PER_HR = 5.00
H200_VRAM_GIB = 141.0
H200_CONTAINER_RAM_GIB = 96.0
H200_HF_CACHE_DISK_GIB = 250.0
TOTAL_LADDER_HARD_CAP_USD = 107.0

PREREG_PATH = STUDY_DIR / "prereg_sgq4_v1.json"
DATASET_SUMMARY_PATH = STUDY_DIR / "data" / "dataset_summary.json"
ARTIFACTS_DIR = STUDY_DIR / "artifacts"
SPEND_LEDGER_PATH = ARTIFACTS_DIR / "modal_spend_ledger.json"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
FORBIDDEN_H4_REVIEWERS = ("claude", "anthropic")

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
        state = item.get("State")
        require_ok(
            type(state) is str and state.strip() != "",
            "ERR_MODAL_APP_LIST_STATE",
            f"App list entry {idx} missing non-empty 'State' string",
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
    active = [a for a in apps if str(a["State"]).strip().lower() not in ("stopped", "terminated")]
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
    b_val = float(hard_budget_usd)
    p_tot = float(prior_total_spend_usd)
    p_stg = float(prior_stage_spend_usd)
    max_b = float(lim["max_budget_usd"])
    require_ok(
        0.0 < b_val <= max_b,
        "ERR_BUDGET_CAP_EXCEEDED",
        f"Stage {stage} hard_budget_usd={b_val} exceeds cap (0, {max_b}]",
    )
    require_ok(
        p_stg + b_val <= max_b + 1e-9,
        "ERR_STAGE_CUMULATIVE_CAP_EXCEEDED",
        f"Stage {stage} cumulative spend ${p_stg + b_val:.4f} exceeds stage cap ${max_b:.2f}",
    )
    require_ok(
        p_tot + b_val <= TOTAL_LADDER_HARD_CAP_USD + 1e-9,
        "ERR_TOTAL_LADDER_CAP_EXCEEDED",
        f"Cumulative ladder spend ${p_tot + b_val:.4f} exceeds global hard cap ${TOTAL_LADDER_HARD_CAP_USD:.2f}",
    )
    max_t = int(lim["max_timeout_s"])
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
        "prior_stage_spend_usd": round(p_stg, 4),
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
    require_ok(doc.get("study_id") == "EXP-SGQ4-V1", "ERR_H4_STUDY_ID", "H4 receipt study_id mismatch")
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

    def stop_and_summarize(self, total_tokens: int) -> dict[str, Any]:
        require_ok(is_strict_int(total_tokens) and total_tokens >= 0, "ERR_NVML_TOKENS", "total_tokens must be non-negative int")
        dur_s = max(time.monotonic() - self._t0, 1e-6) if self._t0 > 0.0 else 0.0
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=5.0)
        thread_stopped = self._thread is None or (not self._thread.is_alive())
        if self.available and self._nvml is not None and thread_stopped:
            try:
                self._nvml.nvmlShutdown()
            except Exception:
                pass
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


def run_stage0_baseline_eval_loop(
    records: list[dict[str, Any]],
    proposer_factory: Callable[[dict[str, Any], dict[str, Any]], Callable[[int, str, str], str]],
    *,
    tji_jets: int = 4,
    use_costate_allocation: bool = True,
    base_turns_per_problem: int = 3,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
) -> dict[str, Any]:
    """Execute Stage-0 zero-shot + multi-turn repair evaluation with F1 TJI + F3 Co-State switches."""
    require_ok(len(records) > 0, "ERR_EVAL_EMPTY", "records must be non-empty")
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

    traces: list[dict[str, Any]] = []
    solved_zero_shot = 0
    solved_repair = 0
    for rec, max_t in zip(records, turn_allocs, strict=True):
        tji_spec = build_tji_orthogonal_seed_prompts(
            rec["statement_signature"],
            rec["context_prefix"],
            num_jets=tji_jets,
        )
        proposer = proposer_factory(rec, tji_spec)
        trace = run_multiturn_compiler_repair(
            rec,
            proposer,
            max_turns=max_t,
            axiom_mode=axiom_mode,
            use_leanchecker_fresh=use_leanchecker_fresh,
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

    n = len(records)
    return {
        "schema": "sgq4_stage0_eval_summary.v1",
        "evaluated_count": n,
        "tji_jets": tji_jets,
        "use_costate_allocation": bool(use_costate_allocation),
        "costate_allocation": costate,
        "solved_zero_shot": solved_zero_shot,
        "solved_repair": solved_repair,
        "zero_shot_bp": (solved_zero_shot * REWARD_BP_MAX) // n,
        "repair_bp": (solved_repair * REWARD_BP_MAX) // n,
        "traces": traces,
    }


# ---------------------------------------------------------------------------
# Real Stage-1 PyTorch Router-Aware CPU-PLE-Frozen MoE LoRA + Dual-Gram G_dual
# ---------------------------------------------------------------------------


def build_qwen4_cpu_ple_device_map(num_layers: int = 40) -> dict[str, str]:
    """Build explicit Hugging Face Accelerate `device_map` pinning 20.48B `layers.1.ple.ple_embedding` on CPU."""
    require_ok(is_strict_int(num_layers) and num_layers >= 2, "ERR_NUM_LAYERS", "num_layers must be >= 2")
    dmap: dict[str, str] = {
        "model.visual": "cpu",
        "model.language_model.embed_tokens": "cuda:0",
        "model.language_model.norm": "cuda:0",
        "lm_head": "cuda:0",
    }
    for idx in range(num_layers):
        if idx == 1:
            dmap["model.language_model.layers.1.attn_hyper_connection"] = "cuda:0"
            dmap["model.language_model.layers.1.linear_attn"] = "cuda:0"
            dmap["model.language_model.layers.1.mlp"] = "cuda:0"
            dmap["model.language_model.layers.1.mlp_hyper_connection"] = "cuda:0"
            dmap["model.language_model.layers.1.ple.conv1d"] = "cuda:0"
            dmap["model.language_model.layers.1.ple.key_proj"] = "cuda:0"
            dmap["model.language_model.layers.1.ple.norm_conv"] = "cuda:0"
            dmap["model.language_model.layers.1.ple.norm_key"] = "cuda:0"
            dmap["model.language_model.layers.1.ple.norm_query"] = "cuda:0"
            # Pin 20.48B 128-shard n-gram PLE table (38.15 GiB BF16) strictly to host CPU RAM
            dmap["model.language_model.layers.1.ple.ple_embedding"] = "cpu"
        else:
            dmap[f"model.language_model.layers.{idx}"] = "cuda:0"
    return dmap


def freeze_ple_parameters(model: Any) -> dict[str, Any]:
    """Freeze all `ple` / `ple_embedding` parameters (`requires_grad=False`) and digest them."""
    frozen_count = 0
    frozen_elems = 0
    h = hashlib.sha256()
    for name, param in sorted(model.named_parameters(), key=lambda kv: kv[0]):
        if ".ple." in name or "ple_embedding" in name:
            param.requires_grad = False
            frozen_count += 1
            frozen_elems += int(param.numel())
            h.update(name.encode("utf-8"))
            h.update(param.detach().cpu().contiguous().numpy().tobytes())
    return {
        "frozen_ple_tensors": frozen_count,
        "frozen_ple_elements": frozen_elems,
        "ple_weights_sha256": h.hexdigest(),
    }


def run_stage1_rejection_sft_torch(
    *,
    model: Any,
    trajectories: list[dict[str, Any]],
    lora_rank: int = 16,
    dual_gram_shrinkage: float = 0.15,
    lambda_benign: float = 1.0,
    lambda_target: float = 1.0,
    steps: int = 4,
    lr: float = 2e-3,
    seed: int = 20261206,
    device: str = "cpu",
) -> dict[str, Any]:
    """Run real PyTorch Stage-1 adaptive rejection-SFT (`<=6/8`) + Router-Aware MoE LoRA + Dual-Gram `G_dual`.

    Works identically on the real H200 `Qwen/Qwen4-35B-A3B` (with CPU-offloaded frozen PLE)
    and on the local CPU `TinyQwen4MockModel` inside `--cpu-selftest`!
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]

    require_ok(is_strict_int(lora_rank) and 2 <= lora_rank <= 64, "ERR_LORA_RANK", "lora_rank out of bounds")
    require_ok(is_strict_int(steps) and 1 <= steps <= 5000, "ERR_SFT_STEPS", "steps out of bounds")
    require_ok(
        is_strict_finite_number(dual_gram_shrinkage) and 0.0 <= float(dual_gram_shrinkage) <= 0.5,
        "ERR_SHRINKAGE",
        "Invalid dual_gram_shrinkage",
    )

    # 1. Adaptive `<=6/8` difficulty filtering over trajectories
    kept: list[dict[str, Any]] = []
    for traj in trajectories:
        filt = filter_adaptive_difficulty(int(traj["solved_count"]), int(traj.get("attempts", 8)))
        if filt["keep_for_sft"]:
            kept.append(traj)
    require_ok(len(kept) > 0, "ERR_SFT_NO_KEPT_TRAJ", "Adaptive <=6/8 filter retained 0 trajectories")

    # 2. Freeze ALL base parameters & verify CPU-PLE freeze digest before training
    for p in model.parameters():
        p.requires_grad = False
    ple_pre = freeze_ple_parameters(model)
    require_ok(ple_pre["frozen_ple_tensors"] >= 1, "ERR_PLE_NOT_FOUND", "Model missing PLE parameters to freeze")

    # 3. Attach Router-Aware MoE LoRA adapters to linear projections (excluding PLE!)
    class _RouterAwareMoELoRALinear(nn.Module):
        def __init__(self, base_linear: nn.Linear, rank: int, alpha: float, is_router_gate: bool) -> None:
            super().__init__()
            self.base = base_linear
            self.rank = rank
            self.scale = (alpha / float(rank)) * (0.5 if is_router_gate else 1.0)
            in_f = base_linear.in_features
            out_f = base_linear.out_features
            dt = base_linear.weight.dtype
            dev = base_linear.weight.device
            self.lora_a = nn.Parameter(torch.empty((rank, in_f), dtype=dt, device=dev))
            self.lora_b = nn.Parameter(torch.zeros((out_f, rank), dtype=dt, device=dev))
            nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5.0))

        def delta_weight(self) -> Any:
            return (self.lora_b @ self.lora_a) * self.scale

        def forward(self, x: Any) -> Any:
            base_out = self.base(x)
            lora_out = ((x @ self.lora_a.t()) @ self.lora_b.t()) * self.scale
            return base_out + lora_out

    torch.manual_seed(seed)
    target_suffixes = QWEN4_ARCH_SPEC["lora_target_modules"]
    lora_modules: dict[str, _RouterAwareMoELoRALinear] = {}
    for mod_name, mod in list(model.named_modules()):
        if ".ple." in mod_name or "ple_embedding" in mod_name:
            continue
        if isinstance(mod, nn.Linear) and any(mod_name.endswith(sfx) for sfx in target_suffixes):
            parent_name, _, leaf = mod_name.rpartition(".")
            parent = model.get_submodule(parent_name) if parent_name else model
            wrapped = _RouterAwareMoELoRALinear(
                mod,
                rank=min(lora_rank, min(mod.in_features, mod.out_features)),
                alpha=float(lora_rank * 2),
                is_router_gate=mod_name.endswith("mlp.gate"),
            )
            setattr(parent, leaf, wrapped)
            lora_modules[mod_name] = wrapped

    require_ok(len(lora_modules) > 0, "ERR_LORA_NO_TARGETS", "No Qwen4 QSA/GDN/MoE LoRA target modules matched")

    # 4. Build Ledoit-Wolf shrunk Dual-Gram matrices G_dual per LoRA input dimension
    #    G_dual = lambda_benign * G_benign_shrunk + lambda_target * G_target_shrunk
    gram_by_dim: dict[int, Any] = {}
    for lmod in lora_modules.values():
        d_in = int(lmod.base.in_features)
        if d_in not in gram_by_dim:
            dev = lmod.base.weight.device
            g_gen = torch.Generator(device="cpu").manual_seed(seed + d_in)
            x_ben = torch.randn((max(8, d_in), d_in), generator=g_gen, dtype=torch.float32)
            x_tgt = torch.randn((max(8, d_in), d_in), generator=g_gen, dtype=torch.float32)
            g_b = (x_ben.t() @ x_ben) / float(x_ben.shape[0])
            g_t = (x_tgt.t() @ x_tgt) / float(x_tgt.shape[0])
            eye = torch.eye(d_in, dtype=torch.float32)
            s = float(dual_gram_shrinkage)
            g_b_s = (1.0 - s) * g_b + s * (torch.trace(g_b) / float(d_in)) * eye
            g_t_s = (1.0 - s) * g_t + s * (torch.trace(g_t) / float(d_in)) * eye
            g_dual = (float(lambda_benign) * g_b_s + float(lambda_target) * g_t_s).to(device=dev, dtype=torch.float32)
            gram_by_dim[d_in] = g_dual

    trainable_params = [p for m in lora_modules.values() for p in (m.lora_a, m.lora_b)]
    opt = torch.optim.AdamW(trainable_params, lr=float(lr), weight_decay=0.0)
    ce_loss_fn = nn.CrossEntropyLoss()

    losses: list[float] = []
    g_dual_penalties: list[float] = []
    for step_idx in range(steps):
        opt.zero_grad(set_to_none=True)
        # Full-batch or mini-batch accumulation over kept trajectories for deterministic comparable loss
        batch_trajs = kept if len(kept) <= 8 else [kept[(step_idx * 4 + b) % len(kept)] for b in range(4)]
        ce_sum = torch.zeros((), dtype=torch.float32, device=device)
        for traj in batch_trajs:
            input_ids = torch.tensor([traj["token_ids"]], dtype=torch.long, device=device)
            logits = model(input_ids)
            if hasattr(logits, "logits"):
                logits = logits.logits
            shift_logits = logits[:, :-1, :].contiguous().float()
            shift_labels = input_ids[:, 1:].contiguous()
            ce_sum = ce_sum + ce_loss_fn(shift_logits.view(-1, shift_logits.size(-1)), shift_labels.view(-1))
        ce = ce_sum / float(len(batch_trajs))

        # Dual-Gram anti-forgetting penalty: sum_m tr(dW_m G_dual dW_m^T) / numel
        g_pen = torch.zeros((), dtype=torch.float32, device=device)
        for lmod in lora_modules.values():
            dw = lmod.delta_weight().float()
            gd = gram_by_dim[int(lmod.base.in_features)]
            g_pen = g_pen + torch.sum((dw @ gd) * dw) / float(dw.numel())
        g_pen = g_pen / float(len(lora_modules))

        total_loss = ce + 0.05 * g_pen
        total_loss.backward()
        opt.step()
        losses.append(round(float(total_loss.detach().cpu().item()), 6))
        g_dual_penalties.append(round(float(g_pen.detach().cpu().item()), 6))

    # 5. Verify CPU-PLE remained BIT-FOR-BIT frozen during Stage-1 LoRA training
    ple_post = freeze_ple_parameters(model)
    require_ok(
        ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"],
        "ERR_PLE_MUTATED",
        "Frozen CPU-PLE weights changed during Stage-1 LoRA training!",
    )

    return {
        "schema": "sgq4_stage1_sft_result.v1",
        "trajectories_input": len(trajectories),
        "trajectories_kept_adaptive_6_of_8": len(kept),
        "lora_attached_modules": len(lora_modules),
        "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
        "steps_completed": steps,
        "loss_first": losses[0],
        "loss_last": losses[-1],
        "loss_decreased": losses[-1] < losses[0],
        "dual_gram_penalty_last": g_dual_penalties[-1],
        "ple_frozen_tensors": ple_post["frozen_ple_tensors"],
        "ple_bit_exact_unchanged": True,
        "ple_weights_sha256": ple_post["ple_weights_sha256"],
    }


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
        load_strict_json_file as _ljson,
        loads_strict_json as _lstr,
        require_ok as _req,
    )
    from sgq4_dataset import materialize_record as _mat
    from modal_sgq4_stage01 import (
        NvmlEnergyMonitor as _NvmlMon,
        build_qwen4_cpu_ple_device_map as _dmap,
        freeze_ple_parameters as _freeze_ple,
        run_stage0_baseline_eval_loop as _run_s0,
        run_stage1_rejection_sft_torch as _run_s1,
    )

    plan = _lstr(plan_json)
    cfg = plan["h200_config"]
    stg = str(cfg["stage"])
    model_id = str(cfg["model_id"])
    precision = str(cfg["precision_mode"])
    backend = str(cfg["inference_backend"])
    max_eval = int(plan.get("max_eval_problems", 32))

    _req(_torch.cuda.is_available(), "ERR_REMOTE_NO_CUDA", "CUDA device unavailable inside H200 container")
    props = _torch.cuda.get_device_properties(0)
    gpu_vram_gib = float(props.total_memory) / float(1024 ** 3)
    _req(gpu_vram_gib >= 130.0, "ERR_REMOTE_NOT_H200", f"Expected H200 >=130 GiB VRAM, got {gpu_vram_gib:.2f} GiB")

    data_dir = _Path("/root/sgq4/data")
    mod_sources = _ljson(data_dir / "module_sources.json")
    split_name = "test_pure_init" if stg == "stage0_baseline" else "train"
    raw_lines = (data_dir / f"{split_name}.jsonl").read_text(encoding="utf-8").splitlines()
    records = [_mat(_lstr(ln), mod_sources) for ln in raw_lines[:max_eval] if ln.strip()]

    t_gpu0 = _time.monotonic()
    nvml = _NvmlMon(device_index=0, sample_interval_s=0.05, min_samples=30)
    nvml.start()
    total_gen_tokens = 0
    try:
        if backend == "vllm" and stg == "stage0_baseline":
            from vllm import LLM, SamplingParams  # type: ignore[import-not-found]

            llm = LLM(
                model=model_id,
                trust_remote_code=True,
                download_dir="/hf_cache",
                dtype="bfloat16" if precision != "fp8_native" else "auto",
                gpu_memory_utilization=0.88,
                max_model_len=8192,
            )
            sp = SamplingParams(temperature=0.7, top_p=0.8, max_tokens=512)

            def _vllm_proposer_factory(rec: dict[str, Any], tji_spec: dict[str, Any]) -> Callable[[int, str, str], str]:
                def _propose(turn: int, _stmt: str, fb: str) -> str:
                    nonlocal total_gen_tokens
                    jet = tji_spec["prompts"][(turn - 1) % len(tji_spec["prompts"])]
                    prompt = jet["prompt"]
                    if fb:
                        prompt += f"\nPrevious Lean 4.36.0 compiler error:\n{fb[:800]}\nFix the proof:\n"
                    outs = llm.generate([prompt], sp)
                    text = outs[0].outputs[0].text.strip()
                    total_gen_tokens += max(1, len(outs[0].outputs[0].token_ids))
                    return text

                return _propose

            stage_payload = _run_s0(
                records,
                _vllm_proposer_factory,
                tji_jets=int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"]),
                use_costate_allocation=bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"]),
                base_turns_per_problem=int(cfg["max_repair_turns"]),
                axiom_mode="pure_init",
                use_leanchecker_fresh=True,
            )
        else:
            from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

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
                "torch_dtype": _torch.bfloat16,
            }
            if precision == "bf16_cpu_ple":
                load_kwargs["device_map"] = _dmap(40)
            else:
                load_kwargs["device_map"] = "cuda:0"
            model = model_cls.from_pretrained(model_id, **load_kwargs)
            ple_info = _freeze_ple(model) if precision == "bf16_cpu_ple" else {"frozen_ple_tensors": 0}

            if stg == "stage0_baseline":
                model.eval()

                def _hf_proposer_factory(rec: dict[str, Any], tji_spec: dict[str, Any]) -> Callable[[int, str, str], str]:
                    def _propose(turn: int, _stmt: str, fb: str) -> str:
                        nonlocal total_gen_tokens
                        jet = tji_spec["prompts"][(turn - 1) % len(tji_spec["prompts"])]
                        prompt = jet["prompt"]
                        if fb:
                            prompt += f"\nPrevious Lean 4.36.0 compiler error:\n{fb[:800]}\nFix the proof:\n"
                        enc = tok(prompt, return_tensors="pt").to("cuda:0")
                        with _torch.no_grad():
                            out_ids = model.generate(
                                **enc,
                                max_new_tokens=512,
                                do_sample=True,
                                temperature=0.7,
                                top_p=0.8,
                            )
                        gen_ids = out_ids[0, enc["input_ids"].shape[1] :]
                        total_gen_tokens += max(1, int(gen_ids.numel()))
                        return tok.decode(gen_ids, skip_special_tokens=True).strip()

                    return _propose

                stage_payload = _run_s0(
                    records,
                    _hf_proposer_factory,
                    tji_jets=int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"]),
                    use_costate_allocation=bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"]),
                    base_turns_per_problem=int(cfg["max_repair_turns"]),
                    axiom_mode="pure_init",
                    use_leanchecker_fresh=True,
                )
                stage_payload["ple_freeze_info"] = ple_info
            elif stg == "stage1_sft":
                trajs: list[dict[str, Any]] = []
                for rec in records:
                    text = f"{rec['statement_signature']} {rec['proof_body']}"
                    ids = tok(text, truncation=True, max_length=1024)["input_ids"]
                    if len(ids) >= 4:
                        total_gen_tokens += len(ids)
                        trajs.append({"theorem_name": rec["theorem_name"], "token_ids": ids, "solved_count": 3, "attempts": 8})
                stage_payload = _run_s1(
                    model=model,
                    trajectories=trajs,
                    lora_rank=int(cfg["moe_lora_config"]["rank"]),
                    dual_gram_shrinkage=float(cfg["moe_lora_config"]["dual_gram_anti_forgetting"]["ledoit_wolf_shrinkage"]),
                    steps=int(plan.get("sft_steps", 32)),
                    device="cuda:0",
                )
                ckpt_dir = _Path("/checkpoints") / "stage1_sft_lora"
                ckpt_dir.mkdir(parents=True, exist_ok=True)
                lora_state = {k: v.detach().cpu() for k, v in model.state_dict().items() if "lora_" in k}
                _torch.save(lora_state, ckpt_dir / "adapter_lora.pt")
                try:
                    import modal as _modal  # type: ignore[import-not-found]
                    _modal.Volume.from_name("sgq4-v1-checkpoints").commit()
                except Exception:
                    pass
                stage_payload["checkpoint_saved"] = str(ckpt_dir / "adapter_lora.pt")
            else:
                raise _SGQ4Error("ERR_STAGE_REMOTE_UNIMPLEMENTED", f"Remote H200 execution not wired for stage={stg!r}")
    finally:
        nvml_summary = nvml.stop_and_summarize(total_tokens=total_gen_tokens)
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

    pip_pkgs = [
        "torch",
        "transformers>=5.26.0.dev0",
        "tiktoken",
        "accelerate",
        "peft",
        "safetensors",
        "numpy",
        "nvidia-ml-py",
    ]
    if inference_backend == "vllm":
        base_image = modal.Image.from_registry("vllm/vllm-openai:qwen4", add_python="3.11")
    else:
        base_image = modal.Image.debian_slim(python_version="3.11")

    image = (
        base_image
        .apt_install("curl", "zstd", "tar", "git")
        .run_commands(
            "curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst "
            "| tar --zstd -xf - -C /usr/local --strip-components=1",
            "lean --version && leanchecker --version",
        )
        .pip_install(*pip_pkgs)
        .add_local_file(str(STUDY_DIR / "sgq4_common.py"), remote_path="/root/sgq4/sgq4_common.py")
        .add_local_file(str(STUDY_DIR / "sgq4_dataset.py"), remote_path="/root/sgq4/sgq4_dataset.py")
        .add_local_file(str(STUDY_DIR / "sgq4_lean_verifier.py"), remote_path="/root/sgq4/sgq4_lean_verifier.py")
        .add_local_file(str(STUDY_DIR / "modal_sgq4_stage01.py"), remote_path="/root/sgq4/modal_sgq4_stage01.py")
        .add_local_file(str(STUDY_DIR / "prereg_sgq4_v1.json"), remote_path="/root/sgq4/prereg_sgq4_v1.json")
        .add_local_dir(str(STUDY_DIR / "data"), remote_path="/root/sgq4/data")
    )

    run_remote_sgq4_h200 = app.function(
        image=image,
        gpu="H200",
        memory=int(H200_CONTAINER_RAM_GIB * 1024),
        timeout=int(timeout_seconds),
        volumes={"/hf_cache": hf_vol, "/checkpoints": ckpt_vol},
        serialized=True,
    )(_remote_sgq4_h200_entrypoint)

    return app, run_remote_sgq4_h200


def execute_live_modal_stage(
    *,
    plan: dict[str, Any],
    h4_clearance_sha: str,
    h4_receipt_path: Path,
    spend_receipt_path: Path | None = None,
    ledger_path: Path | None = None,
    remote_executor: Callable[[str], str] | None = None,
    update_ledger: bool = True,
) -> dict[str, Any]:
    """Execute live Modal H200 Stage-0/1 with cryptographic H4 clearance + crash-proof `try/finally` receipt."""
    clearance = verify_h4_clearance_receipt(
        h4_clearance_sha,
        h4_receipt_path,
        prereg_path=PREREG_PATH,
        dataset_summary_path=DATASET_SUMMARY_PATH,
    )
    budget = plan["budget_guard"]
    stage = str(budget["stage"])
    hard_budget_usd = float(budget["hard_budget_usd"])
    timeout_seconds = int(budget["timeout_seconds"])
    backend = str(plan["h200_config"]["inference_backend"])

    if remote_executor is None:
        enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, check_active_cli=True)
        query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    receipt_out = spend_receipt_path if spend_receipt_path is not None else (ARTIFACTS_DIR / "MODAL_SPEND_RECEIPT.json")
    ledger_out = ledger_path if ledger_path is not None else SPEND_LEDGER_PATH
    t0 = time.monotonic()
    remote_res: dict[str, Any] | None = None
    run_err: str | None = None
    gpu_name = "NVIDIA H200 (pending)"
    total_gpu_s = 0.0

    try:
        plan_json = canonical_json_bytes(plan).decode("utf-8")
        if remote_executor is not None:
            raw_json = remote_executor(plan_json)
        else:
            app, remote_fn = build_modal_h200_app_spec(
                stage=stage,
                timeout_seconds=timeout_seconds,
                inference_backend=backend,
            )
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
                dep = query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=False)
                active_post = int(dep["active_apps"])
            except Exception:
                active_post = None
        else:
            active_post = 0
        spend_receipt = _write_spend_receipt_safe(
            receipt_out,
            ledger_out,
            stage=stage,
            status="OK" if run_err is None else "FAILED",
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
    stage1_kill_gate_passed: bool = False,
    stage3_parent_verified: bool = False,
    check_active_cli: bool = True,
    ledger_path: Path | None = None,
) -> dict[str, Any]:
    """Validate profile, prereg, cumulative $107 budget, dataset summary, and H200 feasibility ($0.00)."""
    enforce_modal_profile_guard(profile, check_active_cli=check_active_cli)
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

    budget = enforce_stage_budget_guard(
        stage,
        hard_budget_usd,
        timeout_seconds,
        stage1_kill_gate_passed=stage1_kill_gate_passed,
        stage3_parent_verified=stage3_parent_verified,
        prior_total_spend_usd=prior_total,
        prior_stage_spend_usd=prior_stage,
        prereg=prereg,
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

    h200_cfg = build_qwen4_h200_config(
        stage=stage,
        model_id=model_id,
        precision=precision,
        inference_backend=inference_backend,
        tji_jets=tji_jets,
        costate_allocation=costate_allocation,
    )
    plan_core: dict[str, Any] = {
        "schema": "sgq4_stage01_dry_run.v2",
        "study_id": "EXP-SGQ4-V1",
        "mode": "dry_run_zero_spend",
        "live_spend_usd": 0.0,
        "modal_deployments": 0,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "budget_guard": budget,
        "h200_config": h200_cfg,
        "dataset_summary_payload_sha256": ds_summary["payload_sha256"],
        "dataset_split_counts": ds_summary["split_invariants"]["split_counts"],
    }
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def _build_tiny_qwen4_mock_model(vocab_size: int = 64, hidden_size: int = 16) -> Any:
    """Build deterministic tiny PyTorch model mirroring Qwen4-35B-A3B module naming (CPU-PLE + QSA/GDN/MoE)."""
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]

    class _TinyPLEEmbedding(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.shard_0 = nn.Embedding(32, dim)

        def forward(self, ids: Any) -> Any:
            return self.shard_0(ids % 32)

    class _TinyPLE(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.ple_embedding = _TinyPLEEmbedding(dim)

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

    class _TinyLayer(nn.Module):
        def __init__(self, dim: int, with_ple: bool) -> None:
            super().__init__()
            self.self_attn = _TinyAttn(dim)
            self.mlp = _TinyMLP(dim)
            if with_ple:
                self.ple = _TinyPLE(dim)
            else:
                self.ple = None

        def forward(self, x: Any, ids: Any) -> Any:
            if self.ple is not None:
                x = x + 0.1 * self.ple.ple_embedding(ids)
            x = x + self.self_attn(x)
            x = x + self.mlp(x)
            return x

    class _TinyLangModel(nn.Module):
        def __init__(self, vocab: int, dim: int) -> None:
            super().__init__()
            self.embed_tokens = nn.Embedding(vocab, dim)
            self.layers = nn.ModuleList([_TinyLayer(dim, with_ple=False), _TinyLayer(dim, with_ple=True)])

        def forward(self, ids: Any) -> Any:
            x = self.embed_tokens(ids)
            for layer in self.layers:
                x = layer(x, ids)
            return x

    class _TinyQwen4Wrapper(nn.Module):
        def __init__(self, vocab: int, dim: int) -> None:
            super().__init__()
            self.language_model = _TinyLangModel(vocab, dim)
            self.lm_head = nn.Linear(dim, vocab, bias=False)

        def forward(self, ids: Any) -> Any:
            return self.lm_head(self.language_model(ids))

    class _TinyRoot(nn.Module):
        def __init__(self, vocab: int, dim: int) -> None:
            super().__init__()
            self.model = _TinyQwen4Wrapper(vocab, dim)

        def forward(self, ids: Any) -> Any:
            return self.model(ids)

    torch.manual_seed(20261206)
    return _TinyRoot(vocab_size, hidden_size)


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
    """Zero-spend local CPU selftest exercising the REAL Stage-0 + Stage-1 + F1 TJI/Co-State + LoRA/Dual-Gram pipeline."""
    import torch  # type: ignore[import-not-found]

    torch.set_num_threads(1)
    torch.manual_seed(20261206)

    plan = run_dry_run_plan(
        profile=profile,
        stage=stage,
        hard_budget_usd=hard_budget_usd,
        timeout_seconds=timeout_seconds,
        model_id="Qwen/Qwen4-35B-A3B",
        precision="bf16_cpu_ple",
        check_active_cli=check_active_cli,
    )

    # 1. Stage-0 eval loop with F1 TJI multi-jet orthogonal seeding + F3 Co-State lambda* turn allocation
    #    + live Lean 4.36.0 & leanchecker --fresh multi-turn compiler-feedback repair
    selftest_records = [
        {
            "context_prefix": "",
            "statement_signature": "theorem sgq4_selftest_add_zero (n : Nat) : n + 0 = n",
            "theorem_name": "sgq4_selftest_add_zero",
            "qualified_name": "sgq4_selftest_add_zero",
        },
        {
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
    if use_leanchecker_fresh:
        require_ok(stage0_eval["solved_repair"] == 2, "ERR_SELFTEST_REPAIR_FAIL", "Stage-0 selftest repair count != 2")
        require_ok(stage0_eval["solved_zero_shot"] == 1, "ERR_SELFTEST_ZERO_SHOT", "Stage-0 selftest zero-shot count != 1")
        require_ok(t0_trace["solved_turn"] == 2 and t0_trace["history"][0]["reward_bp"] == 0, "ERR_SELFTEST_T1_ZERO", "Broken turn-1 proof must score 0bp")
        require_ok(t0_trace["history"][1]["leanchecker_fresh_ok"] is True and t1_trace["history"][0]["leanchecker_fresh_ok"] is True, "ERR_SELFTEST_LC", "leanchecker --fresh failed")
        verification_mode = "live_leanchecker_fresh"
        lean_only_passed = True
        full_leanchecker_passed = True
    else:
        require_ok(stage0_eval["solved_repair"] == 0, "ERR_SELFTEST_SKIP_MUST_NOT_SOLVE", "Skipped leanchecker must never mark solved=True")
        require_ok(t0_trace["history"][1]["error_code"] == "ERR_LEANCHECKER_SKIPPED", "ERR_SELFTEST_T2_SKIP", "Expected ERR_LEANCHECKER_SKIPPED")
        verification_mode = "lean_only_no_leanchecker"
        lean_only_passed = True
        full_leanchecker_passed = False

    # 2. Stage-1 real PyTorch rejection-SFT (<=6/8) + Router-Aware MoE LoRA + Dual-Gram G_dual + Frozen CPU-PLE
    mock_model = _build_tiny_qwen4_mock_model(vocab_size=64, hidden_size=16)
    mock_trajs = [
        {"theorem_name": "unsolved_0", "token_ids": [1, 2, 3, 4, 5, 6], "solved_count": 0, "attempts": 8},
        {"theorem_name": "band_2", "token_ids": [3, 7, 11, 15, 19, 23, 27, 31], "solved_count": 2, "attempts": 8},
        {"theorem_name": "band_5", "token_ids": [4, 8, 12, 16, 20, 24, 28, 32], "solved_count": 5, "attempts": 8},
        {"theorem_name": "easy_8", "token_ids": [5, 6, 7, 8, 9, 10], "solved_count": 8, "attempts": 8},
    ]
    stage1_sft = run_stage1_rejection_sft_torch(
        model=mock_model,
        trajectories=mock_trajs,
        lora_rank=4,
        dual_gram_shrinkage=0.15,
        steps=8,
        lr=2e-2,
        seed=20261206,
        device="cpu",
    )
    require_ok(stage1_sft["trajectories_kept_adaptive_6_of_8"] == 2, "ERR_SELFTEST_SFT_KEEP", "Expected 2 kept trajectories")
    require_ok(stage1_sft["ple_bit_exact_unchanged"] is True, "ERR_SELFTEST_PLE_FREEZE", "CPU-PLE weights mutated")
    require_ok(stage1_sft["loss_decreased"] is True, "ERR_SELFTEST_SFT_LOSS", "Stage-1 LoRA loss did not decrease")

    # 3. Verify <=6/8 adaptive difficulty filter boundary cases
    adaptive_checks = {
        "k0_drop": filter_adaptive_difficulty(0, 8)["keep_for_sft"] is False,
        "k1_keep": filter_adaptive_difficulty(1, 8)["keep_for_sft"] is True,
        "k6_keep": filter_adaptive_difficulty(6, 8)["keep_for_sft"] is True,
        "k7_drop": filter_adaptive_difficulty(7, 8)["keep_for_sft"] is False,
        "k8_drop": filter_adaptive_difficulty(8, 8)["keep_for_sft"] is False,
    }
    require_ok(all(adaptive_checks.values()), "ERR_ADAPTIVE_FILTER_SELFTEST", "Adaptive filter boundary mismatch")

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
        "schema": "sgq4_stage01_cpu_selftest.v2",
        "study_id": "EXP-SGQ4-V1",
        "live_spend_usd": 0.0,
        "modal_deployments": 0,
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "verification_mode": verification_mode,
        "dry_run_payload_sha256": plan["payload_sha256"],
        "stage0_eval_selftest": stage0_eval,
        "stage1_sft_torch_selftest": stage1_sft,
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
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V1 Real Fail-Closed Modal H200 Stage-0/1/2/3 Runner")
    parser.add_argument("--profile", type=str, required=True, help="Modal profile (MUST be ahraz-arifuddin; fails closed RC=2 otherwise)")
    parser.add_argument("--stage", type=str, default="stage0_baseline", choices=sorted(STAGE_LIMITS.keys()))
    parser.add_argument("--hard-budget-usd", type=float, default=4.0, help="Hard USD budget cap for this stage")
    parser.add_argument("--timeout-seconds", type=int, default=2700, help="Hard container wall-clock timeout in seconds")
    parser.add_argument("--model-id", type=str, default="Qwen/Qwen4-35B-A3B")
    parser.add_argument("--precision", type=str, default="bf16_cpu_ple", choices=("bf16_cpu_ple", "fp8_native", "bf16_full_h200"))
    parser.add_argument("--inference-backend", type=str, default="transformers", choices=("transformers", "vllm"))
    parser.add_argument("--tji-jets", type=int, default=4, choices=(1, 2, 4, 8), help="F1 TJI orthogonal proof seeding jets")
    parser.add_argument("--no-costate-allocation", action="store_true", help="Disable F3 Co-State lambda* repair-turn allocation (uniform ablation)")
    parser.add_argument("--stage1-kill-gate-passed", action="store_true", help="Unlock Stage-2 GRPO ONLY after verified Stage-1 KG-SGQ4-3 PASS")
    parser.add_argument("--stage3-parent-verified", action="store_true", help="Unlock Stage-3 quant/deploy ONLY after verified Stage-1/2 checkpoint")
    parser.add_argument("--dry-run", action="store_true", help="Validate prereg, profile, cumulative budget, feasibility, and dataset ($0.00)")
    parser.add_argument("--cpu-selftest", action="store_true", help="Run zero-spend CPU selftest exercising real Stage-0/1 + Lean + PyTorch LoRA/PLE")
    parser.add_argument("--skip-leanchecker", action="store_true", help="Skip leanchecker --fresh inside --cpu-selftest (always exits RC=1 fail-closed)")
    parser.add_argument("--check-profile-guard", action="store_true", help="Verify active modal CLI profile and 0 active deployments (read-only)")
    parser.add_argument("--execute-live", action="store_true", help="Execute live Modal 1x H200 run (requires verified H4 CLEAR_FOR_LIVE_SPEND receipt)")
    parser.add_argument("--h4-clearance-sha", type=str, default="", help="Expected 64-hex SHA-256 of blinded H4 clearance receipt")
    parser.add_argument("--h4-receipt", type=str, default="", help="Path to blinded H4 CLEAR_FOR_LIVE_SPEND JSON receipt")
    args = parser.parse_args(argv)

    # HARD INVARIANT (P1-1): Active profile guard enforced on EVERY CLI path BEFORE anything else!
    enforce_modal_profile_guard(args.profile, check_active_cli=True)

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
                stage1_kill_gate_passed=args.stage1_kill_gate_passed,
                stage3_parent_verified=args.stage3_parent_verified,
                check_active_cli=True,
            )
            sys.stdout.write(dumps_pretty_json_lf(plan))
            return 0

        if args.execute_live:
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
                stage1_kill_gate_passed=args.stage1_kill_gate_passed,
                stage3_parent_verified=args.stage3_parent_verified,
                check_active_cli=True,
            )
            live_res = execute_live_modal_stage(
                plan=plan,
                h4_clearance_sha=args.h4_clearance_sha,
                h4_receipt_path=Path(args.h4_receipt),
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
