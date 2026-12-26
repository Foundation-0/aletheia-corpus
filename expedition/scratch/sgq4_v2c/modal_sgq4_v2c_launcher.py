#!/usr/bin/env python3
"""EXP-SGQ4-V2C: Standalone Dry-Run-Verified Modal H200 Launcher.

STRICT $0 SPEND GATE:
  - Default mode and --dry-run perform 100% local CPU validation ($0.00 spend, zero
    network calls, zero modal imports/deploys).
  - --live is FAIL-CLOSED unless ALL of:
      1. --confirm-spend is explicitly passed,
      2. --max-budget-usd <= V2C_HARD_BUDGET_CAP_USD ($8.00) and worst-case
         (timeout_seconds / 3600) * $6.90/hr <= --max-budget-usd,
      3. Cumulative EXP-SGQ4 spend ledger + worst-case <= $107.00 global cap,
      4. Valid H4 (0-Claude) clearance receipt SHA-256 matches frozen code+prereg,
      5. Modal profile is strictly 'ahraz-arifuddin' (NEVER 'mlabs').
  - Zero bare assert statements; zero host-path literals; pure stdlib in dry-run path.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from sgq4_v2c_core import (
    H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
    H200_CONSERVATIVE_GPU_RATE_USD_PER_HR,
    NVML_REQUIRED_DISCLAIMER,
    SEALED_6ARM_BASELINES_N200,
    STUDY_ID_V2C,
    V2C_CHECKPOINT_SUBDIR,
    V2C_FINAL_ADAPTER_SUBDIR,
    SGQ4V2CError,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    estimate_v2c_wall_and_cost,
    is_strict_finite_number,
    is_strict_int,
    require_ok,
    sanitize_json_neg_zero,
    sha256_bytes,
    validate_v2c_isolated_checkpoint_dir,
)

REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"
FORBIDDEN_MODAL_PROFILES = frozenset({"mlabs", "default"})
FORBIDDEN_H4_TOKENS = ("claude", "anthropic", "opus-", "sonnet-", "haiku-")

V2C_HARD_BUDGET_CAP_USD = 8.00
V2C_DEFAULT_TIMEOUT_SECONDS = 3600
V2C_GLOBAL_LADDER_CAP_USD = 107.00
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

DEFAULT_STUDY_REF_DIR = _THIS_DIR.parent.parent / "studies" / "siligoedel-qwen4"
DEFAULT_PREREG_PATH = _THIS_DIR / "PREREG_SGQ4_V2C.json"
DEFAULT_PLAN_OUT = _THIS_DIR / "v2c_dry_run_plan.json"

V2C_FROZEN_CODE_FILES: dict[str, str] = {
    "sgq4_v2c_core_sha256": "sgq4_v2c_core.py",
    "modal_sgq4_v2c_launcher_sha256": "modal_sgq4_v2c_launcher.py",
    "verify_sgq4_v2c_exact_q_oracle_sha256": "verify_sgq4_v2c_exact_q_oracle.py",
    "test_sgq4_v2c_sha256": "test_sgq4_v2c.py",
}


def read_regular_bytes(path: Path) -> bytes:
    """Fail-closed symlink-safe regular-file reader."""
    require_ok(path.exists(), "ERR_V2C_FILE_MISSING", f"Required file does not exist: {path.name}")
    require_ok(not path.is_symlink(), "ERR_V2C_SYMLINK_REJECT", f"Symlink rejected: {path.name}")
    require_ok(path.is_file(), "ERR_V2C_NOT_FILE", f"Not a regular file: {path.name}")
    return path.read_bytes()


def load_strict_json_file(path: Path) -> dict[str, Any]:
    raw = read_regular_bytes(path).decode("utf-8")

    def _reject_const(token: str) -> Any:
        raise SGQ4V2CError("ERR_V2C_JSON_CONST", f"Disallowed JSON constant {token!r} in {path.name}")

    doc = json.loads(raw, parse_constant=_reject_const)
    require_ok(isinstance(doc, dict), "ERR_V2C_JSON_OBJ", f"Expected JSON object in {path.name}")
    return doc


def write_atomic_text_lf(path: Path, text: str) -> None:
    require_ok("\r" not in text, "ERR_V2C_CRLF", f"CRLF forbidden in output {path.name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8", newline="\n")
    os.replace(tmp, path)


def validate_modal_profile_name(profile: str) -> None:
    require_ok(isinstance(profile, str) and bool(profile.strip()), "ERR_V2C_PROFILE_EMPTY", "Modal profile must be non-empty")
    clean = profile.strip()
    require_ok(
        clean not in FORBIDDEN_MODAL_PROFILES,
        "ERR_V2C_PROFILE_FORBIDDEN",
        f"Forbidden Modal profile {clean!r}; MUST use {REQUIRED_MODAL_PROFILE!r}",
    )
    require_ok(
        clean == REQUIRED_MODAL_PROFILE,
        "ERR_V2C_PROFILE_MISMATCH",
        f"Modal profile must be {REQUIRED_MODAL_PROFILE!r}, got {clean!r}",
    )


def validate_v2c_budget_and_timeout(
    *,
    max_budget_usd: float = V2C_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2C_DEFAULT_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Fail-closed --max-budget-usd and timeout guard enforcing <= $8.00 all-in bound."""
    require_ok(
        is_strict_finite_number(max_budget_usd) and 0.50 <= float(max_budget_usd) <= V2C_HARD_BUDGET_CAP_USD + 1e-9,
        "ERR_V2C_BUDGET_CAP",
        f"--max-budget-usd={max_budget_usd!r} must lie in [0.50, {V2C_HARD_BUDGET_CAP_USD:.2f}]",
    )
    require_ok(
        is_strict_int(timeout_seconds) and 600 <= int(timeout_seconds) <= 4170,
        "ERR_V2C_TIMEOUT_BOUNDS",
        f"--timeout-seconds={timeout_seconds!r} must lie in [600, 4170]",
    )
    worst_gpu_usd = round((float(timeout_seconds) / 3600.0) * H200_CONSERVATIVE_GPU_RATE_USD_PER_HR, 4)
    worst_all_in_usd = round((float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR, 4)
    require_ok(
        worst_all_in_usd <= float(max_budget_usd) + 1e-9,
        "ERR_V2C_WORST_CASE_OVER_BUDGET",
        f"timeout={timeout_seconds}s implies worst-case all-in ${worst_all_in_usd:.4f} > --max-budget-usd ${float(max_budget_usd):.2f}",
    )
    return sanitize_json_neg_zero(
        {
            "max_budget_usd": round(float(max_budget_usd), 4),
            "hard_budget_cap_usd": V2C_HARD_BUDGET_CAP_USD,
            "timeout_seconds": int(timeout_seconds),
            "all_in_rate_bound_usd_per_hr": H200_ALL_IN_SETTLED_RATE_USD_PER_HR,
            "worst_case_gpu_conservative_usd": worst_gpu_usd,
            "worst_case_all_in_settled_usd": worst_all_in_usd,
            "within_hard_cap": True,
        }
    )


def enforce_v2c_cumulative_spend_guard(
    *,
    ledger_path: Path,
    worst_case_all_in_usd: float,
    stage_hard_cap_usd: float = V2C_HARD_BUDGET_CAP_USD,
    global_ladder_cap_usd: float = V2C_GLOBAL_LADDER_CAP_USD,
) -> dict[str, Any]:
    """Read-only check ensuring prior EXP-SGQ4 ledger + V2C worst-case <= $107.00 ladder cap."""
    prior_total = 0.0
    prior_v2c = 0.0
    ledger_present = False
    if ledger_path.is_file() and not ledger_path.is_symlink():
        ledger_present = True
        led = load_strict_json_file(ledger_path)
        prior_total = float(led.get("cumulative_total_usd", 0.0))
        by_stage = dict(led.get("cumulative_usd_by_stage", {}))
        prior_v2c = float(by_stage.get(V2C_CHECKPOINT_SUBDIR, 0.0))
    proj_v2c = round(prior_v2c + float(worst_case_all_in_usd), 4)
    proj_total = round(prior_total + float(worst_case_all_in_usd), 4)
    require_ok(
        proj_v2c <= float(stage_hard_cap_usd) + 1e-9,
        "ERR_V2C_STAGE_CAP",
        f"Projected V2C spend ${proj_v2c:.4f} exceeds stage cap ${float(stage_hard_cap_usd):.2f}",
    )
    require_ok(
        proj_total <= float(global_ladder_cap_usd) + 1e-9,
        "ERR_V2C_GLOBAL_CAP",
        f"Projected EXP-SGQ4 cumulative spend ${proj_total:.4f} exceeds global cap ${float(global_ladder_cap_usd):.2f}",
    )
    return sanitize_json_neg_zero(
        {
            "ledger_present": ledger_present,
            "prior_global_usd": round(prior_total, 4),
            "prior_v2c_usd": round(prior_v2c, 4),
            "projected_v2c_worst_case_usd": proj_v2c,
            "projected_global_worst_case_usd": proj_total,
            "stage_hard_cap_usd": round(float(stage_hard_cap_usd), 4),
            "global_ladder_cap_usd": round(float(global_ladder_cap_usd), 4),
            "within_both_caps": True,
        }
    )


def verify_v2c_h4_clearance_receipt(
    h4_clearance_sha: str,
    receipt_path: Path,
    *,
    expected_code_shas: dict[str, str],
    expected_prereg_sha: str,
) -> dict[str, Any]:
    """Fail-closed H4 (0-Claude) pre-spend clearance validator required before --live."""
    require_ok(bool(HEX64_RE.match(h4_clearance_sha)), "ERR_V2C_H4_SHA_FMT", "h4_clearance_sha must be 64-hex lowercase SHA-256")
    raw = read_regular_bytes(receipt_path)
    actual_sha = sha256_bytes(raw)
    require_ok(actual_sha == h4_clearance_sha, "ERR_V2C_H4_SHA_MISMATCH", "H4 receipt SHA-256 mismatch")
    doc = load_strict_json_file(receipt_path)
    require_ok(str(doc.get("verdict", "")) == "CLEAR_FOR_LIVE_SPEND", "ERR_V2C_H4_VERDICT", f"H4 verdict not CLEAR: {doc.get('verdict')!r}")
    reviewers = doc.get("reviewers", [])
    require_ok(isinstance(reviewers, list) and len(reviewers) >= 2, "ERR_V2C_H4_REVIEWERS", "Need >=2 blinded non-Claude reviewers")
    for rev in reviewers:
        rev_s = json.dumps(rev, sort_keys=True).lower()
        for tok in FORBIDDEN_H4_TOKENS:
            require_ok(tok not in rev_s, "ERR_V2C_H4_CLAUDE_BANNED", f"H4 violation: forbidden token {tok!r} in reviewer metadata")
        require_ok(int(rev.get("p0", 1)) == 0 and int(rev.get("p1", 1)) == 0, "ERR_V2C_H4_BLOCKERS", "Non-zero P0/P1 findings in H4 receipt")
    require_ok(str(doc.get("prereg_sha256", "")) == expected_prereg_sha, "ERR_V2C_H4_PREREG_BIND", "H4 receipt prereg SHA mismatch")
    bound = doc.get("code_shas", {})
    require_ok(isinstance(bound, dict), "ERR_V2C_H4_CODE_SHAS", "Missing code_shas in H4 receipt")
    for k, exp in expected_code_shas.items():
        require_ok(str(bound.get(k, "")) == exp, "ERR_V2C_H4_CODE_BIND", f"H4 code SHA mismatch for {k}")
    return {"receipt_sha256": actual_sha, "reviewers_count": len(reviewers), "h4_zero_claude_verified": True}


def compute_v2c_code_shas(base_dir: Path = _THIS_DIR) -> dict[str, str]:
    out: dict[str, str] = {}
    for key, rel in sorted(V2C_FROZEN_CODE_FILES.items()):
        out[key] = sha256_bytes(read_regular_bytes(base_dir / rel))
    return out


def compute_prereg_bundle_digest(prereg_sha: str, code_shas: dict[str, str]) -> str:
    payload = {"study_id": STUDY_ID_V2C, "prereg_sha256": prereg_sha, "code_shas": dict(sorted(code_shas.items()))}
    return sha256_bytes(canonical_json_bytes(payload))


def build_v2c_dry_run_plan(
    *,
    prereg_path: Path = DEFAULT_PREREG_PATH,
    study_ref_dir: Path = DEFAULT_STUDY_REF_DIR,
    modal_profile: str = REQUIRED_MODAL_PROFILE,
    max_budget_usd: float = V2C_HARD_BUDGET_CAP_USD,
    timeout_seconds: int = V2C_DEFAULT_TIMEOUT_SECONDS,
    mopd_enabled: bool = True,
    detreduce_tsd_enabled: bool = True,
) -> dict[str, Any]:
    """Validate preregistration, sealed parent artifacts, caps & CLI knobs at $0.00 spend."""
    validate_modal_profile_name(modal_profile)
    budget_guard = validate_v2c_budget_and_timeout(max_budget_usd=max_budget_usd, timeout_seconds=timeout_seconds)

    ledger_path = study_ref_dir / "artifacts" / "modal_spend_ledger.json"
    cum_guard = enforce_v2c_cumulative_spend_guard(
        ledger_path=ledger_path,
        worst_case_all_in_usd=float(budget_guard["worst_case_all_in_settled_usd"]),
        stage_hard_cap_usd=float(max_budget_usd),
    )

    prereg_raw = read_regular_bytes(prereg_path)
    prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = load_strict_json_file(prereg_path)
    require_ok(str(prereg_doc.get("study_id", "")) == STUDY_ID_V2C, "ERR_V2C_STUDY_ID", "Prereg study_id mismatch")
    validate_modal_profile_name(str(prereg_doc.get("modal_profile", "")))
    ckpt_pol = dict(prereg_doc["checkpoint_policy"])
    validate_v2c_isolated_checkpoint_dir(str(ckpt_pol["adapter_volume_subdir"]))
    validate_v2c_isolated_checkpoint_dir(str(ckpt_pol["final_adapter_volume_subdir"]))

    # Verify sealed parent EXP-SGQ4 artifact digests read-only if reference study dir exists
    parent_bindings: dict[str, dict[str, Any]] = {}
    for label, entry in sorted(dict(prereg_doc.get("sealed_parent_artifacts", {})).items()):
        rel = str(entry["relative_path"])
        exp_sha = str(entry["sha256"])
        full = study_ref_dir / rel
        if full.is_file() and not full.is_symlink():
            actual = sha256_bytes(read_regular_bytes(full))
            require_ok(actual == exp_sha, "ERR_V2C_PARENT_SHA", f"Sealed parent artifact {label} SHA mismatch")
            parent_bindings[label] = {"verified_on_disk": True, "sha256": actual}
        else:
            parent_bindings[label] = {"verified_on_disk": False, "expected_sha256": exp_sha}

    hp = dict(prereg_doc["rlvr_hyperparams"])
    est = estimate_v2c_wall_and_cost(
        num_macro_iters=int(hp["num_macro_iters"]),
        prompts_per_iter=int(hp["prompts_per_iter"]),
        group_size=int(hp["group_size"]),
        max_active_groups_per_iter=int(hp["max_active_groups_per_iter"]),
        timeout_seconds=int(timeout_seconds),
        hard_budget_cap_usd=float(max_budget_usd),
        mopd_enabled=bool(mopd_enabled),
    )
    require_ok(est["fits_hard_budget_cap"], "ERR_V2C_EST_CAP", f"Cost estimate exceeds cap: {est}")
    require_ok(est["fits_timeout_with_margin"], "ERR_V2C_EST_TIMEOUT", f"Wall estimate exceeds timeout margin: {est}")

    code_shas = compute_v2c_code_shas(_THIS_DIR)
    bundle_sha = compute_prereg_bundle_digest(prereg_sha, code_shas)

    plan_core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_dry_run_plan.v1",
            "study_id": STUDY_ID_V2C,
            "execution_mode": "DRY_RUN_ZERO_SPEND",
            "live_spend_usd": 0.0,
            "modal_profile": modal_profile,
            "h4_policy": "STRICT_ZERO_CLAUDE",
            "prereg_file": prereg_path.name,
            "prereg_sha256": prereg_sha,
            "code_shas": code_shas,
            "prereg_bundle_sha256": bundle_sha,
            "modal_compute_spec": {
                "gpu": "H200",
                "gpu_count": 1,
                "vcpus": 16,
                "ram_gib": 128,
                "timeout_seconds": int(timeout_seconds),
                "volume_name": "sgq4-v1-checkpoints",
                "write_subdir": V2C_CHECKPOINT_SUBDIR,
                "final_adapter_subdir": V2C_FINAL_ADAPTER_SUBDIR,
                "zero_vram_colocation_spawn": True,
                "ple_uint8_sha256_invariance_check": True,
            },
            "budget_guard": budget_guard,
            "cumulative_spend_guard": cum_guard,
            "wall_and_cost_estimate": est,
            "algorithm_flags": {
                "asymmetric_clip_dr_grpo": True,
                "epoch_anchor_filter_hard_rate": float(hp["hard_anchor_rate"]),
                "epoch_anchor_filter_easy_rate": float(hp["easy_anchor_rate"]),
                "cascade2_mopd_enabled": bool(mopd_enabled),
                "mopd_weight": float(hp["mopd_weight"]),
                "mopd_is_window": [float(hp["mopd_is_lo"]), float(hp["mopd_is_hi"])],
                "detreduce_tsd_enabled": bool(detreduce_tsd_enabled),
            },
            "kill_gates_preregistered": prereg_doc["kill_gates_v2c"],
            "nvml_telemetry_policy": {
                "separated_phases": [
                    "v2c_vllm_rollout_gpu_only",
                    "v2c_asym_drgrpo_mopd_train",
                    "v2c_eval_test_pure_init",
                ],
                "sample_interval_s": 0.05,
                "valid_sample_ratio_required": 1.0,
                "disclaimer": NVML_REQUIRED_DISCLAIMER,
            },
            "sealed_6arm_baselines_n200": SEALED_6ARM_BASELINES_N200,
            "sealed_parent_bindings": parent_bindings,
        }
    )
    plan = dict(plan_core)
    plan["payload_sha256"] = sha256_bytes(canonical_json_bytes(plan_core))
    return plan


def build_modal_h200_app_spec(*, timeout_seconds: int = V2C_DEFAULT_TIMEOUT_SECONDS) -> dict[str, Any]:
    """Return declarative Modal H200 app spec (lazy modal import only on explicit --live)."""
    validate_v2c_budget_and_timeout(max_budget_usd=V2C_HARD_BUDGET_CAP_USD, timeout_seconds=timeout_seconds)
    return {
        "app_name": "exp-sgq4-v2c-asym-drgrpo-cascade",
        "modal_profile": REQUIRED_MODAL_PROFILE,
        "gpu": "H200",
        "cpu": 16.0,
        "memory_mib": 128 * 1024,
        "timeout": int(timeout_seconds),
        "volumes": {"/checkpoints": "sgq4-v1-checkpoints"},
        "env": {
            "VLLM_FLASHINFER_AUTOTUNE": "0",
            "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
            "TOKENIZERS_PARALLELISM": "false",
        },
        "entrypoint_contract": "spawn_isolated_rollout_verify_train_eval_with_pynvml_teardown",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="EXP-SGQ4-V2C Asymmetric-Clip Dr.GRPO + 10%/5% Filter + Cascade-2 MOPD Modal H200 Launcher"
    )
    parser.add_argument("--dry-run", action="store_true", help="Validate prereg/caps/CLI locally ($0 spend)")
    parser.add_argument("--live", action="store_true", help="Launch live Modal H200 run (requires --confirm-spend + H4 receipt)")
    parser.add_argument("--confirm-spend", action="store_true", help="Explicit PI spend confirmation required with --live")
    parser.add_argument("--modal-profile", type=str, default=REQUIRED_MODAL_PROFILE, help="Modal profile (must be ahraz-arifuddin)")
    parser.add_argument("--max-budget-usd", type=float, default=V2C_HARD_BUDGET_CAP_USD, help="Hard all-in USD cap (<= $8.00)")
    parser.add_argument("--timeout-seconds", type=int, default=V2C_DEFAULT_TIMEOUT_SECONDS, help="Hard Modal timeout in seconds")
    parser.add_argument("--disable-mopd", action="store_true", help="Run pure Asymmetric-Clip Dr.GRPO ablation without MOPD term")
    parser.add_argument("--disable-detreduce-tsd", action="store_true", help="Disable strict DetReduce-TSD r_t==1 parity guard")
    parser.add_argument("--prereg", type=str, default=str(DEFAULT_PREREG_PATH), help="Path to frozen PREREG_SGQ4_V2C.json")
    parser.add_argument("--study-ref-dir", type=str, default=str(DEFAULT_STUDY_REF_DIR), help="Read-only sealed parent study dir")
    parser.add_argument("--plan-out", type=str, default=str(DEFAULT_PLAN_OUT), help="Output path for dry-run plan JSON")
    parser.add_argument("--h4-clearance-sha", type=str, default="", help="Required with --live: 64-hex H4 receipt SHA-256")
    parser.add_argument("--h4-receipt", type=str, default="", help="Required with --live: path to H4 clearance JSON")
    args = parser.parse_args(argv)

    plan = build_v2c_dry_run_plan(
        prereg_path=Path(args.prereg),
        study_ref_dir=Path(args.study_ref_dir),
        modal_profile=str(args.modal_profile),
        max_budget_usd=float(args.max_budget_usd),
        timeout_seconds=int(args.timeout_seconds),
        mopd_enabled=(not bool(args.disable_mopd)),
        detreduce_tsd_enabled=(not bool(args.disable_detreduce_tsd)),
    )

    if args.dry_run or not args.live:
        write_atomic_text_lf(Path(args.plan_out), dumps_pretty_json_lf(plan))
        print(dumps_pretty_json_lf(plan))
        return 0

    # Fail-closed live spend gate: refuse unless PI explicitly confirms AND H4 clearance passes
    require_ok(
        bool(args.confirm_spend),
        "ERR_V2C_LIVE_REQUIRES_CONFIRM_SPEND",
        "Refusing live Modal spend without explicit --confirm-spend flag",
    )
    require_ok(
        bool(args.h4_clearance_sha) and bool(args.h4_receipt),
        "ERR_V2C_H4_REQUIRED",
        "--live requires both --h4-clearance-sha and --h4-receipt",
    )
    verify_v2c_h4_clearance_receipt(
        str(args.h4_clearance_sha),
        Path(args.h4_receipt),
        expected_code_shas=dict(plan["code_shas"]),
        expected_prereg_sha=str(plan["prereg_sha256"]),
    )
    raise SGQ4V2CError(
        "ERR_V2C_LIVE_DISPATCH_LOCKED",
        "Live H200 dispatch hook is locked in pre-greenlight prep build; wire remote_fn after PI 1-word greenlight.",
    )


if __name__ == "__main__":
    raise SystemExit(main())
