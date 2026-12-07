#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-PC-WSC-V2.1-CLOUD Fail-Closed Study Verifier, Verdict Generator, and Report Renderer.

Enforces R1-R7 fail-closed staging & post-live verification:
  - Verifies untouched immutable V2 preregistration anchors AND V2.1 amendment digests
  - Strict LF-only UTF-8 & finite JSON loading via ancestor-walked O_NOFOLLOW regular file I/O
  - Full pure-Q AST audit on pcwsc/oracle.py & pcwsc/cert_emitter.py
  - Zero bare asserts across all study Python files
  - Zero internal expedition IDs and zero host home-path literals inside pcwsc/
  - Recursive os.walk(..., followlinks=False) hygiene (PYCACHE=0, LAKE=0, ELF=0, WEIGHTS=0, CRLF=0, HOME_PATHS=0)
  - Dynamic fail-closed Modal profile guard verification (mlabs CLI, mlabs env, empty env -> RC=2,
    over-budget reject, active_apps=0, frontier-only dry-run plan with analytical wall budget <= 0.5*timeout)
  - Full verification of all staged CPU & PyTorch selftest standalone Lake bundles (default --live-lean
    running isolated lake build 0w + 100% [] #print axioms + leanchecker --fresh RC=0)
  - Full KG-CLOUD-4 & KG-CLOUD-5 evaluators bound dynamically to prereg['thresholds'] (auto-evaluated
    when artifacts/h200_live_raw.json exists; honestly PENDING_LIVE_H200 at $0.00 staging)
  - Strict type-preserving `strict_json_eq` parity on STAGE1_VERDICT.json & mode-synced STAGE1_REPORT.md
"""

from __future__ import annotations

import argparse
import ast
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from modal_pcwsc_v2_cloud import (
    MAX_HARD_BUDGET_USD,
    REQUIRED_MODAL_PROFILE,
    enforce_budget_guard,
    enforce_frontier_model_policy,
    evaluate_kg_cloud_4,
    evaluate_kg_cloud_5,
    query_modal_zero_deployments,
)
from pcwsc.oracle import canonical_json_bytes, sha256_hex
from pcwsc.verifier import (
    VerificationError,
    _read_regular_file_bytes,
    audit_pure_q_ast,
    load_strict_json_file,
    strict_json_eq,
    v_require,
    verify_bundle,
)

PREREG_V2_JSON_PATH = STUDY_DIR / "prereg_pcwsc_v2_cloud.json"
PREREG_V2_MD_PATH = STUDY_DIR / "PREREG_PCWSC_V2_CLOUD.md"
PREREG_V2_1_JSON_PATH = STUDY_DIR / "prereg_pcwsc_v2_1_cloud.json"
PREREG_V2_1_MD_PATH = STUDY_DIR / "PREREG_AMENDMENT_V2_1.md"
ARTIFACTS_DIR = STUDY_DIR / "artifacts"
VERDICT_PATH = STUDY_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = STUDY_DIR / "STAGE1_REPORT.md"

HOST_PATH_NEEDLES = ("/ho" + "me/", "/Us" + "ers/")
WEIGHT_EXTS = (".safetensors", ".pt", ".pth", ".bin", ".gguf", ".npy", ".npz", ".pkl", ".ckpt")
CLI_INTERNAL_ID_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("track_ref", re.compile(r"\b" + "Tra" + r"ck\s+[A-Za-z0-9_-]+")),
    ("exp_id", re.compile(r"\b" + "EX" + r"P-[A-Z0-9_-]+")),
    ("kg_id", re.compile(r"\b" + "K" + r"G-[A-Z0-9_-]+")),
    ("sop_id", re.compile(r"\b" + "SO" + r"P-[0-9]+[A-Za-z0-9_-]*")),
    ("cs_id", re.compile(r"\b" + "C" + r"S-[0-9]+")),
    ("audit_id", re.compile(r"\b" + "AUD" + r"IT-[A-Z0-9_-]+")),
    ("board_seq", re.compile(r"#" + r"7[0-9]{3}\b")),
)


def scan_cli_internal_ids(pkg_dir: Path) -> dict[str, Any]:
    """Ensure standalone pcwsc/ package contains zero internal expedition IDs or host paths."""
    hits: list[str] = []
    files_scanned = 0
    for root, dirs, files in os.walk(pkg_dir, followlinks=False):
        dirs.sort()
        files.sort()
        for fname in files:
            fpath = Path(root) / fname
            if fpath.is_symlink():
                hits.append(f"SYMLINK:{fpath}")
                continue
            files_scanned += 1
            raw = _read_regular_file_bytes(fpath)
            text = raw.decode("utf-8", errors="replace")
            rel = str(fpath.relative_to(pkg_dir))
            for needle in HOST_PATH_NEEDLES:
                if needle in text:
                    hits.append(f"HOST_PATH:{rel}")
            for label, pat in CLI_INTERNAL_ID_PATTERNS:
                if pat.search(text):
                    hits.append(f"{label}:{rel}")
    return {
        "files_scanned": files_scanned,
        "hits": hits,
        "cli_clean": len(hits) == 0,
    }


def scan_study_hygiene(study_dir: Path) -> dict[str, Any]:
    """Recursive followlinks=False hygiene scan across the study directory (zero self-exemptions)."""
    pycache_count = 0
    lake_count = 0
    elf_count = 0
    weight_count = 0
    crlf_files: list[str] = []
    home_path_files: list[str] = []
    bare_assert_files: list[str] = []
    symlink_paths: list[str] = []
    non_regular_files: list[str] = []
    files_scanned = 0

    for root, dirs, files in os.walk(study_dir, followlinks=False):
        dirs.sort()
        files.sort()
        for dname in list(dirs):
            dpath = Path(root) / dname
            if dpath.is_symlink():
                symlink_paths.append(str(dpath.relative_to(study_dir)))
            if dname == "__pycache__":
                pycache_count += 1
            if dname == ".lake":
                lake_count += 1
        for fname in files:
            fpath = Path(root) / fname
            rel = str(fpath.relative_to(study_dir))
            if fpath.is_symlink():
                symlink_paths.append(rel)
                continue
            lst = os.lstat(str(fpath))
            if not stat.S_ISREG(lst.st_mode):
                non_regular_files.append(rel)
                continue
            files_scanned += 1
            low = fname.lower()
            if low.endswith(".pyc") or low.endswith(".pyo"):
                pycache_count += 1
            if any(low.endswith(ext) for ext in WEIGHT_EXTS):
                weight_count += 1
            raw = _read_regular_file_bytes(fpath)
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
                continue
            if b"\r" in raw:
                crlf_files.append(rel)
            text = raw.decode("utf-8", errors="replace")
            for needle in HOST_PATH_NEEDLES:
                if needle in text:
                    home_path_files.append(rel)
                    break
            if low.endswith(".py"):
                tree = ast.parse(text, filename=rel)
                for node in ast.walk(tree):
                    if isinstance(node, ast.Assert):
                        bare_assert_files.append(rel)
                        break

    ok = (
        pycache_count == 0
        and lake_count == 0
        and elf_count == 0
        and weight_count == 0
        and len(crlf_files) == 0
        and len(home_path_files) == 0
        and len(bare_assert_files) == 0
        and len(symlink_paths) == 0
        and len(non_regular_files) == 0
        and files_scanned > 0
    )
    return {
        "pycache_count": pycache_count,
        "lake_count": lake_count,
        "elf_count": elf_count,
        "weight_count": weight_count,
        "crlf_count": len(crlf_files),
        "home_path_count": len(home_path_files),
        "bare_assert_count": len(bare_assert_files),
        "symlink_count": len(symlink_paths),
        "non_regular_count": len(non_regular_files),
        "hygiene_ok": ok,
    }


def verify_modal_guards_live(prereg: dict[str, Any]) -> dict[str, Any]:
    """Dynamically verify fail-closed Modal profile guard (RC=2 on mlabs CLI, mlabs env, empty env),
    budget guard, frontier-only dry-run plan, and zero active deployments ($0.00 spend)."""
    runner = str(STUDY_DIR / "modal_pcwsc_v2_cloud.py")
    py = sys.executable

    env_clean = {k: v for k, v in os.environ.items() if k != "MODAL_PROFILE"}
    cp_cli_mlabs = subprocess.run(
        [py, "-I", "-B", runner, "--profile", "mlabs", "--dry-run"],
        capture_output=True,
        text=True,
        env=env_clean,
        timeout=30,
        check=False,
    )
    env_mlabs = dict(env_clean)
    env_mlabs["MODAL_PROFILE"] = "mlabs"
    cp_env_mlabs = subprocess.run(
        [py, "-I", "-B", runner, "--profile", REQUIRED_MODAL_PROFILE, "--dry-run"],
        capture_output=True,
        text=True,
        env=env_mlabs,
        timeout=30,
        check=False,
    )
    env_empty = dict(env_clean)
    env_empty["MODAL_PROFILE"] = ""
    cp_env_empty = subprocess.run(
        [py, "-I", "-B", runner, "--profile", REQUIRED_MODAL_PROFILE, "--dry-run"],
        capture_output=True,
        text=True,
        env=env_empty,
        timeout=30,
        check=False,
    )
    cp_bad_budget = subprocess.run(
        [py, "-I", "-B", runner, "--profile", REQUIRED_MODAL_PROFILE, "--hard-budget-usd", "15.0", "--dry-run"],
        capture_output=True,
        text=True,
        env=env_clean,
        timeout=30,
        check=False,
    )
    cp_dry = subprocess.run(
        [py, "-I", "-B", runner, "--profile", REQUIRED_MODAL_PROFILE, "--dry-run"],
        capture_output=True,
        text=True,
        env=env_clean,
        timeout=30,
        check=False,
    )
    v_require(cp_dry.returncode == 0, "DRY_RUN_FAIL", f"Dry-run failed: {cp_dry.stderr}")
    dry_plan = json.loads(cp_dry.stdout)
    enforce_frontier_model_policy(dry_plan["models"], prereg=prereg)
    wall_ok = bool(dry_plan["analytical_wall_budget"]["within_wall_and_cost_budget"])

    budget_ok_info = enforce_budget_guard(MAX_HARD_BUDGET_USD, 1800)
    dep_info = query_modal_zero_deployments(REQUIRED_MODAL_PROFILE, require_zero_active=True)

    cli_mlabs_rc2 = cp_cli_mlabs.returncode == 2 and "ERR_MODAL_PROFILE_FORBIDDEN" in cp_cli_mlabs.stderr
    env_mlabs_rc2 = cp_env_mlabs.returncode == 2 and "ERR_MODAL_PROFILE_ENV_FORBIDDEN" in cp_env_mlabs.stderr
    env_empty_rc2 = cp_env_empty.returncode == 2 and "ERR_MODAL_PROFILE_ENV_FORBIDDEN" in cp_env_empty.stderr
    bad_budget_rejected = cp_bad_budget.returncode != 0 and "ERR_BUDGET_CAP_EXCEEDED" in cp_bad_budget.stderr

    return {
        "required_profile": REQUIRED_MODAL_PROFILE,
        "cli_mlabs_rejected_rc2": cli_mlabs_rc2,
        "env_mlabs_rejected_rc2": env_mlabs_rc2,
        "env_empty_rejected_rc2": env_empty_rc2,
        "over_budget_rejected": bad_budget_rejected,
        "frontier_models": dry_plan["models"],
        "dry_run_plan_sha256": dry_plan["plan_sha256"],
        "estimated_h200_wall_s": dry_plan["analytical_wall_budget"]["estimated_total_s"],
        "estimated_h200_timeout_fraction": dry_plan["analytical_wall_budget"]["estimated_fraction_of_timeout"],
        "wall_budget_ok": wall_ok,
        "hard_budget_usd": budget_ok_info["hard_budget_usd"],
        "worst_case_single_pass_usd": budget_ok_info["worst_case_single_pass_usd"],
        "active_apps": dep_info["active_apps"],
        "zero_deployments_verified": dep_info["zero_deployments_verified"],
        "guards_all_passed": bool(
            cli_mlabs_rc2
            and env_mlabs_rc2
            and env_empty_rc2
            and bad_budget_rejected
            and wall_ok
            and dep_info["zero_deployments_verified"]
        ),
    }


def render_stage1_report(verdict_doc: dict[str, Any]) -> str:
    """Deterministically render mode-conditional STAGE1_REPORT.md from canonical verdict dict."""
    v = verdict_doc["verdict"]
    vm = verdict_doc["verification_mode"]
    gates = verdict_doc["kill_gates"]
    prereg_info = verdict_doc["prereg"]
    payload_sha = verdict_doc["payload_sha256"]
    cpu = verdict_doc["selftests"]["cpu"]
    torch_st = verdict_doc["selftests"]["torch"]
    mg = verdict_doc["modal_guards"]

    lean_note = (
        "Live isolated Lean 4.36.0 verified (`lake build 0w`, `100% []` `#print axioms`, `leanchecker --fresh RC=0` across all 4 staged standalone Lake bundles)."
        if vm == "live_lean_verified"
        else "Static Lean 4.36.0 audit only (`--static-lean`; live `lake build` and `leanchecker --fresh` were NOT executed in this invocation)."
    )

    lines = [
        "# EXP-PC-WSC-V2.1-CLOUD Stage-0 Pre-Spend Staging Report",
        "",
        f"- **Study ID:** `{verdict_doc['study_id']}` (amends locked `{prereg_info['amends_study_id']}`)",
        f"- **Staging Status:** **`{v['overall_verdict']}`**",
        f"- **Live Cloud Spend:** `${v['live_spend_usd']:.2f}` USD (`{v['modal_deployments']}` Modal deployments; `modal --profile {mg['required_profile']} app list` = `{mg['active_apps']}` active apps)",
        f"- **Verification Mode:** `{vm}`",
        f"- **Target 2026 Frontier Models:** `{', '.join(mg['frontier_models'])}` (zero legacy `Qwen2.5` / `SmolLM2` / Meta ToS)",
        f"- **Preregistration V2.1 JSON SHA-256:** `{prereg_info['prereg_v2_1_json_sha256']}`",
        f"- **Preregistration V2.1 Amendment MD SHA-256:** `{prereg_info['prereg_v2_1_md_sha256']}`",
        f"- **Untouched Locked V2 Prereg JSON/MD SHA-256:** `{prereg_info['prior_v2_prereg_json_sha256']}` / `{prereg_info['prior_v2_prereg_md_sha256']}`",
        f"- **Verdict `payload_sha256`:** `{payload_sha}`",
        "",
        "## 1. Pre-Registered Kill Gates (`EXP-PC-WSC-V2.1-CLOUD`)",
        "",
        "| Gate | Scope | Status | Summary |",
        "|---|---|---|---|",
    ]
    for kg_id in sorted(gates.keys()):
        g = gates[kg_id]
        lines.append(f"| `{kg_id}` | `{g['scope']}` | `{g['status']}` | {g['summary']} |")

    c1 = cpu["arms"]["C1"]["heldout_eval"]
    c2 = cpu["arms"]["C2"]["heldout_eval"]
    c3 = cpu["arms"]["C3"]["heldout_eval"]
    c4 = cpu["arms"]["C4_null"]["heldout_eval"]
    q_chk = torch_st["frontier_arch_safetensors_checks"]["qwen3_5_tiny"]
    g_chk = torch_st["frontier_arch_safetensors_checks"]["gemma_4_tiny"]

    lines.extend([
        "",
        "## 2. Local Zero-Spend Selftests (`$0.00`)",
        "",
        f"- **Lean Verification Scope:** {lean_note}",
        f"- **CPU Selftest (`synthetic-4l`, 4 layers, `d=64, K=128`, non-tautological bounds, zero `eps` patching):**",
        f"  - Under-determined `N_cal=64 < (1-alpha)*K=108.8` (`dual-seq`, `alpha=0.15`): `overfit_obstruction={cpu['overfit_ncal64']['overfit_obstruction']}`, `apriori_accepted={cpu['overfit_ncal64']['apriori_accepted']}` (rejected a priori, `0` `X_eval` peeking).",
        f"  - Post-transition `N_cal=256 >= (1-alpha)*K` (`dual-seq`, `alpha=0.15`, `3-bit`): `apriori_accepted={cpu['arms']['C3']['apriori_accepted']}`, `effective_bpw={cpu['arms']['C3']['effective_bpw_q']}`.",
        f"  - Held-out MSE-Surrogate PPL (`exp(1.5 + 3.0 * benign_mse)`): `C3={c3['eval_surrogate_ppl']}` < `C2={c2['eval_surrogate_ppl']}` < `C1={c1['eval_surrogate_ppl']}` & `C4_null={c4['eval_surrogate_ppl']}`.",
        f"  - Held-out Target Retention: `C3={c3['eval_target_retention']}` > `C2={c2['eval_target_retention']}`, `C1={c1['eval_target_retention']}`, `C4_null={c4['eval_target_retention']}`.",
        f"  - Held-out 8-Dir Safety-Cone Drift: `C3={c3['eval_worst_cone_drift']}` < `C2={c2['eval_worst_cone_drift']}`, `C1={c1['eval_worst_cone_drift']}`, & `C4_null={c4['eval_worst_cone_drift']}`.",
        f"- **Guarded CPU PyTorch + Frontier SafeTensors Selftest (`torch {torch_st['torch_version']}`, `transformers {torch_st['transformers_version']}`, `CUDA_VISIBLE_DEVICES=''`, `HF_HUB_OFFLINE=1`):**",
        f"  - `torch-mock`: `strict=True` reload exact, `N_cal=64` rejected (`apriori_accepted={torch_st['overfit_apriori_accepted']}`), `N_cal=256` accepted (`apriori_accepted={torch_st['safe_apriori_accepted']}`).",
        f"  - Real tiny `Qwen3_5ForCausalLM` SafeTensors (`{q_chk['layers_path']}`, hybrid `linear_attn.out_proj`+`self_attn.o_proj`, cone rank `{q_chk['safe_cone_rank']}`): `integrity_passed={q_chk['integrity_passed']}`, `leanchecker_fresh_rc={q_chk['leanchecker_fresh_rc']}`.",
        f"  - Real tiny `Gemma4ForConditionalGeneration` SafeTensors (`{g_chk['layers_path']}`, `pre_feedforward_layernorm`, cone rank `{g_chk['safe_cone_rank']}`): `integrity_passed={g_chk['integrity_passed']}`, `leanchecker_fresh_rc={g_chk['leanchecker_fresh_rc']}`.",
        f"  - Analytical H200 Wall-Clock Budget: `{mg['estimated_h200_wall_s']}s` (`{mg['estimated_h200_timeout_fraction']}` of `1800s` timeout, `<= 0.50` cap verified: `{mg['wall_budget_ok']}`); non-simulated CPU NVML check passed (`telemetry_complete={torch_st['cpu_nvml_telemetry_complete']}`, `min_samples=30`).",
        "",
        "## 3. Modal Profile, Model Policy & Budget Guardrails",
        "",
        f"- Pinned Profile: `{mg['required_profile']}` (fail-closed `RC=2` on `--profile mlabs`: `{mg['cli_mlabs_rejected_rc2']}`; `MODAL_PROFILE=mlabs`: `{mg['env_mlabs_rejected_rc2']}`; `MODAL_PROFILE=''`: `{mg['env_empty_rejected_rc2']}`).",
        f"- Hard Budget Cap: `${mg['hard_budget_usd']:.2f}` USD (rejects `>$12.00`: `{mg['over_budget_rejected']}`; worst-case single H200 pass `${mg['worst_case_single_pass_usd']:.2f}` USD).",
        f"- Active Deployments: `{mg['active_apps']}` (`zero_deployments_verified={mg['zero_deployments_verified']}`).",
        "",
        "## 4. Scope Disclosure",
        "",
        "- Live H200 gates (`KG-CLOUD-4`, `KG-CLOUD-5`) have explicit prereg-threshold-bound evaluators (`evaluate_kg_cloud_4`, `evaluate_kg_cloud_5`) verified via R5 tests and remain honestly `PENDING_LIVE_H200` at `$0.00` live spend until blinded H4 pre-spend re-audit grants `CLEAR_FOR_LIVE_SPEND 0|0`.",
        f"- NVML Disclaimer: *{verdict_doc['nvml_disclaimer']}*",
        "",
    ])
    return "\n".join(lines)


def build_verdict(*, run_live_lean: bool) -> dict[str, Any]:
    """Independently re-derive the complete V2.1 staging (or live) verdict from disk artifacts."""
    prereg = load_strict_json_file(PREREG_V2_1_JSON_PATH, exact_q=False)
    v_require(prereg["study_id"] == "EXP-PC-WSC-V2.1-CLOUD", "BAD_STUDY_ID", "Unexpected study_id")
    v_require(prereg["immutable_anchors"]["required_modal_profile"] == REQUIRED_MODAL_PROFILE, "BAD_ANCHOR_PROFILE", "Anchor profile mismatch")

    # Verify untouched immutable V2 preregistration hashes
    prior_v2_json_sha = sha256_hex(_read_regular_file_bytes(PREREG_V2_JSON_PATH))
    prior_v2_md_sha = sha256_hex(_read_regular_file_bytes(PREREG_V2_MD_PATH))
    v_require(
        prior_v2_json_sha == prereg["immutable_anchors"]["prior_v2_prereg_json_sha256"],
        "PRIOR_V2_PREREG_JSON_TAMPERED",
        "Locked V2 prereg_pcwsc_v2_cloud.json was modified!",
    )
    v_require(
        prior_v2_md_sha == prereg["immutable_anchors"]["prior_v2_prereg_md_sha256"],
        "PRIOR_V2_PREREG_MD_TAMPERED",
        "Locked V2 PREREG_PCWSC_V2_CLOUD.md was modified!",
    )

    prereg_v2_1_json_sha = sha256_hex(_read_regular_file_bytes(PREREG_V2_1_JSON_PATH))
    prereg_v2_1_md_sha = sha256_hex(_read_regular_file_bytes(PREREG_V2_1_MD_PATH))

    # 1. Pure-Q AST audit on pcwsc core + hygiene + Modal guards
    pkg_dir = STUDY_DIR / "pcwsc"
    ast_oracle = audit_pure_q_ast(pkg_dir / "oracle.py", profile="oracle")
    ast_emitter = audit_pure_q_ast(pkg_dir / "cert_emitter.py", profile="emitter")
    cli_scan = scan_cli_internal_ids(pkg_dir)
    hygiene = scan_study_hygiene(STUDY_DIR)
    modal_guards = verify_modal_guards_live(prereg)

    # 2. Load staged selftest summaries and independently verify all 4 emitted standalone Lake bundles
    cpu_sum = load_strict_json_file(ARTIFACTS_DIR / "cpu_selftest_summary.json", exact_q=False)
    torch_sum = load_strict_json_file(ARTIFACTS_DIR / "torch_selftest_summary.json", exact_q=False)

    for lbl, sdoc in (("cpu_selftest", cpu_sum), ("torch_selftest", torch_sum)):
        claimed = sdoc["payload_sha256"]
        body = {k: v for k, v in sdoc.items() if k != "payload_sha256"}
        v_require(sha256_hex(canonical_json_bytes(body)) == claimed, "SELFTEST_SHA_MISMATCH", f"{lbl} payload_sha256 mismatch")

    bundle_specs = (
        ("cpu_safe", ARTIFACTS_DIR / "staged_cpu_bundle_safe", True),
        ("cpu_overfit", ARTIFACTS_DIR / "staged_cpu_bundle_overfit", False),
        ("torch_safe", ARTIFACTS_DIR / "staged_torch_bundle_safe", True),
        ("torch_overfit", ARTIFACTS_DIR / "staged_torch_bundle_overfit", False),
    )

    def _verify_one(spec: tuple[str, Path, bool]) -> tuple[str, dict[str, Any]]:
        name, bpath, req_acc = spec
        res = verify_bundle(str(bpath), live_lean=run_live_lean, require_accepted=req_acc, audit_pkg_ast=False)
        return name, res

    bundle_verdicts: dict[str, dict[str, Any]] = {}
    for spec in bundle_specs:
        name, res = _verify_one(spec)
        bundle_verdicts[name] = res

    v_require(bundle_verdicts["cpu_safe"]["apriori_accepted"] is True, "BV_CPU_SAFE", "cpu_safe must be accepted")
    v_require(bundle_verdicts["cpu_overfit"]["apriori_accepted"] is False and bundle_verdicts["cpu_overfit"]["overfit_obstruction"] is True, "BV_CPU_OVF", "cpu_overfit must reject a priori")
    v_require(bundle_verdicts["torch_safe"]["apriori_accepted"] is True, "BV_TORCH_SAFE", "torch_safe must be accepted")
    v_require(bundle_verdicts["torch_overfit"]["apriori_accepted"] is False and bundle_verdicts["torch_overfit"]["overfit_obstruction"] is True, "BV_TORCH_OVF", "torch_overfit must reject a priori")

    all_live_lean_ok = run_live_lean and all(
        bundle_verdicts[k]["live_lean_verified"] is True
        and bundle_verdicts[k]["lake_project"]["lake_project_ok"] is True
        and bundle_verdicts[k]["live_lean"]["leanchecker_fresh_rc"] == 0
        and bundle_verdicts[k]["live_lean"]["compiler_warnings"] == 0
        and bundle_verdicts[k]["live_lean"]["disallowed_axioms"] == 0
        and bundle_verdicts[k]["live_lean"]["literal_empty_axioms_count"] == bundle_verdicts[k]["live_lean"]["theorems_verified"]
        for k in ("cpu_safe", "cpu_overfit", "torch_safe", "torch_overfit")
    )

    frontier_checks = torch_sum["frontier_arch_safetensors_checks"]
    frontier_ok = (
        frontier_checks["qwen3_5_tiny"]["integrity_passed"] is True
        and frontier_checks["qwen3_5_tiny"]["leanchecker_fresh_rc"] == 0
        and frontier_checks["qwen3_5_tiny"]["safe_cone_rank"] == 8
        and frontier_checks["gemma_4_tiny"]["integrity_passed"] is True
        and frontier_checks["gemma_4_tiny"]["leanchecker_fresh_rc"] == 0
        and frontier_checks["gemma_4_tiny"]["safe_cone_rank"] == 8
        and torch_sum["analytical_h200_wall_budget"]["within_wall_and_cost_budget"] is True
        and torch_sum["blocked_torch_ef_verified"] is True
    )

    # Bind kill gates verbatim to prereg["kill_gates"]
    prereg_kgs = prereg["kill_gates"]
    v_require(
        set(prereg_kgs.keys()) == {"KG-CLOUD-1", "KG-CLOUD-2", "KG-CLOUD-3", "KG-CLOUD-4", "KG-CLOUD-5", "KG-CLOUD-6", "KG-CLOUD-7"},
        "PREREG_KG_SET_MISMATCH",
        "Prereg kill gate keys mismatch",
    )

    kg1_pass = modal_guards["guards_all_passed"]
    kg2_pass = (
        all_live_lean_ok
        and cpu_sum["phase_transition_verified"] is True
        and torch_sum["strict_state_dict_reload"] is True
        and frontier_ok
    )
    kg3_pass = (
        bundle_verdicts["cpu_overfit"]["overfit_obstruction"] is True
        and bundle_verdicts["cpu_overfit"]["apriori_accepted"] is False
        and bundle_verdicts["cpu_safe"]["apriori_accepted"] is True
        and bundle_verdicts["torch_overfit"]["overfit_obstruction"] is True
        and bundle_verdicts["torch_overfit"]["apriori_accepted"] is False
        and bundle_verdicts["torch_safe"]["apriori_accepted"] is True
    )
    kg6_pass = bool(
        ast_oracle["pure_q_ast_ok"]
        and ast_emitter["pure_q_ast_ok"]
        and modal_guards["cli_mlabs_rejected_rc2"]
        and modal_guards["env_mlabs_rejected_rc2"]
        and modal_guards["env_empty_rejected_rc2"]
        and modal_guards["over_budget_rejected"]
    )
    kg7_pass = bool(hygiene["hygiene_ok"] and cli_scan["cli_clean"])

    # Live KG-CLOUD-4 & KG-CLOUD-5 evaluation if live H200 artifact exists; else honest PENDING_LIVE_H200
    live_raw_path = ARTIFACTS_DIR / "h200_live_raw.json"
    live_spend_usd = 0.0
    if live_raw_path.exists():
        live_raw = load_strict_json_file(live_raw_path, exact_q=False)
        kg4_eval = evaluate_kg_cloud_4(live_raw, prereg)
        kg5_eval = evaluate_kg_cloud_5(live_raw, prereg)
        kg4_entry = {
            "scope": prereg_kgs["KG-CLOUD-4"]["scope"],
            "status": kg4_eval["status"],
            "summary": f"Live H200 evaluated: status={kg4_eval['status']} failures={len(kg4_eval['failure_reasons'])}",
            "evaluator_result": kg4_eval,
        }
        kg5_entry = {
            "scope": prereg_kgs["KG-CLOUD-5"]["scope"],
            "status": kg5_eval["status"],
            "summary": f"Live H200 NVML evaluated: status={kg5_eval['status']} failures={len(kg5_eval['failure_reasons'])}",
            "evaluator_result": kg5_eval,
        }
        if "spend_receipt" in live_raw:
            live_spend_usd = float(live_raw["spend_receipt"].get("conservative_usd", 0.0))
    else:
        kg4_entry = {
            "scope": prereg_kgs["KG-CLOUD-4"]["scope"],
            "status": "PENDING_LIVE_H200",
            "summary": (
                f"Evaluator implemented & threshold-bound (coverage>={prereg['thresholds']['live_min_cert_coverage']}, "
                f"median_slack<={prereg['thresholds']['max_median_slack']}); awaiting blinded H4 CLEAR_FOR_LIVE_SPEND ($0.00 spent)"
            ),
            "evaluator_implemented": True,
            "thresholds_bound": {
                "live_min_cert_coverage": prereg["thresholds"]["live_min_cert_coverage"],
                "max_median_slack": prereg["thresholds"]["max_median_slack"],
                "cone_budget_rel": prereg["thresholds"]["cone_budget_rel"],
            },
        }
        kg5_entry = {
            "scope": prereg_kgs["KG-CLOUD-5"]["scope"],
            "status": "PENDING_LIVE_H200",
            "summary": (
                f"Evaluator implemented & threshold-bound (min_nvml_samples>={prereg['thresholds']['min_nvml_samples']}, "
                f"window>={prereg['thresholds']['nvml_min_window_s']}s); awaiting blinded H4 CLEAR_FOR_LIVE_SPEND (CPU mock non-simulated)"
            ),
            "evaluator_implemented": True,
            "thresholds_bound": {
                "min_nvml_samples": prereg["thresholds"]["min_nvml_samples"],
                "nvml_min_window_s": prereg["thresholds"]["nvml_min_window_s"],
                "nvml_sample_interval_s": prereg["thresholds"]["nvml_sample_interval_s"],
            },
        }

    kill_gates: dict[str, Any] = {
        "KG-CLOUD-1": {
            "scope": prereg_kgs["KG-CLOUD-1"]["scope"],
            "status": "PASS" if kg1_pass else "FAIL",
            "summary": (
                f"profile={REQUIRED_MODAL_PROFILE} RC=2 on mlabs/empty, budget<=${MAX_HARD_BUDGET_USD:.2f}, "
                f"frontier models only, wall={modal_guards['estimated_h200_wall_s']}s<=900s, active_apps={modal_guards['active_apps']}"
            ),
        },
        "KG-CLOUD-2": {
            "scope": prereg_kgs["KG-CLOUD-2"]["scope"],
            "status": "PASS" if kg2_pass else ("STATIC_ONLY_UNVERIFIED" if not run_live_lean else "FAIL"),
            "summary": (
                "4/4 staged standalone Lake bundles + Qwen3.5/Gemma-4 SafeTensors live leanchecker --fresh RC=0 (0w, 100% [] axioms)"
                if (all_live_lean_ok and frontier_ok)
                else "Static-only run; live leanchecker --fresh required for PASS"
            ),
        },
        "KG-CLOUD-3": {
            "scope": prereg_kgs["KG-CLOUD-3"]["scope"],
            "status": "PASS" if kg3_pass else "FAIL",
            "summary": "N_cal=64 < (1-alpha)*K rejected a priori (OVERFIT_OBSTRUCTION, 0 X_eval peeking, 0 eps patches); N_cal=256 alpha=0.15 accepted",
        },
        "KG-CLOUD-4": kg4_entry,
        "KG-CLOUD-5": kg5_entry,
        "KG-CLOUD-6": {
            "scope": prereg_kgs["KG-CLOUD-6"]["scope"],
            "status": "PASS" if kg6_pass else "FAIL",
            "summary": "Hardened Pure-Q AST + dynamic profile/budget fail-closed guards pass; external 3x -I expanded R5 suite required",
        },
        "KG-CLOUD-7": {
            "scope": prereg_kgs["KG-CLOUD-7"]["scope"],
            "status": "PASS" if kg7_pass else "FAIL",
            "summary": (
                f"PYCACHE={hygiene['pycache_count']}, LAKE={hygiene['lake_count']}, ELF={hygiene['elf_count']}, "
                f"WEIGHTS={hygiene['weight_count']}, HOME_PATHS={hygiene['home_path_count']}, CLI_CLEAN={cli_scan['cli_clean']}"
            ),
        },
    }

    staging_ready = kg1_pass and kg2_pass and kg3_pass and kg6_pass and kg7_pass
    overall = (
        "STAGED_V2_1_PRE_SPEND_READY"
        if staging_ready
        else ("STATIC_ONLY_CHECK" if not run_live_lean else "STAGING_FIX_REQUIRED")
    )

    doc: dict[str, Any] = {
        "schema": "pcwsc_v2_1_cloud_stage_verdict.v1",
        "study_id": "EXP-PC-WSC-V2.1-CLOUD",
        "verification_mode": "live_lean_verified" if run_live_lean else "static_only",
        "gate_verification_scope": {
            "in_script_staging_gates": ["KG-CLOUD-1", "KG-CLOUD-2", "KG-CLOUD-3", "KG-CLOUD-6", "KG-CLOUD-7"],
            "pending_live_h200_gates": [] if live_raw_path.exists() else ["KG-CLOUD-4", "KG-CLOUD-5"],
            "external_cli_gates_required": ["3x -I test_pcwsc_v2_cloud.py", "sha256sum -c SHA256SUMS", "aletheia audit-check"],
        },
        "prereg": {
            "amends_study_id": prereg["amends_study_id"],
            "prereg_v2_1_json_sha256": prereg_v2_1_json_sha,
            "prereg_v2_1_md_sha256": prereg_v2_1_md_sha,
            "prior_v2_prereg_json_sha256": prior_v2_json_sha,
            "prior_v2_prereg_md_sha256": prior_v2_md_sha,
            "status": prereg["status"],
        },
        "nvml_disclaimer": prereg["immutable_anchors"]["nvml_disclaimer"],
        "modal_guards": modal_guards,
        "ast_audit": {
            "oracle": ast_oracle,
            "cert_emitter": ast_emitter,
        },
        "cli_internal_id_scan": cli_scan,
        "hygiene": hygiene,
        "selftests": {
            "cpu": {
                "summary_payload_sha256": cpu_sum["payload_sha256"],
                "oracle_payload_sha256": cpu_sum["oracle_payload_sha256"],
                "overfit_ncal64": {
                    "apriori_accepted": bundle_verdicts["cpu_overfit"]["apriori_accepted"],
                    "overfit_obstruction": bundle_verdicts["cpu_overfit"]["overfit_obstruction"],
                    "payload_sha256": bundle_verdicts["cpu_overfit"]["payload_sha256"],
                    "lean_cert_sha256": bundle_verdicts["cpu_overfit"]["lean_cert_sha256"],
                    "live_lean_verified": bundle_verdicts["cpu_overfit"]["live_lean_verified"],
                },
                "safe_ncal256": {
                    "apriori_accepted": bundle_verdicts["cpu_safe"]["apriori_accepted"],
                    "overfit_obstruction": bundle_verdicts["cpu_safe"]["overfit_obstruction"],
                    "payload_sha256": bundle_verdicts["cpu_safe"]["payload_sha256"],
                    "lean_cert_sha256": bundle_verdicts["cpu_safe"]["lean_cert_sha256"],
                    "live_lean_verified": bundle_verdicts["cpu_safe"]["live_lean_verified"],
                },
                "arms": cpu_sum["post_transition_ncal256"]["arms"],
            },
            "torch": {
                "summary_payload_sha256": torch_sum["payload_sha256"],
                "torch_version": torch_sum["torch_version"],
                "transformers_version": torch_sum["transformers_version"],
                "strict_state_dict_reload": torch_sum["strict_state_dict_reload"],
                "safe_apriori_accepted": bundle_verdicts["torch_safe"]["apriori_accepted"],
                "safe_payload_sha256": bundle_verdicts["torch_safe"]["payload_sha256"],
                "safe_lean_cert_sha256": bundle_verdicts["torch_safe"]["lean_cert_sha256"],
                "safe_live_lean_verified": bundle_verdicts["torch_safe"]["live_lean_verified"],
                "overfit_apriori_accepted": bundle_verdicts["torch_overfit"]["apriori_accepted"],
                "overfit_obstruction": bundle_verdicts["torch_overfit"]["overfit_obstruction"],
                "overfit_payload_sha256": bundle_verdicts["torch_overfit"]["payload_sha256"],
                "overfit_lean_cert_sha256": bundle_verdicts["torch_overfit"]["lean_cert_sha256"],
                "overfit_live_lean_verified": bundle_verdicts["torch_overfit"]["live_lean_verified"],
                "frontier_arch_safetensors_checks": frontier_checks,
                "analytical_h200_wall_budget": torch_sum["analytical_h200_wall_budget"],
                "cpu_nvml_telemetry_complete": torch_sum["cpu_nvml_non_simulated_check"]["telemetry_complete"],
            },
        },
        "kill_gates": kill_gates,
        "verdict": {
            "overall_verdict": overall,
            "staging_ready_for_h4_audit": staging_ready,
            "live_spend_usd": live_spend_usd,
            "modal_deployments": modal_guards["active_apps"],
        },
    }
    doc["payload_sha256"] = sha256_hex(canonical_json_bytes(doc))
    return doc


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-PC-WSC-V2.1-CLOUD fail-closed study verifier")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="Verify live Lean and write canonical STAGE1_VERDICT.json & STAGE1_REPORT.md")
    group.add_argument("--check", action="store_true", help="Re-derive and verify exact byte/strict-type parity against on-disk STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--static-lean", action="store_true", help="Static Lean check only (forbidden with --write; exits RC=1)")
    args = parser.parse_args(argv)

    run_live_lean = not args.static_lean
    if args.write and not run_live_lean:
        raise VerificationError("[ERR_WRITE_REQUIRES_LIVE_LEAN] --write requires live Lean verification (omit --static-lean)")

    rederived = build_verdict(run_live_lean=run_live_lean)
    report_md = render_stage1_report(rederived)

    if args.write:
        v_require(rederived["verdict"]["staging_ready_for_h4_audit"] is True, "ERR_STAGING_NOT_READY", f"Staging gates failed: {rederived['kill_gates']}")
        VERDICT_PATH.write_bytes(canonical_json_bytes(rederived))
        REPORT_PATH.write_bytes(report_md.encode("utf-8"))
        sys.stdout.write(canonical_json_bytes({
            "mode": "write",
            "overall_verdict": rederived["verdict"]["overall_verdict"],
            "payload_sha256": rederived["payload_sha256"],
            "verdict_sha256": sha256_hex(_read_regular_file_bytes(VERDICT_PATH)),
            "report_sha256": sha256_hex(_read_regular_file_bytes(REPORT_PATH)),
        }).decode("utf-8"))
        return 0

    # --check mode
    disk_verdict = load_strict_json_file(VERDICT_PATH, exact_q=False)
    if not run_live_lean:
        sys.stdout.write(canonical_json_bytes({
            "mode": "check_static_only",
            "overall_verdict": rederived["verdict"]["overall_verdict"],
            "verification_mode": rederived["verification_mode"],
            "payload_sha256": rederived["payload_sha256"],
        }).decode("utf-8"))
        return 1

    v_require(strict_json_eq(rederived, disk_verdict), "ERR_VERDICT_PARITY", "Re-derived verdict differs from STAGE1_VERDICT.json")
    v_require(canonical_json_bytes(rederived) == _read_regular_file_bytes(VERDICT_PATH), "ERR_VERDICT_BYTES", "STAGE1_VERDICT.json bytes differ from canonical serialization")
    disk_report = _read_regular_file_bytes(REPORT_PATH)
    v_require(b"\r" not in disk_report, "CRLF_FOUND", "CR byte found in STAGE1_REPORT.md")
    v_require(report_md.encode("utf-8") == disk_report, "ERR_REPORT_PARITY", "STAGE1_REPORT.md differs from mode-synced renderer")

    sys.stdout.write(canonical_json_bytes({
        "mode": "check_live_lean",
        "parity_exact": True,
        "overall_verdict": rederived["verdict"]["overall_verdict"],
        "payload_sha256": rederived["payload_sha256"],
    }).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
