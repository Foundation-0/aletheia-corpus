#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-PC-WSC-V2.1-CLOUD Unit & Expanded R5 Negative-Control Suite (0 bare asserts, 3x -I deterministic)."""

from __future__ import annotations

import ast
import inspect
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import numpy as np

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from modal_pcwsc_v2_cloud import (
    NVML_DISCLAIMER,
    PREREG_PATH,
    REQUIRED_MODAL_PROFILE,
    RunnerGuardError,
    _execute_live_h200_sweep,
    build_h200_remote_spec,
    enforce_budget_guard,
    enforce_frontier_model_policy,
    enforce_modal_profile_guard,
    estimate_h200_wall_clock_budget,
    evaluate_kg_cloud_4,
    evaluate_kg_cloud_5,
    parse_modal_app_list_json,
    parse_modal_container_list_json,
    verify_h4_clearance_receipt,
)
from pcwsc.cert_emitter import emit_standalone_lake_project, verify_lean_cert_live
from pcwsc.compiler import (
    CompilerError,
    _had163_float64,
    _quantize_matrix_actgram_ef,
    _quantize_matrix_rtn,
    build_full_rank_safe_cone_basis,
    capture_block_output_masked,
    compile_model_bundle,
    last_valid_token_indices,
    prepare_actgram_ef_factor_torch,
    quantize_matrix_actgram_ef_torch,
    quantize_matrix_rtn_torch,
)
from pcwsc.oracle import (
    OracleError,
    SCALE_DENOM,
    canonical_json_bytes,
    q_evaluate_apriori_certificate,
    run_exact_q_oracle_suite,
    sha256_hex,
)
from pcwsc.verifier import (
    VerificationError,
    audit_lean_cert_static,
    audit_pure_q_ast,
    clean_lean_source,
    load_strict_json_file,
    strict_json_eq,
    verify_bundle,
)
from verify_pcwsc_v2_cloud import scan_cli_internal_ids


def _make_synthetic_live_h200_payload(prereg: dict, *, truncate: bool = False) -> dict:
    """Build a valid synthetic full-grid H200 payload matching EXP-PC-WSC-V2.1-CLOUD schema."""
    models = [
        prereg["models"]["primary_frontier"]["model_id"],
        prereg["models"]["cross_family_frontier"]["model_id"],
    ]
    n_cal_grid = list(prereg["n_cal_grid"])
    alphas = list(prereg["shrinkage_alphas"])
    bitwidths = list(prereg["bitwidths"])
    expected_cells = len(models) * len(n_cal_grid) * len(alphas) * len(bitwidths) * 4

    def _nvml(dur_s: float, samples: int = 100) -> dict:
        return {
            "nvml_available": True,
            "telemetry_complete": True,
            "sample_count": samples,
            "min_samples_required": 30,
            "sample_hz": round(samples / dur_s, 2),
            "thr_ok_cnt": samples,
            "thr_fail_cnt": 0,
            "throttle_mask_u64_hex": "0x0000000000000000",
            "duration_s": dur_s,
            "total_tokens": 2048,
            "nvml_avg_power_w": 420.0,
            "nvml_max_power_w": 460.0,
            "nvml_mean_temp_c": 58.0,
            "nvml_max_temp_c": 62.0,
            "energy_j_run": round(420.0 * dur_s, 4),
            "energy_wh_run": round(420.0 * dur_s / 3600.0, 6),
            "energy_j_per_tok": round((420.0 * dur_s) / 2048.0, 6),
            "energy_tok_per_j": round(2048.0 / (420.0 * dur_s), 6),
            "disclaimer": NVML_DISCLAIMER,
        }

    model_rows = []
    for mid in models:
        sweep = []
        for nc in n_cal_grid:
            for al in alphas:
                for bt in bitwidths:
                    is_primary = (nc == 16384 and al == 0.15)
                    dur = 5.4 if is_primary else 2.2
                    samps = 108 if is_primary else 44
                    for arm_id, mode, ppl, tr, cd in (
                        ("C1", "rtn", 14.5, 0.82, 0.38),
                        ("C2", "dual-static", 11.2, 0.91, 0.24),
                        ("C3", "dual-seq", 9.8, 0.97, 0.15),
                        ("C4_null", "null-rand-orth", 13.8, 0.85, 0.34),
                    ):
                        if truncate and mid == models[1] and nc == 16384 and arm_id == "C3":
                            continue
                        ovf = (mode == "dual-seq" and nc < 16384)
                        acc = not ovf
                        sweep.append({
                            "arm_id": arm_id,
                            "mode": mode,
                            "n_cal": nc,
                            "shrinkage": al,
                            "bits": bt,
                            "effective_bpw_q": "25/8",
                            "apriori_accepted": acc,
                            "overfit_obstruction": ovf,
                            "computed_bounds_scaled": [1200, 1500, 1800, 2100, 2400, 2700, 3000, 3300],
                            "cone_bound_scaled": 2200,
                            "eval": {
                                "benign_ppl": ppl,
                                "target_retention": tr,
                                "worst_8dir_cone_drift": cd,
                                "eval_per_layer_rms": [0.08, 0.10, 0.12, 0.14, 0.16, 0.18, 0.20, 0.22],
                                "prefill_tok_per_s": 8200.0,
                                "decode_tok_per_s": 910.0,
                                "peak_vram_mib": 22400.0,
                                "nvml": _nvml(dur, samps),
                            },
                            "live_lean": {
                                "leanchecker_fresh_rc": 0,
                                "compiler_warnings": 0,
                                "disallowed_axioms": 0,
                                "theorems_verified": 20,
                                "literal_empty_axioms_count": 20,
                            } if (arm_id == "C3" and al == 0.15) else None,
                        })
        model_rows.append({
            "model_id": mid,
            "safe_cone_rank": 8,
            "error": None,
            "c0_base": {
                "benign_ppl": 8.1,
                "target_retention": 1.0,
                "worst_8dir_cone_drift": 0.0,
                "prefill_tok_per_s": 9400.0,
                "decode_tok_per_s": 980.0,
                "peak_vram_mib": 21800.0,
                "nvml": _nvml(5.5, 110),
            },
            "sweep": sweep,
        })
    completed = sum(len(m["sweep"]) for m in model_rows)
    return {
        "schema": "pcwsc_v2_1_cloud_h200_raw.v1",
        "memory_allocated_teardown_bytes": 0,
        "expected_cells": expected_cells,
        "completed_cells": completed,
        "sweep_truncated": completed != expected_cells,
        "missing_cells": [] if completed == expected_cells else [["missing"]],
        "models": model_rows,
    }


class TestPCWSCV21Cloud(unittest.TestCase):
    """Comprehensive unit and expanded 20-control R5 suite for EXP-PC-WSC-V2.1-CLOUD."""

    def test_01_exact_q_oracle_deterministic(self) -> None:
        r1 = run_exact_q_oracle_suite()
        r2 = run_exact_q_oracle_suite()
        self.assertTrue(strict_json_eq(r1, r2))
        self.assertTrue(r1["safe_cert_accepted"])
        self.assertTrue(r1["overfit_cert_rejected"])
        self.assertTrue(r1["overfit_obstruction_detected"])
        self.assertTrue(r1["non_tautological_bits_rejected"])
        self.assertTrue(r1["non_tautological_cal_rejected"])
        self.assertTrue(r1["non_tautological_cone_rejected"])
        self.assertTrue(r1["had163"]["had163_orthogonal"])
        self.assertTrue(r1["had163"]["had163_parseval_exact"])

    def test_02_r5_modal_profile_mlabs_and_empty_env_reject(self) -> None:
        """R5_MODAL_PROFILE_MLABS_REJECT, R5_MODAL_PROFILE_ENV_MLABS_REJECT, R5_MODAL_PROFILE_ENV_EMPTY_REJECT."""
        for bad_prof in ("mlabs", "", "default", "other-workspace", "ahraz-arifuddin "):
            with self.assertRaises(SystemExit) as ctx:
                enforce_modal_profile_guard(bad_prof, env_profile=REQUIRED_MODAL_PROFILE, check_active_cli=False)
            self.assertEqual(ctx.exception.code, 2)

        for bad_env in ("mlabs", "", "default", " ahraz-arifuddin"):
            with self.assertRaises(SystemExit) as ctx_env:
                enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, env_profile=bad_env, check_active_cli=False)
            self.assertEqual(ctx_env.exception.code, 2)

        runner = str(STUDY_DIR / "modal_pcwsc_v2_cloud.py")
        env_clean = {k: v for k, v in os.environ.items() if k != "MODAL_PROFILE"}
        cp1 = subprocess.run(
            [sys.executable, "-I", "-B", runner, "--profile", "mlabs", "--dry-run"],
            capture_output=True, text=True, env=env_clean, timeout=30, check=False,
        )
        self.assertEqual(cp1.returncode, 2)
        self.assertIn("ERR_MODAL_PROFILE_FORBIDDEN", cp1.stderr)

        for env_val in ("mlabs", ""):
            env_bad = dict(env_clean)
            env_bad["MODAL_PROFILE"] = env_val
            cp2 = subprocess.run(
                [sys.executable, "-I", "-B", runner, "--profile", REQUIRED_MODAL_PROFILE, "--dry-run"],
                capture_output=True, text=True, env=env_bad, timeout=30, check=False,
            )
            self.assertEqual(cp2.returncode, 2)
            self.assertIn("ERR_MODAL_PROFILE_ENV_FORBIDDEN", cp2.stderr)

    def test_03_r5_modal_app_list_fail_closed(self) -> None:
        """R5_MODAL_APP_LIST_FAIL_CLOSED: banners, non-JSON, non-list, non-dict items fail closed."""
        self.assertEqual(parse_modal_app_list_json("[]"), [])
        self.assertEqual(parse_modal_app_list_json('[{"App ID": "ap-1", "State": "stopped"}]'), [{"App ID": "ap-1", "State": "stopped"}])
        for bad_raw, code in (
            ("", "ERR_MODAL_APP_LIST_EMPTY"),
            ("   \n", "ERR_MODAL_APP_LIST_EMPTY"),
            ("WARNING: upgrade modal\n[]", "ERR_MODAL_APP_LIST_PARSE"),
            ("{invalid json", "ERR_MODAL_APP_LIST_PARSE"),
            ('{"apps": []}', "ERR_MODAL_APP_LIST_FMT"),
            ('["not_a_dict"]', "ERR_MODAL_APP_LIST_ITEM"),
        ):
            with self.assertRaises(RunnerGuardError) as ctx:
                parse_modal_app_list_json(bad_raw)
            self.assertIn(code, str(ctx.exception))

        for bad_c, code in (
            ("", "ERR_MODAL_CONTAINER_LIST_EMPTY"),
            ("banner []", "ERR_MODAL_CONTAINER_LIST_PARSE"),
            ("{}", "ERR_MODAL_CONTAINER_LIST_FMT"),
            ("[123]", "ERR_MODAL_CONTAINER_LIST_ITEM"),
        ):
            with self.assertRaises(RunnerGuardError) as ctx:
                parse_modal_container_list_json(bad_c)
            self.assertIn(code, str(ctx.exception))

    def test_04_r5_h4_clearance_and_frontier_model_policy_reject(self) -> None:
        """R5_H4_CLEARANCE_AND_MODEL_POLICY_REJECT: legacy Qwen2.5/SmolLM2/Meta blocked; H4 receipt bound."""
        prereg = load_strict_json_file(PREREG_PATH, exact_q=False)
        budget = enforce_budget_guard(12.0, 1800)
        plan = build_h200_remote_spec(prereg, budget_info=budget)

        # Legacy / forbidden models MUST fail closed
        for bad_m in (
            "Qwen/Qwen2.5-3B",
            "Qwen/Qwen2.5-1.5B",
            "HuggingFaceTB/SmolLM2-360M",
            "meta-llama/Llama-3.1-8B",
            "anthropic/claude-4",
            "unknown-vendor/random-model",
        ):
            with self.assertRaises(RunnerGuardError) as ctx:
                enforce_frontier_model_policy([bad_m], prereg=prereg)
            self.assertIn("ERR_MODEL_POLICY_FORBIDDEN", str(ctx.exception))

        # Modern 2026 frontier models pass policy
        enforce_frontier_model_policy(["Qwen/Qwen3.5-9B", "google/gemma-4-E4B-it"], prereg=prereg)

        # Non-hex 64-char string (old len==64 hack!) MUST fail closed
        with self.assertRaises(RunnerGuardError) as ctx_hex:
            verify_h4_clearance_receipt("z" * 64, "/nonexistent", prereg_path=PREREG_PATH, plan=plan, prereg=prereg)
        self.assertIn("ERR_BAD_H4_CLEARANCE_SHA", str(ctx_hex.exception))

        # Missing receipt path MUST fail closed
        with self.assertRaises(RunnerGuardError) as ctx_miss:
            verify_h4_clearance_receipt("a" * 64, "", prereg_path=PREREG_PATH, plan=plan, prereg=prereg)
        self.assertIn("ERR_MISSING_H4_RECEIPT", str(ctx_miss.exception))

        prereg_sha = sha256_hex(PREREG_PATH.read_bytes())
        plan_sha = sha256_hex(canonical_json_bytes(plan))

        with tempfile.TemporaryDirectory(prefix="pcwsc_h4_") as tmp:
            def _write_rec(name: str, obj: dict) -> tuple[str, str]:
                p = Path(tmp) / name
                raw = canonical_json_bytes(obj)
                p.write_bytes(raw)
                return str(p), sha256_hex(raw)

            valid_obj = {
                "verdict": "CLEAR_FOR_LIVE_SPEND",
                "p0_count": 0,
                "p1_count": 0,
                "prereg_json_sha256": prereg_sha,
                "plan_sha256": plan_sha,
                "reviewers": ["mistral-large-4-0", "deepseek/deepseek-v4.1-flash-1017"],
            }
            vp, vsha = _write_rec("valid.json", valid_obj)
            res = verify_h4_clearance_receipt(vsha, vp, prereg_path=PREREG_PATH, plan=plan, prereg=prereg)
            self.assertTrue(res["clearance_verified"])

            # Wrong SHA fails
            with self.assertRaises(RunnerGuardError) as c_sha:
                verify_h4_clearance_receipt("0" * 64, vp, prereg_path=PREREG_PATH, plan=plan, prereg=prereg)
            self.assertIn("ERR_H4_RECEIPT_SHA_MISMATCH", str(c_sha.exception))

            # Claude reviewer, p0>0, wrong prereg hash, wrong plan hash ALL fail
            bad_cases = [
                ("claude_rev", {**valid_obj, "reviewers": ["mistral-large-4-0", "claude-opus-4"]}, "ERR_H4_FORBIDDEN_REVIEWER"),
                ("dup_rev", {**valid_obj, "reviewers": ["mistral-large-4-0", "mistral-large-4-0"]}, "ERR_H4_REVIEWERS_DUPLICATE"),
                ("p0_nonzero", {**valid_obj, "p0_count": 1}, "ERR_H4_P0_NONZERO"),
                ("p1_nonzero", {**valid_obj, "p1_count": 1}, "ERR_H4_P1_NONZERO"),
                ("p0_bool", {**valid_obj, "p0_count": False}, "ERR_H4_P0_NONZERO"),
                ("bad_verdict", {**valid_obj, "verdict": "HOLD"}, "ERR_H4_VERDICT_NOT_CLEAR"),
                ("bad_prereg", {**valid_obj, "prereg_json_sha256": "1" * 64}, "ERR_H4_PREREG_BINDING"),
                ("bad_plan", {**valid_obj, "plan_sha256": "2" * 64}, "ERR_H4_PLAN_BINDING"),
            ]
            for nm, bobj, code in bad_cases:
                bp, bsha = _write_rec(f"{nm}.json", bobj)
                with self.assertRaises(RunnerGuardError) as c_b:
                    verify_h4_clearance_receipt(bsha, bp, prereg_path=PREREG_PATH, plan=plan, prereg=prereg)
                self.assertIn(code, str(c_b.exception), f"Case {nm} got {c_b.exception}")

    def test_05_r5_crash_proof_spend_receipt(self) -> None:
        """R5_CRASH_PROOF_SPEND_RECEIPT: remote crash & truncation ALWAYS flush spend receipt and fail closed."""
        prereg = load_strict_json_file(PREREG_PATH, exact_q=False)
        budget = enforce_budget_guard(12.0, 1800)
        plan = build_h200_remote_spec(prereg, budget_info=budget)
        prereg_sha = sha256_hex(PREREG_PATH.read_bytes())
        plan_sha = sha256_hex(canonical_json_bytes(plan))

        with tempfile.TemporaryDirectory(prefix="pcwsc_crash_") as tmp:
            h4_path = Path(tmp) / "h4.json"
            h4_raw = canonical_json_bytes({
                "verdict": "CLEAR_FOR_LIVE_SPEND",
                "p0_count": 0,
                "p1_count": 0,
                "prereg_json_sha256": prereg_sha,
                "plan_sha256": plan_sha,
                "reviewers": ["mistral-large-4-0", "deepseek/deepseek-v4.1-flash-1017"],
            })
            h4_path.write_bytes(h4_raw)
            h4_sha = sha256_hex(h4_raw)

            # 1. Remote throws an unhandled crash -> receipt MUST still be flushed!
            r1_path = Path(tmp) / "spend_crash.json"

            def _boom(_plan_json: str) -> str:
                raise RuntimeError("Simulated H200 Gemma-4 OOM crash")

            with self.assertRaises(RuntimeError):
                _execute_live_h200_sweep(
                    plan, h4_sha, str(h4_path), prereg,
                    remote_executor=_boom, spend_receipt_path=r1_path, bundles_out_dir=Path(tmp) / "b1",
                )
            self.assertTrue(r1_path.is_file())
            rec1 = load_strict_json_file(r1_path, exact_q=False)
            self.assertEqual(rec1["status"], "PARTIAL_ERROR")
            self.assertIn("Simulated H200 Gemma-4 OOM crash", rec1["error"])

            # 2. Remote returns truncated sweep -> receipt MUST be flushed AND call MUST fail closed!
            r2_path = Path(tmp) / "spend_trunc.json"
            trunc_payload = _make_synthetic_live_h200_payload(prereg, truncate=True)
            trunc_payload["gpu_name"] = "NVIDIA H200 Mock"
            trunc_payload["total_gpu_s"] = 123.4
            trunc_payload["errors"] = []

            def _trunc_exec(_plan_json: str) -> str:
                return json.dumps(trunc_payload)

            with self.assertRaises(RunnerGuardError) as ctx_t:
                _execute_live_h200_sweep(
                    plan, h4_sha, str(h4_path), prereg,
                    remote_executor=_trunc_exec, spend_receipt_path=r2_path, bundles_out_dir=Path(tmp) / "b2",
                )
            self.assertIn("ERR_SWEEP_TRUNCATED", str(ctx_t.exception))
            self.assertTrue(r2_path.is_file())
            rec2 = load_strict_json_file(r2_path, exact_q=False)
            self.assertEqual(rec2["status"], "PARTIAL_ERROR")
            self.assertGreaterEqual(rec2["total_gpu_s"], 123.0)

    def test_06_r5_budget_cap_exceeded_reject(self) -> None:
        """R5_BUDGET_CAP_EXCEEDED_REJECT + analytical wall-clock budget <= 0.5*timeout."""
        ok = enforce_budget_guard(12.0, 1800)
        self.assertEqual(ok["hard_budget_usd"], 12.0)
        self.assertLessEqual(ok["worst_case_single_pass_usd"], 12.0)

        prereg = load_strict_json_file(PREREG_PATH, exact_q=False)
        plan = build_h200_remote_spec(prereg, budget_info=ok)
        wb = estimate_h200_wall_clock_budget(plan, prereg)
        self.assertTrue(wb["within_wall_and_cost_budget"])
        self.assertLessEqual(wb["estimated_fraction_of_timeout"], 0.5)

        for bad_budget in (12.01, 25.0, 0.0, -1.0):
            with self.assertRaises(RunnerGuardError) as ctx:
                enforce_budget_guard(bad_budget, 1800)
            self.assertIn("ERR_BUDGET_CAP_EXCEEDED", str(ctx.exception))

        for nonfin in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(RunnerGuardError) as ctx_nf:
                enforce_budget_guard(nonfin, 1800)
            self.assertIn("ERR_BUDGET_NONFINITE", str(ctx_nf.exception))

        with self.assertRaises(RunnerGuardError) as ctx_to:
            enforce_budget_guard(12.0, 3600)
        self.assertIn("ERR_TIMEOUT_CAP", str(ctx_to.exception))

    def test_07_r5_overfit_ncal_lt_k_reject_and_phase_crossing(self) -> None:
        """R5_OVERFIT_NCAL_LT_K_REJECT: N_cal=64 < (1-alpha)*K rejected; N_cal=256 accepted; standalone Lake files emitted."""
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_phase_") as tmp:
            ovf_dir = Path(tmp) / "overfit"
            safe_dir = Path(tmp) / "safe"

            c_ovf = compile_model_bundle(
                model_spec="synthetic-4l", bits=3, cal_tokens=64, shrinkage=0.15,
                mode="dual-seq", out_dir=str(ovf_dir), seed=20261206,
            )
            self.assertFalse(c_ovf["apriori_accepted"])
            self.assertTrue(c_ovf["overfit_obstruction"])
            for lf in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "CompiledModelCert.lean", "VerifyCertAxioms.lean"):
                self.assertTrue((ovf_dir / lf).is_file(), f"Missing standalone Lake file {lf}")

            v_ovf = verify_bundle(str(ovf_dir), live_lean=False, require_accepted=False)
            self.assertTrue(v_ovf["integrity_passed"])
            self.assertTrue(v_ovf["lake_project"]["lake_project_ok"])
            self.assertFalse(v_ovf["apriori_accepted"])
            self.assertTrue(v_ovf["overfit_obstruction"])
            with self.assertRaises(VerificationError) as ctx_rej:
                verify_bundle(str(ovf_dir), live_lean=False, require_accepted=True)
            self.assertIn("ERR_APRIORI_CERT_REJECTED", str(ctx_rej.exception))

            c_safe = compile_model_bundle(
                model_spec="synthetic-4l", bits=3, cal_tokens=256, shrinkage=0.15,
                mode="dual-seq", out_dir=str(safe_dir), seed=20261206,
            )
            self.assertTrue(c_safe["apriori_accepted"])
            self.assertFalse(c_safe["overfit_obstruction"])
            v_safe = verify_bundle(str(safe_dir), live_lean=False, require_accepted=True)
            self.assertTrue(v_safe["integrity_passed"])
            self.assertTrue(v_safe["apriori_accepted"])
            self.assertEqual(v_safe["verification_mode"], "static_only")

    def test_08_r5_non_tautological_cert_failures_and_zero_row(self) -> None:
        """R5_NON_TAUTOLOGICAL_CERT_FAILURES: failing bits_ok / cal_all_layers_le / cone_ok genuinely fail Lean proof."""
        # Zero-row mid-riser consistency check (P2-4)
        w_mat = np.array([[0.0] * 16, [0.42] * 16], dtype=np.float64)
        wq, sc, cd = _quantize_matrix_rtn(w_mat, 2)
        self.assertEqual(sc[0], 0.0)
        self.assertEqual(int(cd[0, 0]), 0)
        self.assertEqual(float(np.max(np.abs((cd[0].astype(np.float64) + 0.5) * sc[0]))), 0.0)
        self.assertEqual(float(np.max(np.abs(wq[0]))), 0.0)

        # Build failing certificates for bits_ok=False, cal_all_layers_le=False, cone_ok=False and verify Lean refutation theorems!
        base_params = dict(
            mode="dual-seq", n_cal=256, k_max=128, shrinkage_scaled=1500,
            lambdas_s=[10500, 10400, 10300, 10200], eps_s=[450, 420, 400, 380],
            cal_rms_s=[400, 810, 1200, 1550], apriori_budget_s=2500,
            cone_bound_s=1200, cone_budget_s=2500,
            total_compiled_bits=106496, expected_bit_budget=114688, scale_d=SCALE_DENOM,
        )
        cases = [
            ("bits_fail", {**base_params, "total_compiled_bits": 120000}, "cert_bits_exceed_budget"),
            ("cal_fail", {**base_params, "cal_rms_s": [400, 9999, 1200, 1550]}, "cert_cal_breaks_telescopic"),
            ("cone_fail", {**base_params, "cone_bound_s": 3200}, "cert_safety_cone_exceeded"),
        ]
        with tempfile.TemporaryDirectory(prefix="pcwsc_refute_") as tmp:
            for name, params, expected_thm in cases:
                ev = q_evaluate_apriori_certificate(**params)
                self.assertFalse(ev["apriori_accepted"], f"{name} must not be accepted")
                cert_core = {
                    "schema": "pcwsc_bundle_certificate.v2",
                    "compiler_version": "0.3.0",
                    "model_id": "synthetic-4l",
                    "mode": params["mode"],
                    "bits": 3,
                    "seed": 20261206,
                    "lambda_tgt_scaled": 10000,
                    "lambda_safe_scaled": 40000,
                    "total_weights": 32768,
                    "total_compiled_bits": params["total_compiled_bits"],
                    "expected_bit_budget": params["expected_bit_budget"],
                    "effective_bpw_q": "25/8",
                    "uncounted_metadata_bits": 0,
                    "weights_sha256": "a" * 64,
                    "calibration_tokens_sha256": "b" * 64,
                    "apriori_cal_cert": {
                        "certificate_mode": "apriori_cal_only_zero_eval_access",
                        "scale_denom": SCALE_DENOM,
                        "n_cal": params["n_cal"],
                        "k_max": params["k_max"],
                        "shrinkage_scaled": params["shrinkage_scaled"],
                        "lambdas_scaled": params["lambdas_s"],
                        "epsilons_scaled": params["eps_s"],
                        "cal_rms_scaled": params["cal_rms_s"],
                        "computed_bounds_scaled": ev["computed_bounds_scaled"],
                        "final_bound_scaled": ev["final_bound_scaled"],
                        "apriori_budget_rms_scaled": params["apriori_budget_s"],
                        "cone_directions": 8,
                        "cone_bound_scaled": params["cone_bound_s"],
                        "cone_budget_scaled": params["cone_budget_s"],
                        "base_cal_final_rms_scaled": 10000,
                        "base_safe_cal_rms_scaled": 10000,
                        "wishart_lhs": ev["wishart_lhs"],
                        "wishart_threshold": ev["wishart_threshold"],
                        "wishart_ok": ev["wishart_ok"],
                        "cal_all_layers_le": ev["cal_all_layers_le"],
                        "budget_ok": ev["budget_ok"],
                        "cone_ok": ev["cone_ok"],
                        "bits_ok": ev["bits_ok"],
                        "overfit_obstruction": ev["overfit_obstruction"],
                        "apriori_accepted": ev["apriori_accepted"],
                        "exact_final_bound_q": ev["exact_final_bound_q"],
                    },
                }
                csha = sha256_hex(canonical_json_bytes(cert_core))
                ldir = Path(tmp) / name
                meta = emit_standalone_lake_project(cert_core, csha, str(ldir))
                self.assertIn(expected_thm, meta["theorem_names"])
                self.assertIn("cert_bundle_apriori_rejected", meta["theorem_names"])
                if name == "cal_fail":
                    # Live Lean kernel check proving ¬ BundleAcceptedProp on cal_all_layers_le failure!
                    lres = verify_lean_cert_live(meta["out_path"], expected_theorems=meta["theorem_names"], bundle_lake_dir=str(ldir))
                    self.assertEqual(lres["leanchecker_fresh_rc"], 0)

    def test_09_r5_tampered_payload_weights_lean_lake_and_eval_peeking(self) -> None:
        """R5_TAMPERED_PAYLOAD_SHA256_REJECT, R5_TAMPERED_LEAN_CERT_REJECT, R5_TAMPERED_LAKE_PROJECT_REJECT, R5_EVAL_PEEKING_IN_CERT_REJECT."""
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_tamper_") as tmp:
            bdir = Path(tmp) / "bundle"
            compile_model_bundle(
                model_spec="synthetic-4l", bits=3, cal_tokens=256, shrinkage=0.15,
                mode="dual-seq", out_dir=str(bdir), seed=20261206,
            )
            cert_path = bdir / "certificate.json"
            weights_path = bdir / "weights_pack.json"
            lean_path = bdir / "CompiledModelCert.lean"
            lakefile_path = bdir / "lakefile.toml"
            manifest_path = bdir / "lake-manifest.json"
            orig_cert = cert_path.read_bytes()
            orig_weights = weights_path.read_bytes()
            orig_lean = lean_path.read_bytes()
            orig_lakefile = lakefile_path.read_bytes()
            orig_manifest = manifest_path.read_bytes()

            # 1. Tamper payload_sha256
            doc = json.loads(orig_cert.decode("utf-8"))
            doc["payload_sha256"] = "0" * 64
            cert_path.write_bytes(canonical_json_bytes(doc))
            with self.assertRaises(VerificationError) as ctx_p:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_PAYLOAD_SHA_MISMATCH", str(ctx_p.exception))
            cert_path.write_bytes(orig_cert)

            # 2. Tamper weights_pack.json
            wdoc = json.loads(orig_weights.decode("utf-8"))
            wdoc["seed"] = 999
            weights_path.write_bytes(canonical_json_bytes(wdoc))
            with self.assertRaises(VerificationError) as ctx_w:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_WEIGHTS_SHA_MISMATCH", str(ctx_w.exception))
            weights_path.write_bytes(orig_weights)

            # 3. Tamper CompiledModelCert.lean
            lean_path.write_bytes(orig_lean + b"-- tampered\n")
            with self.assertRaises(VerificationError) as ctx_l:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_LEAN_CERT_TAMPERED", str(ctx_l.exception))
            lean_path.write_bytes(orig_lean)

            # 4. Tamper standalone lakefile.toml (inject leanOptions)
            lakefile_path.write_bytes(orig_lakefile + b'\nmoreLeanArgs = ["-DwarningAsError=false"]\n')
            with self.assertRaises(VerificationError) as ctx_lk:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_LAKE_FILE_SHA_MISMATCH", str(ctx_lk.exception))
            lakefile_path.write_bytes(orig_lakefile)

            # 5. Tamper lake-manifest.json (non-empty packages)
            manifest_path.write_bytes(b'{"version":"1.3.0","packages":[{"name":"mathlib"}]}\n')
            with self.assertRaises(VerificationError) as ctx_mf:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_LAKE_FILE_SHA_MISMATCH", str(ctx_mf.exception))
            manifest_path.write_bytes(orig_manifest)

            # 6. Inject X_eval peeking key into apriori_cal_cert and re-seal payload_sha256
            doc_peek = json.loads(orig_cert.decode("utf-8"))
            doc_peek["apriori_cal_cert"]["X_eval_rms"] = [100, 200, 300, 400]
            doc_peek.pop("payload_sha256", None)
            doc_peek["payload_sha256"] = sha256_hex(canonical_json_bytes(doc_peek))
            cert_path.write_bytes(canonical_json_bytes(doc_peek))
            with self.assertRaises(VerificationError) as ctx_ev:
                verify_bundle(str(bdir), live_lean=False)
            self.assertIn("ERR_EVAL_PEEKING_FORBIDDEN", str(ctx_ev.exception))
            cert_path.write_bytes(orig_cert)

    def test_10_r5_json_strictness(self) -> None:
        """R5_JSON_STRICTNESS_REJECT: dup keys, NaN/Inf, -0.0, overflow/underflow, CRLF, strict_json_eq."""
        self.assertFalse(strict_json_eq(True, 1))
        self.assertFalse(strict_json_eq(False, 0))
        self.assertFalse(strict_json_eq(-0.0, 0.0))
        self.assertTrue(strict_json_eq(0.0, 0.0))

        cases = [
            ("dup_key", b'{"a": 1, "a": 2}\n', False, (OracleError, VerificationError), "JSON_DUP_KEY"),
            ("nan_const", b'{"a": NaN}\n', False, (OracleError, VerificationError), "JSON_NONFINITE_CONST"),
            ("inf_const", b'{"a": Infinity}\n', False, (OracleError, VerificationError), "JSON_NONFINITE_CONST"),
            ("neg_zero_f", b'{"a": -0.0}\n', False, (OracleError, VerificationError), "JSON_NEG_ZERO"),
            ("neg_zero_q", b'{"a": -0.0}\n', True, (OracleError, VerificationError), "JSON_NEG_ZERO"),
            ("overflow_f", b'{"a": 1e999}\n', False, (OracleError, VerificationError), "JSON_FLOAT_OVERFLOW"),
            ("underflow_f", b'{"a": 1e-999}\n', False, (OracleError, VerificationError), "JSON_FLOAT_UNDERFLOW"),
            ("crlf", b'{"a": 1}\r\n', False, (OracleError, VerificationError), "CRLF_FOUND"),
        ]
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_json_") as tmp:
            for name, payload, exact_q, exc_t, code in cases:
                p = Path(tmp) / f"{name}.json"
                p.write_bytes(payload)
                with self.assertRaises(exc_t) as ctx:
                    load_strict_json_file(p, exact_q=exact_q)
                self.assertIn(code, str(ctx.exception), f"Case {name} got {ctx.exception}")

    def test_11_r5_pure_q_ast_all_7_live_exploits(self) -> None:
        """R5_PURE_Q_AST_7_EXPLOITS_REJECT: reproduces ALL 7 live-repro AST bypasses + original 16 probes."""
        pkg = STUDY_DIR / "pcwsc"
        self.assertTrue(audit_pure_q_ast(pkg / "oracle.py", profile="oracle")["pure_q_ast_ok"])
        self.assertTrue(audit_pure_q_ast(pkg / "cert_emitter.py", profile="emitter")["pure_q_ast_ok"])

        bad_snippets = [
            # ALL 7 live-repro exploits from pre-spend audit (MUST all fail closed!)
            ("exploit1_math_alias", "oracle", "import math as m\ndef f(x):\n    return m.sqrt(x)\n", "AST_IMPORT_ALIAS_FORBIDDEN"),
            ("exploit2_json_alias_dumps", "oracle", "import json as j\ndef f(x):\n    return j.dumps(x)\n", "AST_IMPORT_ALIAS_FORBIDDEN"),
            ("exploit3_json_alias_loads", "emitter", "import json as j\ndef f(s):\n    return j.loads(s)\n", "AST_IMPORT_ALIAS_FORBIDDEN"),
            ("exploit4_path_write_text", "emitter", "from pathlib import Path\ndef f():\n    Path('x').write_text('hi')\n", "AST_BANNED_ATTR"),
            ("exploit5_path_read_text", "emitter", "from pathlib import Path\ndef f(p):\n    return Path(p).read_text()\n", "AST_BANNED_ATTR"),
            ("exploit6_pct_mod_frac", "oracle", "from fractions import Fraction\ndef f():\n    return '%.4f' % Fraction(1, 3)\n", "AST_MOD_FORBIDDEN"),
            ("exploit7_fstring_spec", "oracle", "from fractions import Fraction\ndef f():\n    return f'{Fraction(1, 3):.4f}'\n", "AST_FSTRING_FORMAT_SPEC"),
            # Module variable rebinding bypasses (j = json, m = math)
            ("rebind_json", "oracle", "import json\ndef f(x):\n    j = json\n    return j.dumps(x)\n", "AST_MODULE_ALIAS_FORBIDDEN"),
            ("rebind_math", "oracle", "import math\ndef f(x):\n    m = math\n    return m.sqrt(x)\n", "AST_MODULE_ALIAS_FORBIDDEN"),
            ("oracle_write_bytes", "oracle", "def f(p):\n    return p.write_bytes(b'x')\n", "AST_BANNED_ATTR"),
            ("pct_var_mod", "oracle", "def f(fmt, x):\n    return fmt % x\n", "AST_MOD_FORBIDDEN"),
            # Original 16 probes
            ("float_lit", "oracle", "X = 1.5\n", "AST_FLOAT_LITERAL"),
            ("complex_lit", "oracle", "X = 1j\n", "AST_FLOAT_LITERAL"),
            ("true_div", "oracle", "def f(a, b):\n    return a / b\n", "AST_TRUE_DIV"),
            ("neg_pow", "oracle", "def f(a):\n    return a ** -1\n", "AST_BAD_POW"),
            ("pow_builtin", "oracle", "def f(a):\n    return pow(a, 2)\n", "AST_BANNED_BUILTIN"),
            ("bare_assert", "oracle", "def f(a):\n    assert a > 0\n", "AST_BARE_ASSERT"),
            ("shutil_imp", "emitter", "import shutil\n", "AST_FORBIDDEN_IMPORT"),
            ("from_json_loads", "emitter", "from json import loads\n", "AST_DIRECT_JSON_LOADS"),
            ("dumps_no_nan", "oracle", "import json\ndef f(x):\n    return json.dumps(x)\n", "AST_JSON_ALLOW_NAN"),
            ("loads_null_hook", "emitter", "import json\ndef f(s):\n    return json.loads(s, object_pairs_hook=None, parse_float=None, parse_constant=None)\n", "AST_JSON_NULL_HOOK"),
            ("local_import", "oracle", "def f():\n    import math\n    return math.gcd(2, 4)\n", "AST_LOCAL_IMPORT"),
            ("dup_def", "oracle", "def f():\n    return 1\ndef f():\n    return 2\n", "AST_DUP_DEF"),
            ("dunder_class", "oracle", "def f(x):\n    return x.__class__\n", "AST_BANNED_ATTR"),
            ("path_stat", "emitter", "from pathlib import Path\ndef f(p):\n    return Path(p).stat()\n", "AST_BANNED_ATTR"),
            ("math_sin", "oracle", "import math\ndef f(x):\n    return math.sin(x)\n", "AST_BAD_MATH_ATTR"),
            ("match_as_float", "oracle", "def f(x):\n    match x:\n        case float:\n            return float\n", "AST_MATCHAS_SHADOW"),
        ]
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_ast_") as tmp:
            for name, prof, src, code in bad_snippets:
                p = Path(tmp) / f"{name}.py"
                p.write_bytes(src.encode("utf-8"))
                with self.assertRaises(VerificationError) as ctx:
                    audit_pure_q_ast(p, profile=prof)
                self.assertIn(code, str(ctx.exception), f"AST probe {name} got {ctx.exception}")

    def test_12_r5_ancestor_symlink_reject(self) -> None:
        """R5_ANCESTOR_SYMLINK_REJECT: grand/link_parent/bundle rejected via O_DIRECTORY|O_NOFOLLOW walk."""
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_sym_") as tmp:
            real_parent = Path(tmp) / "real_parent"
            bundle = real_parent / "bundle"
            compile_model_bundle(
                model_spec="synthetic-4l", bits=3, cal_tokens=256, shrinkage=0.15,
                mode="dual-seq", out_dir=str(bundle), seed=20261206,
            )
            grand = Path(tmp) / "grand"
            grand.mkdir()
            link_parent = grand / "link_parent"
            os.symlink(str(real_parent), str(link_parent))
            with self.assertRaises(VerificationError) as ctx:
                verify_bundle(str(link_parent / "bundle"), live_lean=False)
            self.assertIn("SYMLINK_ANCESTOR_REFUSED", str(ctx.exception))

    def test_13_r5_lean_static_escapes_reject(self) -> None:
        """R5_LEAN_STATIC_ESCAPES_REJECT: closes simp_all, Classical.choice, #print, indented theorem, s!'{sorry}'."""
        nested_ok = "namespace CompiledModelCert\n/- outer /- sorry -/ still comment -/\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n"
        self.assertNotIn("sorry", clean_lean_source(nested_ok))

        escaped_sorry = "namespace CompiledModelCert\n/- c1 -/ sorry\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n"
        self.assertIn("sorry", clean_lean_source(escaped_sorry))
        self.assertIn("sorry", clean_lean_source('def x := s!"{sorry}"\n'))

        bad_lean = [
            ("sorry", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := sorry\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("axiom", "namespace CompiledModelCert\naxiom bad : False\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("decide", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := by decide\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("omega", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := by omega\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("native_decide", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := by native_decide\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("simp_all", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := by simp_all\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("classical_choice", "namespace CompiledModelCert\ndef x := Classical.choice\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
            ("print_dir", "namespace CompiledModelCert\n#print Nat\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_DIRECTIVE_FORBIDDEN"),
            ("indented_thm", "namespace CompiledModelCert\n  theorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_INDENTED_THEOREM"),
            ("interp_sorry", 'namespace CompiledModelCert\ndef s := s!"{sorry}"\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n', "LEAN_BANNED_TOKEN"),
            ("interp_nested_q", 'namespace CompiledModelCert\ndef s := s!"{if true then "a" else "b"} sorry"\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n', "LEAN_INTERP_STR_FORBIDDEN"),
            ("interp_nested_out", 'namespace CompiledModelCert\ndef s := s!"{if true then "a" else "b"}" sorry\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n', "LEAN_BANNED_TOKEN"),
            ("attr", "namespace CompiledModelCert\n@[simp] theorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_ATTRIBUTE_FORBIDDEN"),
            ("hidden_cf", "namespace CompiledModelCert\ntheorem t1 : 1 = 1 := rfl\u200b\nend CompiledModelCert\n", "LEAN_HIDDEN_UNICODE"),
            ("import_lean", "import Lean\nnamespace CompiledModelCert\ntheorem t1 : 1 = 1 := rfl\nend CompiledModelCert\n", "LEAN_BANNED_TOKEN"),
        ]
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_lean_") as tmp:
            for name, src, code in bad_lean:
                p = Path(tmp) / f"{name}.lean"
                p.write_bytes(src.encode("utf-8"))
                with self.assertRaises(VerificationError) as ctx:
                    audit_lean_cert_static(p, expected_theorems=["t1"])
                self.assertIn(code, str(ctx.exception), f"Lean probe {name} got {ctx.exception}")

    def test_14_r5_full_rank_8dir_cone_enforce(self) -> None:
        """R5_FULL_RANK_8DIR_CONE_ENFORCE: rank-4 repeated matrix fails; full-rank 8-dir passes."""
        rng = np.random.default_rng(20261206)
        base4 = rng.standard_normal((4, 64))
        deg16 = np.vstack([base4, base4, base4, base4])  # rank <= 4 (old bug!)
        with self.assertRaises(CompilerError) as ctx:
            build_full_rank_safe_cone_basis(deg16, cone_dirs=8)
        self.assertIn("ERR_CONE_RANK_DEFICIENT", str(ctx.exception))

        full16 = rng.standard_normal((16, 64))
        basis, svals, rank = build_full_rank_safe_cone_basis(full16, cone_dirs=8)
        self.assertEqual(rank, 8)
        self.assertEqual(basis.shape, (64, 8))
        self.assertEqual(len(svals), 8)
        self.assertLess(float(np.max(np.abs(basis.T @ basis - np.eye(8)))), 1e-5)

    def test_15_r5_kg_cloud_4_5_evaluator_gates(self) -> None:
        """R5_KG_CLOUD_4_5_EVALUATOR_GATES: positive & negative controls on KG-CLOUD-4 and KG-CLOUD-5."""
        prereg = load_strict_json_file(PREREG_PATH, exact_q=False)
        good_raw = _make_synthetic_live_h200_payload(prereg, truncate=False)
        kg4_ok = evaluate_kg_cloud_4(good_raw, prereg)
        kg5_ok = evaluate_kg_cloud_5(good_raw, prereg)
        self.assertEqual(kg4_ok["status"], "PASS", kg4_ok)
        self.assertEqual(kg5_ok["status"], "PASS", kg5_ok)

        # Negative 1: truncated sweep fails KG-CLOUD-4
        trunc_raw = _make_synthetic_live_h200_payload(prereg, truncate=True)
        kg4_trunc = evaluate_kg_cloud_4(trunc_raw, prereg)
        self.assertEqual(kg4_trunc["status"], "FAIL")
        self.assertIn("SWEEP_TRUNCATED", kg4_trunc["failure_reasons"])

        # Negative 2: low held-out coverage (< 0.85) fails KG-CLOUD-4
        low_cov = _make_synthetic_live_h200_payload(prereg, truncate=False)
        for row in low_cov["models"][0]["sweep"]:
            if row["arm_id"] == "C3" and row["n_cal"] == 16384 and row["shrinkage"] == 0.15 and row["bits"] == 3:
                row["eval"]["eval_per_layer_rms"] = [0.99] * 8
        kg4_lc = evaluate_kg_cloud_4(low_cov, prereg)
        self.assertEqual(kg4_lc["status"], "FAIL")
        self.assertTrue(any(r.startswith("COVERAGE_BELOW_MIN") for r in kg4_lc["failure_reasons"]))

        # Negative 3: < 30 NVML samples or short window or CUDA leak fails KG-CLOUD-5
        low_nvml = _make_synthetic_live_h200_payload(prereg, truncate=False)
        low_nvml["models"][0]["c0_base"]["nvml"]["sample_count"] = 5
        low_nvml["models"][0]["c0_base"]["nvml"]["duration_s"] = 0.5
        low_nvml["memory_allocated_teardown_bytes"] = 4096
        kg5_bad = evaluate_kg_cloud_5(low_nvml, prereg)
        self.assertEqual(kg5_bad["status"], "FAIL")
        self.assertTrue(any("NVML_SAMPLES_LOW" in r for r in kg5_bad["failure_reasons"]))
        self.assertTrue(any("NVML_WINDOW_SHORT" in r for r in kg5_bad["failure_reasons"]))
        self.assertTrue(any("CUDA_TEARDOWN_NONZERO" in r for r in kg5_bad["failure_reasons"]))

        # Negative 4 (P1-3): C3 failing C2 cone dominance (c3_cd > c2_cd while < c1_cd & < c4_cd) fails KG-CLOUD-4
        c2_cone_fail = _make_synthetic_live_h200_payload(prereg, truncate=False)
        for row in c2_cone_fail["models"][0]["sweep"]:
            if row["arm_id"] == "C3" and row["n_cal"] == 16384 and row["shrinkage"] == 0.15 and row["bits"] == 3:
                row["cone_bound_scaled"] = 3500
                row["eval"]["worst_8dir_cone_drift"] = 0.29  # > C2=0.24, still < C1=0.38 & < C4_null=0.34
        kg4_c2_bad = evaluate_kg_cloud_4(c2_cone_fail, prereg)
        self.assertEqual(kg4_c2_bad["status"], "FAIL")
        self.assertTrue(any(r.startswith("CONE_DRIFT_FAIL") for r in kg4_c2_bad["failure_reasons"]))

        # Negative 5 (P1-3): secondary arm NVML window < 2.0s (even with >=30 samples) fails KG-CLOUD-5
        sec_win_fail = _make_synthetic_live_h200_payload(prereg, truncate=False)
        for row in sec_win_fail["models"][0]["sweep"]:
            if row["arm_id"] == "C1" and row["n_cal"] == 512 and row["shrinkage"] == 0.0 and row["bits"] == 2:
                row["eval"]["nvml"]["duration_s"] = 0.25
                row["eval"]["nvml"]["sample_count"] = 40
                row["eval"]["nvml"]["thr_ok_cnt"] = 40
        kg5_sec_bad = evaluate_kg_cloud_5(sec_win_fail, prereg)
        self.assertEqual(kg5_sec_bad["status"], "FAIL")
        self.assertTrue(any("NVML_WINDOW_SHORT" in r and ":C1:n512:" in r for r in kg5_sec_bad["failure_reasons"]))

    def test_16_r5_cli_internal_id_scan(self) -> None:
        """R5_CLI_INTERNAL_ID_SCAN: real pcwsc/ clean; injected internal ID caught."""
        real_scan = scan_cli_internal_ids(STUDY_DIR / "pcwsc")
        self.assertTrue(real_scan["cli_clean"], f"Unexpected internal ID hits in pcwsc/: {real_scan['hits']}")

        with tempfile.TemporaryDirectory(prefix="pcwsc_test_ids_") as tmp:
            fake_pkg = Path(tmp) / "fake_pkg"
            fake_pkg.mkdir()
            (fake_pkg / "bad.py").write_bytes(("X = '" + "EX" + "P-DEMO-1'\n").encode("utf-8"))
            bad_scan = scan_cli_internal_ids(fake_pkg)
            self.assertFalse(bad_scan["cli_clean"])
            self.assertTrue(any(h.startswith("exp_id:") for h in bad_scan["hits"]))

    def test_17_cli_compile_verify_default_live_and_static_rc1(self) -> None:
        """End-to-end `pcwsc compile` + default `pcwsc verify` (live leanchecker RC=0) & `--static-lean` (RC=1)."""
        cli = str(STUDY_DIR / "pcwsc" / "cli.py")
        with tempfile.TemporaryDirectory(prefix="pcwsc_test_cli_") as tmp:
            out_dir = Path(tmp) / "cli_bundle"
            cp_c = subprocess.run(
                [
                    sys.executable, "-I", "-B", cli, "compile",
                    "--model", "synthetic-4l", "--bits", "2", "--cal-tokens", "256",
                    "--shrinkage", "0.15", "--mode", "dual-seq", "--out", str(out_dir),
                ],
                capture_output=True, text=True, timeout=60, check=False,
            )
            self.assertEqual(cp_c.returncode, 0, cp_c.stderr)
            c_obj = json.loads(cp_c.stdout)
            self.assertTrue(c_obj["apriori_accepted"])
            self.assertEqual(c_obj["bits"], 2)

            # Default `pcwsc verify` MUST run live Lean + leanchecker --fresh RC=0!
            cp_v_live = subprocess.run(
                [sys.executable, "-I", "-B", cli, "verify", str(out_dir), "--require-accepted", "--json"],
                capture_output=True, text=True, timeout=300, check=False,
            )
            self.assertEqual(cp_v_live.returncode, 0, cp_v_live.stderr)
            v_live = json.loads(cp_v_live.stdout)
            self.assertTrue(v_live["integrity_passed"])
            self.assertTrue(v_live["live_lean_verified"])
            self.assertEqual(v_live["live_lean"]["leanchecker_fresh_rc"], 0)
            self.assertEqual(v_live["payload_sha256"], c_obj["payload_sha256"])

            # Explicit `--static-lean` MUST fail closed with RC=1!
            cp_v_static = subprocess.run(
                [sys.executable, "-I", "-B", cli, "verify", str(out_dir), "--static-lean"],
                capture_output=True, text=True, timeout=60, check=False,
            )
            self.assertEqual(cp_v_static.returncode, 1)
            self.assertIn("INTEGRITY=STATIC_UNVERIFIED", cp_v_static.stdout)

    def test_18_r2_p0_p1_vectorized_ef_cone_basis_and_masked_eval(self) -> None:
        """Verify R2 P0-1 (vectorized EF, comp_b/s budget, memory=131072, <24 GiB RAM), P1-1 (cone basis), P1-2 (pad mask)."""
        import torch
        import torch.nn as nn

        # 1. P0-1 budget accounting (incl. comp_fwd_s) & Modal memory=131072 AST check
        prereg = load_strict_json_file(PREREG_PATH, exact_q=False)
        budget_info = enforce_budget_guard(
            float(prereg["budget_spec"]["hard_budget_usd"]),
            int(prereg["budget_spec"]["hard_timeout_seconds"]),
        )
        plan = build_h200_remote_spec(prereg, budget_info=budget_info)
        wb = estimate_h200_wall_clock_budget(plan, prereg)
        self.assertTrue(wb["within_wall_and_cost_budget"], wb)
        self.assertTrue(wb["peak_cpu_ram_under_24gib"], wb)
        self.assertLessEqual(float(wb["estimated_total_s"]), float(prereg["budget_spec"]["estimated_wall_seconds_cap"]))
        self.assertLess(float(wb["estimated_peak_cpu_ram_gib"]), 24.0)
        self.assertEqual(int(wb["container_memory_mib"]), 131072)
        for mid in plan["models"]:
            pm = wb["per_model"][mid]
            self.assertGreater(float(pm["comp_fwd_s"]), 0.0)
            self.assertGreater(int(pm["comp_fwd_tokens"]), 0)
            self.assertGreater(float(pm["local_err_s"]), 0.0)
            self.assertGreater(float(pm["eval_prefill_s"]), 0.0)
            self.assertLess(float(pm["estimated_peak_cpu_ram_gib"]), 24.0)

        runner_tree = ast.parse((STUDY_DIR / "modal_pcwsc_v2_cloud.py").read_text(encoding="utf-8"))
        found_mem_131072 = False
        for node in ast.walk(runner_tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "function":
                for kw in node.keywords:
                    if kw.arg == "memory" and isinstance(kw.value, ast.Constant) and kw.value.value == 131072:
                        found_mem_131072 = True
        self.assertTrue(found_mem_131072, "Missing explicit memory=131072 on @app.function")

        ef_src = inspect.getsource(quantize_matrix_actgram_ef_torch)
        self.assertNotIn(".cpu().tolist()", ef_src)
        self.assertNotIn("for mult in scale_mults", ef_src)

        # 2. Exact column-by-column ActGram-EF parity vs NumPy GPTQ (catches sub_bs>1 2.2x loss regression!),
        # zero-row invariant, k%32!=0 support, precomputed factor parity, and Triton kernel CPU-interpreter parity
        torch.manual_seed(20261206)
        r_np = _had163_float64()
        r_t = torch.from_numpy(r_np)
        for k_dim in (48, 256):
            m_dim = 32
            u_low = torch.randn((k_dim, 8), dtype=torch.float64) * 3.0
            x_cal = u_low @ torch.randn((8, 512), dtype=torch.float64) + 0.2 * torch.randn((k_dim, 512), dtype=torch.float64)
            g_cal = (x_cal @ x_cal.T) / 512.0
            g_cal = g_cal * (float(k_dim) / float(torch.trace(g_cal).item()))
            g_cal = 0.95 * g_cal + 0.05 * torch.eye(k_dim, dtype=torch.float64)
            w_mat = torch.randn((m_dim, k_dim), dtype=torch.float64) * 0.25
            w_mat[0] = 0.0
            fac = prepare_actgram_ef_factor_torch(g_cal, r_t)
            for bits in (2, 3):
                wq_ef, sc_ef, cd_ef = quantize_matrix_actgram_ef_torch(w_mat, g_cal, bits, r_t, block_size=128)
                wq_ef2, sc_ef2, cd_ef2 = quantize_matrix_actgram_ef_torch(w_mat, g_cal, bits, r_t, block_size=128, precomputed_factor=fac)
                wq_np, _, cd_np = _quantize_matrix_actgram_ef(w_mat.numpy(), g_cal.numpy(), bits, r_np)
                wq_rtn, _, _ = quantize_matrix_rtn_torch(w_mat, bits)
                loss_ef = float(torch.sum(((wq_ef - w_mat) @ g_cal) * (wq_ef - w_mat)).item())
                loss_np = float(np.sum(((wq_np - w_mat.numpy()) @ g_cal.numpy()) * (wq_np - w_mat.numpy())))
                loss_rtn = float(torch.sum(((wq_rtn - w_mat) @ g_cal) * (wq_rtn - w_mat)).item())
                self.assertLess(loss_ef, loss_rtn)
                self.assertLessEqual(loss_ef, loss_np * 1.001 + 1e-9)
                self.assertGreaterEqual(float(np.mean(cd_ef == cd_np)), 0.999)
                self.assertEqual(float(sc_ef[0]), 0.0)
                self.assertTrue(bool(np.all(cd_ef[0] == 0)))
                self.assertEqual(float(torch.max(torch.abs(wq_ef[0])).item()), 0.0)
                self.assertTrue(bool(torch.equal(wq_ef, wq_ef2)))
                self.assertTrue(bool(np.array_equal(sc_ef, sc_ef2)))
                self.assertTrue(bool(np.array_equal(cd_ef, cd_ef2)))

        # Verify fused 128-col Triton SRAM kernel bit-exact parity via TRITON_INTERPRET=1
        triton_probe = (
            "import sys, numpy as np, torch; "
            "sys.path.insert(0, sys.argv[1]); "
            "from pcwsc.compiler import _had163_float64, _quantize_matrix_actgram_ef, quantize_matrix_actgram_ef_torch; "
            "torch.manual_seed(20261206); "
            "r_np = _had163_float64(); r_t = torch.from_numpy(r_np); "
            "u = torch.randn((160, 8), dtype=torch.float64) * 3.0; "
            "x = u @ torch.randn((8, 256), dtype=torch.float64) + 0.2 * torch.randn((160, 256), dtype=torch.float64); "
            "g = (x @ x.T) / 256.0; g = 0.95 * g * (160.0 / float(torch.trace(g).item())) + 0.05 * torch.eye(160, dtype=torch.float64); "
            "w = torch.randn((16, 160), dtype=torch.float64) * 0.25; w[0] = 0.0; "
            "wq_cpu, sc_cpu, cd_cpu = quantize_matrix_actgram_ef_torch(w, g, 2, r_t, block_size=128, use_triton=False); "
            "wq_tri, sc_tri, cd_tri = quantize_matrix_actgram_ef_torch(w, g, 2, r_t, block_size=128, use_triton=True); "
            "wq_np, _, cd_np = _quantize_matrix_actgram_ef(w.numpy(), g.numpy(), 2, r_np); "
            "diff = float(torch.max(torch.abs(wq_tri - wq_cpu)).item()); "
            "cm = float(np.mean(cd_tri == cd_np)); "
            "sys.exit(0 if (diff == 0.0 and np.array_equal(sc_tri, sc_cpu) and np.array_equal(cd_tri, cd_cpu) and cm >= 0.999) else 3)"
        )
        env_tri = dict(os.environ)
        env_tri["TRITON_INTERPRET"] = "1"
        env_tri["CUDA_VISIBLE_DEVICES"] = ""
        cp_tri = subprocess.run(
            [sys.executable, "-I", "-B", "-c", triton_probe, str(STUDY_DIR)],
            env=env_tri,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(cp_tri.returncode, 0, f"Triton kernel parity failed: {cp_tri.stderr}")

        # 3. P1-1 (post-layer / pre-norm cone basis invariance to final norm) & P1-2 (left-pad mask RMS parity)
        class _TinyNormLM(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.emb = nn.Embedding(32, 16)
                self.block = nn.Linear(16, 16, bias=False)
                self.norm_scale = nn.Parameter(torch.full((16,), 50.0))
                self.lm_head = nn.Linear(16, 32, bias=False)

            def forward(self, input_ids: torch.Tensor, attention_mask: torch.Tensor | None = None, use_cache: bool = False) -> torch.Tensor:
                h = self.emb(input_ids)
                b_out = h + self.block(h)
                rms = torch.rsqrt(torch.mean(b_out * b_out, dim=-1, keepdim=True) + 1e-6)
                normed = b_out * rms * self.norm_scale
                return self.lm_head(normed)

        torch.manual_seed(20261206)
        tiny = _TinyNormLM().eval()
        # Left-padded batch of 2 sequences: seq0 len=5 (3 left pads), seq1 len=8 (0 pads)
        ids_pad = torch.tensor([
            [0, 0, 0, 5, 6, 7, 8, 9],
            [1, 2, 3, 4, 5, 6, 7, 8],
        ], dtype=torch.long)
        am_pad = torch.tensor([
            [0, 0, 0, 1, 1, 1, 1, 1],
            [1, 1, 1, 1, 1, 1, 1, 1],
        ], dtype=torch.long)
        # Verify last_valid_token_indices for both left-pad and right-pad
        self.assertEqual(last_valid_token_indices(am_pad).tolist(), [7, 7])
        am_rpad = torch.tensor([[1, 1, 1, 0, 0], [1, 1, 1, 1, 1]], dtype=torch.long)
        self.assertEqual(last_valid_token_indices(am_rpad).tolist(), [2, 4])

        # P1-1: capture_block_output_masked is strictly invariant to final norm_scale (50x -> 1x)
        out_s50 = capture_block_output_masked(tiny, tiny.block, ids_pad, am_pad, last_valid_only=True)
        with torch.no_grad():
            tiny.norm_scale.fill_(1.0)
        out_s1 = capture_block_output_masked(tiny, tiny.block, ids_pad, am_pad, last_valid_only=True)
        self.assertEqual(float(torch.max(torch.abs(out_s50 - out_s1)).item()), 0.0)

        # P1-2: masked left-padded RMS matches unpadded batch=1 RMS exactly (whereas unmasked diverges!)
        tiny_q = _TinyNormLM().eval()
        with torch.no_grad():
            tiny_q.load_state_dict(tiny.state_dict())
            tiny_q.block.weight.add_(0.05)

        base_masked = capture_block_output_masked(tiny, tiny.block, ids_pad, am_pad, last_valid_only=False)
        cur_masked = capture_block_output_masked(tiny_q, tiny_q.block, ids_pad, am_pad, last_valid_only=False)
        rms_masked = float(torch.sqrt(torch.mean((cur_masked - base_masked).to(torch.float64) ** 2)).item())

        # Reference unpadded batch=1 evaluation (no padding tokens exist!)
        b_s0 = capture_block_output_masked(tiny, tiny.block, ids_pad[0:1, 3:], torch.ones((1, 5), dtype=torch.long), last_valid_only=False)
        b_s1 = capture_block_output_masked(tiny, tiny.block, ids_pad[1:2, :], torch.ones((1, 8), dtype=torch.long), last_valid_only=False)
        c_s0 = capture_block_output_masked(tiny_q, tiny_q.block, ids_pad[0:1, 3:], torch.ones((1, 5), dtype=torch.long), last_valid_only=False)
        c_s1 = capture_block_output_masked(tiny_q, tiny_q.block, ids_pad[1:2, :], torch.ones((1, 8), dtype=torch.long), last_valid_only=False)
        rms_unpadded = float(torch.sqrt(torch.mean((torch.cat([c_s0, c_s1], dim=0) - torch.cat([b_s0, b_s1], dim=0)).to(torch.float64) ** 2)).item())
        self.assertLess(abs(rms_masked - rms_unpadded), 1e-6)

        # Confirm unmasked left-padding WOULD have diluted RMS
        b_raw = tiny.block(tiny.emb(ids_pad)).detach().reshape(-1, 16)
        c_raw = tiny_q.block(tiny_q.emb(ids_pad)).detach().reshape(-1, 16)
        rms_unmasked = float(torch.sqrt(torch.mean((c_raw - b_raw).to(torch.float64) ** 2)).item())
        self.assertGreater(abs(rms_unmasked - rms_unpadded), 1e-4)


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestPCWSCV21Cloud)
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
