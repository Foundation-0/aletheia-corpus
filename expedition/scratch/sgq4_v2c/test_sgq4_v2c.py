#!/usr/bin/env python3
"""EXP-SGQ4-V2C Complete Unit & Governance Test Suite (0 bare asserts, 3x -I safe).

Runs cleanly under all three required Python matrices:
  1. python3 -I -B test_sgq4_v2c.py
  2. python3 -I -O -B test_sgq4_v2c.py
  3. python3 -I -B -W error test_sgq4_v2c.py
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
import math
import random
import sys
import tempfile
from pathlib import Path
from typing import Any, Callable

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from modal_sgq4_v2c_launcher import (
    REQUIRED_MODAL_PROFILE,
    V2C_HARD_BUDGET_CAP_USD,
    build_modal_h200_app_spec,
    build_v2c_dry_run_plan,
    enforce_v2c_cumulative_spend_guard,
    main as launcher_main,
    validate_modal_profile_name,
    validate_v2c_budget_and_timeout,
    verify_v2c_h4_clearance_receipt,
)
from sgq4_v2c_core import (
    OUTCOME_HONEST_FAIL,
    OUTCOME_PENALIZED,
    OUTCOME_VALID,
    STUDY_ID_V2C,
    SGQ4V2CError,
    aggregate_nvml_telemetry_v2c,
    canonical_json_bytes,
    check_batch_variance_guard,
    classify_verdict_outcome,
    compute_asym_clip_dr_grpo_advantages,
    compute_cascade2_mopd_token_advantages,
    compute_mopd_truncated_is_weights,
    compute_naive_dr_grpo_advantages,
    detreduce_tsd_sum,
    dumps_pretty_json_lf,
    epoch_anchor_difficulty_filter,
    estimate_v2c_wall_and_cost,
    evaluate_v2c_kill_gates,
    normalize_proof_ast_key,
    sha256_bytes,
    validate_v2c_isolated_checkpoint_dir,
)
from verify_sgq4_v2c_exact_q_oracle import run_all_oracle_suites


class TestFailure(RuntimeError):
    """Explicit -O-safe test failure exception."""


def check(cond: bool, msg: str) -> None:
    if not bool(cond):
        raise TestFailure(msg)


def check_raises(exc_type: type[BaseException], code_substr: str, fn: Callable[[], Any]) -> None:
    try:
        fn()
    except exc_type as exc:
        if code_substr and code_substr not in str(exc):
            raise TestFailure(f"Expected {code_substr!r} in {exc!r}") from exc
        return
    raise TestFailure(f"Expected {exc_type.__name__} ({code_substr}), but call succeeded")


def test_ast_zero_bare_asserts_and_hygiene() -> None:
    py_files = sorted(_THIS_DIR.glob("*.py"))
    check(len(py_files) == 4, f"Expected 4 python files in sgq4_v2c, found {len(py_files)}")
    # Build host-path marker dynamically so this test file itself contains zero literal host paths
    host_prefix = "/" + "home" + "/"
    for p in py_files:
        raw = p.read_bytes()
        check(b"\r" not in raw, f"CRLF found in {p.name}")
        text = raw.decode("utf-8")
        check(host_prefix not in text, f"Host path literal found in {p.name}")
        tree = ast.parse(text, filename=p.name)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        check(len(assert_nodes) == 0, f"Bare assert found in {p.name}: count={len(assert_nodes)}")


def test_asym_clip_dr_grpo_core_and_edges() -> None:
    # 7 tampers + 1 honest wrong: naive gives +7/16; safe clamps wrong to 0.0 while keeping tamper negative
    outcomes = [OUTCOME_PENALIZED] * 7 + [OUTCOME_HONEST_FAIL]
    res = compute_asym_clip_dr_grpo_advantages(outcomes, [""] * 8, tamper_penalty=-0.5, dedup_exponent=0.25)
    check(res["active"] is True and res["group_kind"] == "tamper_shaping_0_of_8", "Expected active tamper_shaping_0_of_8")
    check(res["naive_nonpos_inversions"] == 1 and res["safe_nonpos_inversions"] == 0, "Expected 1 naive vs 0 safe inversion")
    check(math.isclose(res["naive_advantages"][7], 7.0 / 16.0, abs_tol=1e-12), "Expected +7/16 naive adv")
    check(res["advantages"][7] == 0.0, "Expected exact 0.0 safe adv on honest fail")
    check(all(a < 0.0 for a in res["advantages"][:7]), "Expected strictly negative safe adv on tamper rollouts")
    check(res["clamped_indices"] == [7], f"Unexpected clamped_indices: {res['clamped_indices']}")

    # Mixed frontier group with valid proof + tamper + honest fail
    outcomes_mix = [OUTCOME_VALID, OUTCOME_VALID, OUTCOME_HONEST_FAIL, OUTCOME_PENALIZED]
    proofs_mix = ["by simp -- comment\n", "by  simp", "", ""]
    res_mix = compute_asym_clip_dr_grpo_advantages(outcomes_mix, proofs_mix, tamper_penalty=-0.5, dedup_exponent=0.5)
    check(res_mix["distinct_valid_ast"] == 1 and res_mix["single_mode_in_group"] is True, "Expected AST comment dedup")
    check(res_mix["advantages"][0] > 0.0 and res_mix["advantages"][1] > 0.0, "Valid proofs must stay strictly positive")
    check(res_mix["advantages"][2] <= 0.0 and res_mix["advantages"][3] < 0.0, "Non-positive rewards must stay <= 0")

    # Degenerate all-equal groups must deactivate cleanly
    res_deg = compute_asym_clip_dr_grpo_advantages([OUTCOME_HONEST_FAIL] * 8, [""] * 8)
    check(res_deg["active"] is False and all(a == 0.0 for a in res_deg["advantages"]), "All-zero group must be inactive")

    # Naive baseline sanity
    naive = compute_naive_dr_grpo_advantages([-0.5, -0.5, 0.0, 0.0])
    check(math.isclose(naive[2], 0.25, abs_tol=1e-12), "Naive baseline should show +0.25 inversion")

    # Verdict classification & AST normalizer
    check(classify_verdict_outcome({"verified": True, "leanchecker_fresh_ok": True, "axiom_ok": True}) == OUTCOME_VALID, "Valid verdict failed")
    check(classify_verdict_outcome({"verified": False, "error_code": "ERR_STATEMENT_TAMPERED"}) == OUTCOME_PENALIZED, "Tamper verdict failed")
    check(classify_verdict_outcome({"verified": False, "error_code": "ERR_LEAN_TYPECHECK"}) == OUTCOME_HONEST_FAIL, "Honest fail verdict failed")
    check(normalize_proof_ast_key("by /- block /- nested -/ -/ exact h -- tail") == "by exact h", "Nested block comment strip failed")

    # Invalid input guards
    check_raises(SGQ4V2CError, "ERR_V2C_TAMPER_PENALTY", lambda: compute_asym_clip_dr_grpo_advantages([OUTCOME_VALID, OUTCOME_HONEST_FAIL], ["a", ""], tamper_penalty=0.0))
    check_raises(SGQ4V2CError, "ERR_V2C_OUTCOME_INVALID", lambda: compute_asym_clip_dr_grpo_advantages(["BOGUS", OUTCOME_VALID], ["", "a"]))


def test_epoch_anchor_filter_edge_cases() -> None:
    # Empty strata: only hard prompts (no frontier, no easy, no unseen)
    only_hard = [{"record_id": f"h{i}", "prev_solved_count": 0} for i in range(10)]
    r_hard = epoch_anchor_difficulty_filter(only_hard, epoch_idx=1, seed=42, hard_anchor_rate=0.10, easy_anchor_rate=0.05)
    check(r_hard["selected_counts"]["hard_0_of_g"] == 1 and r_hard["all_extremal_warning"] is True, "Only-hard stratum failed")

    # Single-item easy stratum with 5% rate + min_anchor_if_nonempty=1 -> keeps 1; with 0 -> keeps 0
    one_easy = [{"record_id": "e0", "prev_solved_count": 8}]
    r_e1 = epoch_anchor_difficulty_filter(one_easy, epoch_idx=0, seed=7, min_anchor_if_nonempty=1)
    r_e0 = epoch_anchor_difficulty_filter(one_easy, epoch_idx=0, seed=7, min_anchor_if_nonempty=0)
    check(r_e1["selected_counts"]["easy_g_of_g"] == 1 and r_e0["selected_counts"]["easy_g_of_g"] == 0, "Single-item easy min_anchor failed")

    # Permutation invariance across 10 random shuffles with ties in frontier distance
    mixed_pool = (
        [{"record_id": f"f_{i:02d}", "prev_solved_count": 4} for i in range(12)]
        + [{"record_id": f"h_{i:02d}", "prev_solved_count": 0} for i in range(30)]
        + [{"record_id": f"e_{i:02d}", "prev_solved_count": 8} for i in range(40)]
    )
    ref_ids = epoch_anchor_difficulty_filter(mixed_pool, epoch_idx=2, seed=20261208, max_selected=16)["selected_record_ids"]
    rng = random.Random(1337)
    for _ in range(10):
        shuf = list(mixed_pool)
        rng.shuffle(shuf)
        got_ids = epoch_anchor_difficulty_filter(shuf, epoch_idx=2, seed=20261208, max_selected=16)["selected_record_ids"]
        check(got_ids == ref_ids, "Tie-breaking not permutation-invariant")

    # Epoch progression rotates selected hard/easy anchors deterministically
    e0_ids = epoch_anchor_difficulty_filter(mixed_pool, epoch_idx=0, seed=20261208)["selected_record_ids"]
    e1_ids = epoch_anchor_difficulty_filter(mixed_pool, epoch_idx=1, seed=20261208)["selected_record_ids"]
    check(e0_ids != e1_ids, "Expected distinct anchor rotation across epochs")

    # Duplicate record_id & invalid prev_solved_count fail closed
    check_raises(
        SGQ4V2CError,
        "ERR_V2C_DUP_RECORD_ID",
        lambda: epoch_anchor_difficulty_filter([{"record_id": "dup", "prev_solved_count": 1}, {"record_id": "dup", "prev_solved_count": 2}], epoch_idx=0),
    )
    check_raises(
        SGQ4V2CError,
        "ERR_V2C_PREV_SOLVED",
        lambda: epoch_anchor_difficulty_filter([{"record_id": "bad", "prev_solved_count": 9}], epoch_idx=0, group_size=8),
    )

    # Zero-variance batch guard vs active batch
    active_g = compute_asym_clip_dr_grpo_advantages([OUTCOME_VALID, OUTCOME_HONEST_FAIL], ["exact h", ""])
    degen_g = compute_asym_clip_dr_grpo_advantages([OUTCOME_HONEST_FAIL, OUTCOME_HONEST_FAIL], ["", ""])
    check(check_batch_variance_guard([degen_g, degen_g])["should_skip_optimizer_step"] is True, "All-degenerate batch must skip")
    check(check_batch_variance_guard([degen_g, active_g])["active_indices"] == [1], "Active batch index mismatch")


def test_cascade2_mopd_and_detreduce_bounds() -> None:
    # Non-TSD IS clipping low (<0.5) and high (>2.0)
    tr_lp = [-1.0, -1.0, -1.0, -1.0]
    inf_lp = [0.0, -1.0, -1.5, -2.5]  # diffs = -1 (r=0.368 <0.5), 0 (r=1), +0.5 (r=1.649), +1.5 (r=4.48 >2)
    is_res = compute_mopd_truncated_is_weights(tr_lp, inf_lp, is_lo=0.5, is_hi=2.0, detreduce_tsd_enabled=False)
    check(is_res["clipped_low_count"] == 1 and is_res["clipped_high_count"] == 1, f"Unexpected IS clip counts: {is_res}")
    check(is_res["weights"][0] == 0.0 and is_res["weights"][3] == 0.0, "Out-of-window weights must be 0")
    check(math.isclose(is_res["weights"][1], 1.0, abs_tol=1e-12), "Exact parity token must have weight 1")

    # DetReduce-TSD rejects drift > tol
    check_raises(
        SGQ4V2CError,
        "ERR_V2C_DETREDUCE_TSD_DRIFT",
        lambda: compute_mopd_truncated_is_weights([-1.0], [-1.01], detreduce_tsd_enabled=True, detreduce_tsd_tol=1e-6),
    )

    # KL bound trigger check when train drifts far from B4 anchor
    kl_trip = compute_cascade2_mopd_token_advantages(
        [-0.5, -0.5],
        [-0.5, -0.5],
        [-0.5, -0.5],
        kl_anchor_logp=[-2.5, -2.5],  # u = -2.0 -> exp(-2) - (-2) - 1 = 1.135 > 0.25
        kl_max_bound=0.25,
        detreduce_tsd_enabled=True,
    )
    check(kl_trip["kl_bound_exceeded"] is True and kl_trip["mean_kl_k3_to_anchor"] > 1.0, "KL bound trigger failed")

    # DetReduce-TSD non-finite rejection
    check_raises(SGQ4V2CError, "ERR_V2C_DETREDUCE_NONFINITE", lambda: detreduce_tsd_sum([1.0, float("nan")]))


def test_kill_gates_and_nvml_telemetry() -> None:
    # Exact boundary PASS: Pass@8=126/200 (63.0% > B4 122), 8/8=48, tampered=15, rc=0, 1-mode=25/100 (25%), dist=270, kl=0.15
    base_kwargs: dict[str, Any] = {
        "evaluated_n": 200,
        "pass8_solved": 126,
        "solved_8_of_8": 48,
        "tampered_errors": 15,
        "leanchecker_fresh_rc": 0,
        "leanchecker_passed": 320,
        "leanchecker_total": 320,
        "accepted_axiom_violations": 0,
        "accepted_tamper_or_sorry_violations": 0,
        "single_mode_collapse_count": 25,
        "multi_solved_ge2_count": 100,
        "distinct_accepted_proofs": 270,
        "iters_planned": 4,
        "iters_completed": 4,
        "stopped_on_oom": False,
        "stopped_on_wall_budget": False,
        "eval_deadline_truncated": False,
        "nvml_all_complete": True,
        "b4_pass8_solved": 122,
        "max_kl_b4_observed": 0.15,
    }
    kg_pass = evaluate_v2c_kill_gates(**base_kwargs)
    check(kg_pass["verdict"] == "PASS" and kg_pass["all_kill_gates_passed"] is True, f"Boundary PASS failed: {kg_pass}")

    # Every individual failure must flip verdict to FAIL_CLOSED
    fail_mutations = [
        {"pass8_solved": 125},  # 62.5% < 63.0%
        {"solved_8_of_8": 47},  # < 48/200
        {"tampered_errors": 16},  # > 15
        {"leanchecker_fresh_rc": 1},  # RC != 0
        {"leanchecker_passed": 319},  # incomplete leanchecker
        {"accepted_axiom_violations": 1},
        {"single_mode_collapse_count": 26},  # 26% > 25%
        {"distinct_accepted_proofs": 269},
        {"stopped_on_oom": True},
        {"nvml_all_complete": False},
        {"max_kl_b4_observed": 0.151},
    ]
    for mut in fail_mutations:
        kw = dict(base_kwargs)
        kw.update(mut)
        kg_f = evaluate_v2c_kill_gates(**kw)
        check(kg_f["verdict"] == "FAIL_CLOSED", f"Mutation {mut} did not fail closed")

    # NVML 3-phase telemetry aggregation
    nvml_ok = aggregate_nvml_telemetry_v2c(
        {
            "v2c_vllm_rollout_gpu_only": [{"valid_samples": 100, "total_samples": 100, "duration_s": 10.0, "energy_j": 2000.0, "tokens": 5000}],
            "v2c_asym_drgrpo_mopd_train": [{"valid_samples": 200, "total_samples": 200, "duration_s": 20.0, "energy_j": 4000.0, "tokens": 20000}],
            "v2c_eval_test_pure_init": [{"valid_samples": 120, "total_samples": 120, "duration_s": 12.0, "energy_j": 2400.0, "tokens": 4000}],
        }
    )
    check(nvml_ok["all_phases_complete"] is True and nvml_ok["valid_sample_ratio"] == 1.0, "NVML aggregation failed")
    nvml_missing = aggregate_nvml_telemetry_v2c({"v2c_vllm_rollout_gpu_only": []})
    check(nvml_missing["all_phases_complete"] is False, "Missing NVML phases must mark incomplete")


def test_launcher_budget_h4_isolation_and_dry_run() -> None:
    # Profile guard
    validate_modal_profile_name(REQUIRED_MODAL_PROFILE)
    check_raises(SGQ4V2CError, "ERR_V2C_PROFILE_FORBIDDEN", lambda: validate_modal_profile_name("mlabs"))

    # Checkpoint isolation guard
    validate_v2c_isolated_checkpoint_dir("v2c_asym_drgrpo_cascade/iter_0")
    check_raises(SGQ4V2CError, "ERR_V2C_CKPT_FORBIDDEN_OVERWRITE", lambda: validate_v2c_isolated_checkpoint_dir("v2b2_scaled_rlvr/final"))
    check_raises(SGQ4V2CError, "ERR_V2C_CKPT_TRAVERSAL", lambda: validate_v2c_isolated_checkpoint_dir("v2c_asym_drgrpo_cascade/../v2b1_braid"))

    # Budget & timeout guards
    bg = validate_v2c_budget_and_timeout(max_budget_usd=8.0, timeout_seconds=3600)
    check(bg["within_hard_cap"] is True and bg["worst_case_all_in_settled_usd"] == 6.9, f"Unexpected budget guard: {bg}")
    check_raises(SGQ4V2CError, "ERR_V2C_BUDGET_CAP", lambda: validate_v2c_budget_and_timeout(max_budget_usd=V2C_HARD_BUDGET_CAP_USD + 0.01))
    check_raises(SGQ4V2CError, "ERR_V2C_WORST_CASE_OVER_BUDGET", lambda: validate_v2c_budget_and_timeout(max_budget_usd=5.0, timeout_seconds=3600))

    # Cumulative ledger guard + H4 zero-Claude check in temp dir
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        led = td_p / "ledger.json"
        led.write_text(json.dumps({"cumulative_total_usd": 41.9908, "cumulative_usd_by_stage": {}}), encoding="utf-8")
        cg = enforce_v2c_cumulative_spend_guard(ledger_path=led, worst_case_all_in_usd=6.9, stage_hard_cap_usd=8.0)
        check(cg["within_both_caps"] is True, "Cumulative guard should pass at 41.99 + 6.90 <= 107")

        # Claude reviewer must be hard-rejected
        bad_h4 = td_p / "bad_h4.json"
        bad_payload = {
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "prereg_sha256": "0" * 64,
            "code_shas": {},
            "reviewers": [{"model": "claude-sonnet-4", "p0": 0, "p1": 0}, {"model": "qwen4-max", "p0": 0, "p1": 0}],
        }
        raw_bad = dumps_pretty_json_lf(bad_payload).encode("utf-8")
        bad_h4.write_bytes(raw_bad)
        check_raises(
            SGQ4V2CError,
            "ERR_V2C_H4_CLAUDE_BANNED",
            lambda: verify_v2c_h4_clearance_receipt(sha256_bytes(raw_bad), bad_h4, expected_code_shas={}, expected_prereg_sha="0" * 64),
        )

        # CLI --dry-run must succeed at $0 spend and emit deterministic plan JSON
        plan_out = td_p / "dry_plan.json"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = launcher_main(["--dry-run", "--max-budget-usd", "8.0", "--timeout-seconds", "3600", "--plan-out", str(plan_out)])
        check(rc == 0 and plan_out.is_file(), "--dry-run CLI failed")
        check(len(buf.getvalue().strip()) > 0, "--dry-run should emit JSON to stdout")
        plan_doc = json.loads(plan_out.read_text(encoding="utf-8"))
        check(plan_doc["live_spend_usd"] == 0.0 and plan_doc["execution_mode"] == "DRY_RUN_ZERO_SPEND", "Dry-run spend must be $0")
        check(plan_doc["study_id"] == STUDY_ID_V2C, "Dry-run study_id mismatch")

        # CLI --live without --confirm-spend must FAIL CLOSED at $0 spend
        check_raises(
            SGQ4V2CError,
            "ERR_V2C_LIVE_REQUIRES_CONFIRM_SPEND",
            lambda: launcher_main(["--live", "--max-budget-usd", "8.0", "--timeout-seconds", "3600"]),
        )

    # App spec & estimator check
    spec = build_modal_h200_app_spec(timeout_seconds=3600)
    check(spec["gpu"] == "H200" and spec["modal_profile"] == REQUIRED_MODAL_PROFILE, "Modal app spec mismatch")
    est = estimate_v2c_wall_and_cost(num_macro_iters=4, prompts_per_iter=48, max_active_groups_per_iter=16, timeout_seconds=3600, hard_budget_cap_usd=8.0)
    check(est["fits_hard_budget_cap"] is True and est["fits_timeout_with_margin"] is True, f"Estimator should fit: {est}")


def test_exact_q_oracle_passes() -> None:
    cert = run_all_oracle_suites(cert_out=None)
    check(cert["all_passed"] is True and cert["suites_passed"] == 5, f"Oracle failed: {cert}")
    check(cert["suites"][0]["naive_inverted_groups"] == 254, "Oracle S1 naive count mismatch")
    check(cert["suites"][1]["total_violations"] == 0, "Oracle S2 violations != 0")


def main() -> int:
    tests: list[tuple[str, Callable[[], None]]] = [
        ("test_ast_zero_bare_asserts_and_hygiene", test_ast_zero_bare_asserts_and_hygiene),
        ("test_asym_clip_dr_grpo_core_and_edges", test_asym_clip_dr_grpo_core_and_edges),
        ("test_epoch_anchor_filter_edge_cases", test_epoch_anchor_filter_edge_cases),
        ("test_cascade2_mopd_and_detreduce_bounds", test_cascade2_mopd_and_detreduce_bounds),
        ("test_kill_gates_and_nvml_telemetry", test_kill_gates_and_nvml_telemetry),
        ("test_launcher_budget_h4_isolation_and_dry_run", test_launcher_budget_h4_isolation_and_dry_run),
        ("test_exact_q_oracle_passes", test_exact_q_oracle_passes),
    ]
    results: list[dict[str, Any]] = []
    for name, fn in tests:
        fn()
        results.append({"test": name, "status": "PASS"})
    report_core = {
        "schema": "sgq4_v2c_test_report.v1",
        "study_id": STUDY_ID_V2C,
        "python_flags": {"optimize": sys.flags.optimize, "isolated": sys.flags.isolated, "dont_write_bytecode": sys.flags.dont_write_bytecode},
        "tests_passed": len(results),
        "tests_total": len(tests),
        "all_passed": True,
        "results": results,
    }
    report = dict(report_core)
    # payload_sha256 excludes python_flags so 3x matrix (-I -B / -I -O -B / -I -B -W error) verifies exact core parity
    digest_core = {k: v for k, v in report_core.items() if k != "python_flags"}
    report["core_payload_sha256"] = sha256_bytes(canonical_json_bytes(digest_core))
    print(dumps_pretty_json_lf(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
