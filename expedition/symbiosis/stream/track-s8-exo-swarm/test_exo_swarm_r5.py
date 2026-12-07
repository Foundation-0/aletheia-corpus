#!/usr/bin/env python3
"""Assertion-free R5 mutation, AST conjunct & known-answer test suite for Track S8 (AUDIT-105R).

Zero bare `assert` statements; runs clean under `-I -B`, `-I -O -B`, and `-I -B -W error`.
Exercises every guard, every boolean sub-clause, exact violation codes (preventing masking),
live mini-intake parsing & digest verification, and adversarial bypass probes (including
EXO105-BYPASS-01..03) across `exo_swarm_oracle.py` and `exo_swarm_audit.py`.
"""
from __future__ import annotations

import copy
import hashlib
import io
import json
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.append(str(HERE))

import exo_swarm_audit as audit  # noqa: E402
import exo_swarm_oracle as oracle  # noqa: E402

DIGEST_A = hashlib.sha256(b"exo-swarm-test-artifact-a").hexdigest()
DIGEST_B = hashlib.sha256(b"exo-swarm-test-artifact-b").hexdigest()
DIGEST_C = hashlib.sha256(b"exo-swarm-test-artifact-c").hexdigest()
DIGEST_D = hashlib.sha256(b"exo-swarm-test-artifact-d").hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def require_raises(exc_type: type[BaseException], fn: Any, msg: str, substr: str | None = None) -> None:
    try:
        fn()
    except exc_type as exc:
        if substr is not None and substr not in str(exc):
            raise RuntimeError(f"WRONG_ERROR_MSG({msg}): expected {substr!r} in {str(exc)!r}") from exc
        return
    raise RuntimeError(f"EXPECTED_{exc_type.__name__}_NOT_RAISED: {msg}")


def _base_concurrency_spec() -> dict[str, Any]:
    return {
        "plan_id": "plan-01",
        "max_retries": 1,
        "host_grants": {"lead": ["route", "read"], "w1": ["read", "run_tests"]},
        "actor_tiers": {"lead": "standard", "w1": "fast"},
        "tasks": ["t1", "t2"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 1},
            {"op": "ack", "task_id": "t1", "actor": "w1", "epoch": 1},
            {"op": "dispatch", "task_id": "t1", "actor": "w1", "epoch": 1},
            {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"], "route_tier": "fast"},
            {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": DIGEST_A},
            {"op": "claim_complete", "task_id": "t1", "actor": "w1"},
        ],
    }


def _base_two_zone_spec() -> dict[str, Any]:
    env = {
        "schema": oracle.AIRLOCK_ENVELOPE_SCHEMA,
        "envelope_id": "env-001",
        "claim_ledger": {
            "claim_id": "c-001",
            "finite_outcome_grammar": ["PASS", "FAIL"],
            "falsifier_predicate": "x > 0",
            "novelty_default": "N0",
            "linguistic_ceiling": "E2_SEALED_PASS",
        },
        "pinned_inputs": {
            "files": [{"id": "d1", "sha256": DIGEST_A, "bytes": 10}],
            "seeds": [42, 43],
        },
        "artifact_bundle": [
            {"relpath": "src/a.py", "sha256": DIGEST_B, "role": "code"},
            {"relpath": "tests/t.py", "sha256": DIGEST_C, "role": "test"},
        ],
    }
    env_sha = oracle.canonical_sha256(env)
    return {
        "zone_a": {
            "mode": "socratic",
            "conductor": None,
            "participants": ["p1", "p2"],
            "round_robin_enforced": False,
            "silent_turns_allowed": True,
            "silent_turns_observed": 1,
            "distinct_hypotheses_count": 2,
            "output_tag": "UNVERIFIED_HYPOTHESIS",
            "agreement_counted_as_evidence": False,
        },
        "airlock_envelope": env,
        "zone_b": {
            "channel_mode": "private_c02",
            "verifier_seat": "v1",
            "read_scope": ["env-001"],
            "blocked_channels": sorted(oracle.ZONE_B_REQUIRED_BLOCKED_CHANNELS),
            "can_read_zone_a_board": False,
            "can_approve_own_changes": False,
            "write_scopes": [],
        },
        "verdict_packet": {
            "schema": oracle.AIRLOCK_VERDICT_SCHEMA,
            "envelope_id": "env-001",
            "envelope_sha256": env_sha,
            "verifier_seat": "v1",
            "part_e_verdict": "VERIFIED",
            "part_i_grade": "E2_SEALED_PASS",
            "outcome_matched": "PASS",
            "r5_killed": 10,
            "r5_total": 10,
            "counterexample": None,
        },
    }


def test_primitives_and_hygiene() -> None:
    require(oracle.is_strict_int(5), "int 5")
    require(not oracle.is_strict_int(True), "bool rejected")
    require(not oracle.is_strict_int("5"), "str rejected")

    require(oracle.is_nonempty_str("x"), "nonempty str")
    require(not oracle.is_nonempty_str("   "), "blank str rejected")
    require(not oracle.is_nonempty_str(123), "non-str rejected")

    require(oracle.is_hex64(DIGEST_A), "valid hex64")
    require(not oracle.is_hex64("0" * 64), "null all-zero hex64 rejected")
    require(not oracle.is_hex64("a" * 64), "uniform-hex placeholder rejected")
    require(not oracle.is_hex64(DIGEST_A.upper()), "uppercase hex64 rejected")
    require(not oracle.is_hex64(DIGEST_A[:63]), "short hex64 rejected")
    require(not oracle.is_hex64(123), "int hex64 rejected")

    require(oracle.is_valid_id("abc-1_2.3:4"), "valid id")
    require(not oracle.is_valid_id("bad id!"), "bad chars id rejected")
    require(not oracle.is_valid_id(""), "empty id rejected")
    require(not oracle.is_valid_id(123), "int id rejected")

    require(oracle.is_valid_capability("run_tests"), "valid capability")
    require(not oracle.is_valid_capability("READ"), "uppercase capability rejected")
    require(not oracle.is_valid_capability(" read "), "padded capability rejected")
    require(not oracle.is_valid_capability(123), "int capability rejected")

    require(oracle.has_control_char("a\x00b"), "NUL control char")
    require(oracle.has_control_char("a\x7fb"), "DEL control char")
    require(not oracle.has_control_char("a b~"), "printable ascii clean")

    require(oracle._in_str_set("transient", oracle.ALLOWED_FAILURE_CLASSES), "valid str in set")
    require(not oracle._in_str_set(["transient"], oracle.ALLOWED_FAILURE_CLASSES), "unhashable list fails closed")
    require(not oracle._in_str_set("bogus", oracle.ALLOWED_FAILURE_CLASSES), "unknown str fails")

    require(oracle.is_safe_relpath("a/b.py"), "valid relpath")
    for bad in ("", "  ", "/abs/a.py", "a\\b.py", "a\x00b", "../a.py", "a/../b", "./a", "a//b", "a/b/", "a b.py", 123):
        require(not oracle.is_safe_relpath(bad), f"unsafe relpath rejected: {bad!r}")

    flt = json.loads("1.25")
    require(oracle.contains_float(flt), "scalar float detected")
    require(oracle.contains_float({"a": [1, {"b": flt}]}), "nested float value detected")
    require(oracle.contains_float({flt: 1}), "float key detected")
    require(oracle.contains_float((1, flt)), "tuple float detected")
    require(oracle.contains_float(complex(1, 2)), "complex rejected")
    require(oracle.contains_float({1, 2}), "set rejected")
    require(oracle.contains_float(frozenset({1})), "frozenset rejected")
    require(oracle.contains_float(b"raw"), "bytes rejected")
    require(not oracle.contains_float({"a": [1, "x", True, None]}), "clean obj has no float")
    require_raises(
        ValueError,
        lambda: oracle.canonical_json_bytes({"x": flt}),
        "canonical rejects float",
        "FLOAT_FORBIDDEN_IN_CANONICAL_JSON",
    )

    require(oracle.fraction_str(2, 4) == "1/2", "fraction_str reduces")
    require_raises(ValueError, lambda: oracle.fraction_str(True, 2), "fraction_str bool num", "INVALID_FRACTION_INPUT")
    require_raises(ValueError, lambda: oracle.fraction_str(1, True), "fraction_str bool den", "INVALID_FRACTION_INPUT")
    require_raises(ValueError, lambda: oracle.fraction_str(1, 0), "fraction_str zero den", "INVALID_FRACTION_INPUT")
    require_raises(ValueError, lambda: oracle.fraction_str(1, -1), "fraction_str neg den", "INVALID_FRACTION_INPUT")

    ts = {"holder": "w1", "epoch": 1}
    require(oracle._fence_matches(ts, "w1", 1), "fence matches exact")
    require(not oracle._fence_matches(ts, "lead", 1), "fence rejects wrong actor")
    require(not oracle._fence_matches(ts, "w1", True), "fence rejects bool epoch")
    require(not oracle._fence_matches(ts, "w1", 2), "fence rejects wrong epoch")


def test_supervision_decide_exhaustive() -> None:
    d_retry = oracle.decide_supervision_retry(
        task_state="failed", failure_class="transient", effect_class="not_dispatched",
        attempt_number=1, max_retries=1, stop_requested=False,
    )
    require(d_retry == {"action": "retry", "reason": "transient_pre_dispatch_failure", "reconcile": False}, "retry")

    d_max10 = oracle.decide_supervision_retry(
        task_state="failed", failure_class="transient", effect_class="not_dispatched",
        attempt_number=10, max_retries=10, stop_requested=False,
    )
    require(d_max10["action"] == "retry", "max_retries=10 boundary passes")

    d_exhaust = oracle.decide_supervision_retry(
        task_state="failed", failure_class="transient", effect_class="not_dispatched",
        attempt_number=2, max_retries=1, stop_requested=False,
    )
    require(d_exhaust == {"action": "final", "reason": "retry_budget_exhausted", "reconcile": False}, "exhausted")

    d_stop = oracle.decide_supervision_retry(
        task_state="failed", failure_class="transient", effect_class="external",
        attempt_number=1, max_retries=2, stop_requested=True,
    )
    require(d_stop == {"action": "final", "reason": "cancelled", "reconcile": True}, "stop_requested final+reconcile")

    for st in ("stopped", "cancelled"):
        d_st = oracle.decide_supervision_retry(
            task_state=st, failure_class="transient", effect_class="not_dispatched",
            attempt_number=1, max_retries=2, stop_requested=False,
        )
        require(d_st == {"action": "final", "reason": "cancelled", "reconcile": False}, f"state={st} final")

    for fc in ("cancelled", "denied", "spend_limit", "permanent"):
        d_fc = oracle.decide_supervision_retry(
            task_state="failed", failure_class=fc, effect_class="unknown",
            attempt_number=1, max_retries=2, stop_requested=False,
        )
        require(d_fc == {"action": "final", "reason": fc, "reconcile": True}, f"failure_class={fc} final")

    d_comp = oracle.decide_supervision_retry(
        task_state="completed", failure_class="unknown", effect_class="external",
        attempt_number=1, max_retries=2, stop_requested=False,
    )
    require(d_comp == {"action": "final", "reason": "completed", "reconcile": False}, "completed final")

    d_run = oracle.decide_supervision_retry(
        task_state="running", failure_class="transient", effect_class="not_dispatched",
        attempt_number=1, max_retries=2, stop_requested=False,
    )
    require(d_run == {"action": "reconcile", "reason": "not_settled_failure", "reconcile": True}, "running reconciles")

    d_ext = oracle.decide_supervision_retry(
        task_state="failed", failure_class="transient", effect_class="external",
        attempt_number=1, max_retries=2, stop_requested=False,
    )
    require(d_ext == {"action": "reconcile", "reason": "effects_require_reconciliation", "reconcile": True}, "ext")

    d_unk = oracle.decide_supervision_retry(
        task_state="failed", failure_class="unknown", effect_class="not_dispatched",
        attempt_number=1, max_retries=2, stop_requested=False,
    )
    require(d_unk == {"action": "reconcile", "reason": "failure_requires_classification", "reconcile": True}, "unk")

    # Input validation guards with exact error tags
    bad_calls = [
        ({"task_state": 1}, "INVALID_TASK_STATE"),
        ({"failure_class": "bogus"}, "INVALID_FAILURE_CLASS"),
        ({"effect_class": "bogus"}, "INVALID_EFFECT_CLASS"),
        ({"attempt_number": 0}, "INVALID_ATTEMPT_NUMBER"),
        ({"attempt_number": True}, "INVALID_ATTEMPT_NUMBER"),
        ({"max_retries": -1}, "INVALID_MAX_RETRIES"),
        ({"max_retries": 11}, "INVALID_MAX_RETRIES"),
        ({"max_retries": True}, "INVALID_MAX_RETRIES"),
        ({"stop_requested": 1}, "INVALID_STOP_REQUESTED"),
    ]
    base_kw: dict[str, Any] = {
        "task_state": "failed",
        "failure_class": "transient",
        "effect_class": "not_dispatched",
        "attempt_number": 1,
        "max_retries": 0,
        "stop_requested": False,
    }
    for override, err_tag in bad_calls:
        kw = dict(base_kw, **override)
        require_raises(ValueError, lambda kw=kw: oracle.decide_supervision_retry(**kw), f"decide {override}", err_tag)


def test_concurrency_certifier_all_guards() -> None:
    good = _base_concurrency_spec()
    res = oracle.certify_exo_concurrency_trace(good)
    require(res["passed"] and res["violation_count"] == 0, f"baseline trace must pass: {res}")

    # Boundary max_retries=0 and max_retries=10 pass
    for mr in (0, 10):
        s_mr = copy.deepcopy(good)
        s_mr["max_retries"] = mr
        require(oracle.certify_exo_concurrency_trace(s_mr)["passed"], f"max_retries={mr} passes")

    # Valid retry lifecycle: reserve(1) -> fail(1) -> retry -> reserve(2) -> dispatch(2) -> complete(2)
    s_retry_ok = copy.deepcopy(good)
    s_retry_ok["max_retries"] = 1
    s_retry_ok["events"] = [
        {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 1},
        {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1},
        {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"},
        {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 2},
        {"op": "dispatch", "task_id": "t1", "actor": "w1", "epoch": 2},
        {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 2, "artifact_sha256": DIGEST_C},
        {"op": "claim_complete", "task_id": "t1", "actor": "w1"},
    ]
    r_rok = oracle.certify_exo_concurrency_trace(s_retry_ok)
    require(r_rok["passed"] and r_rok["task_final_states"]["t1"] == "completed", f"valid retry lifecycle: {r_rok}")

    # Exhausted retry budget rejected cleanly (max_retries=1 -> 2nd retry fails)
    s_retry_ex = copy.deepcopy(good)
    s_retry_ex["max_retries"] = 1
    s_retry_ex["events"] = [
        {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 1},
        {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1},
        {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"},
        {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 2},
        {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 2},
        {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"},
    ]
    r_rex = oracle.certify_exo_concurrency_trace(s_retry_ex)
    require(r_rex["violations"] == ["EV5:I2_ILLEGAL_RETRY:t1:retry_budget_exhausted"], f"retry exhaust: {r_rex}")

    # Top-level structure & float rejection (exact violation codes!)
    require(oracle.certify_exo_concurrency_trace("bad")["violations"] == ["INVALID_SPEC_OR_FLOAT_PRESENT"], "non-dict")
    s_flt = copy.deepcopy(good)
    s_flt["max_retries"] = json.loads("0.5")
    require(oracle.certify_exo_concurrency_trace(s_flt)["violations"] == ["INVALID_SPEC_OR_FLOAT_PRESENT"], "float")
    s_key = copy.deepcopy(good)
    s_key["extra"] = 1
    require(oracle.certify_exo_concurrency_trace(s_key)["violations"] == ["UNEXPECTED_SPEC_KEYS"], "extra key")

    # Individual header validation guards (exact violation codes, non-empty wrong types!)
    header_cases = [
        ("plan_id", "", ["INVALID_PLAN_ID"]),
        ("plan_id", "bad id!", ["INVALID_PLAN_ID"]),
        ("max_retries", -1, ["INVALID_MAX_RETRIES"]),
        ("max_retries", 11, ["INVALID_MAX_RETRIES"]),
        ("max_retries", True, ["INVALID_MAX_RETRIES"]),
        ("host_grants", {}, ["INVALID_HOST_GRANTS"]),
        ("host_grants", ["x"], ["INVALID_HOST_GRANTS"]),
        ("actor_tiers", {}, ["INVALID_ACTOR_TIERS"]),
        ("actor_tiers", ["x"], ["INVALID_ACTOR_TIERS"]),
        ("tasks", [], ["INVALID_TASKS"]),
        ("tasks", "t1", ["INVALID_TASKS"]),
        ("events", [], ["INVALID_EVENTS"]),
        ("events", "e1", ["INVALID_EVENTS"]),
    ]
    for field, bad_val, exp_v in header_cases:
        s = copy.deepcopy(good)
        s[field] = bad_val
        r = oracle.certify_exo_concurrency_trace(s)
        require(r["violations"] == exp_v, f"header {field}={bad_val!r}: got {r['violations']}")

    # Grant, tier & task validation guards (exact violation codes, including EXO105-BYPASS-01!)
    s_ge1 = copy.deepcopy(good); s_ge1["host_grants"]["bad actor!"] = ["read"]
    require(oracle.certify_exo_concurrency_trace(s_ge1)["violations"] == ["INVALID_GRANT_ENTRY"], "bad actor name")
    s_ge2 = copy.deepcopy(good); s_ge2["host_grants"]["w1"] = "read"
    require(oracle.certify_exo_concurrency_trace(s_ge2)["violations"] == ["INVALID_GRANT_ENTRY", "INVALID_ACTOR_TIER:w1"], "non-list caps")
    s_ge3 = copy.deepcopy(good); s_ge3["host_grants"]["w1"] = ["read", "run_tests", 123]
    require(oracle.certify_exo_concurrency_trace(s_ge3)["violations"] == ["INVALID_GRANT_CAPABILITY", "INVALID_ACTOR_TIER:w1"], "non-str cap")
    s_ge4 = copy.deepcopy(good); s_ge4["host_grants"]["w1"] = ["read", "run_tests", "approve"]
    require(oracle.certify_exo_concurrency_trace(s_ge4)["violations"] == ["I4_HOST_GRANT_CONTAINS_ELEVATION_CAP:w1"], "elev cap")
    s_ge5 = copy.deepcopy(good); s_ge5["host_grants"]["w1"] = ["read", "run_tests", " APPROVE "]
    require(oracle.certify_exo_concurrency_trace(s_ge5)["violations"] == ["I4_HOST_GRANT_CONTAINS_ELEVATION_CAP:w1"], "case/ws elev cap")
    s_ge6 = copy.deepcopy(good); s_ge6["host_grants"]["w1"] = ["read", "READ"]
    require(oracle.certify_exo_concurrency_trace(s_ge6)["violations"] == ["INVALID_GRANT_CAPABILITY", "INVALID_ACTOR_TIER:w1"], "non-canonical cap")
    s_t1 = copy.deepcopy(good); s_t1["actor_tiers"]["ghost"] = "fast"
    require(oracle.certify_exo_concurrency_trace(s_t1)["violations"] == ["INVALID_ACTOR_TIER:ghost"], "ghost tier")
    s_t2 = copy.deepcopy(good); s_t2["actor_tiers"]["w1"] = "ultra"
    require(oracle.certify_exo_concurrency_trace(s_t2)["violations"] == ["INVALID_ACTOR_TIER:w1", "MISSING_ACTOR_TIER:w1"], "bad tier")
    s_t3 = copy.deepcopy(good); del s_t3["actor_tiers"]["w1"]
    require(oracle.certify_exo_concurrency_trace(s_t3)["violations"] == ["MISSING_ACTOR_TIER:w1"], "missing actor tier")
    s_dup = copy.deepcopy(good); s_dup["tasks"] = ["t1", "t1"]
    require(oracle.certify_exo_concurrency_trace(s_dup)["violations"] == ["INVALID_OR_DUPLICATE_TASK:t1"], "dup task")
    s_bt = copy.deepcopy(good); s_bt["tasks"] = ["bad task!"]
    require(oracle.certify_exo_concurrency_trace(s_bt)["violations"] == ["INVALID_OR_DUPLICATE_TASK:bad task!"], "bad task")

    # Event-level exact violation probes (including EXO105-BYPASS-01, 02a, 02b, 03!)
    res_ev = {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 1}
    disp_ev = {"op": "dispatch", "task_id": "t1", "actor": "w1", "epoch": 1}
    complete_seq = [
        res_ev,
        disp_ev,
        {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": DIGEST_A},
    ]
    bad_event_cases: list[tuple[list[Any], list[str]]] = [
        (["not_a_dict"], ["EV0:NOT_A_DICT"]),
        ([{"op": "mystery", "task_id": "t1", "actor": "w1"}], ["EV0:UNKNOWN_OP"]),
        ([{"op": ["reserve"]}], ["EV0:UNKNOWN_OP"]),
        ([{"op": "stop_plan", "smuggled": 1}], ["EV0:UNEXPECTED_EVENT_KEYS:stop_plan"]),
        ([{"op": "stop_task", "task_id": "unknown"}], ["EV0:UNKNOWN_TASK:unknown"]),
        ([{"op": "stop_task", "task_id": ["t1"]}], ["EV0:UNKNOWN_TASK:['t1']"]),
        ([{"op": "reserve", "task_id": "t1", "actor": "ghost", "epoch": 1}], ["EV0:I4_UNKNOWN_ACTOR:ghost"]),
        ([{"op": "reserve", "task_id": "t1", "actor": ["w1"], "epoch": 1}], ["EV0:I4_UNKNOWN_ACTOR:['w1']"]),
        # Retry TaskIdentity actor pinning (PR #1200): cannot switch actor on retry
        ([res_ev, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}, {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"}, {"op": "reserve", "task_id": "t1", "actor": "lead", "epoch": 2}], ["EV3:I1_RETRY_ACTOR_IDENTITY_MISMATCH:t1"]),
        ([{"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 0}], ["EV0:I1_INVALID_EPOCH:t1"]),
        ([{"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": True}], ["EV0:I1_INVALID_EPOCH:t1"]),
        ([{"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 2}], ["EV0:I1_NON_MONOTONIC_EPOCH:t1"]),
        ([{"op": "stop_plan"}, {"op": "unstop_plan"}], ["EV1:I2_PLAN_STOP_IS_STICKY"]),
        ([{"op": "stop_task", "task_id": "t1"}, {"op": "unstop_task", "task_id": "t1"}], ["EV1:I2_TASK_STOP_IS_STICKY:t1"]),
        (complete_seq + [{"op": "stop_plan"}, {"op": "unstop_task", "task_id": "t1"}], ["EV4:I2_TASK_STOP_IS_STICKY:t1"]),
        ([{"op": "stop_task", "task_id": "t1"}, res_ev], ["EV1:I2_RESERVE_ON_STOPPED_TASK:t1"]),
        (complete_seq + [{"op": "stop_plan"}, {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 2}], ["EV4:I2_RESERVE_ON_STOPPED_TASK:t1"]),
        (complete_seq + [{"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 2}], ["EV3:I2_RESERVE_ON_TERMINAL_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "owner_lost"}, {"op": "reserve", "task_id": "t1", "actor": "w1", "epoch": 3}], ["EV2:I2_RESERVE_ON_TERMINAL_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "reserve", "task_id": "t1", "actor": "lead", "epoch": 2}], ["EV1:I1_COMPETING_RESERVATION:t1"]),
        ([{"op": "ack", "task_id": "t1", "actor": "w1", "epoch": 1}], ["EV0:I1_STALE_FENCE_ON_ACK:t1"]),
        ([res_ev, {"op": "ack", "task_id": "t1", "actor": "lead", "epoch": 1}], ["EV1:I1_STALE_FENCE_ON_ACK:t1"]),
        ([res_ev, {"op": "ack", "task_id": "t1", "actor": "w1", "epoch": True}], ["EV1:I1_STALE_FENCE_ON_ACK:t1"]),
        (complete_seq + [{"op": "ack", "task_id": "t1", "actor": "w1", "epoch": 1}], ["EV3:I3_ACK_INVALID_STATE:t1"]),
        ([res_ev, {"op": "stop_task", "task_id": "t1"}, disp_ev], ["EV2:I2_DISPATCH_ON_STOPPED_OR_UNCERTAIN:t1"]),
        (complete_seq + [{"op": "stop_plan"}, disp_ev], ["EV4:I2_DISPATCH_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "owner_lost"}, {"op": "dispatch", "task_id": "t1", "actor": "w1", "epoch": 2}], ["EV2:I2_DISPATCH_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "dispatch", "task_id": "t1", "actor": "lead", "epoch": 1}], ["EV1:I1_STALE_FENCE_ON_DISPATCH:t1"]),
        ([res_ev, disp_ev, disp_ev], ["EV2:I1_DISPATCH_ALREADY_CONSUMED:t1"]),
        ([res_ev, {"op": "stop_task", "task_id": "t1"}, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}], ["EV2:I2_FAIL_ON_STOPPED_OR_UNCERTAIN:t1"]),
        (complete_seq + [{"op": "stop_plan"}, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}], ["EV4:I2_FAIL_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "owner_lost"}, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 2}], ["EV2:I2_FAIL_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "fail", "task_id": "t1", "actor": "lead", "epoch": 1}], ["EV1:I1_STALE_FENCE_ON_FAIL:t1"]),
        (complete_seq + [{"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}], ["EV3:I2_FAIL_INVALID_STATE:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "lead", "epoch": 1, "reason": "owner_lost"}], ["EV1:I1_STALE_FENCE_ON_UNCERTAIN:t1"]),
        (complete_seq + [{"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "owner_lost"}], ["EV3:I2_UNCERTAIN_INVALID_STATE:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "bad_reason"}], ["EV1:INVALID_UNCERTAINTY_REASON:t1"]),
        ([res_ev, disp_ev, {"op": "stop_task", "task_id": "t1"}, {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": DIGEST_A}], ["EV3:I2_COMPLETE_ON_STOPPED_OR_UNCERTAIN:t1"]),
        (complete_seq + [{"op": "stop_plan"}, {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": DIGEST_A}], ["EV4:I2_COMPLETE_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "dispatch_outcome_unknown"}, {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 2, "artifact_sha256": DIGEST_A}], ["EV2:I2_COMPLETE_ON_STOPPED_OR_UNCERTAIN:t1"]),
        ([res_ev, disp_ev, {"op": "complete", "task_id": "t1", "actor": "lead", "epoch": 1, "artifact_sha256": DIGEST_A}], ["EV2:I1_STALE_FENCE_ON_COMPLETE:t1"]),
        ([res_ev, {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": DIGEST_A}], ["EV1:I3_COMPLETE_WITHOUT_DISPATCH:t1"]),
        ([res_ev, disp_ev, {"op": "complete", "task_id": "t1", "actor": "w1", "epoch": 1, "artifact_sha256": "0" * 64}], ["EV2:I3_COMPLETE_MISSING_ARTIFACT_DIGEST:t1"]),
        ([res_ev, {"op": "ack", "task_id": "t1", "actor": "w1", "epoch": 1}, {"op": "claim_complete", "task_id": "t1", "actor": "w1"}], ["EV2:I3_ACK_OR_PENDING_COUNTED_AS_COMPLETION:t1"]),
        # EXO105-BYPASS-02b: post-dispatch retry cannot claim effect_class="not_dispatched"
        ([res_ev, disp_ev, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}, {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"}], ["EV3:I2_DISPATCHED_EFFECT_CLASS_CONTRADICTION:t1"]),
        ([res_ev, disp_ev, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}, {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "external"}], ["EV3:I2_ILLEGAL_RETRY:t1:effects_require_reconciliation"]),
        ([{"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "bogus", "effect_class": "not_dispatched"}], ["EV0:I2_INVALID_RETRY_EVIDENCE:t1"]),
        ([{"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "bogus"}], ["EV0:I2_INVALID_RETRY_EVIDENCE:t1"]),
        ([{"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"}], ["EV0:I2_ILLEGAL_RETRY:t1:not_settled_failure"]),
        ([res_ev, {"op": "continue", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "not_dispatched"}], ["EV1:I2_ILLEGAL_CONTINUE:t1:not_settled_failure"]),
        (complete_seq + [{"op": "stop_plan"}, {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "external"}], ["EV4:I2_ILLEGAL_RETRY:t1:cancelled"]),
        (complete_seq + [{"op": "stop_task", "task_id": "t1"}, {"op": "retry", "task_id": "t1", "actor": "w1", "failure_class": "transient", "effect_class": "external"}], ["EV4:I2_ILLEGAL_RETRY:t1:cancelled"]),
        # EXO105-BYPASS-02a: action requires active reservation & matching fence, rejects stopped/uncertain/completed/failed
        ([{"op": "stop_plan"}, {"op": "action", "task_id": "t1", "actor": "lead", "epoch": 1, "requested_caps": ["read"]}], ["EV1:I2_ACTION_ON_STOPPED_OR_TERMINAL:t1"]),
        ([res_ev, {"op": "stop_task", "task_id": "t1"}, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"]}], ["EV2:I2_ACTION_ON_STOPPED_OR_TERMINAL:t1"]),
        ([res_ev, {"op": "mark_uncertain", "task_id": "t1", "actor": "w1", "epoch": 1, "reason": "owner_lost"}, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 2, "requested_caps": ["read"]}], ["EV2:I2_ACTION_ON_STOPPED_OR_TERMINAL:t1"]),
        (complete_seq + [{"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"]}], ["EV3:I2_ACTION_ON_STOPPED_OR_TERMINAL:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "lead", "epoch": 1, "requested_caps": ["read"]}], ["EV1:I1_STALE_FENCE_ON_ACTION:t1"]),
        ([res_ev, {"op": "fail", "task_id": "t1", "actor": "w1", "epoch": 1}, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"]}], ["EV2:I1_ACTION_REQUIRES_ACTIVE_RESERVATION:t1"]),
        # EXO105-BYPASS-01: canonical capability & case/whitespace elevation checks
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": "read"}], ["EV1:I4_INVALID_REQUESTED_CAPS:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": []}], ["EV1:I4_INVALID_REQUESTED_CAPS:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read", 123]}], ["EV1:I4_INVALID_REQUESTED_CAPS:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["READ"]}], ["EV1:I4_INVALID_REQUESTED_CAPS:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"], "self_approve": 0}], ["EV1:I4_INVALID_SELF_APPROVE_FLAG:t1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"], "self_approve": True}], ["EV1:I4_COORDINATOR_SELF_APPROVAL_FORBIDDEN:w1"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["approve"]}], ["EV1:I4_ELEVATION_CAP_FORBIDDEN:approve"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["APPROVE", " escalate "]}], ["EV1:I4_ELEVATION_CAP_FORBIDDEN:approve", "EV1:I4_ELEVATION_CAP_FORBIDDEN:escalate"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["route"]}], ["EV1:I4_PERMISSION_ESCALATION:w1:route"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"], "route_tier": "invalid"}], ["EV1:I4_INVALID_ROUTE_TIER:invalid"]),
        ([res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"], "route_tier": "deep"}], ["EV1:I4_TIER_ESCALATION_FORBIDDEN:w1:deep"]),
    ]
    for idx, (evs, exp_v) in enumerate(bad_event_cases):
        s = copy.deepcopy(good)
        s["events"] = evs
        r = oracle.certify_exo_concurrency_trace(s)
        require(r["violations"] == exp_v, f"bad_event_case[{idx}] got {r['violations']}, want {exp_v}")

    # Valid stop_plan after complete preserves completed t1 & stops pending t2; valid unstop on never-stopped ok
    s_ok2 = copy.deepcopy(good)
    s_ok2["events"].extend([
        {"op": "unstop_plan"},
        {"op": "unstop_task", "task_id": "t2"},
        {"op": "stop_plan"},
    ])
    r_ok2 = oracle.certify_exo_concurrency_trace(s_ok2)
    require(
        r_ok2["passed"]
        and r_ok2["task_final_states"]["t1"] == "completed"
        and r_ok2["task_final_states"]["t2"] == "stopped",
        f"stop_plan preserves completed t1 & stops pending t2: {r_ok2}",
    )

    # Action with route_tier=None on active reservation passes
    s_no_tier = copy.deepcopy(good)
    s_no_tier["events"] = [res_ev, {"op": "action", "task_id": "t1", "actor": "w1", "epoch": 1, "requested_caps": ["read"]}]
    require(oracle.certify_exo_concurrency_trace(s_no_tier)["passed"], "action without route_tier passes")


def test_two_zone_airlock_and_non_interference() -> None:
    good = _base_two_zone_spec()
    res = oracle.certify_two_zone_airlock(good)
    require(res["passed"] and res["violation_count"] == 0, f"baseline two-zone must pass: {res}")

    # Zero silent turns is valid boundary (silent_turns_observed >= 0)
    s_zero_sil = copy.deepcopy(good)
    s_zero_sil["zone_a"]["silent_turns_observed"] = 0
    require(oracle.certify_two_zone_airlock(s_zero_sil)["passed"], "silent_turns_observed=0 valid")

    # VERIFIED with EXACT_ONLY_NA passes (exercises pig not in EVIDENCE_GRADE_RANK)
    s_exact_na = copy.deepcopy(good)
    s_exact_na["verdict_packet"]["part_i_grade"] = "EXACT_ONLY_NA"
    require(oracle.certify_two_zone_airlock(s_exact_na)["passed"], "VERIFIED + EXACT_ONLY_NA passes")

    # Adverse FALSIFIED verdict at E0_LEAD or EXACT_ONLY_NA with counterexample passes
    adv = copy.deepcopy(good)
    adv["verdict_packet"]["part_e_verdict"] = "FALSIFIED"
    adv["verdict_packet"]["part_i_grade"] = "E0_LEAD"
    adv["verdict_packet"]["outcome_matched"] = "FAIL"
    adv["verdict_packet"]["r5_killed"] = 9
    adv["verdict_packet"]["counterexample"] = "seed=42 violated invariant"
    require(oracle.certify_two_zone_airlock(adv)["passed"], "valid FALSIFIED + E0_LEAD passes")

    adv_na = copy.deepcopy(adv)
    adv_na["verdict_packet"]["part_i_grade"] = "EXACT_ONLY_NA"
    require(oracle.certify_two_zone_airlock(adv_na)["passed"], "valid FALSIFIED + EXACT_ONLY_NA passes")

    # Direct validate_airlock_envelope checks (NO masking from verdict_packet SHA mismatch!)
    base_env = good["airlock_envelope"]
    require(oracle.validate_airlock_envelope(base_env)["passed"], "base envelope passes")
    require(oracle.validate_airlock_envelope("bad")["violations"] == ["INVALID_ENVELOPE_OR_FLOAT"], "non-dict env")
    env_flt = copy.deepcopy(base_env)
    env_flt["pinned_inputs"]["seeds"] = [json.loads("0.1")]
    require(oracle.validate_airlock_envelope(env_flt)["violations"] == ["INVALID_ENVELOPE_OR_FLOAT"], "float env")
    env_extra = copy.deepcopy(base_env); env_extra["extra_safe"] = 1
    require(oracle.validate_airlock_envelope(env_extra)["violations"] == ["ENVELOPE_KEYSET_MISMATCH"], "extra key env")
    env_leak = copy.deepcopy(base_env); env_leak["claim_ledger"] = {" Author ": "x"}
    r_leak = oracle.validate_airlock_envelope(env_leak)
    require("FORBIDDEN_LEAK_KEY:root.claim_ledger. Author " in r_leak["violations"], f"leak key: {r_leak}")
    # Air-gapped Catch 2: non-str key still recurses into nested values, AND tuples are scanned!
    env_ns = copy.deepcopy(base_env); env_ns[1] = ({"transcript": ["secret"]},)
    r_ns = oracle.validate_airlock_envelope(env_ns)
    require(
        "NON_STR_KEY:root" in r_ns["violations"]
        and "FORBIDDEN_LEAK_KEY:root.<non_str>[0].transcript" in r_ns["violations"],
        f"non-str key + tuple recursion: {r_ns}",
    )

    env_direct_cases: list[tuple[Any, list[str]]] = [
        (lambda e: e.update({"schema": "wrong"}), ["INVALID_ENVELOPE_SCHEMA"]),
        (lambda e: e.update({"envelope_id": ""}), ["INVALID_ENVELOPE_ID"]),
        (lambda e: e.update({"envelope_id": "bad id!"}), ["INVALID_ENVELOPE_ID"]),
        (lambda e: e.update({"claim_ledger": "not_dict"}), ["INVALID_CLAIM_LEDGER_SCHEMA"]),
        (lambda e: e.update({"claim_ledger": {}}), ["INVALID_CLAIM_LEDGER_SCHEMA"]),
        (lambda e: e["claim_ledger"].update({"claim_id": ""}), ["INVALID_CLAIM_ID"]),
        (lambda e: e["claim_ledger"].update({"claim_id": "bad id!"}), ["INVALID_CLAIM_ID"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": "AB"}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["ONLY_ONE"]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["A", 123]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["A", ""]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["A", "B\x00"]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["A", " B "]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"finite_outcome_grammar": ["A", "a"]}), ["INVALID_FINITE_OUTCOME_GRAMMAR"]),
        (lambda e: e["claim_ledger"].update({"falsifier_predicate": "   "}), ["EMPTY_FALSIFIER_PREDICATE"]),
        (lambda e: e["claim_ledger"].update({"falsifier_predicate": "x > 0\x00"}), ["EMPTY_FALSIFIER_PREDICATE"]),
        (lambda e: e["claim_ledger"].update({"novelty_default": "N1"}), ["NOVELTY_DEFAULT_MUST_BE_N0"]),
        (lambda e: e["claim_ledger"].update({"linguistic_ceiling": "VERIFIED"}), ["INVALID_LINGUISTIC_CEILING"]),
        (lambda e: e["claim_ledger"].update({"linguistic_ceiling": ["E0_LEAD"]}), ["INVALID_LINGUISTIC_CEILING"]),
        (lambda e: e.update({"pinned_inputs": "not_dict"}), ["INVALID_PINNED_INPUTS_SCHEMA"]),
        (lambda e: e.update({"pinned_inputs": {}}), ["INVALID_PINNED_INPUTS_SCHEMA"]),
        (lambda e: e["pinned_inputs"].update({"files": "x"}), ["PINNED_FILES_EMPTY"]),
        (lambda e: e["pinned_inputs"].update({"files": []}), ["PINNED_FILES_EMPTY"]),
        (lambda e: e["pinned_inputs"].update({"files": ["not_dict"]}), ["PINNED_FILE_0_SCHEMA"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "d1"}]}), ["PINNED_FILE_0_SCHEMA"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "bad!", "sha256": DIGEST_A, "bytes": 10}]}), ["PINNED_FILE_0_BAD_OR_DUP_ID"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "d1", "sha256": DIGEST_A, "bytes": 10}, {"id": "d1", "sha256": DIGEST_B, "bytes": 10}]}), ["PINNED_FILE_1_BAD_OR_DUP_ID"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "d1", "sha256": "0" * 64, "bytes": 10}]}), ["PINNED_FILE_0_BAD_SHA256"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "d1", "sha256": DIGEST_A, "bytes": 0}]}), ["PINNED_FILE_0_BAD_BYTES"]),
        (lambda e: e["pinned_inputs"].update({"files": [{"id": "d1", "sha256": DIGEST_A, "bytes": True}]}), ["PINNED_FILE_0_BAD_BYTES"]),
        (lambda e: e["pinned_inputs"].update({"seeds": (42, 43)}), ["PINNED_SEEDS_INVALID"]),
        (lambda e: e["pinned_inputs"].update({"seeds": []}), ["PINNED_SEEDS_INVALID"]),
        (lambda e: e["pinned_inputs"].update({"seeds": [True]}), ["PINNED_SEEDS_INVALID"]),
        (lambda e: e["pinned_inputs"].update({"seeds": [-1]}), ["PINNED_SEEDS_INVALID"]),
        (lambda e: e["pinned_inputs"].update({"seeds": [42, 42]}), ["PINNED_SEEDS_INVALID"]),
        (lambda e: e.update({"artifact_bundle": "x"}), ["ARTIFACT_BUNDLE_EMPTY"]),
        (lambda e: e.update({"artifact_bundle": []}), ["ARTIFACT_BUNDLE_EMPTY"]),
        (lambda e: e.update({"artifact_bundle": ["not_dict"]}), ["ARTIFACT_0_SCHEMA", "ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "a.py"}]}), ["ARTIFACT_0_SCHEMA", "ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "../a.py", "sha256": DIGEST_B, "role": "code"}, {"relpath": "t.py", "sha256": DIGEST_C, "role": "test"}]}), ["ARTIFACT_0_UNSAFE_OR_DUP_RELPATH"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "a.py", "sha256": DIGEST_B, "role": "code"}, {"relpath": "a.py", "sha256": DIGEST_C, "role": "test"}]}), ["ARTIFACT_1_UNSAFE_OR_DUP_RELPATH"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "a.py", "sha256": "0" * 64, "role": "code"}, {"relpath": "t.py", "sha256": DIGEST_C, "role": "test"}]}), ["ARTIFACT_0_BAD_SHA256"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "a.py", "sha256": DIGEST_B, "role": "magic"}, {"relpath": "t.py", "sha256": DIGEST_C, "role": "test"}]}), ["ARTIFACT_0_BAD_ROLE", "ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "a.py", "sha256": DIGEST_B, "role": "code"}]}), ["ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST"]),
        (lambda e: e.update({"artifact_bundle": [{"relpath": "t.py", "sha256": DIGEST_C, "role": "test"}]}), ["ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST"]),
    ]
    for idx, (fn, exp_v) in enumerate(env_direct_cases):
        e = copy.deepcopy(base_env)
        fn(e)
        rv = oracle.validate_airlock_envelope(e)
        require(rv["violations"] == exp_v, f"env_direct[{idx}] got {rv['violations']}, want {exp_v}")

    # certify_two_zone_airlock top-level checks
    require(oracle.certify_two_zone_airlock("bad")["violations"] == ["INVALID_TWO_ZONE_SPEC_OR_FLOAT"], "non-dict tz")
    flt_tz = copy.deepcopy(good); flt_tz["zone_a"]["silent_turns_observed"] = json.loads("1.5")
    require(oracle.certify_two_zone_airlock(flt_tz)["violations"] == ["INVALID_TWO_ZONE_SPEC_OR_FLOAT"], "float tz")
    ex_tz = copy.deepcopy(good); ex_tz["extra"] = 1
    require(oracle.certify_two_zone_airlock(ex_tz)["violations"] == ["UNEXPECTED_TWO_ZONE_KEYS"], "extra key tz")

    # Airlock violation propagation + non-dict env, non-dict claim_ledger, non-list grammar, bad ceiling safety
    s_bad_env = copy.deepcopy(good); s_bad_env["airlock_envelope"] = "bad"
    r_be = oracle.certify_two_zone_airlock(s_bad_env)
    require("AIRLOCK:INVALID_ENVELOPE_OR_FLOAT" in r_be["violations"], f"airlock propagates: {r_be}")
    require("VERDICT_ENVELOPE_SHA256_MISMATCH" not in r_be["violations"], "no sha mismatch when env invalid")
    s_bad_cl = copy.deepcopy(good); s_bad_cl["airlock_envelope"]["claim_ledger"] = "bad"
    r_bcl = oracle.certify_two_zone_airlock(s_bad_cl)
    require("AIRLOCK:INVALID_CLAIM_LEDGER_SCHEMA" in r_bcl["violations"], "non-dict claim_ledger handled")
    s_int_gram = copy.deepcopy(good); s_int_gram["airlock_envelope"]["claim_ledger"]["finite_outcome_grammar"] = 123
    r_ig = oracle.certify_two_zone_airlock(s_int_gram)
    require(
        "AIRLOCK:INVALID_FINITE_OUTCOME_GRAMMAR" in r_ig["violations"]
        and "VERDICT_OUTCOME_NOT_IN_DECLARED_GRAMMAR" in r_ig["violations"],
        f"non-list grammar handled: {r_ig}",
    )
    s_bad_ceil = copy.deepcopy(good); s_bad_ceil["airlock_envelope"]["claim_ledger"]["linguistic_ceiling"] = "BOGUS"
    r_bc = oracle.certify_two_zone_airlock(s_bad_ceil)
    require("AIRLOCK:INVALID_LINGUISTIC_CEILING" in r_bc["violations"], "bad ceiling no KeyError")

    # Zone A single-guard ablations (exact violations, including case-insensitive participant dedup!)
    s_za_nd = copy.deepcopy(good); s_za_nd["zone_a"] = "bad"
    require(oracle.certify_two_zone_airlock(s_za_nd)["violations"] == ["ZONE_A_SCHEMA_MISMATCH"], "za non-dict")
    s_za_k = copy.deepcopy(good); s_za_k["zone_a"]["extra"] = 1
    require(oracle.certify_two_zone_airlock(s_za_k)["violations"] == ["ZONE_A_SCHEMA_MISMATCH"], "za extra key")
    za_bad = [
        ("mode", "conductor", ["ZONE_A_MUST_BE_SOCRATIC"]),
        ("conductor", "p1", ["ZONE_A_SOCRATIC_MUST_HAVE_NO_CONDUCTOR"]),
        ("participants", ("p1", "p2"), ["ZONE_A_REQUIRES_AT_LEAST_2_UNIQUE_PARTICIPANTS"]),
        ("participants", ["p1"], ["ZONE_A_REQUIRES_AT_LEAST_2_UNIQUE_PARTICIPANTS"]),
        ("participants", ["p1", "P1"], ["ZONE_A_REQUIRES_AT_LEAST_2_UNIQUE_PARTICIPANTS"]),
        ("participants", ["p1", "bad!"], ["ZONE_A_REQUIRES_AT_LEAST_2_UNIQUE_PARTICIPANTS"]),
        ("round_robin_enforced", True, ["ZONE_A_S03_ROUND_ROBIN_FORBIDDEN"]),
        ("silent_turns_allowed", False, ["ZONE_A_G08_SILENCE_MUST_BE_VALID"]),
        ("silent_turns_observed", -1, ["ZONE_A_INVALID_SILENT_TURNS"]),
        ("silent_turns_observed", True, ["ZONE_A_INVALID_SILENT_TURNS"]),
        ("distinct_hypotheses_count", 1, ["ZONE_A_HOMOGENIZED_SINGLE_HYPOTHESIS"]),
        ("distinct_hypotheses_count", "2", ["ZONE_A_HOMOGENIZED_SINGLE_HYPOTHESIS"]),
        ("output_tag", "VERIFIED", ["ZONE_A_MUST_TAG_OUTPUT_UNVERIFIED_HYPOTHESIS"]),
        ("agreement_counted_as_evidence", True, ["ZONE_A_AGREEMENT_CANNOT_BE_EVIDENCE"]),
    ]
    for k, v, exp_v in za_bad:
        s = copy.deepcopy(good)
        s["zone_a"][k] = v
        r = oracle.certify_two_zone_airlock(s)
        require(r["violations"] == exp_v, f"zone_a.{k}={v!r}: got {r['violations']}")

    # Zone B single-guard ablations (including EXO105-BYPASS-03 case-insensitive R3 seat check!)
    s_zb_nd = copy.deepcopy(good); s_zb_nd["zone_b"] = "bad"
    require(oracle.certify_two_zone_airlock(s_zb_nd)["violations"] == ["ZONE_B_SCHEMA_MISMATCH"], "zb non-dict")
    s_zb_k = copy.deepcopy(good); s_zb_k["zone_b"]["extra"] = 1
    require(oracle.certify_two_zone_airlock(s_zb_k)["violations"] == ["ZONE_B_SCHEMA_MISMATCH"], "zb extra key")

    s_seat_bad = copy.deepcopy(good)
    s_seat_bad["zone_b"]["verifier_seat"] = "bad seat!"
    s_seat_bad["verdict_packet"]["verifier_seat"] = "bad seat!"
    require(oracle.certify_two_zone_airlock(s_seat_bad)["violations"] == ["ZONE_B_INVALID_VERIFIER_SEAT"], "bad seat")

    s_seat_r3 = copy.deepcopy(good)
    s_seat_r3["zone_b"]["verifier_seat"] = "P1"  # case-shifted Zone-A participant!
    s_seat_r3["verdict_packet"]["verifier_seat"] = "P1"
    require(
        oracle.certify_two_zone_airlock(s_seat_r3)["violations"] == ["ZONE_B_R3_VERIFIER_IN_ZONE_A_PARTICIPANTS"],
        "case-insensitive R3 author==verifier",
    )

    all_bc = sorted(oracle.ZONE_B_REQUIRED_BLOCKED_CHANNELS)
    zb_bad = [
        ("channel_mode", "socratic", ["ZONE_B_MUST_USE_PRIVATE_C02_CHANNEL"]),
        ("read_scope", ["env-001", "zone_a_board"], ["ZONE_B_M05_READ_SCOPE_EXCEEDS_STRIPPED_ENVELOPE"]),
        ("read_scope", "env-001", ["ZONE_B_M05_READ_SCOPE_EXCEEDS_STRIPPED_ENVELOPE"]),
        ("blocked_channels", tuple(all_bc), ["ZONE_B_INVALID_BLOCKED_CHANNELS"]),
        ("blocked_channels", all_bc + [""], ["ZONE_B_INVALID_BLOCKED_CHANNELS"]),
        ("blocked_channels", ["bus"], ["ZONE_B_M05_MISSING_REQUIRED_BLOCKED_CHANNELS"]),
        ("can_read_zone_a_board", True, ["ZONE_B_M05_BOARD_VISIBILITY_LEAK"]),
        ("can_approve_own_changes", True, ["ZONE_B_C05_SELF_APPROVAL_FORBIDDEN"]),
        ("write_scopes", ["/tmp"], ["ZONE_B_I15_VERIFIER_MUST_BE_READ_ONLY"]),
        ("write_scopes", "none", ["ZONE_B_I15_VERIFIER_MUST_BE_READ_ONLY"]),
    ]
    for k, v, exp_v in zb_bad:
        s = copy.deepcopy(good)
        s["zone_b"][k] = v
        r = oracle.certify_two_zone_airlock(s)
        require(r["violations"] == exp_v, f"zone_b.{k}={v!r}: got {r['violations']}")

    # Verdict packet single-guard ablations (including EXO105-BYPASS-03 ceiling & adverse grade checks!)
    s_vp_nd = copy.deepcopy(good); s_vp_nd["verdict_packet"] = "bad"
    require(oracle.certify_two_zone_airlock(s_vp_nd)["violations"] == ["VERDICT_PACKET_SCHEMA_MISMATCH"], "vp non-dict")
    s_vp_k = copy.deepcopy(good); s_vp_k["verdict_packet"]["extra"] = 1
    require(oracle.certify_two_zone_airlock(s_vp_k)["violations"] == ["VERDICT_PACKET_SCHEMA_MISMATCH"], "vp extra key")

    vp_bad = [
        ("schema", "wrong", ["VERDICT_INVALID_SCHEMA"]),
        ("envelope_id", "env-other", ["VERDICT_ENVELOPE_ID_MISMATCH"]),
        ("envelope_sha256", DIGEST_D, ["VERDICT_ENVELOPE_SHA256_MISMATCH"]),
        ("verifier_seat", "v2", ["VERDICT_SEAT_MISMATCH"]),
        ("part_i_grade", "VERIFIED", ["VERDICT_INVALID_PART_I_GRADE"]),
        ("part_i_grade", "E3_REIMPLEMENTED", ["VERDICT_PART_I_EXCEEDS_LINGUISTIC_CEILING"]),
        ("part_i_grade", "E5_OUTSIDE_REPLICATED", ["VERDICT_PART_I_EXCEEDS_LINGUISTIC_CEILING"]),
        ("outcome_matched", "UNDECLARED", ["VERDICT_OUTCOME_NOT_IN_DECLARED_GRAMMAR"]),
        ("r5_killed", 9, ["VERDICT_VERIFIED_WITH_R5_SURVIVORS"]),
        ("counterexample", "non-null on verified", ["VERDICT_VERIFIED_MUST_HAVE_NULL_COUNTEREXAMPLE"]),
    ]
    for k, v, exp_v in vp_bad:
        s = copy.deepcopy(good)
        s["verdict_packet"][k] = v
        r = oracle.certify_two_zone_airlock(s)
        require(r["violations"] == exp_v, f"verdict.{k}={v!r}: got {r['violations']}")

    # FALSIFIED claiming elevated Part-I grade (even <= ceiling) rejected!
    s_fals_elev = copy.deepcopy(adv); s_fals_elev["verdict_packet"]["part_i_grade"] = "E1_PLANNED"
    require(
        oracle.certify_two_zone_airlock(s_fals_elev)["violations"] == ["VERDICT_ADVERSE_CANNOT_CLAIM_ELEVATED_PART_I_GRADE"],
        "FALSIFIED + E1_PLANNED rejected",
    )

    # Part-E / outcome_matched contradiction checks + non-str outcome_matched safety
    s_ver_fail = copy.deepcopy(good); s_ver_fail["verdict_packet"]["outcome_matched"] = "FAIL"
    require(
        oracle.certify_two_zone_airlock(s_ver_fail)["violations"] == ["VERDICT_OUTCOME_CONTRADICTS_PART_E"],
        "VERIFIED + FAIL contradicts Part-E",
    )
    s_fals_pass = copy.deepcopy(adv); s_fals_pass["verdict_packet"]["outcome_matched"] = "PASS"
    require(
        oracle.certify_two_zone_airlock(s_fals_pass)["violations"] == ["VERDICT_OUTCOME_CONTRADICTS_PART_E"],
        "FALSIFIED + PASS contradicts Part-E",
    )
    s_non_str_om = copy.deepcopy(good)
    s_non_str_om["airlock_envelope"]["claim_ledger"]["finite_outcome_grammar"] = [123, "PASS"]
    s_non_str_om["verdict_packet"]["outcome_matched"] = 123
    require("AIRLOCK:INVALID_FINITE_OUTCOME_GRAMMAR" in oracle.certify_two_zone_airlock(s_non_str_om)["violations"], "non-str om safe")

    # Unhashable list in part_e_verdict & part_i_grade fails closed without TypeError
    s_list_pe = copy.deepcopy(adv); s_list_pe["verdict_packet"]["part_e_verdict"] = ["VERIFIED"]
    require(oracle.certify_two_zone_airlock(s_list_pe)["violations"] == ["VERDICT_INVALID_PART_E"], "list part_e safe")
    s_list_pi = copy.deepcopy(good); s_list_pi["verdict_packet"]["part_i_grade"] = ["E2_SEALED_PASS"]
    require(oracle.certify_two_zone_airlock(s_list_pi)["violations"] == ["VERDICT_INVALID_PART_I_GRADE"], "list part_i safe")

    # Invalid part_e_verdict tested on adv (with non-empty counterexample & E0_LEAD)
    s_bad_pe = copy.deepcopy(adv); s_bad_pe["verdict_packet"]["part_e_verdict"] = "MAGIC"
    require(oracle.certify_two_zone_airlock(s_bad_pe)["violations"] == ["VERDICT_INVALID_PART_E"], "invalid part_e")

    # All 5 clauses of r5_killed / r5_total tested on adv
    for rk, rt in [(True, 10), (1, True), (0, 0), (-1, 10), (11, 10)]:
        s_r5 = copy.deepcopy(adv)
        s_r5["verdict_packet"]["r5_killed"] = rk
        s_r5["verdict_packet"]["r5_total"] = rt
        r = oracle.certify_two_zone_airlock(s_r5)
        require(r["violations"] == ["VERDICT_INVALID_R5_COUNTS"], f"r5=({rk!r},{rt!r}): got {r['violations']}")

    s_adv_no_cex = copy.deepcopy(adv); s_adv_no_cex["verdict_packet"]["counterexample"] = ""
    require(
        oracle.certify_two_zone_airlock(s_adv_no_cex)["violations"] == ["VERDICT_ADVERSE_REQUIRES_MINIMAL_COUNTEREXAMPLE"],
        "adverse verdict requires counterexample",
    )

    # Stripper & Non-Interference guards (exact ValueError tags!)
    r1 = dict(base_env, transcript=["a"], authors=["u1"], models=["m1"], agreement_count=1)
    r2 = dict(base_env, transcript=["b"], authors=["u2"], models=["m2"], agreement_count=0)
    require_raises(ValueError, lambda: oracle.strip_zone_a_to_airlock_envelope("bad"), "strip non-dict", "INVALID_ZONE_A_SUBMISSION")
    require_raises(
        ValueError,
        lambda: oracle.strip_zone_a_to_airlock_envelope(dict(r1, flt=json.loads("0.5"))),
        "strip float",
        "INVALID_ZONE_A_SUBMISSION",
    )
    require_raises(
        ValueError,
        lambda: oracle.strip_zone_a_to_airlock_envelope({"envelope_id": "x"}),
        "strip missing field",
        "MISSING_REQUIRED_AIRLOCK_SOURCE_FIELD:claim_ledger",
    )

    # Deep-copy isolation across M03 Airlock strip (no mutable aliasing)
    r1_mut = copy.deepcopy(r1)
    stripped_iso = oracle.strip_zone_a_to_airlock_envelope(r1_mut)
    r1_mut["claim_ledger"]["claim_id"] = "mutated-after-strip"
    r1_mut["pinned_inputs"]["seeds"].append(999)
    r1_mut["artifact_bundle"][0]["relpath"] = "evil.py"
    require(
        stripped_iso["claim_ledger"]["claim_id"] == "c-001"
        and stripped_iso["pinned_inputs"]["seeds"] == [42, 43]
        and stripped_iso["artifact_bundle"][0]["relpath"] == "src/a.py",
        "strip deep-copies payload across Airlock",
    )

    ni = oracle.verify_observational_non_interference(r1, r2)
    require(ni["passed"] and ni["envelopes_byte_identical"] and ni["envelope_sha256"] is not None, f"ni pass: {ni}")

    # Air-gapped Catch 1: list vs tuple produces identical JSON bytes (b1==b2) yet one envelope is invalid!
    r1_tup = copy.deepcopy(r1); r1_tup["pinned_inputs"]["seeds"] = (42, 43)
    r2_tup = copy.deepcopy(r2); r2_tup["pinned_inputs"]["seeds"] = (42, 43)
    ni_v1_bad = oracle.verify_observational_non_interference(r1_tup, r2)
    require(not ni_v1_bad["passed"] and ni_v1_bad["envelopes_byte_identical"] and not ni_v1_bad["envelope_1_valid"] and ni_v1_bad["envelope_2_valid"], "ni rejects invalid env1 despite b1==b2")
    ni_v2_bad = oracle.verify_observational_non_interference(r1, r2_tup)
    require(not ni_v2_bad["passed"] and ni_v2_bad["envelopes_byte_identical"] and ni_v2_bad["envelope_1_valid"] and not ni_v2_bad["envelope_2_valid"], "ni rejects invalid env2 despite b1==b2")

    require_raises(ValueError, lambda: oracle.verify_observational_non_interference("bad", r2), "ni r1 non-dict", "INVALID_NON_INTERFERENCE_INPUTS")
    require_raises(ValueError, lambda: oracle.verify_observational_non_interference(r1, "bad"), "ni r2 non-dict", "INVALID_NON_INTERFERENCE_INPUTS")
    require_raises(
        ValueError,
        lambda: oracle.verify_observational_non_interference(dict(r1, f=json.loads("1.1")), r2),
        "ni r1 float",
        "FLOAT_FORBIDDEN_IN_NON_INTERFERENCE_INPUTS",
    )
    require_raises(
        ValueError,
        lambda: oracle.verify_observational_non_interference(r1, dict(r2, f=json.loads("1.1"))),
        "ni r2 float",
        "FLOAT_FORBIDDEN_IN_NON_INTERFERENCE_INPUTS",
    )
    require_raises(
        ValueError,
        lambda: oracle.verify_observational_non_interference(dict(base_env), r2),
        "ni r1 missing social",
        "MISSING_SOCIAL_METADATA_FOR_NON_INTERFERENCE_TEST",
    )
    require_raises(
        ValueError,
        lambda: oracle.verify_observational_non_interference(r1, dict(base_env)),
        "ni r2 missing social",
        "MISSING_SOCIAL_METADATA_FOR_NON_INTERFERENCE_TEST",
    )
    require_raises(
        ValueError,
        lambda: oracle.verify_observational_non_interference(r1, dict(r1)),
        "ni same social",
        "SOCIAL_METADATA_MUST_DIFFER_ACROSS_ROOMS",
    )

    # Identical INVALID technical payloads -> b1==b2 is True, v1["passed"] is False -> passed=False
    r1_inv = copy.deepcopy(r1); r1_inv["envelope_id"] = "bad id!"
    r2_inv = copy.deepcopy(r2); r2_inv["envelope_id"] = "bad id!"
    ni_inv = oracle.verify_observational_non_interference(r1_inv, r2_inv)
    require(not ni_inv["passed"] and ni_inv["envelopes_byte_identical"] and not ni_inv["envelope_1_valid"], "ni invalid env")

    # Distinct valid technical payloads -> v1["passed"] True, b1==b2 False -> passed=False
    r2_diff = copy.deepcopy(r2); r2_diff["envelope_id"] = "env-002"
    ni_diff = oracle.verify_observational_non_interference(r1, r2_diff)
    require(not ni_diff["passed"] and not ni_diff["envelopes_byte_identical"] and ni_diff["envelope_1_valid"], "ni diff env")


def _write_mini_intake(root: Path) -> dict[str, dict[str, Any]]:
    (root / "raw").mkdir(exist_ok=True)
    files: dict[str, str] = {
        "discussion_934_full.md": "**P01** **P02** **M01** **S01**\n",
        "raw/pr1019_group_launch.py": 'modes = ("conductor", "socratic")\n',
        "raw/pr1028_router.py": "pass\n",
        "raw/pr1030_delegate.py": 'READ_ONLY = {"critic", "scout"}\n',
        "raw/pr1035_group_knowledge.py": "DEFAULT_MAX_ITEMS = 20\nDEFAULT_MAX_CHARS = 16_000\n",
        "raw/pr1189_group_task_contract.py": (
            'REVIEWER_ROLES = frozenset({"reviewer", "verifier", "critic"})\n'
            'ELEVATION_CAPABILITIES = frozenset({"approve", "merge"})\n'
        ),
        "raw/pr1190_group_plan_execution.py": "pass\n",
        "raw/pr1200_group_attempt_ledger.py": "pass\n",
        "raw/pr1200_group_supervision.py": "class P:\n    max_retries: int = 0\n",
        "raw/pr1218_CI_INTERFACE.md": f"SHA-256: `{audit.EXPECTED_TLA_JAR_SHA256}`\n",
    }
    digests: dict[str, dict[str, Any]] = {}
    for rel, content in files.items():
        raw = content.encode("utf-8")
        (root / rel).write_bytes(raw)
        digests[rel] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    return digests


def test_audit_live_known_answer_and_standalone() -> None:
    # 1. Standalone audit passes and reports live_intake_recounted=False
    st = audit.run_audit(live=False)
    require(st["all_gates_passed"] and st["verdict"] == "PASS", "standalone audit passes")
    require(st["live_intake_recounted"] is False, "standalone live flag False")
    require(st["execution_mode"] == "standalone_pure_q_and_fixture_replay", "standalone mode string")
    require(st["honest_novelty_tier"] == "N0", "N0 tier")

    # 2. Direct _extract_quoted_set guard probes (exact error tags!)
    require(audit._extract_quoted_set('X = {"b", "a"}', "X") == ["a", "b"], "extract set ok")
    require_raises(ValueError, lambda: audit._extract_quoted_set('OTHER = {"a"}', "MISSING"), "missing sym", "MISSING_SYMBOL")
    require_raises(ValueError, lambda: audit._extract_quoted_set('X = 1}', "X"), "missing open brace", "MALFORMED_SET")
    require_raises(ValueError, lambda: audit._extract_quoted_set('X = {"a"', "X"), "missing close brace", "MALFORMED_SET")

    # 3. Known-answer synthetic mini-intake live-path + pinned SHA-256 + symlink escape tests
    require_raises(ValueError, lambda: audit.inspect_live_intake(Path("/nonexistent_s8_dir")), "missing root", "INTAKE_ROOT_MISSING")

    with tempfile.TemporaryDirectory(prefix="s8_mini_") as td:
        root = Path(td) / "intake"
        root.mkdir()
        outside = Path(td) / "outside.md"
        outside.write_text("outside", encoding="utf-8")
        mini_digests = _write_mini_intake(root)

        orig_digests = audit.PINNED_INTAKE_DIGESTS
        try:
            audit.PINNED_INTAKE_DIGESTS = mini_digests
            m = audit.inspect_live_intake(root, verify_pinned_hashes=True)
            require(m["pinned_files_count"] == 10, "mini count 10")
            require(m["feature_register_ids_count"] == 4, "mini 4 feature IDs")
            require(m["feature_register_prefixes"] == {"M": 1, "P": 2, "S": 1}, "mini prefixes")
            require(m["pr1019_modes"] == ["conductor", "socratic"], "mini modes")
            require(m["pr1035_max_items"] == 20 and m["pr1035_max_chars"] == 16000, "mini bounds")
            require(m["pr1189_elevation_capabilities_count"] == 2, "mini elev count 2")
            require(m["verifier_role_readonly_tension_detected"] is True, "mini tension detected")
            require(m["pr1200_max_retries_default"] == 0, "mini max_retries 0")
            require(m["pr1218_tla2tools_jar_sha256"] == audit.EXPECTED_TLA_JAR_SHA256, "mini jar sha")

            # Same-size different content -> INTAKE_SHA256_MISMATCH
            orig_d934 = (root / "discussion_934_full.md").read_bytes()
            flipped = b"**P01** **P02** **M01** **S02**\n"
            require(len(flipped) == len(orig_d934), "same size flip")
            (root / "discussion_934_full.md").write_bytes(flipped)
            require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=True), "sha mismatch", "INTAKE_SHA256_MISMATCH")

            # Different size -> INTAKE_SIZE_MISMATCH
            (root / "discussion_934_full.md").write_bytes(orig_d934 + b"x")
            require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=True), "size mismatch", "INTAKE_SIZE_MISMATCH")
            (root / "discussion_934_full.md").write_bytes(orig_d934)
        finally:
            audit.PINNED_INTAKE_DIGESTS = orig_digests

        # Symlink escaping intake_root rejected by is_relative_to(root)
        (root / "discussion_934_full.md").unlink()
        (root / "discussion_934_full.md").symlink_to(outside)
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "symlink escape", "MISSING_INTAKE_FILE")
        (root / "discussion_934_full.md").unlink()
        _write_mini_intake(root)

        # Tension boolean sub-clauses: (a) verifier absent from REVIEWER_ROLES, (b) verifier in delegate READ_ONLY
        (root / "raw/pr1189_group_task_contract.py").write_text(
            'REVIEWER_ROLES = frozenset({"reviewer", "critic"})\nELEVATION_CAPABILITIES = frozenset({"approve"})\n',
            encoding="utf-8",
        )
        require(audit.inspect_live_intake(root, verify_pinned_hashes=False)["verifier_role_readonly_tension_detected"] is False, "no verifier in reviewer_roles")
        _write_mini_intake(root)
        (root / "raw/pr1030_delegate.py").write_text('READ_ONLY = {"critic", "scout", "verifier"}\n', encoding="utf-8")
        require(audit.inspect_live_intake(root, verify_pinned_hashes=False)["verifier_role_readonly_tension_detected"] is False, "verifier in delegate READ_ONLY")
        _write_mini_intake(root)

        # Missing PR1035 bounds (each regex clause individually!)
        (root / "raw/pr1035_group_knowledge.py").write_text("DEFAULT_MAX_CHARS = 16_000\n", encoding="utf-8")
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "missing items", "PR1035_BOUNDS_NOT_FOUND")
        (root / "raw/pr1035_group_knowledge.py").write_text("DEFAULT_MAX_ITEMS = 20\n", encoding="utf-8")
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "missing chars", "PR1035_BOUNDS_NOT_FOUND")
        _write_mini_intake(root)

        # Missing PR1200 retries, missing PR1218 jar SHA, missing file
        (root / "raw/pr1200_group_supervision.py").write_text("pass\n", encoding="utf-8")
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "missing retries", "PR1200_MAX_RETRIES_NOT_FOUND")
        _write_mini_intake(root)
        (root / "raw/pr1218_CI_INTERFACE.md").write_text("no sha\n", encoding="utf-8")
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "missing jar sha", "PR1218_TLA_JAR_SHA_NOT_FOUND")
        (root / "raw/pr1218_CI_INTERFACE.md").unlink()
        require_raises(ValueError, lambda: audit.inspect_live_intake(root, verify_pinned_hashes=False), "missing file", "MISSING_INTAKE_FILE")

    # 4. Pillar 1 check ablation (every individual check & strict int/schema guard flips passed=False)
    require(not audit.certify_intake_metrics("bad")["passed"], "pillar1 non-dict")
    m_flt = copy.deepcopy(audit.STANDALONE_INTAKE_FIXTURE)
    m_flt["pr1189_reviewer_roles"] = ["critic", "reviewer", "verifier", json.loads("1.5")]
    r_mflt = audit.certify_intake_metrics(m_flt)
    require((not r_mflt["passed"]) and r_mflt["checks"] == {"intake_metrics_schema_ok": False}, "pillar1 float")
    m_ex = copy.deepcopy(audit.STANDALONE_INTAKE_FIXTURE); m_ex["extra"] = 1
    require(not audit.certify_intake_metrics(m_ex)["passed"], "pillar1 extra key")
    require(audit._exact_int(0, 0) and not audit._exact_int(False, 0) and not audit._exact_int(1, 0), "_exact_int strict")

    bad_pref_bool = dict(audit.STANDALONE_INTAKE_FIXTURE["feature_register_prefixes"], A=True, C=7)
    bad_pref_zero = dict(audit.STANDALONE_INTAKE_FIXTURE["feature_register_prefixes"], A=0, C=8)
    bad_pref_keys = dict(audit.STANDALONE_INTAKE_FIXTURE["feature_register_prefixes"])
    del bad_pref_keys["A"]; bad_pref_keys["Z"] = 3
    for field, bad_val in [
        ("pinned_files_count", 9),
        ("feature_register_ids_count", 47),
        ("feature_register_prefixes", "not_dict"),
        ("feature_register_prefixes", bad_pref_keys),
        ("feature_register_prefixes", bad_pref_bool),
        ("feature_register_prefixes", bad_pref_zero),
        ("feature_register_prefixes", dict(audit.STANDALONE_INTAKE_FIXTURE["feature_register_prefixes"], A=1)),
        ("pr1019_modes", ["conductor"]),
        ("pr1035_max_items", 21),
        ("pr1035_max_chars", 16001),
        ("pr1189_elevation_capabilities_count", 18),
        ("pr1189_reviewer_roles", "verifier"),
        ("pr1189_reviewer_roles", ["critic", "reviewer"]),
        ("pr1030_delegate_read_only_roles", ("critic", "scout")),
        ("pr1030_delegate_read_only_roles", ["critic", "scout", "verifier"]),
        ("verifier_role_readonly_tension_detected", False),
        ("pr1200_max_retries_default", False),
        ("pr1200_max_retries_default", 1),
        ("pr1218_tla2tools_jar_sha256", "0" * 64),
    ]:
        m_bad = copy.deepcopy(audit.STANDALONE_INTAKE_FIXTURE)
        m_bad[field] = bad_val
        require(not audit.certify_intake_metrics(m_bad)["passed"], f"pillar1 {field}={bad_val!r} must fail")

    # 5. Aggregation conjunct ablations for _build_concurrency_suite, _build_two_zone_suite & run_audit
    orig_conc = oracle.certify_exo_concurrency_trace
    try:
        for fail_pid, flip_to in [
            ("plan-exo-001", False),
            ("plan-cex-i1", True),
            ("plan-cex-i2", True),
            ("plan-cex-i3", True),
            ("plan-cex-i4", True),
        ]:
            def _patched_conc(spec: dict[str, Any], _pid: str = fail_pid, _ft: bool = flip_to) -> dict[str, Any]:
                out = orig_conc(spec)
                if spec["plan_id"] == _pid:
                    out = dict(out, passed=_ft)
                return out
            oracle.certify_exo_concurrency_trace = _patched_conc
            require(not audit._build_concurrency_suite()["passed"], f"conc suite detects {fail_pid} flip")
    finally:
        oracle.certify_exo_concurrency_trace = orig_conc

    orig_ni = oracle.verify_observational_non_interference
    orig_tz = oracle.certify_two_zone_airlock
    try:
        oracle.verify_observational_non_interference = lambda r1, r2: dict(orig_ni(r1, r2), passed=False)
        require(not audit._build_two_zone_suite()["passed"], "two-zone detects ni fail")
        oracle.verify_observational_non_interference = orig_ni

        def _fail_ok_tz(spec: dict[str, Any]) -> dict[str, Any]:
            out = orig_tz(spec)
            if spec["zone_b"]["verifier_seat"] == "blinded-verifier-0":
                out = dict(out, passed=False)
            return out
        oracle.certify_two_zone_airlock = _fail_ok_tz
        require(not audit._build_two_zone_suite()["passed"], "two-zone detects compliant fail")

        def _pass_leak_tz(spec: dict[str, Any]) -> dict[str, Any]:
            out = orig_tz(spec)
            if spec["zone_b"]["verifier_seat"] == "alice-prover":
                out = dict(out, passed=True)
            return out
        oracle.certify_two_zone_airlock = _pass_leak_tz
        require(not audit._build_two_zone_suite()["passed"], "two-zone detects leaky pass")
    finally:
        oracle.verify_observational_non_interference = orig_ni
        oracle.certify_two_zone_airlock = orig_tz

    orig_p1 = audit.certify_intake_metrics
    orig_p2 = audit._build_concurrency_suite
    orig_p3 = audit._build_two_zone_suite
    try:
        audit.certify_intake_metrics = lambda m: dict(orig_p1(m), passed=False)
        r_f1 = audit.run_audit(live=False)
        require((not r_f1["all_gates_passed"]) and r_f1["verdict"] == "FAIL", "run_audit detects p1 fail")
        audit.certify_intake_metrics = orig_p1

        audit._build_concurrency_suite = lambda: dict(orig_p2(), passed=False)
        r_f2 = audit.run_audit(live=False)
        require((not r_f2["all_gates_passed"]) and r_f2["verdict"] == "FAIL", "run_audit detects p2 fail")
        audit._build_concurrency_suite = orig_p2

        audit._build_two_zone_suite = lambda: dict(orig_p3(), passed=False)
        r_f3 = audit.run_audit(live=False)
        require((not r_f3["all_gates_passed"]) and r_f3["verdict"] == "FAIL", "run_audit detects p3 fail")
    finally:
        audit.certify_intake_metrics = orig_p1
        audit._build_concurrency_suite = orig_p2
        audit._build_two_zone_suite = orig_p3

    # 6. CLI main flags (--standalone, --output, --json, --live, --intake-root, and exit-1 on FAIL)
    with tempfile.TemporaryDirectory(prefix="s8_cli_") as td:
        outp = Path(td) / "out.json"

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = audit.main(["--standalone", "--output", str(outp)])
        require(rc == 0 and outp.is_file() and buf.getvalue() == "", "cli --output silent stdout")

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = audit.main(["--standalone", "--output", str(outp), "--json"])
        require(rc == 0 and len(buf.getvalue()) > 10, "cli --output --json prints stdout")

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = audit.main(["--standalone"])
        require(rc == 0 and json.loads(buf.getvalue())["live_intake_recounted"] is False, "cli --standalone stdout")

        orig_inspect = audit.inspect_live_intake
        try:
            audit.inspect_live_intake = lambda p, verify_pinned_hashes=True: dict(audit.STANDALONE_INTAKE_FIXTURE)
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = audit.main(["--live"])
            require(rc == 0 and json.loads(buf.getvalue())["live_intake_recounted"] is True, "cli --live sets live")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = audit.main(["--intake-root", td])
            require(rc == 0 and json.loads(buf.getvalue())["live_intake_recounted"] is True, "cli --intake-root sets live")

            bad_fix = dict(audit.STANDALONE_INTAKE_FIXTURE, pinned_files_count=9)
            audit.inspect_live_intake = lambda p, verify_pinned_hashes=True: bad_fix
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = audit.main(["--live"])
            require(rc == 1 and json.loads(buf.getvalue())["verdict"] == "FAIL", "cli fail returns 1")
        finally:
            audit.inspect_live_intake = orig_inspect


def main() -> int:
    tests = [
        ("test_primitives_and_hygiene", test_primitives_and_hygiene),
        ("test_supervision_decide_exhaustive", test_supervision_decide_exhaustive),
        ("test_concurrency_certifier_all_guards", test_concurrency_certifier_all_guards),
        ("test_two_zone_airlock_and_non_interference", test_two_zone_airlock_and_non_interference),
        ("test_audit_live_known_answer_and_standalone", test_audit_live_known_answer_and_standalone),
    ]
    for name, fn in tests:
        fn()
        print(f"OK {name}")
    print(f"EXO_SWARM_R5_TESTS: PASS ({len(tests)}/{len(tests)} OK)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
