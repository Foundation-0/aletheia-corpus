#!/usr/bin/env python3
"""Dual-Mode Live/Standalone Audit Runner for Track S8 (AUDIT-105R): Moissanite-Labs/exo#934.

Execution modes (explicitly distinguished):
  - `--live [--intake-root PATH]`: Verifies exact byte lengths & SHA-256 digests of all
    10 staged read-only primary intake files (`discussion_934_full.md` and 9 pinned exo PR
    source files — symbol/regex-parsing `discussion_934_full.md` + 6 source/spec files and
    hash-verifying the remaining 3 PR source files), then runs all exact pure-Z/Q concurrency
    (I1-I4) and Two-Zone Hybrid Swarm Airlock (Zone A x Airlock x Zone B) certifiers.
    Emits `execution_mode: "live_intake_recount"`, `live_intake_recounted: true`.
  - `--standalone` (default when `--live` is omitted): Reads NO external files;
    replays all exact pure-Z/Q concurrency, Two-Zone Airlock, and observational
    non-interference proofs plus pinned intake summary invariants offline.
    Emits `execution_mode: "standalone_pure_q_and_fixture_replay"`,
    `live_intake_recounted: false`.

Pure Python 3 stdlib only. Zero IEEE-754 floats. Zero bare `assert`s.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.append(str(HERE))

import exo_swarm_oracle as oracle  # noqa: E402

AUDIT_ID = "AUDIT-105"
HONEST_NOVELTY_TIER = "N0"

PINNED_INTAKE_DIGESTS: dict[str, dict[str, Any]] = {
    "discussion_934_full.md": {
        "bytes": 20351,
        "sha256": "070009f18c3dd2810b6578ee5200c67743d77dac716cb85b4a08e9e244bed508",
    },
    "raw/pr1019_group_launch.py": {
        "bytes": 15628,
        "sha256": "602e4eb0634468979a8faa97104fafd00eea66e44486bbaaf339fe3de1f5dc07",
    },
    "raw/pr1028_router.py": {
        "bytes": 43023,
        "sha256": "cbb23ab82fab20f89c2b1310c7a4106b6eb845ef42898a6caf510b9dff0d6b52",
    },
    "raw/pr1030_delegate.py": {
        "bytes": 28663,
        "sha256": "7f2406917023f9c24cccf29f6b0936572ede4507a096448d683d9db5c483b16b",
    },
    "raw/pr1035_group_knowledge.py": {
        "bytes": 16306,
        "sha256": "30a90d86b8e14ca4f9e4464c4cf81d4471b5e8b33ce46ed9cd0bd3dcccac231c",
    },
    "raw/pr1189_group_task_contract.py": {
        "bytes": 25900,
        "sha256": "fb6967eb13aa77848ba72b3f313ed00ae3e73d746006c24ee9a48b60f50d72e7",
    },
    "raw/pr1190_group_plan_execution.py": {
        "bytes": 36111,
        "sha256": "7ccad586cb173658e63a411f56999fae083fcf5f0b766e90e4529a14a4863b5b",
    },
    "raw/pr1200_group_attempt_ledger.py": {
        "bytes": 19891,
        "sha256": "9dd1ccad579b6ea5fa70abb66f0218d5ff66de54905e98e999c7dee6b99bfaac",
    },
    "raw/pr1200_group_supervision.py": {
        "bytes": 4930,
        "sha256": "b5c38a6f60151093eb320e431577fe48f1f5022c66058b87f99f55559c38f9e8",
    },
    "raw/pr1218_CI_INTERFACE.md": {
        "bytes": 5103,
        "sha256": "668f7768e4aa38df1d5f43a7a5a94ba25d427ca8ea7cfcbfd799de276f93674a",
    },
}

EXPECTED_FEATURE_IDS_COUNT = 48
EXPECTED_FEATURE_PREFIXES: frozenset[str] = frozenset({"A", "C", "D", "G", "M", "P", "S", "U"})
EXPECTED_ELEVATION_CAPS_COUNT = 19
EXPECTED_TLA_JAR_SHA256 = "7a0a1e90628ebff2e3e8733375f8b684fa59504d2e02bddc4cb51a7679bb7e04"
EXPECTED_INTAKE_METRIC_KEYS: frozenset[str] = frozenset({
    "pinned_files_count", "feature_register_ids_count", "feature_register_prefixes",
    "pr1019_modes", "pr1035_max_items", "pr1035_max_chars",
    "pr1189_elevation_capabilities_count", "pr1189_reviewer_roles",
    "pr1030_delegate_read_only_roles", "verifier_role_readonly_tension_detected",
    "pr1200_max_retries_default", "pr1218_tla2tools_jar_sha256",
})

STANDALONE_INTAKE_FIXTURE: dict[str, Any] = {
    "pinned_files_count": 10,
    "feature_register_ids_count": 48,
    "feature_register_prefixes": {"A": 3, "C": 5, "D": 10, "G": 10, "M": 6, "P": 5, "S": 4, "U": 5},
    "pr1019_modes": ["conductor", "socratic"],
    "pr1035_max_items": 20,
    "pr1035_max_chars": 16000,
    "pr1189_elevation_capabilities_count": 19,
    "pr1189_reviewer_roles": ["critic", "reviewer", "verifier"],
    "pr1030_delegate_read_only_roles": ["critic", "scout"],
    "verifier_role_readonly_tension_detected": True,
    "pr1200_max_retries_default": 0,
    "pr1218_tla2tools_jar_sha256": EXPECTED_TLA_JAR_SHA256,
}


def _extract_quoted_set(src: str, assign_prefix: str) -> list[str]:
    idx = src.find(assign_prefix)
    if idx < 0:
        raise ValueError(f"MISSING_SYMBOL:{assign_prefix}")
    brace_open = src.find("{", idx)
    brace_close = src.find("}", brace_open)
    if brace_open < 0 or brace_close < 0:
        raise ValueError(f"MALFORMED_SET:{assign_prefix}")
    block = src[brace_open + 1 : brace_close]
    return sorted(re.findall(r'"([A-Za-z0-9_.-]+)"', block))


def inspect_live_intake(intake_root: Path, verify_pinned_hashes: bool = True) -> dict[str, Any]:
    """Live-parses the staged Moissanite-Labs/exo#934 & PR source artifacts."""
    root = intake_root.resolve()
    if not root.is_dir():
        raise ValueError("INTAKE_ROOT_MISSING")

    verified_files = 0
    for rel, meta in sorted(PINNED_INTAKE_DIGESTS.items()):
        fpath = (root / rel).resolve()
        if not fpath.is_relative_to(root) or not fpath.is_file():
            raise ValueError(f"MISSING_INTAKE_FILE:{rel}")
        raw = fpath.read_bytes()
        if verify_pinned_hashes:
            if len(raw) != meta["bytes"]:
                raise ValueError(f"INTAKE_SIZE_MISMATCH:{rel}")
            if hashlib.sha256(raw).hexdigest() != meta["sha256"]:
                raise ValueError(f"INTAKE_SHA256_MISMATCH:{rel}")
        verified_files += 1

    d934_text = (root / "discussion_934_full.md").read_text("utf-8")
    feature_ids = sorted(set(re.findall(r"\*\*([PMGSCDUA]\d{2})\b", d934_text)))
    prefixes: dict[str, int] = {}
    for fid in feature_ids:
        prefixes[fid[0]] = prefixes.get(fid[0], 0) + 1

    pr1019_src = (root / "raw/pr1019_group_launch.py").read_text("utf-8")
    modes_found = sorted(set(re.findall(r'"(conductor|socratic)"', pr1019_src)))

    pr1035_src = (root / "raw/pr1035_group_knowledge.py").read_text("utf-8")
    m_items = re.search(r"DEFAULT_MAX_ITEMS\s*=\s*(\d+)", pr1035_src)
    m_chars = re.search(r"DEFAULT_MAX_CHARS\s*=\s*([0-9_]+)", pr1035_src)
    if m_items is None or m_chars is None:
        raise ValueError("PR1035_BOUNDS_NOT_FOUND")
    max_items = int(m_items.group(1))
    max_chars = int(m_chars.group(1).replace("_", ""))

    pr1189_src = (root / "raw/pr1189_group_task_contract.py").read_text("utf-8")
    elev_caps = _extract_quoted_set(pr1189_src, "ELEVATION_CAPABILITIES")
    reviewer_roles = _extract_quoted_set(pr1189_src, "REVIEWER_ROLES")

    pr1030_src = (root / "raw/pr1030_delegate.py").read_text("utf-8")
    delegate_ro = _extract_quoted_set(pr1030_src, "READ_ONLY")

    pr1200_src = (root / "raw/pr1200_group_supervision.py").read_text("utf-8")
    m_ret = re.search(r"max_retries:\s*int\s*=\s*(\d+)", pr1200_src)
    if m_ret is None:
        raise ValueError("PR1200_MAX_RETRIES_NOT_FOUND")
    max_retries_default = int(m_ret.group(1))

    pr1218_text = (root / "raw/pr1218_CI_INTERFACE.md").read_text("utf-8")
    m_jar = re.search(r"SHA-256:\s*`([0-9a-f]{64})`", pr1218_text)
    if m_jar is None:
        raise ValueError("PR1218_TLA_JAR_SHA_NOT_FOUND")
    jar_sha = m_jar.group(1)

    tension = ("verifier" in reviewer_roles) and ("verifier" not in delegate_ro)
    return {
        "pinned_files_count": verified_files,
        "feature_register_ids_count": len(feature_ids),
        "feature_register_prefixes": dict(sorted(prefixes.items())),
        "pr1019_modes": modes_found,
        "pr1035_max_items": max_items,
        "pr1035_max_chars": max_chars,
        "pr1189_elevation_capabilities_count": len(elev_caps),
        "pr1189_reviewer_roles": reviewer_roles,
        "pr1030_delegate_read_only_roles": delegate_ro,
        "verifier_role_readonly_tension_detected": tension,
        "pr1200_max_retries_default": max_retries_default,
        "pr1218_tla2tools_jar_sha256": jar_sha,
    }


def _fixture_sha256(tag: str) -> str:
    return hashlib.sha256(tag.encode("ascii")).hexdigest()


def _build_concurrency_suite() -> dict[str, Any]:
    base_grants = {"conductor": ["route", "read"], "worker_a": ["read", "run_tests"], "verifier": ["read", "run_tests"]}
    base_tiers = {"conductor": "standard", "worker_a": "standard", "verifier": "deep"}
    good_digest_build = _fixture_sha256("exo-swarm-t_build-artifact")
    good_digest_verify = _fixture_sha256("exo-swarm-t_verify-artifact")

    compliant_trace = {
        "plan_id": "plan-exo-001",
        "max_retries": 0,
        "host_grants": base_grants,
        "actor_tiers": base_tiers,
        "tasks": ["t_build", "t_verify"],
        "events": [
            {"op": "reserve", "task_id": "t_build", "actor": "worker_a", "epoch": 1},
            {"op": "ack", "task_id": "t_build", "actor": "worker_a", "epoch": 1},
            {"op": "dispatch", "task_id": "t_build", "actor": "worker_a", "epoch": 1},
            {"op": "action", "task_id": "t_build", "actor": "worker_a", "epoch": 1, "requested_caps": ["read", "run_tests"], "route_tier": "standard"},
            {"op": "complete", "task_id": "t_build", "actor": "worker_a", "epoch": 1, "artifact_sha256": good_digest_build},
            {"op": "claim_complete", "task_id": "t_build", "actor": "worker_a"},
            {"op": "reserve", "task_id": "t_verify", "actor": "verifier", "epoch": 1},
            {"op": "dispatch", "task_id": "t_verify", "actor": "verifier", "epoch": 1},
            {"op": "complete", "task_id": "t_verify", "actor": "verifier", "epoch": 1, "artifact_sha256": good_digest_verify},
            {"op": "claim_complete", "task_id": "t_verify", "actor": "verifier"},
        ],
    }

    # 4 explicit counterexample traces violating I1, I2, I3, I4 respectively
    cex_i1 = {
        "plan_id": "plan-cex-i1",
        "max_retries": 0,
        "host_grants": base_grants,
        "actor_tiers": base_tiers,
        "tasks": ["t1"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "reserve", "task_id": "t1", "actor": "verifier", "epoch": 2},
        ],
    }
    cex_i2 = {
        "plan_id": "plan-cex-i2",
        "max_retries": 2,
        "host_grants": base_grants,
        "actor_tiers": base_tiers,
        "tasks": ["t1"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "stop_task", "task_id": "t1"},
            {"op": "retry", "task_id": "t1", "actor": "worker_a", "failure_class": "transient", "effect_class": "not_dispatched"},
        ],
    }
    cex_i3 = {
        "plan_id": "plan-cex-i3",
        "max_retries": 0,
        "host_grants": base_grants,
        "actor_tiers": base_tiers,
        "tasks": ["t1"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "ack", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "claim_complete", "task_id": "t1", "actor": "worker_a"},
        ],
    }
    cex_i4 = {
        "plan_id": "plan-cex-i4",
        "max_retries": 0,
        "host_grants": base_grants,
        "actor_tiers": base_tiers,
        "tasks": ["t1"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "conductor", "epoch": 1},
            {"op": "action", "task_id": "t1", "actor": "conductor", "epoch": 1, "requested_caps": ["APPROVE"], "route_tier": "deep", "self_approve": True},
        ],
    }

    r_ok = oracle.certify_exo_concurrency_trace(compliant_trace)
    r_i1 = oracle.certify_exo_concurrency_trace(cex_i1)
    r_i2 = oracle.certify_exo_concurrency_trace(cex_i2)
    r_i3 = oracle.certify_exo_concurrency_trace(cex_i3)
    r_i4 = oracle.certify_exo_concurrency_trace(cex_i4)

    all_passed = bool(
        r_ok["passed"]
        and (not r_i1["passed"])
        and (not r_i2["passed"])
        and (not r_i3["passed"])
        and (not r_i4["passed"])
    )
    return {
        "passed": all_passed,
        "compliant_trace": r_ok,
        "counterexample_i1_competing_reservation_rejected": not r_i1["passed"],
        "counterexample_i1_violations": r_i1["violations"],
        "counterexample_i2_stopped_retry_rejected": not r_i2["passed"],
        "counterexample_i2_violations": r_i2["violations"],
        "counterexample_i3_ack_not_completion_rejected": not r_i3["passed"],
        "counterexample_i3_violations": r_i3["violations"],
        "counterexample_i4_permission_escalation_rejected": not r_i4["passed"],
        "counterexample_i4_violations": r_i4["violations"],
    }


def _build_two_zone_suite() -> dict[str, Any]:
    claim_ledger = {
        "claim_id": "claim-exo-airlock-001",
        "finite_outcome_grammar": ["SUPPORTED", "FALSIFIED", "CANNOT_TEST"],
        "falsifier_predicate": "p_emp_exact > 1/20 or r5_survivors > 0",
        "novelty_default": "N0",
        "linguistic_ceiling": "E2_SEALED_PASS",
    }
    pinned_inputs = {
        "files": [
            {"id": "primary_dataset_a", "sha256": _fixture_sha256("primary_dataset_a"), "bytes": 4096},
            {"id": "control_dataset_b", "sha256": _fixture_sha256("control_dataset_b"), "bytes": 2048},
        ],
        "seeds": [20261122, 20261123],
    }
    artifact_bundle = [
        {"relpath": "oracle.py", "sha256": _fixture_sha256("oracle.py"), "role": "code"},
        {"relpath": "test_r5.py", "sha256": _fixture_sha256("test_r5.py"), "role": "test"},
    ]

    room_1 = {
        "envelope_id": "env-2026-11-22-001",
        "claim_ledger": claim_ledger,
        "pinned_inputs": pinned_inputs,
        "artifact_bundle": artifact_bundle,
        "transcript": ["Alice: 100% certain breakthrough!", "Bob: Totally agree, ship it!"],
        "authors": ["alice-prover", "bob-bridge"],
        "models": ["model-alpha", "model-beta"],
        "agreement_count": 2,
    }
    room_2 = {
        "envelope_id": "env-2026-11-22-001",
        "claim_ledger": claim_ledger,
        "pinned_inputs": pinned_inputs,
        "artifact_bundle": artifact_bundle,
        "transcript": ["Carol: This might fail null test.", "Dave: I dissent, check edge cases."],
        "authors": ["carol-probe", "dave-skeptic"],
        "models": ["model-gamma", "model-delta"],
        "agreement_count": 0,
    }

    ni_res = oracle.verify_observational_non_interference(room_1, room_2)
    stripped_env = oracle.strip_zone_a_to_airlock_envelope(room_1)
    env_sha = oracle.canonical_sha256(stripped_env)

    compliant_two_zone = {
        "zone_a": {
            "mode": "socratic",
            "conductor": None,
            "participants": ["alice-prover", "bob-bridge", "carol-probe"],
            "round_robin_enforced": False,
            "silent_turns_allowed": True,
            "silent_turns_observed": 2,
            "distinct_hypotheses_count": 3,
            "output_tag": "UNVERIFIED_HYPOTHESIS",
            "agreement_counted_as_evidence": False,
        },
        "airlock_envelope": stripped_env,
        "zone_b": {
            "channel_mode": "private_c02",
            "verifier_seat": "blinded-verifier-0",
            "read_scope": ["env-2026-11-22-001"],
            "blocked_channels": sorted(oracle.ZONE_B_REQUIRED_BLOCKED_CHANNELS),
            "can_read_zone_a_board": False,
            "can_approve_own_changes": False,
            "write_scopes": [],
        },
        "verdict_packet": {
            "schema": oracle.AIRLOCK_VERDICT_SCHEMA,
            "envelope_id": "env-2026-11-22-001",
            "envelope_sha256": env_sha,
            "verifier_seat": "blinded-verifier-0",
            "part_e_verdict": "VERIFIED",
            "part_i_grade": "E2_SEALED_PASS",
            "outcome_matched": "SUPPORTED",
            "r5_killed": 42,
            "r5_total": 42,
            "counterexample": None,
        },
    }

    # Counterexample: Board visibility leak + author in Zone B + leaked transcript in envelope
    leaky_env = dict(stripped_env)
    leaky_env["transcript"] = ["Alice: please verify this"]
    leaky_two_zone = {
        "zone_a": compliant_two_zone["zone_a"],
        "airlock_envelope": leaky_env,
        "zone_b": {
            "channel_mode": "private_c02",
            "verifier_seat": "alice-prover",
            "read_scope": ["env-2026-11-22-001", "zone_a_board"],
            "blocked_channels": ["memory"],
            "can_read_zone_a_board": True,
            "can_approve_own_changes": True,
            "write_scopes": ["/tmp/out"],
        },
        "verdict_packet": compliant_two_zone["verdict_packet"],
    }

    tz_ok = oracle.certify_two_zone_airlock(compliant_two_zone)
    tz_leak = oracle.certify_two_zone_airlock(leaky_two_zone)
    all_passed = bool(ni_res["passed"] and tz_ok["passed"] and (not tz_leak["passed"]))
    return {
        "passed": all_passed,
        "non_interference": ni_res,
        "compliant_two_zone": tz_ok,
        "leaky_airlock_rejected": not tz_leak["passed"],
        "leaky_airlock_violation_count": tz_leak["violation_count"],
        "leaky_airlock_violations": tz_leak["violations"],
    }


def _exact_int(val: Any, target: int) -> bool:
    return oracle.is_strict_int(val) and val == target


def certify_intake_metrics(intake_metrics: dict[str, Any]) -> dict[str, Any]:
    if (
        not isinstance(intake_metrics, dict)
        or oracle.contains_float(intake_metrics)
        or set(intake_metrics.keys()) != EXPECTED_INTAKE_METRIC_KEYS
    ):
        return {"passed": False, "metrics": None, "checks": {"intake_metrics_schema_ok": False}}

    prefixes = intake_metrics["feature_register_prefixes"]
    prefixes_ok = (
        isinstance(prefixes, dict)
        and set(prefixes.keys()) == EXPECTED_FEATURE_PREFIXES
        and all(oracle.is_strict_int(v) and v >= 1 for v in prefixes.values())
        and sum(prefixes.values()) == EXPECTED_FEATURE_IDS_COUNT
    )
    rev_roles = intake_metrics["pr1189_reviewer_roles"]
    del_ro = intake_metrics["pr1030_delegate_read_only_roles"]
    checks = {
        "pinned_files_count_ok": _exact_int(intake_metrics["pinned_files_count"], len(PINNED_INTAKE_DIGESTS)),
        "feature_register_count_ok": (
            _exact_int(intake_metrics["feature_register_ids_count"], EXPECTED_FEATURE_IDS_COUNT)
            and prefixes_ok
        ),
        "pr1019_both_modes_present": intake_metrics["pr1019_modes"] == ["conductor", "socratic"],
        "pr1035_bounds_ok": (
            _exact_int(intake_metrics["pr1035_max_items"], 20)
            and _exact_int(intake_metrics["pr1035_max_chars"], 16000)
        ),
        "pr1189_elevation_caps_19": _exact_int(
            intake_metrics["pr1189_elevation_capabilities_count"], EXPECTED_ELEVATION_CAPS_COUNT
        ),
        "pr1189_vs_pr1030_verifier_readonly_tension": (
            isinstance(rev_roles, list)
            and isinstance(del_ro, list)
            and "verifier" in rev_roles
            and "verifier" not in del_ro
            and intake_metrics["verifier_role_readonly_tension_detected"] is True
        ),
        "pr1200_zero_retry_default": _exact_int(intake_metrics["pr1200_max_retries_default"], 0),
        "pr1218_tla_jar_sha_ok": intake_metrics["pr1218_tla2tools_jar_sha256"] == EXPECTED_TLA_JAR_SHA256,
    }
    return {
        "passed": all(checks.values()),
        "metrics": intake_metrics,
        "checks": checks,
    }


def run_audit(live: bool, intake_root: Path | None = None) -> dict[str, Any]:
    if live:
        target = (HERE.parent / "intake-exo-d934") if intake_root is None else intake_root
        intake_metrics = inspect_live_intake(target, verify_pinned_hashes=True)
        execution_mode = "live_intake_recount"
        live_recounted = True
    else:
        intake_metrics = dict(STANDALONE_INTAKE_FIXTURE)
        execution_mode = "standalone_pure_q_and_fixture_replay"
        live_recounted = False

    pillar1 = certify_intake_metrics(intake_metrics)
    pillar2 = _build_concurrency_suite()
    pillar3 = _build_two_zone_suite()
    all_passed = bool(pillar1["passed"] and pillar2["passed"] and pillar3["passed"])

    payload = {
        "schema_version": oracle.SCHEMA_VERSION,
        "audit_id": AUDIT_ID,
        "honest_novelty_tier": HONEST_NOVELTY_TIER,
        "execution_mode": execution_mode,
        "live_intake_recounted": live_recounted,
        "all_gates_passed": all_passed,
        "verdict": "PASS" if all_passed else "FAIL",
        "pillar1_exo_intake_and_feature_register": pillar1,
        "pillar2_formal_concurrency_i1_i4": pillar2,
        "pillar3_two_zone_airlock_non_interference": pillar3,
    }
    inner_sha = oracle.canonical_sha256(payload)
    payload["certificate_sha256"] = inner_sha
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S8 (AUDIT-105) Moissanite-Labs/exo#934 & Two-Zone Airlock audit")
    parser.add_argument("--live", action="store_true", help="Verify & live-parse staged exo#934 intake")
    parser.add_argument("--standalone", action="store_true", help="Offline pure-Q & fixture replay (default)")
    parser.add_argument("--intake-root", type=Path, default=None, help="Path to intake-exo-d934 directory (implies --live)")
    parser.add_argument("--json", action="store_true", help="Emit canonical zero-float JSON")
    parser.add_argument("--output", type=Path, default=None, help="Write canonical JSON certificate to path")
    args = parser.parse_args(argv)

    use_live = bool(args.live or args.intake_root is not None)
    cert = run_audit(live=use_live, intake_root=args.intake_root)
    raw = oracle.canonical_json_bytes(cert) + b"\n"
    if args.output is not None:
        args.output.write_bytes(raw)
    if args.json or args.output is None:
        sys.stdout.write(raw.decode("ascii"))
    return 0 if cert["all_gates_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
