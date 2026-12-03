#!/usr/bin/env python3
"""Independent clean-room verification check for AUDIT-105R (Track S8: exo#934 & Two-Zone Airlock).

Zero floats, zero bare asserts, pure Python 3 stdlib only.
Verifies:
  1. All 10 pinned primary intake files in intake-exo-d934/ (exact byte lengths & SHA-256s),
     48 feature IDs across 8 prefixes, PR #1019/#1035/#1189/#1030/#1200/#1218 primary values,
     and PR #1189 vs PR #1030 verifier read-only tension.
  2. All 5 track-s8-exo-swarm/ deliverable SHA-256s, zero /home/ leaks, PYCACHE=0.
  3. Reproducible --live and --standalone certificate parity against committed JSON.
  4. All 4 #665 bypass closures (EXO105-BYPASS-01, 02a, 02b, 03) and all 6 #667
     Blinded Verifier-3 hardening closures with zero TypeError crashes and zero bypasses.
"""
from __future__ import annotations

import copy
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

EXP = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
S8 = EXP / "symbiosis/stream/track-s8-exo-swarm"
INTAKE = EXP / "symbiosis/stream/intake-exo-d934"

EXPECTED_FILES: dict[str, str] = {
    "exo_swarm_oracle.py": "277064d09b5b6a8b91de253e00bbc31a82dbff9bdcf693f68bf4f4c513e9c7dc",
    "exo_swarm_audit.py": "6601bf992ffabc19a39147cfb27d5cf9721edce06b13475172c420396c07edc7",
    "test_exo_swarm_r5.py": "7a43e08adefda7c2b5ffb3b36dd6da506a0be87e78919db239a3344588b87839",
    "exo_swarm_certificate.json": "6c7f750b1e94e4ab03667cda7c42dde553d2136002e15d4f07f29204b8b3ca44",
    "EXO_SWARM_AUDIT_REPORT.md": "403379a114ed6ef607759186105fcf2ee241a0a10aa191ad0003cea4bb7e4171",
}
EXPECTED_STANDALONE_SHA = "48654e6e978aa326fcac88a2fbbb7903d806db92aaa44a4c4de086c8b7060af8"
EXPECTED_R5_SHA = "ef4b48e16a7d6d2fa3624642b0360b2afe3584c76dcc510776d3c44114311e7a"

PINNED_INTAKE: dict[str, tuple[int, str]] = {
    "discussion_934_full.md": (20351, "070009f18c3dd2810b6578ee5200c67743d77dac716cb85b4a08e9e244bed508"),
    "raw/pr1019_group_launch.py": (15628, "602e4eb0634468979a8faa97104fafd00eea66e44486bbaaf339fe3de1f5dc07"),
    "raw/pr1028_router.py": (43023, "cbb23ab82fab20f89c2b1310c7a4106b6eb845ef42898a6caf510b9dff0d6b52"),
    "raw/pr1030_delegate.py": (28663, "7f2406917023f9c24cccf29f6b0936572ede4507a096448d683d9db5c483b16b"),
    "raw/pr1035_group_knowledge.py": (16306, "30a90d86b8e14ca4f9e4464c4cf81d4471b5e8b33ce46ed9cd0bd3dcccac231c"),
    "raw/pr1189_group_task_contract.py": (25900, "fb6967eb13aa77848ba72b3f313ed00ae3e73d746006c24ee9a48b60f50d72e7"),
    "raw/pr1190_group_plan_execution.py": (36111, "7ccad586cb173658e63a411f56999fae083fcf5f0b766e90e4529a14a4863b5b"),
    "raw/pr1200_group_attempt_ledger.py": (19891, "9dd1ccad579b6ea5fa70abb66f0218d5ff66de54905e98e999c7dee6b99bfaac"),
    "raw/pr1200_group_supervision.py": (4930, "b5c38a6f60151093eb320e431577fe48f1f5022c66058b87f99f55559c38f9e8"),
    "raw/pr1218_CI_INTERFACE.md": (5103, "668f7768e4aa38df1d5f43a7a5a94ba25d427ca8ea7cfcbfd799de276f93674a"),
}


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _has_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(v) for v in obj)
    return False


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. File SHAs, zero /home/ leaks, zero pycache
    shas_ok = True
    leaks = 0
    for fn, exp in EXPECTED_FILES.items():
        p = S8 / fn
        if not p.is_file():
            shas_ok = False
            continue
        raw = p.read_bytes()
        if _sha256_bytes(raw) != exp:
            shas_ok = False
        if b"/home/" in raw:
            leaks += 1
    checks["deliverable_shas_match"] = shas_ok
    checks["zero_home_leaks_and_pycache"] = (leaks == 0) and (len(list(S8.rglob("__pycache__"))) == 0)

    # 2. Independent raw intake verification
    intake_ok = True
    for rel, (exp_len, exp_sha) in PINNED_INTAKE.items():
        p = INTAKE / rel
        if not p.is_file():
            intake_ok = False
            continue
        raw = p.read_bytes()
        if len(raw) != exp_len or _sha256_bytes(raw) != exp_sha:
            intake_ok = False
    d934 = (INTAKE / "discussion_934_full.md").read_text(encoding="utf-8")
    fids = sorted(set(re.findall(r"\*\*([PMGSCDUA]\d{2})\b", d934)))
    pr1189 = (INTAKE / "raw/pr1189_group_task_contract.py").read_text(encoding="utf-8")
    pr1030 = (INTAKE / "raw/pr1030_delegate.py").read_text(encoding="utf-8")
    rev_block = pr1189[pr1189.index("REVIEWER_ROLES"):]
    rev_roles = sorted(re.findall(r'"([a-z_]+)"', rev_block[rev_block.index("{") + 1 : rev_block.index("}")]))
    ro_block = pr1030[pr1030.index("READ_ONLY"):]
    ro_roles = sorted(re.findall(r'"([a-z_]+)"', ro_block[ro_block.index("{") + 1 : ro_block.index("}")]))
    checks["intake_10_files_and_48_features_and_tension"] = (
        intake_ok
        and len(fids) == 48
        and ("verifier" in rev_roles)
        and ("verifier" not in ro_roles)
    )

    # 3. Subprocess isolated -I parity for live, standalone, and R5 tests
    r_live = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", "exo_swarm_audit.py", "--live", "--intake-root", "../intake-exo-d934", "--json"],
        cwd=S8,
        capture_output=True,
    )
    r_stand = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", "exo_swarm_audit.py", "--standalone", "--json"],
        cwd=S8,
        capture_output=True,
    )
    r_r5 = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", "test_exo_swarm_r5.py"],
        cwd=S8,
        capture_output=True,
    )
    disk_cert_raw = (S8 / "exo_swarm_certificate.json").read_bytes()
    disk_cert = json.loads(disk_cert_raw.decode("ascii"))
    checks["live_matches_disk_and_zero_floats"] = (
        r_live.returncode == 0
        and r_live.stdout == disk_cert_raw
        and not _has_float(disk_cert)
        and disk_cert.get("all_gates_passed") is True
    )
    checks["standalone_and_r5_exact_shas"] = (
        r_stand.returncode == 0
        and _sha256_bytes(r_stand.stdout) == EXPECTED_STANDALONE_SHA
        and r_r5.returncode == 0
        and _sha256_bytes(r_r5.stdout + r_r5.stderr) == EXPECTED_R5_SHA
    )

    # 4. Direct adversarial regression tests against oracle & audit
    sys.path.insert(0, str(S8))
    import exo_swarm_oracle as o
    import exo_swarm_audit as a

    good_sha = _sha256_bytes(b"check-103-artifact")
    base_trace = {
        "plan_id": "plan-103",
        "max_retries": 2,
        "host_grants": {"worker_a": ["read", "run_tests"], "worker_b": ["read"]},
        "actor_tiers": {"worker_a": "standard", "worker_b": "fast"},
        "tasks": ["t1"],
        "events": [
            {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "dispatch", "task_id": "t1", "actor": "worker_a", "epoch": 1},
            {"op": "action", "task_id": "t1", "actor": "worker_a", "epoch": 1, "requested_caps": ["read"], "route_tier": "standard"},
            {"op": "complete", "task_id": "t1", "actor": "worker_a", "epoch": 1, "artifact_sha256": good_sha},
        ],
    }

    def _rejected(res: dict[str, Any]) -> bool:
        return isinstance(res, dict) and res.get("passed") is False

    # BYPASS-01: case/whitespace elevation caps in host_grants & action
    b01_ok = True
    for cap in ("APPROVE", " escalate ", "COMMIT", ""):
        t1 = copy.deepcopy(base_trace)
        t1["host_grants"]["worker_a"] = [cap]
        t2 = copy.deepcopy(base_trace)
        t2["events"][2]["requested_caps"] = [cap]
        if not (_rejected(o.certify_exo_concurrency_trace(t1)) and _rejected(o.certify_exo_concurrency_trace(t2))):
            b01_ok = False
    checks["closed_bypass01_case_ws_elevation_caps"] = b01_ok

    # BYPASS-02a: action on stopped/completed/unheld task
    t_stop = copy.deepcopy(base_trace)
    t_stop["events"] = [
        {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "stop_plan"},
        {"op": "action", "task_id": "t1", "actor": "worker_b", "epoch": 1, "requested_caps": ["read"]},
    ]
    t_after_done = copy.deepcopy(base_trace)
    t_after_done["events"].append({"op": "action", "task_id": "t1", "actor": "worker_a", "epoch": 1, "requested_caps": ["read"]})
    checks["closed_bypass02a_action_active_fence"] = (
        _rejected(o.certify_exo_concurrency_trace(t_stop))
        and _rejected(o.certify_exo_concurrency_trace(t_after_done))
    )

    # BYPASS-02b: fake not_dispatched after dispatch + retry actor identity swap
    t_dbl = copy.deepcopy(base_trace)
    t_dbl["events"] = [
        {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "dispatch", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "fail", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "retry", "task_id": "t1", "actor": "worker_a", "failure_class": "transient", "effect_class": "not_dispatched"},
    ]
    t_swap = copy.deepcopy(base_trace)
    t_swap["events"] = [
        {"op": "reserve", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "fail", "task_id": "t1", "actor": "worker_a", "epoch": 1},
        {"op": "retry", "task_id": "t1", "actor": "worker_a", "failure_class": "transient", "effect_class": "not_dispatched"},
        {"op": "reserve", "task_id": "t1", "actor": "worker_b", "epoch": 2},
    ]
    checks["closed_bypass02b_retry_dispatched_and_actor_pin"] = (
        _rejected(o.certify_exo_concurrency_trace(t_dbl))
        and _rejected(o.certify_exo_concurrency_trace(t_swap))
    )

    # BYPASS-03 + #667 Airlock/R3/ceiling/polarity/uniform-hex/deepcopy/tuple-ni
    cl = {"claim_id": "c-103", "finite_outcome_grammar": ["SUPPORTED", "FALSIFIED"], "falsifier_predicate": "x > 0", "novelty_default": "N0", "linguistic_ceiling": "E0_LEAD"}
    pi = {"files": [{"id": "f1", "sha256": good_sha, "bytes": 10}], "seeds": [1, 2]}
    ab = [{"relpath": "a.py", "sha256": good_sha, "role": "code"}, {"relpath": "t.py", "sha256": good_sha, "role": "test"}]
    room = {"envelope_id": "env-103", "claim_ledger": cl, "pinned_inputs": pi, "artifact_bundle": ab, "transcript": ["hi"], "authors": ["a"], "models": ["m"], "agreement_count": 1}
    env = o.strip_zone_a_to_airlock_envelope(room)
    room["claim_ledger"]["claim_id"] = "MUTATED"
    deepcopy_ok = env["claim_ledger"]["claim_id"] == "c-103"
    env_sha = o.canonical_sha256(env)
    base_tz = {
        "zone_a": {"mode": "socratic", "conductor": None, "participants": ["alice-prover", "bob-bridge"], "round_robin_enforced": False, "silent_turns_allowed": True, "silent_turns_observed": 0, "distinct_hypotheses_count": 2, "output_tag": "UNVERIFIED_HYPOTHESIS", "agreement_counted_as_evidence": False},
        "airlock_envelope": env,
        "zone_b": {"channel_mode": "private_c02", "verifier_seat": "v-0", "read_scope": ["env-103"], "blocked_channels": sorted(o.ZONE_B_REQUIRED_BLOCKED_CHANNELS), "can_read_zone_a_board": False, "can_approve_own_changes": False, "write_scopes": []},
        "verdict_packet": {"schema": o.AIRLOCK_VERDICT_SCHEMA, "envelope_id": "env-103", "envelope_sha256": env_sha, "verifier_seat": "v-0", "part_e_verdict": "VERIFIED", "part_i_grade": "E0_LEAD", "outcome_matched": "SUPPORTED", "r5_killed": 10, "r5_total": 10, "counterexample": None},
    }
    tz_r3 = copy.deepcopy(base_tz)
    tz_r3["zone_b"]["verifier_seat"] = "Alice-Prover"
    tz_r3["verdict_packet"]["verifier_seat"] = "Alice-Prover"
    tz_ceil = copy.deepcopy(base_tz)
    tz_ceil["verdict_packet"]["part_i_grade"] = "E5_OUTSIDE_REPLICATED"
    tz_pol = copy.deepcopy(base_tz)
    tz_pol["verdict_packet"].update({"part_e_verdict": "FALSIFIED", "outcome_matched": "SUPPORTED", "counterexample": "cex"})
    checks["closed_bypass03_airlock_r3_ceiling_polarity_hex"] = (
        deepcopy_ok
        and (not o.is_hex64("0" * 64))
        and (not o.is_hex64("a" * 64))
        and o.certify_two_zone_airlock(base_tz)["passed"] is True
        and _rejected(o.certify_two_zone_airlock(tz_r3))
        and _rejected(o.certify_two_zone_airlock(tz_ceil))
        and _rejected(o.certify_two_zone_airlock(tz_pol))
    )

    # #667 container/unhashable/extra-key/tuple-ni/intake-bool probes
    t_list = copy.deepcopy(base_trace)
    t_list["events"][0]["op"] = ["reserve"]
    t_extra = copy.deepcopy(base_trace)
    t_extra["events"][0]["smuggle"] = 1
    t_set = copy.deepcopy(base_trace)
    t_set["events"][0]["epoch"] = {1}
    r_a = {"envelope_id": "env-103", "claim_ledger": copy.deepcopy(cl), "pinned_inputs": copy.deepcopy(pi), "artifact_bundle": copy.deepcopy(ab), "transcript": ["1"], "authors": ["a"], "models": ["m1"], "agreement_count": 1}
    r_b = {"envelope_id": "env-103", "claim_ledger": copy.deepcopy(cl), "pinned_inputs": {"files": copy.deepcopy(pi["files"]), "seeds": (1, 2)}, "artifact_bundle": copy.deepcopy(ab), "transcript": ["2"], "authors": ["b"], "models": ["m2"], "agreement_count": 0}
    m_bool = copy.deepcopy(a.STANDALONE_INTAKE_FIXTURE)
    m_bool["pr1200_max_retries_default"] = False
    leaks_nested = o._scan_airlock_leak_keys({"x": ({" TRANSCRIPT ": [1]},), 9: {"Author": "a"}})
    checks["closed_667_containers_unhashables_tuple_ni_intake_bool"] = (
        _rejected(o.certify_exo_concurrency_trace(t_list))
        and _rejected(o.certify_exo_concurrency_trace(t_extra))
        and _rejected(o.certify_exo_concurrency_trace(t_set))
        and _rejected(o.verify_observational_non_interference(r_a, r_b))
        and _rejected(a.certify_intake_metrics(m_bool))
        and any("TRANSCRIPT" in s for s in leaks_nested)
        and any("Author" in s for s in leaks_nested)
    )

    passed_count = sum(1 for v in checks.values() if v)
    out = {
        "audit_id": "AUDIT-105R",
        "check_id": "check_103_audit105r_exo_swarm",
        "checks": checks,
        "overall_clean": passed_count == len(checks),
        "passed_count": passed_count,
        "total_checks": len(checks),
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if out["overall_clean"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
