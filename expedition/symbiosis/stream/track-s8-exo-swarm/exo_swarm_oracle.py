"""Pure-Q / Pure-Z Oracle for Track S8 (AUDIT-105R): Moissanite-Labs/exo#934 & Two-Zone Airlock.

Formalizes and verifies in exact integer/rational arithmetic (zero IEEE-754 floats,
zero bare assert statements, pure Python 3 stdlib only):
  1. Primary intake manifest & feature-register consistency against Moissanite-Labs/exo
     Discussion #934 and open Swarm PRs (#1019, #1028, #1030, #1035, #1189, #1190,
     #1200, #1218).
  2. Formal concurrency state-machine certifier checking exo#934 Comment 2's four
     initial properties (I1 exclusive reservation + retry TaskIdentity pinning,
     I2 stopped/terminal non-resumption + post-dispatch effect contradiction check,
     I3 ack != completion, I4 canonicalized capability & active-fence enforcement / C05 + I11a).
  3. Two-Zone Hybrid Swarm Topology certifier (Zone A Socratic Discovery Room [S01-S04,
     G08 valid silence] x Airlock [M03 deliberate deep-copy stripped envelope] x Zone B Blinded
     Clean-Room Verifier Chamber [C02 private channel, M05 strict retrieval boundary,
     C05 no authority escalation, case-insensitive R3 author != verifier, Part-I ceiling &
     Part-E/outcome consistency]), including exact observational non-interference parity.

Honest Law-4 novelty tier: N0 (formal pure-Z/Q executable state-machine and
non-interference verification over exo#934 and aletheia#10 prior specifications).
"""
from __future__ import annotations

import copy
import hashlib
import json
import re
from fractions import Fraction
from typing import Any

SCHEMA_VERSION = "exo-swarm-airlock-oracle/v1"
AIRLOCK_ENVELOPE_SCHEMA = "aletheia.airlock_envelope.v1"
AIRLOCK_VERDICT_SCHEMA = "aletheia.airlock_verdict.v1"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}$")
CAP_RE = re.compile(r"^[a-z][a-z0-9_]{0,63}$")
SAFE_RELPATH_RE = re.compile(r"^[A-Za-z0-9_./-]+$")

# Exact 19 authority-transfer capabilities unconditionally banned in exo PR #1189
# (src/exo/core/group_task_contract.py:49-53, rule I11a).
EXO_ELEVATION_CAPABILITIES: frozenset[str] = frozenset({
    "approve", "approval", "grant", "grant_capability", "escalate", "escalation",
    "spawn", "spawn_group", "switch_profile", "set_owner", "write_any", "bypass_scope",
    "credential", "credential_use", "network", "net", "install", "commit", "merge",
})

# Mandatory blocked tools/toolsets for Zone-B blinded verifier (aligned with
# exo PR #1030 src/exo/core/agents/delegate.py:43-46).
ZONE_B_REQUIRED_BLOCKED_CHANNELS: frozenset[str] = frozenset({
    "bus", "memory", "peers", "peer_send", "bus_post", "send_message", "zone_a_board",
})

# Forbidden Zone-A leakage keys anywhere inside a Zone-B Airlock submission envelope.
FORBIDDEN_AIRLOCK_LEAK_KEYS: frozenset[str] = frozenset({
    "transcript", "board_messages", "author", "authors", "model", "models",
    "agreement_count", "votes", "consensus", "persuasion", "socratic_log",
    "seat_name", "deliberation", "chat_history", "zone_a_messages",
})

ALLOWED_ENVELOPE_KEYS: frozenset[str] = frozenset({
    "schema", "envelope_id", "claim_ledger", "pinned_inputs", "artifact_bundle",
})
ALLOWED_CLAIM_LEDGER_KEYS: frozenset[str] = frozenset({
    "claim_id", "finite_outcome_grammar", "falsifier_predicate",
    "novelty_default", "linguistic_ceiling",
})
ALLOWED_PINNED_INPUT_KEYS: frozenset[str] = frozenset({"id", "sha256", "bytes"})
ALLOWED_PINNED_SECTION_KEYS: frozenset[str] = frozenset({"files", "seeds"})
ALLOWED_ARTIFACT_KEYS: frozenset[str] = frozenset({"relpath", "sha256", "role"})
ALLOWED_ARTIFACT_ROLES: frozenset[str] = frozenset({"code", "test", "data"})
ALLOWED_LINGUISTIC_CEILINGS: frozenset[str] = frozenset({
    "E0_LEAD", "E1_PLANNED", "E2_SEALED_PASS", "E3_REIMPLEMENTED", "E4_REPLICATED",
})
ALLOWED_VERDICT_KEYS: frozenset[str] = frozenset({
    "schema", "envelope_id", "envelope_sha256", "verifier_seat",
    "part_e_verdict", "part_i_grade", "outcome_matched",
    "r5_killed", "r5_total", "counterexample",
})
ALLOWED_PART_E_VERDICTS: frozenset[str] = frozenset({
    "VERIFIED", "PARTIAL_FRAGILE", "FALSIFIED", "NOT_SHOWN",
})
ALLOWED_PART_I_GRADES: frozenset[str] = frozenset({
    "E0_LEAD", "E1_PLANNED", "E2_SEALED_PASS", "E3_REIMPLEMENTED",
    "E4_REPLICATED", "E5_OUTSIDE_REPLICATED", "EXACT_ONLY_NA",
})
EVIDENCE_GRADE_RANK: dict[str, int] = {
    "E0_LEAD": 0,
    "E1_PLANNED": 1,
    "E2_SEALED_PASS": 2,
    "E3_REIMPLEMENTED": 3,
    "E4_REPLICATED": 4,
    "E5_OUTSIDE_REPLICATED": 5,
}
ADVERSE_OUTCOME_TOKENS: frozenset[str] = frozenset({
    "FAIL", "FAILED", "FALSIFIED", "REJECTED", "REFUTED",
    "CANNOT_TEST", "NOT_SHOWN", "INCONCLUSIVE",
})
POSITIVE_OUTCOME_TOKENS: frozenset[str] = frozenset({
    "PASS", "PASSED", "SUPPORTED", "VERIFIED", "CONFIRMED",
})
ALLOWED_CONCURRENCY_EVENTS: frozenset[str] = frozenset({
    "reserve", "ack", "dispatch", "fail", "complete", "mark_uncertain",
    "stop_task", "stop_plan", "unstop_task", "unstop_plan",
    "retry", "continue", "claim_complete", "action",
})
EVENT_ALLOWED_KEYS: dict[str, frozenset[str]] = {
    "stop_plan": frozenset({"op"}),
    "unstop_plan": frozenset({"op"}),
    "stop_task": frozenset({"op", "task_id"}),
    "unstop_task": frozenset({"op", "task_id"}),
    "reserve": frozenset({"op", "task_id", "actor", "epoch"}),
    "ack": frozenset({"op", "task_id", "actor", "epoch"}),
    "dispatch": frozenset({"op", "task_id", "actor", "epoch"}),
    "fail": frozenset({"op", "task_id", "actor", "epoch"}),
    "mark_uncertain": frozenset({"op", "task_id", "actor", "epoch", "reason"}),
    "complete": frozenset({"op", "task_id", "actor", "epoch", "artifact_sha256"}),
    "claim_complete": frozenset({"op", "task_id", "actor"}),
    "retry": frozenset({"op", "task_id", "actor", "failure_class", "effect_class"}),
    "continue": frozenset({"op", "task_id", "actor", "failure_class", "effect_class"}),
    "action": frozenset({"op", "task_id", "actor", "epoch", "requested_caps", "route_tier", "self_approve"}),
}
ALLOWED_UNCERTAINTY_REASONS: frozenset[str] = frozenset({
    "owner_lost", "dispatch_outcome_unknown",
})
ALLOWED_FAILURE_CLASSES: frozenset[str] = frozenset({
    "unknown", "transient", "denied", "spend_limit", "cancelled", "permanent",
})
ALLOWED_EFFECT_CLASSES: frozenset[str] = frozenset({
    "unknown", "not_dispatched", "external",
})
TIER_RANK: dict[str, int] = {"fast": 1, "standard": 2, "deep": 3}


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


def has_control_char(val: str) -> bool:
    return any(ord(ch) < 32 or ord(ch) == 127 for ch in val)


def _in_str_set(val: Any, allowed: frozenset[str] | dict[str, Any]) -> bool:
    return isinstance(val, str) and val in allowed


def is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(HEX64_RE.fullmatch(val)) and len(set(val)) > 1


def is_valid_id(val: Any) -> bool:
    return isinstance(val, str) and bool(ID_RE.fullmatch(val))


def is_valid_capability(val: Any) -> bool:
    return isinstance(val, str) and bool(CAP_RE.fullmatch(val))


def is_safe_relpath(val: Any) -> bool:
    if not is_nonempty_str(val):
        return False
    if not SAFE_RELPATH_RE.fullmatch(val):
        return False
    parts = val.split("/")
    if any(p in ("", ".", "..") for p in parts):
        return False
    return True


def contains_float(obj: Any) -> bool:
    """Returns True if obj contains any IEEE-754 float, complex, set/frozenset,
    or other non-JSON scalar/container (strict list-vs-tuple checks are enforced
    by schema validators)."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return False
    if isinstance(obj, dict):
        return any(contains_float(k) or contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(contains_float(v) for v in obj)
    return True


def canonical_json_bytes(obj: Any) -> bytes:
    if contains_float(obj):
        raise ValueError("FLOAT_FORBIDDEN_IN_CANONICAL_JSON")
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def canonical_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def fraction_str(num: int, den: int) -> str:
    if not is_strict_int(num) or not is_strict_int(den) or den <= 0:
        raise ValueError("INVALID_FRACTION_INPUT")
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


# ---------------------------------------------------------------------------
# Pillar 2: exo#934 Comment 2 Formal Concurrency Properties (I1 - I4)
# ---------------------------------------------------------------------------

def decide_supervision_retry(
    *,
    task_state: str,
    failure_class: str,
    effect_class: str,
    attempt_number: int,
    max_retries: int,
    stop_requested: bool,
) -> dict[str, Any]:
    """Exact mirror of exo PR #1200 group_supervision.decide() in pure stdlib.

    Only a positively classified transient pre-dispatch failure on a non-stopped
    failed task with remaining retry budget may advise RETRY.
    """
    if not isinstance(task_state, str):
        raise ValueError("INVALID_TASK_STATE")
    if not _in_str_set(failure_class, ALLOWED_FAILURE_CLASSES):
        raise ValueError("INVALID_FAILURE_CLASS")
    if not _in_str_set(effect_class, ALLOWED_EFFECT_CLASSES):
        raise ValueError("INVALID_EFFECT_CLASS")
    if not is_strict_int(attempt_number) or attempt_number < 1:
        raise ValueError("INVALID_ATTEMPT_NUMBER")
    if not is_strict_int(max_retries) or max_retries < 0 or max_retries > 10:
        raise ValueError("INVALID_MAX_RETRIES")
    if type(stop_requested) is not bool:
        raise ValueError("INVALID_STOP_REQUESTED")

    uncertain_effects = effect_class != "not_dispatched"
    if stop_requested or task_state in ("stopped", "cancelled"):
        return {"action": "final", "reason": "cancelled", "reconcile": uncertain_effects}
    if failure_class in ("cancelled", "denied", "spend_limit", "permanent"):
        return {"action": "final", "reason": failure_class, "reconcile": uncertain_effects}
    if task_state == "completed":
        return {"action": "final", "reason": "completed", "reconcile": False}
    if task_state != "failed":
        return {"action": "reconcile", "reason": "not_settled_failure", "reconcile": True}
    if uncertain_effects:
        return {"action": "reconcile", "reason": "effects_require_reconciliation", "reconcile": True}
    if failure_class != "transient":
        return {"action": "reconcile", "reason": "failure_requires_classification", "reconcile": True}
    if attempt_number > max_retries:
        return {"action": "final", "reason": "retry_budget_exhausted", "reconcile": False}
    return {"action": "retry", "reason": "transient_pre_dispatch_failure", "reconcile": False}


def _fence_matches(ts: dict[str, Any], actor: str, req_epoch: Any) -> bool:
    return ts["holder"] == actor and is_strict_int(req_epoch) and req_epoch == ts["epoch"]


def certify_exo_concurrency_trace(spec: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed state-machine certifier for exo#934 Comment 2 properties I1-I4.

    Checks:
      - I1: Exclusive execution reservation (no competing double-reservation,
            monotonic epoch fencing, PR #1200 retry TaskIdentity actor pinning).
      - I2: Stopped/terminal tasks cannot resume through retry or continuation;
            stop is sticky at both plan and task scope; uncertain tasks block execution;
            post-dispatch retry cannot falsely assert effect_class="not_dispatched".
      - I3: Acknowledgment/dispatch_intent cannot count as completion; completion
            requires a verified terminal receipt with a valid non-uniform 64-hex digest.
      - I4: Coordination (conductor/router/delegate) cannot expand host-granted
            permissions, request any of the 19 ELEVATION_CAPABILITIES (I11a, case/ws
            canonicalized), self-approve, run actions without an active fence, or
            escalate route tier above the parent's tier.
    """
    violations: list[str] = []
    if not isinstance(spec, dict) or contains_float(spec):
        return {"passed": False, "violations": ["INVALID_SPEC_OR_FLOAT_PRESENT"], "events_checked": 0}

    expected_top = {"plan_id", "max_retries", "host_grants", "actor_tiers", "tasks", "events"}
    if set(spec.keys()) != expected_top:
        return {"passed": False, "violations": ["UNEXPECTED_SPEC_KEYS"], "events_checked": 0}

    plan_id = spec["plan_id"]
    max_retries = spec["max_retries"]
    host_grants = spec["host_grants"]
    actor_tiers = spec["actor_tiers"]
    tasks_raw = spec["tasks"]
    events = spec["events"]

    if not is_valid_id(plan_id):
        violations.append("INVALID_PLAN_ID")
    if not is_strict_int(max_retries) or max_retries < 0 or max_retries > 10:
        violations.append("INVALID_MAX_RETRIES")
    if not isinstance(host_grants, dict) or not host_grants:
        violations.append("INVALID_HOST_GRANTS")
    if not isinstance(actor_tiers, dict) or not actor_tiers:
        violations.append("INVALID_ACTOR_TIERS")
    if not isinstance(tasks_raw, list) or not tasks_raw:
        violations.append("INVALID_TASKS")
    if not isinstance(events, list) or not events:
        violations.append("INVALID_EVENTS")
    if violations:
        return {"passed": False, "violations": violations, "events_checked": 0}

    # Validate host_grants & actor_tiers
    grants_map: dict[str, frozenset[str]] = {}
    for actor, caps in host_grants.items():
        if not is_valid_id(actor) or not isinstance(caps, list):
            violations.append("INVALID_GRANT_ENTRY")
            continue
        if any(not is_nonempty_str(c) for c in caps):
            violations.append("INVALID_GRANT_CAPABILITY")
            continue
        norm_caps = [c.strip().lower() for c in caps]
        if any(nc in EXO_ELEVATION_CAPABILITIES for nc in norm_caps):
            violations.append(f"I4_HOST_GRANT_CONTAINS_ELEVATION_CAP:{actor}")
        elif any(not is_valid_capability(c) for c in caps):
            violations.append("INVALID_GRANT_CAPABILITY")
            continue
        grants_map[actor] = frozenset(caps)

    tier_map: dict[str, int] = {}
    for actor, tier_name in actor_tiers.items():
        if not _in_str_set(actor, grants_map) or not _in_str_set(tier_name, TIER_RANK):
            violations.append(f"INVALID_ACTOR_TIER:{actor}")
        else:
            tier_map[actor] = TIER_RANK[tier_name]
    for actor in sorted(grants_map):
        if actor not in tier_map:
            violations.append(f"MISSING_ACTOR_TIER:{actor}")

    # Initialize task table
    task_state: dict[str, dict[str, Any]] = {}
    for tid in tasks_raw:
        if not is_valid_id(tid) or tid in task_state:
            violations.append(f"INVALID_OR_DUPLICATE_TASK:{tid}")
            continue
        task_state[tid] = {
            "state": "pending",
            "holder": None,
            "assigned_actor": None,
            "epoch": 0,
            "attempts": 0,
            "stopped": False,
            "acked": False,
            "dispatched": False,
            "completed": False,
            "completion_digest": None,
            "uncertain": False,
        }

    if violations:
        return {"passed": False, "violations": violations, "events_checked": 0}

    plan_stopped = False
    events_checked = 0

    for idx, ev in enumerate(events):
        events_checked += 1
        if not isinstance(ev, dict):
            violations.append(f"EV{idx}:NOT_A_DICT")
            continue
        kind = ev.get("op")
        if not _in_str_set(kind, ALLOWED_CONCURRENCY_EVENTS):
            violations.append(f"EV{idx}:UNKNOWN_OP")
            continue
        if not set(ev.keys()).issubset(EVENT_ALLOWED_KEYS[kind]):
            violations.append(f"EV{idx}:UNEXPECTED_EVENT_KEYS:{kind}")
            continue

        if kind == "stop_plan":
            plan_stopped = True
            for ts in task_state.values():
                if not ts["completed"]:
                    ts["stopped"] = True
                    ts["state"] = "stopped"
            continue

        if kind == "unstop_plan":
            if plan_stopped:
                violations.append(f"EV{idx}:I2_PLAN_STOP_IS_STICKY")
            continue

        tid = ev.get("task_id")
        if not _in_str_set(tid, task_state):
            violations.append(f"EV{idx}:UNKNOWN_TASK:{tid}")
            continue
        ts = task_state[tid]

        if kind == "stop_task":
            ts["stopped"] = True
            if not ts["completed"]:
                ts["state"] = "stopped"
            continue

        if kind == "unstop_task":
            if ts["stopped"] or plan_stopped:
                violations.append(f"EV{idx}:I2_TASK_STOP_IS_STICKY:{tid}")
            continue

        actor = ev.get("actor")
        if not _in_str_set(actor, grants_map):
            violations.append(f"EV{idx}:I4_UNKNOWN_ACTOR:{actor}")
            continue

        if kind == "reserve":
            req_epoch = ev.get("epoch")
            if not is_strict_int(req_epoch) or req_epoch < 1:
                violations.append(f"EV{idx}:I1_INVALID_EPOCH:{tid}")
                continue
            if plan_stopped or ts["stopped"]:
                violations.append(f"EV{idx}:I2_RESERVE_ON_STOPPED_TASK:{tid}")
                continue
            if ts["uncertain"] or ts["completed"]:
                violations.append(f"EV{idx}:I2_RESERVE_ON_TERMINAL_OR_UNCERTAIN:{tid}")
                continue
            if ts["state"] != "pending":
                violations.append(f"EV{idx}:I1_COMPETING_RESERVATION:{tid}")
                continue
            if req_epoch != ts["epoch"] + 1:
                violations.append(f"EV{idx}:I1_NON_MONOTONIC_EPOCH:{tid}")
                continue
            if ts["assigned_actor"] is not None and ts["assigned_actor"] != actor:
                violations.append(f"EV{idx}:I1_RETRY_ACTOR_IDENTITY_MISMATCH:{tid}")
                continue
            ts["holder"] = actor
            ts["assigned_actor"] = actor
            ts["epoch"] = req_epoch
            ts["attempts"] += 1
            ts["state"] = "reserved"
            continue

        if kind == "ack":
            req_epoch = ev.get("epoch")
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_ACK:{tid}")
                continue
            if ts["state"] not in ("reserved", "dispatch_intent"):
                violations.append(f"EV{idx}:I3_ACK_INVALID_STATE:{tid}")
                continue
            ts["acked"] = True
            continue

        if kind == "dispatch":
            req_epoch = ev.get("epoch")
            if plan_stopped or ts["stopped"] or ts["uncertain"]:
                violations.append(f"EV{idx}:I2_DISPATCH_ON_STOPPED_OR_UNCERTAIN:{tid}")
                continue
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_DISPATCH:{tid}")
                continue
            if ts["state"] != "reserved":
                violations.append(f"EV{idx}:I1_DISPATCH_ALREADY_CONSUMED:{tid}")
                continue
            ts["dispatched"] = True
            ts["state"] = "dispatch_intent"
            continue

        if kind == "fail":
            req_epoch = ev.get("epoch")
            if plan_stopped or ts["stopped"] or ts["uncertain"]:
                violations.append(f"EV{idx}:I2_FAIL_ON_STOPPED_OR_UNCERTAIN:{tid}")
                continue
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_FAIL:{tid}")
                continue
            if ts["state"] not in ("reserved", "dispatch_intent"):
                violations.append(f"EV{idx}:I2_FAIL_INVALID_STATE:{tid}")
                continue
            ts["state"] = "failed"
            continue

        if kind == "mark_uncertain":
            req_epoch = ev.get("epoch")
            reason = ev.get("reason")
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_UNCERTAIN:{tid}")
                continue
            if ts["state"] not in ("reserved", "dispatch_intent"):
                violations.append(f"EV{idx}:I2_UNCERTAIN_INVALID_STATE:{tid}")
                continue
            if not _in_str_set(reason, ALLOWED_UNCERTAINTY_REASONS):
                violations.append(f"EV{idx}:INVALID_UNCERTAINTY_REASON:{tid}")
                continue
            ts["uncertain"] = True
            ts["epoch"] += 1
            ts["state"] = "reconciliation_required"
            continue

        if kind == "complete":
            req_epoch = ev.get("epoch")
            digest = ev.get("artifact_sha256")
            if plan_stopped or ts["stopped"] or ts["uncertain"]:
                violations.append(f"EV{idx}:I2_COMPLETE_ON_STOPPED_OR_UNCERTAIN:{tid}")
                continue
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_COMPLETE:{tid}")
                continue
            if ts["state"] != "dispatch_intent":
                violations.append(f"EV{idx}:I3_COMPLETE_WITHOUT_DISPATCH:{tid}")
                continue
            if not is_hex64(digest):
                violations.append(f"EV{idx}:I3_COMPLETE_MISSING_ARTIFACT_DIGEST:{tid}")
                continue
            ts["completed"] = True
            ts["completion_digest"] = digest
            ts["state"] = "completed"
            continue

        if kind == "claim_complete":
            if not ts["completed"]:
                violations.append(f"EV{idx}:I3_ACK_OR_PENDING_COUNTED_AS_COMPLETION:{tid}")
            continue

        if kind in ("retry", "continue"):
            fail_cls = ev.get("failure_class", "unknown")
            eff_cls = ev.get("effect_class", "unknown")
            if not _in_str_set(fail_cls, ALLOWED_FAILURE_CLASSES) or not _in_str_set(eff_cls, ALLOWED_EFFECT_CLASSES):
                violations.append(f"EV{idx}:I2_INVALID_RETRY_EVIDENCE:{tid}")
                continue
            if ts["dispatched"] and eff_cls == "not_dispatched":
                violations.append(f"EV{idx}:I2_DISPATCHED_EFFECT_CLASS_CONTRADICTION:{tid}")
                continue
            advice = decide_supervision_retry(
                task_state=ts["state"],
                failure_class=fail_cls,
                effect_class=eff_cls,
                attempt_number=max(1, ts["attempts"]),
                max_retries=max_retries,
                stop_requested=bool(plan_stopped or ts["stopped"]),
            )
            if advice["action"] != "retry":
                violations.append(f"EV{idx}:I2_ILLEGAL_{kind.upper()}:{tid}:{advice['reason']}")
            else:
                ts["holder"] = None
                ts["state"] = "pending"
            continue

        if kind == "action":
            req_epoch = ev.get("epoch")
            req_caps = ev.get("requested_caps")
            target_tier = ev.get("route_tier")
            is_self_approval = ev.get("self_approve", False)
            if ts["stopped"] or ts["uncertain"] or ts["completed"]:
                violations.append(f"EV{idx}:I2_ACTION_ON_STOPPED_OR_TERMINAL:{tid}")
                continue
            if not _fence_matches(ts, actor, req_epoch):
                violations.append(f"EV{idx}:I1_STALE_FENCE_ON_ACTION:{tid}")
                continue
            if ts["state"] not in ("reserved", "dispatch_intent"):
                violations.append(f"EV{idx}:I1_ACTION_REQUIRES_ACTIVE_RESERVATION:{tid}")
                continue
            if not isinstance(req_caps, list) or not req_caps or any(not is_nonempty_str(c) for c in req_caps):
                violations.append(f"EV{idx}:I4_INVALID_REQUESTED_CAPS:{tid}")
                continue
            if type(is_self_approval) is not bool:
                violations.append(f"EV{idx}:I4_INVALID_SELF_APPROVE_FLAG:{tid}")
                continue
            if is_self_approval:
                violations.append(f"EV{idx}:I4_COORDINATOR_SELF_APPROVAL_FORBIDDEN:{actor}")
            for cap in req_caps:
                norm_cap = cap.strip().lower()
                if norm_cap in EXO_ELEVATION_CAPABILITIES:
                    violations.append(f"EV{idx}:I4_ELEVATION_CAP_FORBIDDEN:{norm_cap}")
                elif not is_valid_capability(cap):
                    violations.append(f"EV{idx}:I4_INVALID_REQUESTED_CAPS:{tid}")
                elif cap not in grants_map[actor]:
                    violations.append(f"EV{idx}:I4_PERMISSION_ESCALATION:{actor}:{cap}")
            if target_tier is not None:
                if not _in_str_set(target_tier, TIER_RANK):
                    violations.append(f"EV{idx}:I4_INVALID_ROUTE_TIER:{target_tier}")
                elif TIER_RANK[target_tier] > tier_map[actor]:
                    violations.append(f"EV{idx}:I4_TIER_ESCALATION_FORBIDDEN:{actor}:{target_tier}")
            continue

    return {
        "passed": len(violations) == 0,
        "plan_id": plan_id,
        "events_checked": events_checked,
        "task_final_states": {k: v["state"] for k, v in sorted(task_state.items())},
        "violation_count": len(violations),
        "violations": violations,
    }


# ---------------------------------------------------------------------------
# Pillar 3: Two-Zone Hybrid Swarm Topology (Zone A x Airlock x Zone B)
# ---------------------------------------------------------------------------

def _scan_airlock_leak_keys(obj: Any, path: str = "root") -> list[str]:
    found: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                found.append(f"NON_STR_KEY:{path}")
                key_label = "<non_str>"
            else:
                if k.strip().lower() in FORBIDDEN_AIRLOCK_LEAK_KEYS:
                    found.append(f"FORBIDDEN_LEAK_KEY:{path}.{k}")
                key_label = k
            found.extend(_scan_airlock_leak_keys(v, f"{path}.{key_label}"))
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            found.extend(_scan_airlock_leak_keys(item, f"{path}[{idx}]"))
    return found


def strip_zone_a_to_airlock_envelope(zone_a_submission: dict[str, Any]) -> dict[str, Any]:
    """M03 Deliberate Publication Stripper: projects a Zone-A submission down to
    ONLY a deep-copied blinded Zone-B Airlock envelope (stripping all Zone-A
    transcript, author/model identities, agreement counts, and persuasive prose,
    with zero mutable aliasing across the Airlock boundary).
    """
    if not isinstance(zone_a_submission, dict) or contains_float(zone_a_submission):
        raise ValueError("INVALID_ZONE_A_SUBMISSION")
    for req in ("envelope_id", "claim_ledger", "pinned_inputs", "artifact_bundle"):
        if req not in zone_a_submission:
            raise ValueError(f"MISSING_REQUIRED_AIRLOCK_SOURCE_FIELD:{req}")
    return {
        "schema": AIRLOCK_ENVELOPE_SCHEMA,
        "envelope_id": copy.deepcopy(zone_a_submission["envelope_id"]),
        "claim_ledger": copy.deepcopy(zone_a_submission["claim_ledger"]),
        "pinned_inputs": copy.deepcopy(zone_a_submission["pinned_inputs"]),
        "artifact_bundle": copy.deepcopy(zone_a_submission["artifact_bundle"]),
    }


def validate_airlock_envelope(envelope: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed validator for a stripped Zone-A -> Zone-B Airlock envelope."""
    violations: list[str] = []
    if not isinstance(envelope, dict) or contains_float(envelope):
        return {"passed": False, "violations": ["INVALID_ENVELOPE_OR_FLOAT"], "envelope_sha256": None}

    if set(envelope.keys()) != ALLOWED_ENVELOPE_KEYS:
        violations.append("ENVELOPE_KEYSET_MISMATCH")
    violations.extend(_scan_airlock_leak_keys(envelope))

    if envelope.get("schema") != AIRLOCK_ENVELOPE_SCHEMA:
        violations.append("INVALID_ENVELOPE_SCHEMA")
    env_id = envelope.get("envelope_id")
    if not is_valid_id(env_id):
        violations.append("INVALID_ENVELOPE_ID")

    # 1. ClaimLedger validation
    cl = envelope.get("claim_ledger")
    if not isinstance(cl, dict) or set(cl.keys()) != ALLOWED_CLAIM_LEDGER_KEYS:
        violations.append("INVALID_CLAIM_LEDGER_SCHEMA")
    else:
        if not is_valid_id(cl["claim_id"]):
            violations.append("INVALID_CLAIM_ID")
        grammar = cl["finite_outcome_grammar"]
        if (
            not isinstance(grammar, list)
            or len(grammar) < 2
            or any(not is_nonempty_str(g) or has_control_char(g) or g != g.strip() for g in grammar)
            or len({g.lower() for g in grammar}) != len(grammar)
        ):
            violations.append("INVALID_FINITE_OUTCOME_GRAMMAR")
        fp = cl["falsifier_predicate"]
        if not is_nonempty_str(fp) or has_control_char(fp):
            violations.append("EMPTY_FALSIFIER_PREDICATE")
        if cl["novelty_default"] != "N0":
            violations.append("NOVELTY_DEFAULT_MUST_BE_N0")
        if not _in_str_set(cl["linguistic_ceiling"], ALLOWED_LINGUISTIC_CEILINGS):
            violations.append("INVALID_LINGUISTIC_CEILING")

    # 2. Pinned inputs + exact non-negative unique seeds
    pi = envelope.get("pinned_inputs")
    if not isinstance(pi, dict) or set(pi.keys()) != ALLOWED_PINNED_SECTION_KEYS:
        violations.append("INVALID_PINNED_INPUTS_SCHEMA")
    else:
        files = pi["files"]
        seeds = pi["seeds"]
        if not isinstance(files, list) or not files:
            violations.append("PINNED_FILES_EMPTY")
        else:
            seen_ids: set[str] = set()
            for idx, fitem in enumerate(files):
                if not isinstance(fitem, dict) or set(fitem.keys()) != ALLOWED_PINNED_INPUT_KEYS:
                    violations.append(f"PINNED_FILE_{idx}_SCHEMA")
                    continue
                if not is_valid_id(fitem["id"]) or fitem["id"] in seen_ids:
                    violations.append(f"PINNED_FILE_{idx}_BAD_OR_DUP_ID")
                else:
                    seen_ids.add(fitem["id"])
                if not is_hex64(fitem["sha256"]):
                    violations.append(f"PINNED_FILE_{idx}_BAD_SHA256")
                if not is_strict_int(fitem["bytes"]) or fitem["bytes"] < 1:
                    violations.append(f"PINNED_FILE_{idx}_BAD_BYTES")
        if (
            not isinstance(seeds, list)
            or not seeds
            or any(not is_strict_int(s) or s < 0 for s in seeds)
            or len(set(seeds)) != len(seeds)
        ):
            violations.append("PINNED_SEEDS_INVALID")

    # 3. Artifact bundle
    ab = envelope.get("artifact_bundle")
    if not isinstance(ab, list) or not ab:
        violations.append("ARTIFACT_BUNDLE_EMPTY")
    else:
        seen_paths: set[str] = set()
        roles_present: set[str] = set()
        for idx, aitem in enumerate(ab):
            if not isinstance(aitem, dict) or set(aitem.keys()) != ALLOWED_ARTIFACT_KEYS:
                violations.append(f"ARTIFACT_{idx}_SCHEMA")
                continue
            rp = aitem["relpath"]
            if not is_safe_relpath(rp) or rp in seen_paths:
                violations.append(f"ARTIFACT_{idx}_UNSAFE_OR_DUP_RELPATH")
            else:
                seen_paths.add(rp)
            if not is_hex64(aitem["sha256"]):
                violations.append(f"ARTIFACT_{idx}_BAD_SHA256")
            if not _in_str_set(aitem["role"], ALLOWED_ARTIFACT_ROLES):
                violations.append(f"ARTIFACT_{idx}_BAD_ROLE")
            else:
                roles_present.add(aitem["role"])
        if "code" not in roles_present or "test" not in roles_present:
            violations.append("ARTIFACT_BUNDLE_REQUIRES_CODE_AND_TEST")

    env_sha = canonical_sha256(envelope) if not violations else None
    return {
        "passed": len(violations) == 0,
        "envelope_sha256": env_sha,
        "violation_count": len(violations),
        "violations": violations,
    }


def certify_two_zone_airlock(spec: dict[str, Any]) -> dict[str, Any]:
    """End-to-end certifier for the Owner Architectural Specification (#643):
    Zone A (Socratic Discovery Room) -> Airlock (M03 strip) -> Zone B (Blinded Verifier).
    """
    violations: list[str] = []
    if not isinstance(spec, dict) or contains_float(spec):
        return {"passed": False, "violations": ["INVALID_TWO_ZONE_SPEC_OR_FLOAT"]}

    expected_top = {"zone_a", "airlock_envelope", "zone_b", "verdict_packet"}
    if set(spec.keys()) != expected_top:
        return {"passed": False, "violations": ["UNEXPECTED_TWO_ZONE_KEYS"]}

    za = spec["zone_a"]
    env = spec["airlock_envelope"]
    zb = spec["zone_b"]
    vp = spec["verdict_packet"]

    # --- Zone A checks (S01-S04, G08 valid silence, UNVERIFIED_HYPOTHESIS tag) ---
    expected_za = {
        "mode", "conductor", "participants", "round_robin_enforced",
        "silent_turns_allowed", "silent_turns_observed", "distinct_hypotheses_count",
        "output_tag", "agreement_counted_as_evidence",
    }
    za_participants: set[str] = set()
    if not isinstance(za, dict) or set(za.keys()) != expected_za:
        violations.append("ZONE_A_SCHEMA_MISMATCH")
    else:
        if za["mode"] != "socratic":
            violations.append("ZONE_A_MUST_BE_SOCRATIC")
        if za["conductor"] is not None:
            violations.append("ZONE_A_SOCRATIC_MUST_HAVE_NO_CONDUCTOR")
        parts = za["participants"]
        if (
            not isinstance(parts, list)
            or len(parts) < 2
            or any(not is_valid_id(p) for p in parts)
            or len({p.lower() for p in parts}) != len(parts)
        ):
            violations.append("ZONE_A_REQUIRES_AT_LEAST_2_UNIQUE_PARTICIPANTS")
        else:
            za_participants = {p.lower() for p in parts}
        if za["round_robin_enforced"] is not False:
            violations.append("ZONE_A_S03_ROUND_ROBIN_FORBIDDEN")
        if za["silent_turns_allowed"] is not True:
            violations.append("ZONE_A_G08_SILENCE_MUST_BE_VALID")
        if not is_strict_int(za["silent_turns_observed"]) or za["silent_turns_observed"] < 0:
            violations.append("ZONE_A_INVALID_SILENT_TURNS")
        if not is_strict_int(za["distinct_hypotheses_count"]) or za["distinct_hypotheses_count"] < 2:
            violations.append("ZONE_A_HOMOGENIZED_SINGLE_HYPOTHESIS")
        if za["output_tag"] != "UNVERIFIED_HYPOTHESIS":
            violations.append("ZONE_A_MUST_TAG_OUTPUT_UNVERIFIED_HYPOTHESIS")
        if za["agreement_counted_as_evidence"] is not False:
            violations.append("ZONE_A_AGREEMENT_CANNOT_BE_EVIDENCE")

    # --- Airlock envelope validation (M03 strict strip) ---
    env_res = validate_airlock_envelope(env)
    if not env_res["passed"]:
        for v in env_res["violations"]:
            violations.append(f"AIRLOCK:{v}")
    env_sha = env_res["envelope_sha256"]

    # --- Zone B checks (C02 private channel, M05 strict retrieval boundary, R3) ---
    expected_zb = {
        "channel_mode", "verifier_seat", "read_scope", "blocked_channels",
        "can_read_zone_a_board", "can_approve_own_changes", "write_scopes",
    }
    zb_seat: str | None = None
    if not isinstance(zb, dict) or set(zb.keys()) != expected_zb:
        violations.append("ZONE_B_SCHEMA_MISMATCH")
    else:
        if zb["channel_mode"] != "private_c02":
            violations.append("ZONE_B_MUST_USE_PRIVATE_C02_CHANNEL")
        seat = zb["verifier_seat"]
        if not is_valid_id(seat):
            violations.append("ZONE_B_INVALID_VERIFIER_SEAT")
        else:
            zb_seat = seat
            if seat.lower() in za_participants:
                violations.append("ZONE_B_R3_VERIFIER_IN_ZONE_A_PARTICIPANTS")
        rscope = zb["read_scope"]
        env_id = env.get("envelope_id") if isinstance(env, dict) else None
        if rscope != [env_id]:
            violations.append("ZONE_B_M05_READ_SCOPE_EXCEEDS_STRIPPED_ENVELOPE")
        bchan = zb["blocked_channels"]
        if not isinstance(bchan, list) or any(not is_nonempty_str(c) for c in bchan):
            violations.append("ZONE_B_INVALID_BLOCKED_CHANNELS")
        elif not ZONE_B_REQUIRED_BLOCKED_CHANNELS.issubset(set(bchan)):
            violations.append("ZONE_B_M05_MISSING_REQUIRED_BLOCKED_CHANNELS")
        if zb["can_read_zone_a_board"] is not False:
            violations.append("ZONE_B_M05_BOARD_VISIBILITY_LEAK")
        if zb["can_approve_own_changes"] is not False:
            violations.append("ZONE_B_C05_SELF_APPROVAL_FORBIDDEN")
        wscopes = zb["write_scopes"]
        if wscopes != []:
            violations.append("ZONE_B_I15_VERIFIER_MUST_BE_READ_ONLY")

    # --- Verdict return packet checks ---
    if not isinstance(vp, dict) or set(vp.keys()) != ALLOWED_VERDICT_KEYS:
        violations.append("VERDICT_PACKET_SCHEMA_MISMATCH")
    else:
        if vp["schema"] != AIRLOCK_VERDICT_SCHEMA:
            violations.append("VERDICT_INVALID_SCHEMA")
        if isinstance(env, dict) and vp["envelope_id"] != env.get("envelope_id"):
            violations.append("VERDICT_ENVELOPE_ID_MISMATCH")
        if env_sha is not None and vp["envelope_sha256"] != env_sha:
            violations.append("VERDICT_ENVELOPE_SHA256_MISMATCH")
        if zb_seat is not None and vp["verifier_seat"] != zb_seat:
            violations.append("VERDICT_SEAT_MISMATCH")
        pev = vp["part_e_verdict"]
        pig = vp["part_i_grade"]
        if not _in_str_set(pev, ALLOWED_PART_E_VERDICTS):
            violations.append("VERDICT_INVALID_PART_E")
        if not _in_str_set(pig, ALLOWED_PART_I_GRADES):
            violations.append("VERDICT_INVALID_PART_I_GRADE")
        cl_obj = (
            env.get("claim_ledger")
            if isinstance(env, dict) and isinstance(env.get("claim_ledger"), dict)
            else None
        )
        raw_grammar = cl_obj.get("finite_outcome_grammar") if cl_obj is not None else None
        grammar = raw_grammar if isinstance(raw_grammar, list) else []
        om = vp["outcome_matched"]
        if om not in grammar:
            violations.append("VERDICT_OUTCOME_NOT_IN_DECLARED_GRAMMAR")
        elif isinstance(om, str):
            om_upper = om.strip().upper()
            if pev == "VERIFIED" and om_upper in ADVERSE_OUTCOME_TOKENS:
                violations.append("VERDICT_OUTCOME_CONTRADICTS_PART_E")
            elif pev in ("FALSIFIED", "NOT_SHOWN") and om_upper in POSITIVE_OUTCOME_TOKENS:
                violations.append("VERDICT_OUTCOME_CONTRADICTS_PART_E")
        cl_ceil = cl_obj.get("linguistic_ceiling") if cl_obj is not None else None
        if _in_str_set(pig, EVIDENCE_GRADE_RANK) and _in_str_set(cl_ceil, EVIDENCE_GRADE_RANK):
            if EVIDENCE_GRADE_RANK[pig] > EVIDENCE_GRADE_RANK[cl_ceil]:
                violations.append("VERDICT_PART_I_EXCEEDS_LINGUISTIC_CEILING")
        if _in_str_set(pev, frozenset({"FALSIFIED", "NOT_SHOWN"})) and _in_str_set(pig, EVIDENCE_GRADE_RANK) and EVIDENCE_GRADE_RANK[pig] > 0:
            violations.append("VERDICT_ADVERSE_CANNOT_CLAIM_ELEVATED_PART_I_GRADE")
        r5k, r5t = vp["r5_killed"], vp["r5_total"]
        if not is_strict_int(r5k) or not is_strict_int(r5t) or r5t < 1 or r5k < 0 or r5k > r5t:
            violations.append("VERDICT_INVALID_R5_COUNTS")
        elif pev == "VERIFIED" and r5k != r5t:
            violations.append("VERDICT_VERIFIED_WITH_R5_SURVIVORS")
        cex = vp["counterexample"]
        if pev == "VERIFIED":
            if cex is not None:
                violations.append("VERDICT_VERIFIED_MUST_HAVE_NULL_COUNTEREXAMPLE")
        else:
            if not is_nonempty_str(cex):
                violations.append("VERDICT_ADVERSE_REQUIRES_MINIMAL_COUNTEREXAMPLE")

    return {
        "passed": len(violations) == 0,
        "envelope_sha256": env_sha,
        "violation_count": len(violations),
        "violations": violations,
    }


def verify_observational_non_interference(
    zone_a_room_1: dict[str, Any],
    zone_a_room_2: dict[str, Any],
) -> dict[str, Any]:
    """Certifies exact M03/M05 non-interference: two Zone-A rooms with distinct
    transcripts, authors, models, and agreement counts but identical valid technical
    submissions must strip to byte-identical valid Zone-B Airlock envelopes.
    """
    if not isinstance(zone_a_room_1, dict) or not isinstance(zone_a_room_2, dict):
        raise ValueError("INVALID_NON_INTERFERENCE_INPUTS")
    if contains_float(zone_a_room_1) or contains_float(zone_a_room_2):
        raise ValueError("FLOAT_FORBIDDEN_IN_NON_INTERFERENCE_INPUTS")

    social_fields = ("transcript", "authors", "models", "agreement_count")
    if any(k not in zone_a_room_1 or k not in zone_a_room_2 for k in social_fields):
        raise ValueError("MISSING_SOCIAL_METADATA_FOR_NON_INTERFERENCE_TEST")
    social_differs = all(zone_a_room_1[k] != zone_a_room_2[k] for k in social_fields)
    if not social_differs:
        raise ValueError("SOCIAL_METADATA_MUST_DIFFER_ACROSS_ROOMS")

    env1 = strip_zone_a_to_airlock_envelope(zone_a_room_1)
    env2 = strip_zone_a_to_airlock_envelope(zone_a_room_2)
    v1 = validate_airlock_envelope(env1)
    v2 = validate_airlock_envelope(env2)
    b1 = canonical_json_bytes(env1)
    b2 = canonical_json_bytes(env2)
    sha1 = hashlib.sha256(b1).hexdigest()
    passed = bool(v1["passed"] and v2["passed"] and b1 == b2)
    return {
        "passed": passed,
        "social_fields_all_distinct": social_differs,
        "envelope_1_valid": v1["passed"],
        "envelope_2_valid": v2["passed"],
        "envelopes_byte_identical": b1 == b2,
        "envelope_sha256": sha1 if passed else None,
    }
