#!/usr/bin/env python3
"""PreToolUse gate for aletheia-hygiene (H1 read_file span, H2 excavation ban,
H3 per-turn inspection budget, read_board cap, H4 No-Claude-on-ML).

Blocks with `{"decision":"deny","reason":...}`; otherwise emits the policy
`pretool_passthrough_decision` (agy treats `{}` as a deny, so a decision is always
emitted; an internal crash fails open with `allow` and is logged). H1/H2/H3/read_board are
enforced only for the root swarm @coordinator (see hygiene_core role detection);
H4 applies to every role. Stdlib only; run as `python3 -I -B`.
"""

from __future__ import annotations

import os
import sys


def _fail_open(hook_name: str, payload: dict, exc: BaseException) -> int:
    """Import/load-time crash must never blank-deny: log + emit an explicit fail-open verdict.

    Self-contained (does not depend on `_core_loader`/`hygiene_core`, which may be
    the very thing that failed to import, e.g. a half-written core mid-edit).
    """
    import json
    import time

    msg = f"{hook_name}: bootstrap error {type(exc).__name__}: {str(exc)[:200]} (fail-open)"
    try:
        d = os.environ.get("ALETHEIA_HYGIENE_STATE_DIR", "").strip() or os.path.expanduser("~/.cache/aletheia-hygiene")
        os.makedirs(d, mode=0o700, exist_ok=True)
        with open(os.path.join(d, "hook_errors.log"), "a", encoding="utf-8") as handle:
            handle.write(time.strftime("%Y-%m-%dT%H:%M:%S") + " " + msg + "\n")
    except BaseException:
        pass
    try:
        sys.stderr.write("[aletheia-hygiene WARNING] " + msg + "\n")
        sys.stdout.write(json.dumps(payload, separators=(",", ":")) + "\n")
        sys.stdout.flush()
    except BaseException:
        pass
    return 0


sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    import _core_loader  # noqa: E402

    hc = _core_loader.load()
except BaseException as _exc:  # noqa: BLE001 - fail open on ANY bootstrap failure
    raise SystemExit(_fail_open("context_hygiene_pre", {"decision": "allow"}, _exc))


def decide(payload: dict[str, Any], policy: dict[str, Any]) -> dict[str, Any]:
    name = hc.tool_name(payload)
    args = hc.tool_args(payload)
    cwd = hc.payload_cwd(payload, args)
    sid = hc.safe_sid(payload.get("conversationId"))
    with hc.StateTxn(policy, sid) as st:
        role = hc.resolve_role(payload, policy, st)
        enforced = hc.is_enforced(role, policy)
        cmd = args.get("commandline")
        if name == "run_command" and isinstance(cmd, str):
            if enforced or policy["scope"].get("h4_applies_to_all_roles", True):
                msg = hc.check_h4_command(cmd, policy, cwd)
                if msg:
                    return hc.deny(st, msg)
            if enforced or policy["scope"].get("python_preflight_all_roles", True):
                msg = hc.check_python_command_preflight(cmd, policy, cwd)
                if msg:
                    return hc.deny(st, msg)
        if not enforced:
            return hc.passthrough(policy)
        hc.sync_input_hash(payload, st)
        if name in policy["h2_commands"]["banned_tools"]:
            return hc.deny(st, (
                f"[HYGIENE-H2 BLOCKED] `{name}` is banned in @coordinator (excavation MUST go to workers). "
                f"Brief a worker in scratch/PROMPT_*.md and launch it via scripts/ext_worker_run.py."
            ))
        if name == "read_board":
            msg = hc.check_read_board(args, policy)
            return hc.deny(st, msg) if msg else hc.passthrough(policy)
        if name == "read_file":
            msg, inspection = hc.check_read_file(args, policy, cwd)
            if msg:
                return hc.deny(st, msg)
        elif name == "run_command" and isinstance(cmd, str):
            verdict = hc.classify_command(cmd, policy, cwd)
            if verdict.violations:
                return hc.deny(st, verdict.violations[0])
            inspection = verdict.inspection
        else:
            return hc.passthrough(policy)
        if inspection:
            if hc.h3_exhausted(st, policy):
                return hc.deny(st, hc.h3_message(st, policy))
            st["turn_inspections"] = int(st["turn_inspections"]) + 1
        call = payload.get("toolCall")
        call_id = call.get("id") if isinstance(call, dict) else None
        if isinstance(call_id, str) and call_id:
            inflight = st["inflight"]
            if len(inflight) >= 32:
                for key in list(inflight)[: len(inflight) - 31]:
                    inflight.pop(key, None)
            inflight[call_id[:128]] = {"i": bool(inspection), "t": name}
    return hc.passthrough(policy)


if __name__ == "__main__":
    raise SystemExit(hc.run_hook("context_hygiene_pre", decide, fail_open={"decision": "allow"}))
