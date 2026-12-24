#!/usr/bin/env python3
"""Measure what every hook costs per turn, find worker slots whose launcher has died, and recheck recorded claims. Read-only.

`hooks` runs each command of `hooks.json` with a synthetic payload, state redirected to a temporary
directory, and reports median and worst latency, the sum per event/tool, and contract breaks (non-zero
exit, output that is not a JSON object, a PreToolUse reply without a decision).

`slots` lists held resource-pool locks. A worker inherits its slot lock, so a slot stays held when the
launcher (`ext_worker_run.py`, `host_resource_guard.py --exec`) is SIGKILLed; nothing then enforces the
worker's timeout. Such a slot is reported as `orphaned` with the pids that hold it. Nothing is killed.
(A flock vanishes with its last holder, so there are no stale locks to clean up.)

`claims` reports claims in `claim_ledger.py`'s database whose run is missing or failed, whose artifact is gone or
changed, or whose gate failed. It rehashes only files whose size or mtime changed; `claim_ledger.py verify` reads all.

Usage: runtime_doctor.py [hooks] [slots] [claims] [--runs N] [--json]      exit 0 fine, 1 problem found, 2 error
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import host_resource_guard as hrg

SCHEMA = "aletheia.runtime_doctor.v1"
SLOW_FRACTION = 0.5  # A hook is `slow` when its worst run used this share of its timeout.
SAMPLE_ARGS: dict[str, dict[str, Any]] = {
    "run_command": {"CommandLine": "git status --short | head -5"},
    "read_file": {"AbsolutePath": "/etc/hostname"},
    "write_file": {"TargetFile": "/tmp/aletheia_doctor_sample.txt", "CodeContent": "x"},
}
STATE_VARS = {  # Every hook's state location, so that a measurement never touches real session state.
    "ALETHEIA_HYGIENE_STATE_DIR": "hygiene", "ALETHEIA_AUTOPEEL_STATE": "autopeel/state.json",
    "ALETHEIA_SOP12_STATE_DIR": "sop12", "ALETHEIA_SOP26_STATE_DIR": "sop26", "PLUGIN_DATA": "plugin_data",
}


def load_hooks(plugin_root: Path) -> list[dict[str, Any]]:
    """`hooks.json` flattened to one row per (event, tool, command)."""
    config = json.loads((plugin_root / "hooks.json").read_text(encoding="utf-8"))
    rows: dict[tuple[str, str, str], dict[str, Any]] = {}
    for group in config.values():
        if not group.get("enabled", True):
            continue
        for event, entries in group.items():
            if not isinstance(entries, list):
                continue
            for entry in entries:
                for hook in entry.get("hooks", [entry]):
                    for tool in (entry.get("matcher") or "").split("|"):
                        key = (event, tool, hook["command"])
                        rows[key] = {"event": event, "tool": tool, "command": hook["command"], "timeout": float(hook.get("timeout", 60))}
    return list(rows.values())


def _payload(event: str, tool: str) -> bytes:
    body: dict[str, Any] = {"conversationId": "aletheia-runtime-doctor", "transcriptPath": "", "workspacePaths": []}
    if tool:
        body["toolCall"] = {"id": "doctor", "name": tool, "args": SAMPLE_ARGS.get(tool, {})}
    return json.dumps(body).encode()


def _contract_problem(event: str, rc: int, out: bytes) -> str:
    if rc != 0:
        return f"exit code {rc}"
    try:
        reply = json.loads(out) if out.strip() else None
    except ValueError:
        return "output is not JSON"
    if reply is not None and not isinstance(reply, dict):
        return "output is not a JSON object"
    if event == "PreToolUse" and "decision" not in (reply or {}):
        return "PreToolUse reply has no decision"
    return ""


def profile_hooks(plugin_root: Path, runs: int) -> dict[str, Any]:
    """Time each hook `runs` times after one warm-up run, one process at a time."""
    rows = load_hooks(plugin_root)
    with tempfile.TemporaryDirectory(prefix="aletheia_doctor_") as tmp:
        env = {**os.environ, **{name: str(Path(tmp) / rel) for name, rel in STATE_VARS.items()}}
        for row in rows:
            times: list[float] = []
            row["problem"] = ""
            payload = _payload(row["event"], row["tool"])
            for i in range(runs + 1):
                start = time.perf_counter()
                # communicate() without a timeout blocks instead of polling, which keeps timings exact; a
                # watchdog kills a hook that hangs, as the host would.
                proc = subprocess.Popen(shlex.split(row["command"]), cwd=plugin_root, env=env, stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                watchdog = threading.Timer(row["timeout"], proc.kill)
                watchdog.start()
                try:
                    out, _ = proc.communicate(payload)
                finally:
                    watchdog.cancel()
                if i:
                    times.append((time.perf_counter() - start) * 1000)
                row["problem"] = row["problem"] or _contract_problem(row["event"], proc.returncode, out)
            row["median_ms"], row["max_ms"] = round(statistics.median(times), 1), round(max(times), 1)
            row["slow"] = row["max_ms"] >= row["timeout"] * 1000 * SLOW_FRACTION
    totals: dict[str, float] = {}
    for row in rows:
        label = row["event"] + (f":{row['tool']}" if row["tool"] else "")
        totals[label] = round(totals.get(label, 0.0) + row["median_ms"], 1)
    return {"runs": runs, "hooks": rows, "sum_of_medians_ms": totals,
            "problems": [f"{r['command']} ({r['event']}): {r['problem'] or 'used over half its timeout'}" for r in rows if r["problem"] or r["slow"]]}


def _lock_holders(paths: set[str]) -> dict[str, list[dict[str, Any]]]:
    """Our processes that have one of the lockfiles open, by path."""
    holders: dict[str, list[dict[str, Any]]] = {p: [] for p in paths}
    ticks = os.sysconf("SC_CLK_TCK")
    uptime = float(Path("/proc/uptime").read_text(encoding="ascii").split()[0])
    for pid in filter(str.isdigit, os.listdir("/proc")):
        base = Path("/proc") / pid
        try:
            found = {os.readlink(base / "fd" / fd) for fd in os.listdir(base / "fd")} & paths
            if not found:
                continue
            fields = (base / "stat").read_text(encoding="utf-8", errors="replace").rpartition(")")[2].split()
            row = {"pid": int(pid), "pgid": int(fields[2]), "age_s": round(uptime - int(fields[19]) / ticks),
                   "name": (base / "comm").read_text(encoding="utf-8", errors="replace").strip()}
        except (OSError, ValueError, IndexError):
            continue  # Exited meanwhile, or not ours.
        for path in found:
            holders[path].append(row)
    return holders


def inspect_slots(lock_dir: Path | None = None) -> dict[str, Any]:
    """Held pool locks and whether the launcher that took each one is still there."""
    root = hrg.default_lock_dir() if lock_dir is None else lock_dir
    names = sorted(n for n in os.listdir(root) if re.fullmatch(r"heavy_model_loader\.lock|pool_.+_slot_\d+(_of_\d+)?\.lock", n)) if root.is_dir() else []
    held = [p for p in (hrg._probe_slot_occupancy(root / n) for n in names) if p["occupied"]]
    real = {p["lock_path"]: os.path.realpath(p["lock_path"]) for p in held}
    holders = _lock_holders(set(real.values()))
    slots = []
    for probe in held:
        try:
            launcher = json.loads(probe["holder"]).get("pid")
        except (ValueError, AttributeError):
            launcher = None
        procs = holders[real[probe["lock_path"]]]
        if not procs or type(launcher) is not int:
            state = "unknown"  # Released meanwhile, another user's, or a lock without metadata.
        else:
            state = "running" if any(p["pid"] == launcher for p in procs) else "orphaned"
        slots.append({"lock": Path(probe["lock_path"]).name, "state": state, "launcher_pid": launcher, "holders": procs})
    return {"lock_dir": str(root), "held": slots,
            "problems": [f"{s['lock']}: launcher {s['launcher_pid']} is gone, pids {[p['pid'] for p in s['holders']]} still hold it without a timeout"
                         for s in slots if s["state"] == "orphaned"]}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Hook latency, orphaned worker slots and broken claims (read-only).")
    ap.add_argument("what", nargs="*", help="hooks, slots and/or claims (default: all)")
    ap.add_argument("--runs", type=int, default=5, help="timed runs per hook (1..50)")
    ap.add_argument("--plugin-root", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--lock-dir", type=Path)
    ap.add_argument("--claims-db", type=Path, help="claim ledger to check (default: the expedition's)")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    parts = ("slots", "hooks", "claims")
    what = args.what or parts
    if not set(what) <= set(parts) or not 1 <= args.runs <= 50:
        ap.error("choose from hooks, slots, claims; --runs must be 1..50")
    report: dict[str, Any] = {"schema": SCHEMA}
    try:
        if "slots" in what:
            report["slots"] = inspect_slots(args.lock_dir)
        if "hooks" in what:
            report["hooks"] = profile_hooks(args.plugin_root.resolve(), args.runs)
        if "claims" in what:
            import claim_ledger
            report["claims"] = claim_ledger.inspect_ledger(args.claims_db or claim_ledger.DEFAULT_DB)
    except (OSError, ValueError, KeyError, hrg.HostResourceGuardError) as exc:
        print(json.dumps({"schema": SCHEMA, "error": f"{type(exc).__name__}: {exc}"}))
        return 2
    problems = [p for part in parts for p in report.get(part, {}).get("problems", [])]
    report["status"] = "PROBLEM" if problems else "OK"
    if args.json:
        print(json.dumps(report, indent=1))
    else:
        for row in sorted(report.get("hooks", {}).get("hooks", []), key=lambda r: -r["median_ms"]):
            print(f"{row['median_ms']:7.1f} ms (max {row['max_ms']:6.1f})  {row['event']:<13} {row['tool']:<16} {row['command'].split('./')[-1]}")
        for label, total in report.get("hooks", {}).get("sum_of_medians_ms", {}).items():
            print(f"{total:7.1f} ms total  {label}")
        for slot in report.get("slots", {}).get("held", []):
            print(f"slot {slot['lock']}: {slot['state']} launcher={slot['launcher_pid']} "
                  f"holders={[(p['pid'], p['name'], str(p['age_s']) + 's') for p in slot['holders']]}")
        if "claims" in report:
            counts = " ".join(f"{k.lower()}={v}" for k, v in report["claims"]["counts"].items())
            print(f"claims {counts}" if report["claims"]["present"] else "claims: no ledger yet")
        for problem in problems:
            print(f"PROBLEM {problem}")
        print(f"status={report['status']}")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
