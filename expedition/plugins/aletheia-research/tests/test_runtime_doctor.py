#!/usr/bin/env python3
"""Runtime doctor: hook contract checks, state isolation, and orphaned slots seen on real processes (R4-safe)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "runtime_doctor.py"
sys.path.insert(0, str(SCRIPT.parent))
import runtime_doctor as doctor


def equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


class HookProfileTests(unittest.TestCase):
    def test_contract_breaks_are_reported(self) -> None:
        bodies = {
            "good": "print('{\"decision\": \"allow\"}')", "silent": "pass", "text": "print('hello')", "crash": "raise SystemExit(3)",
            "hang": "import time; time.sleep(30)", "list": "print('[]')",
        }
        with tempfile.TemporaryDirectory(prefix="doctor_") as tmp:
            root = Path(tmp)
            for name, body in bodies.items():
                (root / f"{name}.py").write_text(body + "\n", encoding="utf-8")
            entry = lambda name: {"type": "command", "command": f"python3 -I -B ./{name}.py", "timeout": 1}  # noqa: E731
            (root / "hooks.json").write_text(json.dumps({
                "on": {"enabled": True, "PreToolUse": [{"matcher": "run_command|read_file", "hooks": [entry("good")]},
                                                       {"matcher": "run_command", "hooks": [entry("silent"), entry("hang")]}],
                       "PreInvocation": [entry("silent"), entry("text"), entry("crash"), entry("list")]},
                "off": {"enabled": False, "Stop": [entry("crash")]},
            }), encoding="utf-8")
            report = doctor.profile_hooks(root, 1)
        got = {(r["event"], r["tool"], r["command"].split("/")[-1]): r["problem"] for r in report["hooks"]}
        equal(got, {
            ("PreToolUse", "run_command", "good.py"): "", ("PreToolUse", "read_file", "good.py"): "",
            ("PreToolUse", "run_command", "silent.py"): "PreToolUse reply has no decision",
            ("PreToolUse", "run_command", "hang.py"): "exit code -9",
            ("PreInvocation", "", "silent.py"): "", ("PreInvocation", "", "text.py"): "output is not JSON",
            ("PreInvocation", "", "crash.py"): "exit code 3", ("PreInvocation", "", "list.py"): "output is not a JSON object",
        })
        equal(len(report["problems"]), 5)

    def test_shipped_hooks_keep_the_contract_and_write_no_state_at_home(self) -> None:
        with tempfile.TemporaryDirectory(prefix="doctor_home_") as home:
            env = {k: v for k, v in os.environ.items() if k != "XDG_CACHE_HOME" and not k.startswith("ALETHEIA_")}
            proc = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "hooks", "--runs", "1", "--json"], env={**env, "HOME": home},
                                  capture_output=True, text=True, timeout=90, check=False)
            left = sorted(str(p.relative_to(home)) for p in Path(home).rglob("*") if p.is_file())
        report = json.loads(proc.stdout)
        equal([r["command"] for r in report["hooks"]["hooks"] if r["problem"]], [])
        equal(left, [])
        if len(report["hooks"]["hooks"]) < 12:
            raise AssertionError("hooks.json was not fully covered")


class SlotTests(unittest.TestCase):
    def test_orphaned_worker_is_found_after_its_launcher_is_killed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="doctor_slots_") as tmp:
            lock_dir, pid_file = Path(tmp), Path(tmp) / "worker.pid"
            equal(doctor.inspect_slots(lock_dir)["held"], [])
            child = "import os,pathlib,sys,time; pathlib.Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(60)"
            guard = subprocess.Popen(
                [sys.executable, "-I", "-B", str(SCRIPT.with_name("host_resource_guard.py")), "--pool", "lean", "--min-mem-gib", "0.1",
                 "--max-psi-avg10", "101", "--lock-dir", tmp, "--exec", "--", sys.executable, "-I", "-B", "-c", child, str(pid_file)],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            worker = 0
            try:
                deadline = time.monotonic() + 15
                while time.monotonic() < deadline and not (pid_file.is_file() and pid_file.read_text(encoding="utf-8")):
                    time.sleep(0.02)
                worker = int(pid_file.read_text(encoding="utf-8"))
                before = doctor.inspect_slots(lock_dir)
                equal([(s["state"], s["launcher_pid"]) for s in before["held"]], [("running", guard.pid)])
                equal(before["problems"], [])
                guard.kill()
                guard.wait(timeout=5)
                after = doctor.inspect_slots(lock_dir)
                equal([(s["state"], [p["pid"] for p in s["holders"]]) for s in after["held"]], [("orphaned", [worker])])
                equal(len(after["problems"]), 1)
                os.kill(worker, 0)  # Reported, not killed.
            finally:
                if guard.poll() is None:
                    guard.kill()
                    guard.wait(timeout=5)
                if worker:
                    os.kill(worker, signal.SIGKILL)
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline and doctor.inspect_slots(lock_dir)["held"]:
                time.sleep(0.02)
            equal(doctor.inspect_slots(lock_dir)["held"], [])


if __name__ == "__main__":
    unittest.main()
