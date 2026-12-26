#!/usr/bin/env python3
"""Process-group isolation and os.killpg teardown regression controls (R4-safe)."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import ext_worker_run as ewr
import host_resource_guard as hrg


def _work_root() -> Path:
    root = Path.home() / ".cache" / "aletheia-work"
    root.mkdir(parents=True, exist_ok=True)
    return root


def _pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def _wait_for_file(path: Path, timeout: float = 5.0) -> str:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if path.is_file():
            text = path.read_text(encoding="utf-8").strip()
            if text:
                return text
        time.sleep(0.02)
    raise AssertionError(f"timed out waiting for {path.name}")


def _equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


class ProcessGroupTeardownTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="ewr_pgroup_", dir=str(_work_root()))
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        env = patch.dict(os.environ, {ewr.TELEMETRY_ENV: str(self.root / "atif.jsonl")})  # Not the real ledger.
        env.start()
        self.addCleanup(env.stop)

    def _spawn_leader_with_grandchild(self, *, leader_sleep: float, ignore_term: bool) -> tuple[subprocess.Popen[bytes], Path]:
        pid_file = self.root / "grandchild.pid"
        grandchild_code = (
            "import signal, time; "
            + ("signal.signal(signal.SIGTERM, signal.SIG_IGN); " if ignore_term else "")
            + "time.sleep(60)"
        )
        leader_code = (
            "import pathlib, subprocess, sys, time\n"
            f"gc = subprocess.Popen([sys.executable, '-I', '-B', '-c', {grandchild_code!r}])\n"
            f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid), encoding='utf-8')\n"
            + (f"time.sleep({leader_sleep!r})\n" if leader_sleep > 0 else "")
        )
        proc = subprocess.Popen(
            [sys.executable, "-I", "-B", "-c", leader_code],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
        return proc, pid_file

    def test_timeout_kills_sigterm_ignoring_grandchild_after_leader_exits(self) -> None:
        proc, pid_file = self._spawn_leader_with_grandchild(leader_sleep=30.0, ignore_term=True)
        try:
            gc_pid = int(_wait_for_file(pid_file))
            _equal(os.getpgid(proc.pid), proc.pid)
            _equal(os.getpgid(gc_pid), proc.pid)
            was_alive = ewr._kill_process_group(proc.pid, proc, grace_seconds=0.3, poll_interval=0.02)
            _equal(was_alive, True)
            _equal(ewr._pgroup_alive(proc.pid), False)
            _equal(_pid_alive(gc_pid), False)
        finally:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except OSError:
                pass
            if proc.poll() is None:
                proc.wait(timeout=2)

    def test_normal_exit_reaps_lingering_grandchild_in_main(self) -> None:
        prompt = self.root / "prompt.txt"
        prompt.write_text("Verify process group teardown on normal exit.\n", encoding="utf-8")
        pid_file = self.root / "normal_gc.pid"
        grandchild_code = "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(60)"
        leader_code = (
            "import pathlib, subprocess, sys\n"
            f"gc = subprocess.Popen([sys.executable, '-I', '-B', '-c', {grandchild_code!r}])\n"
            f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid), encoding='utf-8')\n"
            "print('NORMAL_EXIT_OK')\n"
        )
        worker_argv = [sys.executable, "-I", "-B", "-c", leader_code]
        args = [
            "--cli", "codex", "--model", "gpt-6.1-terra",
            "--prompt", str(prompt),
            "--log", str(self.root / "normal.log"),
            "--pool-lock-dir", str(self.root),
            "--cwd", str(self.root),
            "--timeout", "60",
        ]
        snap = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
        out = io.StringIO()
        orig_kill = ewr._kill_process_group
        def _fast_kill(pgid, proc=None, *, grace_seconds=2.0, poll_interval=0.05):
            return orig_kill(pgid, proc, grace_seconds=min(grace_seconds, 0.25), poll_interval=0.02)
        with patch.object(hrg, "read_ext_cli_snapshot", return_value=snap), \
             patch.object(ewr, "build_argv", return_value=worker_argv), \
             patch.object(ewr, "_kill_process_group", side_effect=_fast_kill), \
             redirect_stdout(out):
            rc = ewr.main(args)
        _equal(rc, 0)
        gc_pid = int(_wait_for_file(pid_file))
        _equal(_pid_alive(gc_pid), False)

    def test_timeout_in_main_returns_124_and_reaps_grandchild(self) -> None:
        prompt = self.root / "prompt_to.txt"
        prompt.write_text("Verify process group teardown on timeout.\n", encoding="utf-8")
        pid_file = self.root / "timeout_gc.pid"
        grandchild_code = "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(60)"
        leader_code = (
            "import pathlib, subprocess, sys, time\n"
            f"gc = subprocess.Popen([sys.executable, '-I', '-B', '-c', {grandchild_code!r}])\n"
            f"pathlib.Path({str(pid_file)!r}).write_text(str(gc.pid), encoding='utf-8')\n"
            "time.sleep(60)\n"
        )
        worker_argv = [sys.executable, "-I", "-B", "-c", leader_code]
        args = [
            "--cli", "codex", "--model", "gpt-6.1-terra",
            "--prompt", str(prompt),
            "--log", str(self.root / "timeout.log"),
            "--pool-lock-dir", str(self.root),
            "--cwd", str(self.root),
            "--timeout", "60",
        ]
        snap = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
        out = io.StringIO()
        orig_wait = subprocess.Popen.wait
        orig_kill = ewr._kill_process_group
        first_wait = {"done": False}

        def _short_wait(self_proc, timeout=None):
            if (not first_wait["done"]) and timeout is not None and timeout >= 60:
                first_wait["done"] = True
                _wait_for_file(pid_file)
                return orig_wait(self_proc, timeout=0.05)
            return orig_wait(self_proc, timeout=timeout)

        def _fast_kill(pgid, proc=None, *, grace_seconds=5.0, poll_interval=0.05):
            return orig_kill(pgid, proc, grace_seconds=min(grace_seconds, 0.25), poll_interval=0.02)

        with patch.object(hrg, "read_ext_cli_snapshot", return_value=snap), \
             patch.object(ewr, "build_argv", return_value=worker_argv), \
             patch.object(subprocess.Popen, "wait", new=_short_wait), \
             patch.object(ewr, "_kill_process_group", side_effect=_fast_kill), \
             redirect_stdout(out):
            rc = ewr.main(args)
        _equal(rc, 124)
        gc_pid = int(_wait_for_file(pid_file))
        _equal(_pid_alive(gc_pid), False)

    def test_terminal_hangup_tears_the_worker_down(self) -> None:
        # The worker has its own session, so SIGHUP reaches only the launcher, which must stop the worker.
        pid_file, prompt = self.root / "hup_worker.pid", self.root / "prompt_hup.txt"
        prompt.write_text("Verify teardown on terminal hangup.\n", encoding="utf-8")
        worker = f"import os, pathlib, time; pathlib.Path({str(pid_file)!r}).write_text(str(os.getpid())); time.sleep(60)"
        snap = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
        launcher = (
            f"import signal, sys; sys.path.insert(0, {str(Path(ewr.__file__).parent)!r})\n"
            "signal.signal(signal.SIGHUP, signal.SIG_DFL)\n"
            "import ext_worker_run as ewr, host_resource_guard as hrg\n"
            f"hrg.read_ext_cli_snapshot = lambda **_: {snap!r}\n"
            f"ewr.build_argv = lambda *a, **k: [sys.executable, '-I', '-B', '-c', {worker!r}]\n"
            f"raise SystemExit(ewr.main(['--cli', 'codex', '--model', 'gpt-6.1-terra', '--prompt', {str(prompt)!r}, '--log', "
            f"{str(self.root / 'hup.log')!r}, '--pool-lock-dir', {str(self.root)!r}, '--cwd', {str(self.root)!r}, '--timeout', '60']))\n"
        )
        proc = subprocess.Popen([sys.executable, "-I", "-B", "-c", launcher], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        worker_pid = 0
        try:
            worker_pid = int(_wait_for_file(pid_file))
            proc.send_signal(signal.SIGHUP)
            _equal(proc.wait(timeout=15), 128 + signal.SIGHUP)
            _equal(_pid_alive(worker_pid), False)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=5)
            if _pid_alive(worker_pid):
                os.killpg(worker_pid, signal.SIGKILL)

    def test_devin_auth_check_uses_start_new_session_and_tears_down_on_timeout(self) -> None:
        recorded: dict[str, object] = {}

        class _FakeProc:
            pid = 999999

            def communicate(self, timeout=None):
                recorded["timeout"] = timeout
                raise subprocess.TimeoutExpired(cmd=["devin"], timeout=timeout or 15)

            def poll(self):
                return 0

        def _fake_popen(argv, **kwargs):
            recorded["argv"] = argv
            recorded["start_new_session"] = kwargs.get("start_new_session")
            return _FakeProc()

        with patch.object(ewr.subprocess, "Popen", side_effect=_fake_popen), \
             patch.object(ewr, "_kill_process_group") as mock_kill:
            err = ewr.devin_auth_check()
        _equal(recorded.get("start_new_session"), True)
        if not err or "timed out" not in err:
            raise AssertionError(f"unexpected devin_auth_check error: {err!r}")
        if mock_kill.call_count < 1 or mock_kill.call_args_list[0].args[0] != 999999:
            raise AssertionError(f"expected _kill_process_group(999999), got {mock_kill.call_args_list!r}")

    def test_sigterm_cancels_devin_preflight_process_group(self) -> None:
        pid_file = self.root / "auth.pids"
        fake_devin = self.root / "devin"
        fake_devin.write_text(
            f"#!{sys.executable}\n"
            "import os, pathlib, subprocess, sys, time\n"
            "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
            f"pathlib.Path({str(pid_file)!r}).write_text(f'{{os.getpid()}} {{child.pid}}')\n"
            "time.sleep(60)\n",
            encoding="utf-8",
        )
        fake_devin.chmod(0o700)
        launcher = (
            f"import sys; sys.path.insert(0, {str(Path(ewr.__file__).parent)!r})\n"
            "from ext_worker_run import devin_auth_check\n"
            "raise SystemExit(devin_auth_check())\n"
        )
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}")
        proc = subprocess.Popen([sys.executable, "-I", "-B", "-c", launcher], env=env)
        pgid = 0
        try:
            pgid, child_pid = map(int, _wait_for_file(pid_file).split())
            self.assertEqual(os.getpgid(child_pid), pgid)
            proc.send_signal(signal.SIGTERM)
            self.assertEqual(proc.wait(timeout=15), 128 + signal.SIGTERM)
            self.assertFalse(_pid_alive(child_pid))
            self.assertFalse(ewr._pgroup_alive(pgid))
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=5)
            if pgid and ewr._pgroup_alive(pgid):
                os.killpg(pgid, signal.SIGKILL)


class RoutingTests(unittest.TestCase):
    def test_lpi346_dry_run_routes(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            prompt = root / "prompt.md"
            prompt.write_text("Verify local command construction.\n", encoding="utf-8")
            args = ["--dry-run", "--prompt", str(prompt), "--log", str(root / "worker.log")]
            for cli, model, flags, expected in (
                ("opencode", "opencode/hy4-flash-free", [], 2),
                ("opencode", "opencode-go/hy4-flash", [], 2),
                ("hermes", "tencent/hy4-flash", [], 2),
                ("hermes", "tencent/hy4-flash:free", [], 2),
                ("commandcode", "HY4-FLASH:FREE", [], 2),
                ("commandcode", "tencent/hy4.1-flash", [], 0),
                ("hermes", "tencent/hy4.1-flash", [], 0),
                ("commandcode", "hy4.1-flash", [], 0),
                ("opencode", ewr.SWEEP_MODEL, ["--sweep-4m"], 0),
                ("opencode", ewr.SWEEP_MODEL, [], 2),
                ("hermes", "subquadratic/subq-savant-1.5", ["--sweep-4m"], 2),
                ("hermes", ewr.SWEEP_MODEL, ["--sweep-4m"], 2),
            ):
                with self.subTest(cli=cli, model=model, flags=flags):
                    out = io.StringIO()
                    with redirect_stdout(out):
                        rc = ewr.main([*args, "--cli", cli, "--model", model, *flags])
                    self.assertEqual(rc, expected, out.getvalue())
                    self.assertIn("route=PASS" if expected == 0 else "[ROUTING-GUARD]", out.getvalue())
            self.assertFalse((root / "worker.log").exists())


if __name__ == "__main__":
    unittest.main()
