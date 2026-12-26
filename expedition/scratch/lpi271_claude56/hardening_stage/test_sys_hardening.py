#!/usr/bin/env python3
"""Regression tests for hazards 1-5 and the P2 fixes in the staged guard and launcher.

Every lock, log and fake CLI lives in a temporary directory; no live lock is opened.
Set HARDENING_TARGET_DIR to run the same tests against another copy of the two scripts
(the unpatched originals are expected to fail).
"""
from __future__ import annotations

from contextlib import redirect_stdout
import errno
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

TARGET = Path(os.environ.get("HARDENING_TARGET_DIR") or Path(__file__).resolve().parent)
sys.path.insert(0, str(TARGET))
import ext_worker_run as ewr
import host_resource_guard as hrg

# Child interpreters run in the same R4 mode as this suite.
PY = [sys.executable, "-I", "-B"]
if sys.flags.optimize:
    PY.append("-O")
if "error" in sys.warnoptions:
    PY += ["-W", "error"]

SNAPSHOT = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
MEMINFO = "MemTotal: 33554432 kB\nMemAvailable: 25165824 kB\n"
PSI = "some avg10=0.00 avg60=0.00 avg300=0.00 total=0\n"


def wait_until(condition, what: str, timeout: float = 5.0) -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        if time.monotonic() >= deadline:
            raise AssertionError(f"timed out waiting for {what}")
        time.sleep(0.01)


def alive(pid: int) -> bool:
    """False for missing and zombie processes."""
    try:
        raw = Path(f"/proc/{pid}/stat").read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return raw[raw.rfind(")") + 2] not in "ZX"


def lock_is_held(path: Path) -> bool:
    """Independent oracle: does not use the code under test."""
    fd = os.open(path, os.O_RDWR)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return False
    except BlockingIOError:
        return True
    finally:
        os.close(fd)


class Base(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="sys_hardening_")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        # Any default lock path resolves inside the sandbox.
        env = patch.dict(os.environ, {"XDG_CACHE_HOME": str(self.root / "cache")})
        env.start()
        self.addCleanup(env.stop)
        self.lock = self.root / "heavy.lock"
        self.meminfo = self.root / "meminfo"
        self.meminfo.write_text(MEMINFO, encoding="utf-8")
        self.psi = self.root / "psi"
        self.psi.write_text(PSI, encoding="utf-8")
        for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            self.addCleanup(signal.signal, signum, signal.getsignal(signum))

    def kill_later(self, pid: int) -> None:
        def _kill() -> None:
            if alive(pid):
                os.kill(pid, signal.SIGKILL)
        self.addCleanup(_kill)

    def read_pid(self, path: Path) -> int:
        wait_until(lambda: path.is_file() and path.read_text(encoding="utf-8").endswith("\n"), path.name)
        pid = int(path.read_text(encoding="utf-8"))
        self.kill_later(pid)
        return pid

    def open_lock(self, path: Path, mode: int) -> int:
        fd = os.open(path, os.O_CREAT | os.O_RDWR, 0o600)
        fcntl.flock(fd, mode | fcntl.LOCK_NB)
        return fd

    def assert_code(self, code: str, fn) -> None:
        with self.assertRaises(hrg.HostResourceGuardError) as caught:
            fn()
        self.assertEqual(caught.exception.code, code)


class GuardExec(Base):
    """Hazard 1 through the real `--exec` command line."""

    def start_guard(self, child_code: str, *flags: str) -> subprocess.Popen[bytes]:
        proc = subprocess.Popen(
            [*PY, str(TARGET / "host_resource_guard.py"), "--lock-file", str(self.lock),
             "--meminfo-file", str(self.meminfo), "--psi-file", str(self.psi), "--skip-proc-scan",
             *flags, "--exec", "--", *PY, "-c", child_code, str(self.root)],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )

        def _reap() -> None:
            if proc.poll() is None:
                proc.kill()
            proc.wait(timeout=5)
        self.addCleanup(_reap)
        return proc

    CHILD = (
        "import os, pathlib, signal, subprocess, sys, time\n"
        "root = pathlib.Path(sys.argv[1])\n"
        "def on_signal(signum, frame):\n"
        "    (root / 'got_signal').write_text(str(int(signum)))\n"
        "    if signum == signal.SIGINT: raise SystemExit(0)\n"
        "for s in (signal.SIGINT, signal.SIGTERM): signal.signal(s, on_signal)\n"
        "gc = subprocess.Popen(['sleep', '60'])\n"
        "(root / 'grandchild').write_text(f'{gc.pid}\\n')\n"
        "(root / 'child').write_text(f'{os.getpid()}\\n')\n"
        "while True: time.sleep(60)\n"
    )

    def test_h1_lock_survives_sigkill_of_guard(self) -> None:
        for flags in ((), ("--timeout-seconds", "60")):
            with self.subTest(flags=flags):
                guard = self.start_guard(self.CHILD, *flags)
                child, grandchild = self.read_pid(self.root / "child"), self.read_pid(self.root / "grandchild")
                guard.kill()
                guard.wait(timeout=5)
                self.assertTrue(alive(child))
                self.assertTrue(lock_is_held(self.lock), "lock was dropped while the model process still runs")
                os.kill(child, signal.SIGKILL)
                os.kill(grandchild, signal.SIGKILL)
                wait_until(lambda: not lock_is_held(self.lock), "lock release after child exit")
                (self.root / "child").unlink()
                (self.root / "grandchild").unlink()

    def test_h1_signals_kill_whole_group_and_release_lock(self) -> None:
        # The child exits on SIGINT but survives SIGTERM, so the latter also covers SIGKILL escalation.
        for signum, flags, codes in (
            (signal.SIGTERM, (), (143,)),
            (signal.SIGINT, ("--timeout-seconds", "60"), (130, -signal.SIGINT)),
        ):
            with self.subTest(signum=signum):
                guard = self.start_guard(self.CHILD, *flags)
                child, grandchild = self.read_pid(self.root / "child"), self.read_pid(self.root / "grandchild")
                guard.send_signal(signum)
                self.assertIn(guard.wait(timeout=5), codes)
                wait_until(lambda: not alive(child) and not alive(grandchild), "group teardown", 1.0)
                self.assertEqual((self.root / "got_signal").read_text(encoding="utf-8"), str(int(signum)))
                self.assertFalse(lock_is_held(self.lock))
                for name in ("child", "grandchild", "got_signal"):
                    (self.root / name).unlink()

    def test_h1_unkillable_group_keeps_lock(self) -> None:
        fd, _ = hrg._acquire_exclusive_lock(self.lock)
        real_popen, spawned = subprocess.Popen, []

        def _popen(*args, **kwargs):
            spawned.append(real_popen(*args, **kwargs))
            return spawned[-1]

        try:
            with patch.object(hrg, "_signal_group", return_value=False), patch.object(subprocess, "Popen", _popen):
                self.assert_code("EXEC_TIMEOUT", lambda: hrg._run_guarded_subprocess(
                    ["sleep", "60"], env=dict(os.environ), timeout_seconds=0.05, held_fd=fd))
            self.assertRaises(OSError, os.fstat, fd)  # Closed in this process.
            self.assertTrue(lock_is_held(self.lock), "LOCK_UN dropped the survivor's lock")
        finally:
            for proc in spawned:
                proc.kill()
                proc.wait(timeout=5)
        self.assertFalse(lock_is_held(self.lock))

    def test_h1_exit_code_and_timeout_contract(self) -> None:
        for code, flags, expected in (
            ("raise SystemExit(7)", (), 7),
            ("raise SystemExit(7)", ("--timeout-seconds", "60"), 7),
            ("import time; time.sleep(60)", ("--timeout-seconds", "0.1"), 2),
        ):
            with self.subTest(expected=expected, flags=flags):
                self.assertEqual(self.start_guard(code, *flags).wait(timeout=5), expected)
                self.assertFalse(lock_is_held(self.lock))


class NvidiaSmi(Base):
    """Hazard 2."""

    def fake_smi(self, body: str) -> dict[str, str]:
        bindir = self.root / "bin"
        bindir.mkdir(exist_ok=True)
        smi = bindir / "nvidia-smi"
        smi.write_text(f"#!/bin/sh\n{body}\n", encoding="utf-8")
        smi.chmod(0o755)
        return {"PATH": f"{bindir}:/usr/bin:/bin"}

    def evaluate(self):
        return hrg.evaluate_host_resources(
            lock_path=self.lock, meminfo_path=self.meminfo, psi_path=self.psi,
            skip_proc_scan=True, require_gpu_idle=True)

    def test_h2_d_state_process_is_bounded(self) -> None:
        waits: list[float | None] = []

        class Wedged:
            """Ignores SIGKILL, like a process in uninterruptible sleep."""
            returncode = None
            pid = 999999
            killed = False

            def __init__(self, *_args, **_kwargs) -> None:
                self.stdout, self.stderr = io.StringIO(), io.StringIO()
                self.args = ["nvidia-smi"]
                procs.append(self)

            def __enter__(self):
                return self

            def __exit__(self, *_exc) -> None:
                self.wait()

            def poll(self):
                return None

            def kill(self) -> None:
                self.killed = True

            def communicate(self, _input=None, timeout=None):
                return self.wait(timeout)

            def wait(self, timeout=None):
                waits.append(timeout)
                if timeout is None:
                    raise AssertionError("unbounded wait on a wedged nvidia-smi")
                raise subprocess.TimeoutExpired("nvidia-smi", timeout)

        procs: list[Wedged] = []
        with patch.object(subprocess, "Popen", Wedged):
            self.assert_code("NVIDIA_SMI_FAILED", self.evaluate)
        self.assertEqual(waits, [10, 2])
        self.assertTrue(procs[0].killed and procs[0].stdout.closed and procs[0].stderr.closed)
        self.assertFalse(lock_is_held(self.lock))

    def test_h2_real_timeout_kills_process(self) -> None:
        pid_file = self.root / "smi_pid"
        env = self.fake_smi(f"echo $$ > '{pid_file}'; exec sleep 60")
        with patch.dict(os.environ, env), patch.object(hrg, "NVIDIA_SMI_TIMEOUT_S", 0.2):
            self.assert_code("NVIDIA_SMI_FAILED", hrg._default_gpu_probe)
        self.assertFalse(alive(self.read_pid(pid_file)))

    def test_h2_missing_binary_is_rc2_without_traceback(self) -> None:
        empty = self.root / "empty"
        empty.mkdir()
        done = subprocess.run(
            [*PY, str(TARGET / "host_resource_guard.py"), "--check", "--require-gpu-idle", "--json",
             "--lock-file", str(self.lock), "--meminfo-file", str(self.meminfo), "--psi-file", str(self.psi),
             "--skip-proc-scan"],
            env={**os.environ, "PATH": str(empty)}, capture_output=True, text=True, timeout=5, check=False)
        self.assertEqual((done.returncode, done.stderr), (2, ""))
        self.assertEqual(json.loads(done.stdout)["error"], "NVIDIA_SMI_FAILED")

    def test_h2_healthy_and_failing_probe_unchanged(self) -> None:
        with patch.dict(os.environ, self.fake_smi('case "$1" in *memory.used) echo 42;; esac; case "$1" in *apps*) echo "7, py, 1 MiB";; esac')):
            self.assertEqual(hrg._default_gpu_probe(), (42.0, ["7, py, 1 MiB"]))
        with patch.dict(os.environ, self.fake_smi("echo broken >&2; exit 9")):
            self.assert_code("NVIDIA_SMI_FAILED", hrg._default_gpu_probe)
        with patch.dict(os.environ, self.fake_smi("echo '[GPU requires reset]'")):
            self.assert_code("GPU_NEEDS_RESET", hrg._default_gpu_probe)


class ProbeInterference(Base):
    """Hazard 4."""

    def test_h4_probes_do_not_collide_but_see_holders(self) -> None:
        other_probe = self.open_lock(self.lock, fcntl.LOCK_SH)
        try:
            self.assertFalse(hrg._probe_slot_occupancy(self.lock)["occupied"])
        finally:
            os.close(other_probe)
        self.lock.write_text("owner\n", encoding="utf-8")
        holder = self.open_lock(self.lock, fcntl.LOCK_EX)
        try:
            self.assertEqual(hrg._probe_slot_occupancy(self.lock),
                             {"lock_path": str(self.lock), "occupied": True, "holder": "owner"})
        finally:
            os.close(holder)

    def test_h4_zero_wait_rides_out_a_probe(self) -> None:
        admission = self.root / "pool_ext_cli_admission.lock"
        cases = (
            (self.lock, fcntl.LOCK_SH, lambda: hrg._acquire_pool_slot([self.lock], pool_name="heavy", wait_seconds=0)),
            (admission, fcntl.LOCK_EX, lambda: hrg.acquire_dynamic_ext_cli_slot(lock_dir=self.root, wait_seconds=0)),
        )
        for path, mode, acquire in cases:
            with self.subTest(path=path.name):
                transient = [self.open_lock(path, mode)]
                sleeps: list[float] = []

                def _sleep(seconds: float) -> None:
                    sleeps.append(seconds)
                    while transient:
                        os.close(transient.pop())

                try:
                    with patch.object(hrg, "read_ext_cli_snapshot", return_value=SNAPSHOT), \
                         patch.object(hrg.time, "sleep", _sleep):
                        hrg._release_lock(acquire()[0])
                finally:
                    while transient:
                        os.close(transient.pop())
                self.assertEqual(len(sleeps), 1)
                self.assertLessEqual(sleeps[0], 0.05)

    def test_h4_real_contention_still_fails_fast(self) -> None:
        paths = hrg.pool_slot_paths("ext-cli", max_slots=1, lock_dir=self.root)
        holders = [self.open_lock(p, fcntl.LOCK_EX) for p in (self.lock, *paths)]
        try:
            start = time.monotonic()
            self.assert_code("LOADER_LOCK_HELD", lambda: hrg._acquire_exclusive_lock(self.lock))
            with patch.object(hrg, "read_ext_cli_snapshot", return_value=SNAPSHOT):
                self.assert_code("POOL_FULL", lambda: hrg.acquire_dynamic_ext_cli_slot(lock_dir=self.root, max_slots=1))
            elapsed = time.monotonic() - start
        finally:
            for fd in holders:
                os.close(fd)
        self.assertGreaterEqual(elapsed, 0.4)
        self.assertLess(elapsed, 2.0)


class LockfileIdentity(Base):
    """P2: replaced lockfile and metadata write errors."""

    def test_p2_recreated_lockfile_is_not_accepted(self) -> None:
        for recreate in (True, False):
            with self.subTest(recreate=recreate):
                real_flock, raced = fcntl.flock, []

                def _flock(fd: int, op: int) -> None:
                    if not raced:  # Another process replaces the file between open and flock.
                        raced.append(os.fstat(fd).st_ino)
                        self.lock.rename(self.root / "old_inode")
                        if recreate:
                            self.lock.write_text("", encoding="utf-8")
                    real_flock(fd, op)

                with patch.object(hrg.fcntl, "flock", _flock):
                    fd, _ = hrg._acquire_exclusive_lock(self.lock)
                try:
                    self.assertEqual(os.fstat(fd).st_ino, self.lock.stat().st_ino)
                    self.assertNotEqual(os.fstat(fd).st_ino, raced[0])
                    self.assertEqual((self.root / "old_inode").read_bytes(), b"")
                    self.assertTrue(lock_is_held(self.lock))
                finally:
                    hrg._release_lock(fd)

    def test_p2_full_disk_is_a_domain_error(self) -> None:
        with patch.object(hrg.os, "fsync", side_effect=OSError(errno.ENOSPC, "No space left on device")):
            self.assert_code("IO_ERROR", lambda: hrg._acquire_exclusive_lock(self.lock))
        self.assertFalse(lock_is_held(self.lock))


class Launcher(Base):
    """Hazards 1, 3 and 5 in ext_worker_run.py."""

    def setUp(self) -> None:
        super().setUp()
        self.prompt = self.root / "prompt.txt"
        self.prompt.write_text("Check the panel layout.\n", encoding="utf-8")
        self.receipt = self.root / "receipt.md"
        self.slot = self.root / "pool_ext_cli_slot_0_of_3.lock"

    def args(self, *extra: str, log: Path | None = None) -> list[str]:
        return ["--cli", "codex", "--model", "gpt-6.3-astra", "--prompt", str(self.prompt),
                "--log", str(log or self.root / "worker.log"), "--pool-lock-dir", str(self.root),
                "--cwd", str(self.root), "--timeout", "60", "--pool-wait", "0", *extra]

    def run_main(self, worker: list[str], *extra: str, log: Path | None = None) -> tuple[int, str]:
        out = io.StringIO()
        with patch.object(hrg, "read_ext_cli_snapshot", return_value=SNAPSHOT), \
             patch.object(ewr, "build_argv", return_value=worker), \
             patch.object(ewr, "homing_summary", return_value=None), redirect_stdout(out):
            rc = ewr.main(self.args(*extra, log=log))
        return rc, out.getvalue()

    def test_h1_slot_survives_sigkill_of_launcher(self) -> None:
        bindir = self.root / "bin"
        bindir.mkdir()
        fake = bindir / "codex"
        fake.write_text(f"#!/bin/sh\necho $$ > '{self.root}/worker_pid'\nexec sleep 60\n", encoding="utf-8")
        fake.chmod(0o755)
        launcher = subprocess.Popen(
            [*PY, str(TARGET / "ext_worker_run.py"), *self.args()],
            env={**os.environ, "HOME": str(self.root), "PATH": f"{bindir}:/usr/bin:/bin"},
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            worker = self.read_pid(self.root / "worker_pid")
        finally:
            launcher.kill()
            launcher.wait(timeout=5)
        self.assertTrue(alive(worker))
        self.assertTrue(lock_is_held(self.slot), "pool slot was freed while the worker still runs")
        os.kill(worker, signal.SIGKILL)
        wait_until(lambda: not lock_is_held(self.slot), "slot release after worker exit")

    def test_h1_surviving_worker_keeps_slot(self) -> None:
        real_popen, spawned = subprocess.Popen, []

        def _popen(*args, **kwargs):
            spawned.append(real_popen(*args, **kwargs))
            return spawned[-1]

        def _wait(proc, timeout=None):
            if timeout is not None and timeout >= 60:
                raise subprocess.TimeoutExpired("worker", timeout)
            return real_wait(proc, timeout)

        real_wait = real_popen.wait
        try:
            with patch.object(ewr, "_kill_process_group", return_value=True), \
                 patch.object(subprocess, "Popen", _popen), patch.object(real_popen, "wait", _wait):
                rc, _ = self.run_main(["sleep", "60"])
            self.assertEqual(rc, 124)
            self.assertTrue(lock_is_held(self.slot))
        finally:
            for proc in spawned:
                proc.kill()
                proc.wait(timeout=5)
        self.assertFalse(lock_is_held(self.slot))

    def test_h3_signal_during_spawn_is_deferred_not_lost(self) -> None:
        real_popen = subprocess.Popen
        for signum, expected in ((signal.SIGTERM, SystemExit), (signal.SIGINT, KeyboardInterrupt)):
            with self.subTest(signum=signum):
                spawned: list[subprocess.Popen[bytes]] = []

                def _popen(*args, **kwargs):
                    proc = real_popen(*args, **kwargs)
                    spawned.append(proc)
                    os.kill(os.getpid(), signum)  # Forked, but the caller has no pid yet.
                    return proc

                previous = signal.getsignal(signum)
                try:
                    with patch.object(subprocess, "Popen", _popen), self.assertRaises(expected) as caught:
                        self.run_main(["sleep", "60"])
                    if expected is SystemExit:
                        self.assertEqual(caught.exception.code, 143)
                    self.assertFalse(alive(spawned[0].pid), "worker was orphaned by the spawn race")
                finally:
                    for proc in spawned:
                        if proc.poll() is None:
                            proc.kill()
                        proc.wait(timeout=5)
                self.assertFalse(lock_is_held(self.slot))
                self.assertIs(signal.getsignal(signum), previous)

    def test_h3_repeat_signals_do_not_abort_teardown(self) -> None:
        ready = self.root / "ready"
        worker = [*PY, "-c", "import os, pathlib, signal, sys, time\n"
                  "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
                  "pathlib.Path(sys.argv[1]).write_text(f'{os.getpid()}\\n')\n"
                  "time.sleep(60)", str(ready)]
        real_wait, real_kill = subprocess.Popen.wait, ewr._kill_process_group
        pids: list[int] = []

        def _wait(proc, timeout=None):
            if timeout is not None and timeout >= 60:
                pids.append(self.read_pid(ready))
                os.kill(os.getpid(), signal.SIGTERM)
            return real_wait(proc, timeout)

        def _kill(pgid, proc=None, **_kwargs):
            os.kill(os.getpid(), signal.SIGTERM)
            os.kill(os.getpid(), signal.SIGINT)
            return real_kill(pgid, proc, grace_seconds=0.1, poll_interval=0.01)

        with patch.object(subprocess.Popen, "wait", _wait), patch.object(ewr, "_kill_process_group", _kill), \
             self.assertRaises(SystemExit) as caught:
            self.run_main(worker)
        self.assertEqual(caught.exception.code, 143)
        self.assertFalse(alive(pids[0]), "worker that ignores SIGTERM survived the teardown")
        self.assertFalse(lock_is_held(self.slot))

    def test_h3_child_signal_state_is_clean(self) -> None:
        code = ("import signal\n"
                "ok = not signal.pthread_sigmask(signal.SIG_BLOCK, []) and signal.getsignal(signal.SIGTERM) is signal.SIG_DFL\n"
                "raise SystemExit(0 if ok else 9)")
        self.assertEqual(self.run_main([*PY, "-c", code])[0], 0)

    def test_h3_caller_ignored_sigint_stays_ignored(self) -> None:
        signal.signal(signal.SIGINT, signal.SIG_IGN)
        code = "import signal; raise SystemExit(0 if signal.getsignal(signal.SIGINT) is signal.SIG_IGN else 9)"
        self.assertEqual(self.run_main([*PY, "-c", code])[0], 0)
        self.assertIs(signal.getsignal(signal.SIGINT), signal.SIG_IGN)

    def write_worker(self, text: str, rc: int = 0) -> list[str]:
        return ["/bin/sh", "-c", 'printf %s "$1" > "$2"; exit "$3"', "sh", text, str(self.receipt), str(rc)]

    def receipt_row(self, output: str) -> str:
        return next(row for row in output.splitlines() if row.startswith("receipt="))

    def test_h5_unchanged_files_are_tagged_stale(self) -> None:
        artifact = self.root / "artifact.bin"
        self.receipt.write_text("old run\n", encoding="utf-8")
        artifact.write_text("old\n", encoding="utf-8")
        rc, out = self.run_main(["true"], "--receipt", str(self.receipt), "--expect", str(artifact))
        self.assertEqual(rc, 0)  # Header text only: the exit code contract is unchanged.
        self.assertTrue(self.receipt_row(out).endswith(" (8 B) STALE"), out)
        self.assertIn("(4B)[STALE]", out)

    def test_h5_rewritten_file_is_not_stale(self) -> None:
        self.receipt.write_text("same", encoding="utf-8")
        os.utime(self.receipt, ns=(1, 1))
        rc, out = self.run_main(self.write_worker("same"), "--receipt", str(self.receipt), "--expect", str(self.receipt))
        self.assertEqual(rc, 0)
        self.assertNotIn("STALE", out)
        self.assertNotIn("PARTIAL?", out)

    def test_h5_failed_run_is_tagged_partial(self) -> None:
        rc, out = self.run_main(self.write_worker("half", rc=3), "--receipt", str(self.receipt))
        self.assertEqual(rc, 3)
        self.assertTrue(self.receipt_row(out).endswith(" (4 B) PARTIAL?"), out)

    def test_h5_missing_receipt_is_still_rc4(self) -> None:
        rc, out = self.run_main(["true"], "--receipt", str(self.receipt))
        self.assertEqual(rc, 4)
        self.assertIn("MISSING", self.receipt_row(out))

    def test_h5_tags_survive_long_paths(self) -> None:
        self.receipt = self.root / ("d" * 120) / ("r" * 60)
        self.receipt.parent.mkdir()
        self.receipt.write_text("old", encoding="utf-8")
        row = self.receipt_row(self.run_main(["false"], "--receipt", str(self.receipt))[1])
        self.assertLessEqual(len(row), ewr.LINE_COLS)
        self.assertTrue(row.endswith(" (3 B) STALE PARTIAL?"), row)

    def test_h5_hash_size_and_body_come_from_one_read(self) -> None:
        def _append() -> None:
            if self.receipt.exists():  # A surviving writer races every step of the summary.
                with self.receipt.open("a", encoding="utf-8") as handle:
                    handle.write("LATE\n")

        real_getsize, real_sha256 = os.path.getsize, hashlib.sha256

        def _getsize(path):
            _append()
            return real_getsize(path)

        def _sha256(data=b""):
            _append()
            return real_sha256(data)

        with patch.object(ewr.os.path, "getsize", _getsize), patch.object(ewr.hashlib, "sha256", _sha256):
            _, out = self.run_main(self.write_worker("first\n"), "--receipt", str(self.receipt))
        body = out.split("--- receipt ---\n", 1)[1].encode("utf-8")
        row = self.receipt_row(out)
        self.assertIn(f"sha={real_sha256(body).hexdigest()[:12]} ({len(body)} B)", row)

    def test_p2_unwritable_log_is_rc2_and_frees_slot(self) -> None:
        rc, out = self.run_main(["true"], log=self.prompt / "x.log")
        self.assertEqual(rc, 2)
        self.assertIn("ERROR log not writable", out)
        self.assertFalse(lock_is_held(self.slot))


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(suite)
    # stdout is free of timings, so it must be byte-identical across the R4 modes.
    print(json.dumps({"errors": len(result.errors), "failures": len(result.failures),
                      "passed": result.wasSuccessful(), "tests": result.testsRun}, sort_keys=True))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
