#!/usr/bin/env python3
"""LPI-127 admission policy and real flock regression controls (R4-safe)."""
from __future__ import annotations

from contextlib import ExitStack, contextmanager, redirect_stdout
import fcntl
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import ext_worker_run as ewr
import host_resource_guard as hrg


def equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def snapshot(mem=19.0, load=1.2, psi=0.0, heavy=False, cpu=16):
    return dict(mem_avail_gib=mem, nproc=cpu, load1=load,
                psi_mem_some10=psi, heavy_lock_held=heavy)


@contextmanager
def held_lock(path: Path):
    # Simulate an old launcher using only flock on its original file.
    with path.open("a+b") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield handle


class DynamicPolicyTests(unittest.TestCase):
    def test_regimes_and_boundaries(self):
        cases = [
            ("extreme RAM", snapshot(mem=0.5), 8, 1),
            ("low RAM", snapshot(mem=3), 8, 2),
            ("heavy lock", snapshot(mem=18, heavy=True), 8, 2),
            ("legacy band", snapshot(mem=7.5, load=2), 8, 3),
            ("moderate RAM", snapshot(mem=12, load=2), 8, 6),
            ("idle host", snapshot(), 8, 8),
            ("CPU backoff", snapshot(load=14), 8, 2),
            ("PSI backoff", snapshot(psi=30), 8, 2),
            ("extreme PSI wins", snapshot(psi=40, heavy=True), 8, 1),
            ("RAM boundary below", snapshot(mem=2 - 1 / 1048576), 8, 1),
            ("RAM boundary at", snapshot(mem=2), 8, 2),
            ("normal branch at 4", snapshot(mem=4), 8, 1),
            ("3-slot boundary below", snapshot(mem=7.5 - 1 / 1048576), 8, 2),
            ("6 GiB", snapshot(mem=6), 8, 2),
            ("9 GiB", snapshot(mem=9), 8, 4),
            ("15 GiB", snapshot(mem=15), 8, 8),
            ("PSI just below 25", snapshot(psi=24.99), 8, 8),
            ("PSI at 25", snapshot(psi=25), 8, 2),
            ("PSI just below 40", snapshot(psi=39.99), 8, 2),
            ("high load at 125%", snapshot(load=20), 8, 2),
            ("small CPU host", snapshot(cpu=4, load=0), 8, 3),
            ("CPU floor", snapshot(cpu=1, load=1), 8, 2),
            ("exact CPU boundary with default ceiling", snapshot(cpu=16, load=4), 8, 8),
            ("CPU boundary below", snapshot(cpu=16, load=4.01), 16, 8),
            ("CPU boundary at", snapshot(cpu=16, load=4), 16, 9),
            ("custom ceiling", snapshot(), 5, 5),
            ("ceiling 1 under pressure", snapshot(heavy=True), 1, 1),
            ("expanded ceiling", snapshot(mem=40, cpu=32, load=1), 16, 16),
            ("invalid load", snapshot(load=float("nan")), 8, 1),
            ("unavailable load", snapshot(load=float("inf")), 8, 1),
        ]
        for label, metrics, ceiling, expected in cases:
            with self.subTest(label=label):
                equal(hrg.compute_dynamic_ext_cli_slots(**metrics, max_slots=ceiling), expected)

    def test_heavy_job_reservation(self):
        for name, metrics, unclaimed, ceiling, expected in (
            ("job still loading 12 GiB", snapshot(mem=18, heavy=True), 12, 8, 2),
            ("job fully loaded", snapshot(mem=18, heavy=True), 0, 8, 4),
            ("partly loaded, 4 fit", snapshot(mem=18, heavy=True), 9, 8, 4),
            ("just under 4 fit", snapshot(mem=18, heavy=True), 9.001, 8, 3),
            ("never above the heavy ceiling", snapshot(mem=64, heavy=True), 0, 16, 4),
            ("never below the old cap", snapshot(mem=5, heavy=True), 12, 8, 2),
            ("low RAM still wins", snapshot(mem=1.5, heavy=True), 0, 8, 1),
            ("PSI still wins", snapshot(psi=25, heavy=True), 0, 8, 2),
            ("load still wins", snapshot(load=20, heavy=True), 0, 8, 2),
            ("caller ceiling still wins", snapshot(heavy=True), 0, 1, 1),
            ("unmeasurable", snapshot(mem=64, heavy=True), None, 8, 2),
            ("nonsense", snapshot(mem=64, heavy=True), -1, 8, 2),
            ("ignored without the lock", snapshot(), 12, 8, 8),
        ):
            with self.subTest(name=name):
                equal(hrg.compute_dynamic_ext_cli_slots(**metrics, max_slots=ceiling, heavy_unclaimed_gib=unclaimed), expected)

    def test_reservation_is_measured_from_the_real_holder(self):
        # A real guard holds the lock while its child holds 600 MiB of private memory.
        with tempfile.TemporaryDirectory() as tmp:
            lock, ready = Path(tmp) / "heavy_model_loader.lock", Path(tmp) / "ready"
            child = ("import pathlib,sys,time; b=bytearray(600<<20); b[::4096]=b'x'*len(b[::4096]); "
                     "pathlib.Path(sys.argv[1]).write_text('x'); time.sleep(30)")
            guard = subprocess.Popen(
                [sys.executable, "-I", "-B", str(Path(hrg.__file__)), "--lock-file", str(lock), "--min-mem-gib", "0.5",
                 "--skip-proc-scan", "--max-psi-avg10", "101", "--exec", "--", sys.executable, "-I", "-B", "-c", child, str(ready)],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                for _ in range(500):
                    if ready.exists() or guard.poll() is not None:
                        break
                    hrg.time.sleep(0.02)
                metrics = hrg.read_ext_cli_snapshot(heavy_lock_path=lock)
                equal(metrics["heavy_lock_held"], True)
                claimed = hrg.DEFAULT_MIN_MEM_GIB - metrics["heavy_unclaimed_gib"]
                if not 0.55 < claimed < 0.75:
                    raise AssertionError(f"claimed {claimed} GiB, expected about 0.6")
            finally:
                guard.terminate()
                guard.wait(timeout=10)
            equal(hrg.read_ext_cli_snapshot(heavy_lock_path=lock)["heavy_lock_held"], False)

    def test_unmeasurable_holders_keep_the_old_cap(self):
        gone = subprocess.run([sys.executable, "-c", "import os; print(os.getpid())"], capture_output=True, text=True, check=True)
        for holder in ("", "legacy metadata", "[]", json.dumps({"pid": 5}), json.dumps({"pid": True, "min_mem_gib": 12}),
                       json.dumps({"pid": 1, "min_mem_gib": 12}), json.dumps({"pid": os.getpid(), "min_mem_gib": "12"}),
                       json.dumps({"pid": int(gone.stdout), "min_mem_gib": 12}), '{"pid": 9, "min_mem_gib": NaN}'):
            equal(hrg._heavy_unclaimed_gib(holder), None)

    def test_env_and_cli_override(self):
        for env, expected in [("0", 1), ("5", 5), ("99", 16), ("bad", 1)]:
            with self.subTest(env=env), patch.dict(os.environ, {"ALETHEIA_EXT_CLI_MAX_SLOTS": env}):
                equal(hrg.ext_cli_max_slots(), expected)
        with patch.dict(os.environ, {"ALETHEIA_EXT_CLI_MAX_SLOTS": "3"}), patch.object(
            hrg, "read_ext_cli_snapshot", return_value=snapshot()
        ):
            equal(hrg.get_dynamic_ext_cli_pool()[0], 3)
            equal(hrg.get_dynamic_ext_cli_pool(6)[0], 6)
        with patch.dict(os.environ):
            os.environ.pop("ALETHEIA_EXT_CLI_MAX_SLOTS", None)
            equal(hrg.ext_cli_max_slots(), 8)

    def test_live_probe_and_fail_safe(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mem, load, psi = root / "meminfo", root / "loadavg", root / "psi"
            heavy = root / "heavy_model_loader.lock"
            mem.write_text("MemTotal: 33554432 kB\nMemAvailable: 19922944 kB\n", encoding="utf-8")
            load.write_text("1.20 1.00 1.00 1/100 123\n", encoding="utf-8")
            psi.write_text("some avg10=30.00 avg60=0.00 avg300=0.00 total=10\n", encoding="utf-8")
            paths = dict(meminfo_path=mem, loadavg_path=load, psi_path=psi, heavy_lock_path=heavy)
            with patch.object(hrg.os, "cpu_count", return_value=16), patch.object(
                hrg.subprocess, "run", side_effect=AssertionError("unexpected GPU subprocess")
            ):
                equal(hrg.read_ext_cli_snapshot(**paths), snapshot(psi=30))
                psi.unlink()
                equal(hrg.read_ext_cli_snapshot(**paths), snapshot())
                heavy.write_bytes(b"legacy metadata")
                with held_lock(heavy):
                    metrics = hrg.read_ext_cli_snapshot(**paths)
                    equal(metrics, snapshot(heavy=True))
                    equal(hrg.compute_dynamic_ext_cli_slots(**metrics), 2)
                    equal(heavy.read_bytes(), b"legacy metadata")
                equal(hrg.read_ext_cli_snapshot(**paths), snapshot())
                load.unlink()
                equal(hrg.compute_dynamic_ext_cli_slots(**hrg.read_ext_cli_snapshot(**paths)), 1)
                mem.unlink()
                equal(hrg.compute_dynamic_ext_cli_slots(**hrg.read_ext_cli_snapshot(**paths)), 1)
            with patch.object(hrg.os, "cpu_count", return_value=None):
                equal(hrg.read_ext_cli_snapshot(**paths)["nproc"], 4)


class DynamicLockTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.paths = hrg.pool_slot_paths("ext-cli", max_slots=16, lock_dir=self.root)

    def acquire(self, **kwargs):
        result = hrg.acquire_dynamic_ext_cli_slot(lock_dir=self.root, **kwargs)
        self.addCleanup(hrg._release_lock, result[0])
        return result

    def test_legacy_slots_and_expansion(self):
        old_paths = [self.root / f"pool_ext_cli_slot_{idx}_of_3.lock" for idx in range(3)]
        equal(self.paths[:3], old_paths)
        equal(hrg.pool_slot_paths("ext-cli", max_slots=2, lock_dir=self.root), old_paths[:2])
        with ExitStack() as stack:
            for path in old_paths:
                path.write_bytes(b"old worker")
                stack.enter_context(held_lock(path))
            old_inodes = [p.stat().st_ino for p in old_paths]
            with patch.object(hrg, "read_ext_cli_snapshot", return_value=snapshot(mem=7.5)):
                with self.assertRaisesRegex(hrg.HostResourceGuardError, "POOL_FULL"):
                    self.acquire(max_slots=8)
            with patch.object(hrg, "read_ext_cli_snapshot", return_value=snapshot()):
                for idx in range(3, 8):
                    result = self.acquire(max_slots=8)
                    equal(result[2:5], (idx, self.paths[idx], 8))
                with self.assertRaisesRegex(hrg.HostResourceGuardError, "POOL_FULL"):
                    self.acquire(max_slots=8)
            equal([p.stat().st_ino for p in old_paths], old_inodes)
            equal([p.read_bytes() for p in old_paths], [b"old worker"] * 3)

    def test_wait_rechecks_expansion(self):
        with ExitStack() as stack:
            for path in self.paths[:3]:
                stack.enter_context(held_lock(path))
            with patch.object(hrg, "read_ext_cli_snapshot", side_effect=[snapshot(mem=7.5), snapshot()]) as probe, patch.object(
                hrg.time, "sleep"
            ) as sleep:
                result = self.acquire(max_slots=8, wait_seconds=1)
                equal(result[2:5], (3, self.paths[3], 8))
                equal(probe.call_count, 2)
                equal(sleep.call_count, 1)

    def test_wait_rechecks_contraction_and_drains(self):
        with ExitStack() as stack:
            for path in self.paths[:8]:
                stack.enter_context(held_lock(path))
            # After the initially full scan, heavy work starts and slots 0 and
            # 1 free. Six high slots are still held, so no new job may enter.
            def drain_on_sleep(_seconds):
                nonlocal stack
                stack.close()
                stack = ExitStack()
                for path in self.paths[2:8]:
                    stack.enter_context(held_lock(path))

            try:
                with patch.object(hrg, "read_ext_cli_snapshot", side_effect=[snapshot(), snapshot(heavy=True)]) as probe, patch.object(
                    hrg.time, "sleep", side_effect=drain_on_sleep
                ), patch.object(hrg.time, "monotonic", side_effect=[0, 0, 0, 1]):
                    with self.assertRaisesRegex(hrg.HostResourceGuardError, "pool_cap=2"):
                        self.acquire(max_slots=8, wait_seconds=1)
                    equal(probe.call_count, 2)
            finally:
                stack.close()
        with held_lock(self.paths[7]), patch.object(hrg, "read_ext_cli_snapshot", return_value=snapshot(heavy=True)):
            equal(self.acquire(max_slots=8)[2:5], (0, self.paths[0], 2))
            with self.assertRaisesRegex(hrg.HostResourceGuardError, "POOL_FULL"):
                self.acquire(max_slots=8)

    def test_dry_run_uses_same_snapshot_and_no_slots(self):
        prompt = self.root / "prompt.txt"
        prompt.write_text("Check the panel layout.\n", encoding="utf-8")
        args = ["--cli", "codex", "--model", "gpt-6.2-sol", "--prompt", str(prompt),
                "--log", str(self.root / "dry.log"), "--pool-lock-dir", str(self.root),
                "--cwd", str(Path.home()), "--max-pool-slots", "6", "--dry-run"]
        output = io.StringIO()
        with patch.object(hrg, "read_ext_cli_snapshot", return_value=snapshot()), redirect_stdout(output):
            equal(ewr.main(args), 0)
        if "pool_cap=6 (mem=19.0G load=1.2 heavy=idle)" not in output.getvalue():
            raise AssertionError(output.getvalue())
        if str(Path.home()) in output.getvalue():
            raise AssertionError("dry-run leaked the host home directory")
        equal(list(self.root.iterdir()), [prompt])
        with redirect_stdout(io.StringIO()):
            equal(ewr.main(args + ["--max-pool-slots", "17"]), 2)
            equal(ewr.main(args + ["--max-pool-slots", "0"]), 2)

    def test_status_reports_draining_workers(self):
        with held_lock(self.paths[7]), held_lock(self.paths[8]), patch.object(
            hrg, "read_ext_cli_snapshot", return_value=snapshot(mem=0.5)
        ):
            report = hrg.get_host_pool_status(lock_dir=self.root)["pools"]["ext-cli"]
            equal((report["max_slots"], report["occupied_slots"], report["free_slots"]), (1, 2, 0))

    def test_direct_guard_shares_launcher_slots(self):
        mem = self.root / "meminfo"
        mem.write_text("MemTotal: 33554432 kB\nMemAvailable: 19922944 kB\n", encoding="utf-8")
        with patch.object(hrg, "read_ext_cli_snapshot", return_value=snapshot()):
            report, fd = hrg.evaluate_host_resources(
                pool_name="ext-cli", pool_slots=8, lock_dir=self.root,
                meminfo_path=mem, min_mem_gib=1, skip_proc_scan=True, hold_lock=True,
            )
            if fd is None:
                raise AssertionError("direct guard did not retain the slot")
            self.addCleanup(hrg._release_lock, fd)
            equal((report["pool_slot"], report["pool_max_slots"]), (0, 8))
            equal(self.acquire(max_slots=8)[2], 1)


if __name__ == "__main__":
    unittest.main()
