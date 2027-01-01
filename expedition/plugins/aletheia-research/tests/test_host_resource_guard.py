#!/usr/bin/env python3
"""SOP-26 admission and GPU fault controls using only temporary locks and fake inputs."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import fcntl
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Barrier
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import host_resource_guard as hrg


class AdmissionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.locks = self.root / "locks"
        self.locks.mkdir()
        self.meminfo = self.root / "meminfo"
        self.meminfo.write_text("MemTotal: 33554432 kB\nMemAvailable: 12582912 kB\n")
        self.psi = self.root / "psi"
        self.psi.write_text("some avg10=0.00 avg60=0.00 avg300=0.00 total=0\n")

    def evaluate(self, pool, **kwargs):
        return hrg.evaluate_host_resources(
            pool_name=pool, lock_dir=self.locks, meminfo_path=self.meminfo, psi_path=self.psi,
            **{"proc_reader": lambda: [], "ignore_pids": set(), **kwargs},
        )

    def cli(self, pool, *args):
        return subprocess.run(
            [sys.executable, "-I", "-B", hrg.__file__, "--check", "--json", "--pool", pool,
             "--lock-dir", str(self.locks), "--meminfo-file", str(self.meminfo),
             "--psi-file", str(self.psi), *args],
            capture_output=True, text=True, timeout=5, check=False,
        )

    def test_lean_defaults_and_memory_override(self):
        spec = hrg.POOL_SPECS["lean"]
        self.assertEqual(spec["max_slots"], 1)
        self.assertEqual(spec["default_min_mem_gib"], 12.0)
        self.assertIs(spec["default_skip_proc_scan"], False)
        self.meminfo.write_text("MemTotal: 33554432 kB\nMemAvailable: 8388608 kB\n")
        fail = self.cli("lean", "--skip-proc-scan")
        self.assertEqual((fail.returncode, json.loads(fail.stdout)["error"]), (2, "INSUFFICIENT_CPU_RAM"))
        good = self.cli("lean", "--skip-proc-scan", "--min-mem-gib", "8")
        self.assertEqual((good.returncode, good.stderr), (0, ""))
        self.assertEqual(json.loads(good.stdout)["min_mem_gib"], 8.0)

    def test_cross_pool_cli_refuses_both_directions_with_proc_scan_skipped(self):
        for holder, requester in (("heavy", "lean"), ("lean", "heavy")):
            with self.subTest(holder=holder):
                _, fd = self.evaluate(holder, hold_lock=True)
                try:
                    got = self.cli(requester, "--skip-proc-scan", "--wait-seconds", "0")
                    self.assertEqual((got.returncode, got.stderr), (2, ""))
                    result = json.loads(got.stdout)
                    self.assertEqual(result["error"], "HEAVY_LEAN_CONFLICT")
                    self.assertIn(f"pool {holder!r}", result["message"])
                finally:
                    hrg._release_lock(fd)
                got = self.cli(requester, "--skip-proc-scan")
                self.assertEqual((got.returncode, got.stderr), (0, ""))

    def test_simultaneous_requests_admit_only_one_pool(self):
        start = Barrier(2, timeout=3)

        def request(pool):
            start.wait()
            try:
                return self.evaluate(pool, hold_lock=True)[1], None
            except hrg.HostResourceGuardError as exc:
                return None, exc.code

        with ThreadPoolExecutor(max_workers=2) as workers:
            results = list(workers.map(request, ("heavy", "lean")))
        try:
            self.assertCountEqual((code for _, code in results), (None, "HEAVY_LEAN_CONFLICT"))
        finally:
            for fd, _ in results:
                if fd is not None:
                    hrg._release_lock(fd)

    def test_legacy_slots_block_while_held_and_a_waiter_can_enter_after_release(self):
        for holder, requester, slots in (("lean", "heavy", 2), ("heavy", "lean", 3)):
            with self.subTest(holder=holder):
                legacy_path = hrg.pool_slot_paths(holder, max_slots=slots, lock_dir=self.locks)[-1]
                with legacy_path.open("wb") as legacy:
                    fcntl.flock(legacy, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    if holder == "lean":
                        with patch.object(hrg, "get_dynamic_ext_cli_pool", return_value=(1, {})):
                            status = hrg.get_host_pool_status(
                                lock_dir=self.locks, meminfo_path=self.meminfo, psi_path=self.psi,
                            )["pools"]["lean"]
                        self.assertEqual((status["max_slots"], status["occupied_slots"], status["free_slots"]), (1, 1, 0))

                    def release(_delay):
                        fcntl.flock(legacy, fcntl.LOCK_UN)

                    with patch.object(hrg.time, "sleep", side_effect=release) as sleep:
                        report, _ = self.evaluate(requester, wait_seconds=1)
                        self.assertTrue(report["passed"])
                        sleep.assert_called_once()

    def test_custom_lock_participates_in_explicit_lock_directory(self):
        for holder, requester in (("heavy", "lean"), ("lean", "heavy")):
            with self.subTest(holder=holder):
                custom_path = self.root / "arbitrary.lock"
                _, fd = self.evaluate(holder, lock_path=custom_path, hold_lock=True)
                try:
                    with self.assertRaises(hrg.HostResourceGuardError) as caught:
                        self.evaluate(requester)
                    self.assertEqual(caught.exception.code, "HEAVY_LEAN_CONFLICT")
                    self.assertIn(str(custom_path), caught.exception.message)
                    if holder == "lean":
                        with self.assertRaises(hrg.HostResourceGuardError) as same_pool:
                            self.evaluate("lean")
                        self.assertEqual(same_pool.exception.code, "POOL_FULL")
                finally:
                    hrg._release_lock(fd)
                self.assertTrue(self.evaluate(requester)[0]["passed"])

    def test_cross_pool_processes_conflict_and_a_waiter_rechecks(self):
        for pool, cmd in (("heavy", "/tool chain/bin/leanchecker\0--fresh\0"),
                          ("lean", "python3\0loader.py\0--run-live-gpu\0")):
            with self.subTest(pool=pool):
                with self.assertRaises(hrg.HostResourceGuardError) as caught:
                    self.evaluate(pool, proc_reader=lambda: [(321, cmd)])
                self.assertEqual(caught.exception.code, "HEAVY_LEAN_CONFLICT")
                reader = Mock(side_effect=[[(321, cmd)], [], []])
                with patch.object(hrg.time, "sleep") as sleep:
                    self.assertTrue(self.evaluate(pool, wait_seconds=1, proc_reader=reader)[0]["passed"])
                    sleep.assert_called_once()

    def test_lean_processes_match_only_executable_basename(self):
        rows = [
            (1, "/tool chain/bin/lake\0build\0"),
            (2, "leanchecker\0--fresh\0"),
            (3, "/tool chain/bin/lean\0-DwarningAsError=true\0Foo.lean\0"),
            (4, "codex\0--prompt\0lake build and lean and leanchecker\0"),
            (5, "python3\0/tmp/lake\0/tmp/lean\0/tmp/leanchecker\0"),
            (6, "/tmp/lake/logger\0--log=/tmp/leanchecker\0"),
            (7, "lake-wrapper build"),
            (8, "lean-wrapper Foo.lean"),
            (9, "/opt/bin/lake build"),
        ]
        with patch.object(hrg, "_default_proc_reader", return_value=rows):
            matches = hrg._find_competing_processes("lean", ignore_pids={9})
        self.assertEqual(
            [(row["pid"], row["patterns"]) for row in matches],
            [(1, ["lake"]), (2, ["leanchecker"]), (3, ["lean"])],
        )
        with self.assertRaises(hrg.HostResourceGuardError) as caught:
            self.evaluate("lean", proc_reader=lambda: rows)
        self.assertEqual(caught.exception.code, "COMPETING_LEAN_PROCESS")
        with self.assertRaises(hrg.HostResourceGuardError) as cross:
            self.evaluate("heavy", proc_reader=lambda: [rows[2]])
        self.assertEqual(cross.exception.code, "HEAVY_LEAN_CONFLICT")
        for pool in ("heavy", "lean"):
            self.assertTrue(self.evaluate(pool, proc_reader=lambda: rows[3:8])[0]["passed"])

    def test_lean_pool_defaults_rss_cap_and_memory_guardrail(self):
        spec = hrg.POOL_SPECS["lean"]
        self.assertIn("lean", hrg._LEAN_EXECUTABLES)
        self.assertEqual(spec["default_timeout_seconds"], hrg.DEFAULT_LEAN_TIMEOUT_SECONDS)
        self.assertEqual(spec["default_max_rss_gib"], hrg.DEFAULT_LEAN_MAX_RSS_GIB)
        self.assertEqual(spec["default_min_mem_abort_gib"], hrg.DEFAULT_LEAN_MIN_MEM_ABORT_GIB)
        self.assertEqual(
            hrg._apply_lean_memory_guardrail(["lean", "Foo.lean"], pool_name="lean", max_rss_gib=8.0),
            ["lean", "-M", "4096", "Foo.lean"],
        )
        self.assertEqual(
            hrg._apply_lean_memory_guardrail(["lean", "-M", "2048", "Foo.lean"], pool_name="lean", max_rss_gib=8.0),
            ["lean", "-M", "2048", "Foo.lean"],
        )
        self.assertEqual(
            hrg._apply_lean_memory_guardrail(["lean", "--version"], pool_name="lean", max_rss_gib=8.0),
            ["lean", "--version"],
        )
        self.assertEqual(
            hrg._apply_lean_memory_guardrail(["lean", "Foo.lean"], pool_name="lean", max_rss_gib=0.0),
            ["lean", "Foo.lean"],
        )
        self.assertEqual(
            hrg._apply_lean_memory_guardrail(["python3", "x.py"], pool_name="lean", max_rss_gib=8.0),
            ["python3", "x.py"],
        )

    def test_exec_rss_and_low_mem_abort_and_lock_release(self):
        # 1. Live CLI --pool lean --max-rss-gib breach fails closed with EXEC_RSS_EXCEEDED and releases lock.
        rss_proc = subprocess.run(
            [
                sys.executable, "-I", "-B", hrg.__file__, "--pool", "lean",
                "--lock-dir", str(self.locks), "--meminfo-file", str(self.meminfo),
                "--psi-file", str(self.psi), "--skip-proc-scan",
                "--max-rss-gib", "0.0001", "--timeout-seconds", "5",
                "--exec", "--", sys.executable, "-I", "-B", "-c", "import time; time.sleep(5)",
            ],
            capture_output=True, text=True, timeout=15, check=False,
        )
        self.assertEqual(rss_proc.returncode, 2, rss_proc.stderr)
        self.assertIn("EXEC_RSS_EXCEEDED", rss_proc.stderr)
        self.assertTrue(self.evaluate("lean")[0]["passed"])

        # 2. Explicit --max-rss-gib 0 --timeout-seconds 0 preserves backward-compatible unbounded override.
        unbounded = subprocess.run(
            [
                sys.executable, "-I", "-B", hrg.__file__, "--pool", "lean",
                "--lock-dir", str(self.locks), "--meminfo-file", str(self.meminfo),
                "--psi-file", str(self.psi), "--skip-proc-scan",
                "--max-rss-gib", "0", "--timeout-seconds", "0",
                "--exec", "--", sys.executable, "-I", "-B", "-c", "import sys; sys.exit(0)",
            ],
            capture_output=True, text=True, timeout=15, check=False,
        )
        self.assertEqual(unbounded.returncode, 0, unbounded.stderr)

        # 3. Low host MemAvailable abort fails closed with EXEC_LOW_HOST_MEM.
        low_mem = self.root / "meminfo_low_abort"
        low_mem.write_text("MemTotal: 33554432 kB\nMemAvailable: 524288 kB\n", encoding="utf-8")
        with self.assertRaises(hrg.HostResourceGuardError) as caught:
            hrg._run_guarded_subprocess(
                [sys.executable, "-I", "-B", "-c", "import time; time.sleep(5)"],
                env=dict(hrg.os.environ),
                timeout_seconds=5.0,
                max_rss_gib=0.0,
                min_mem_abort_gib=2.0,
                meminfo_path=low_mem,
                poll_interval=0.05,
            )
        self.assertEqual(caught.exception.code, "EXEC_LOW_HOST_MEM")


class GpuResetTests(unittest.TestCase):
    def test_fault_signatures(self):
        for row in (
            "NVRM: Xid (PCI:0000:01:00): 119, Timeout after 6s",
            "Xid 119", "Xid 154", "nvrm: firmware returned 0x62",
            "GCx pre-requisite failed", "NV_ERR_TIMEOUT", "[GPU requires reset]",
            "ERR!", "NV_ERR_RESET_REQUIRED", "[N/A], [N/A]",
        ):
            with self.subTest(row=row):
                self.assertTrue(hrg._has_gpu_reset_signal(row))

    def test_healthy_rows(self):
        for row in ("", "2", "42 MiB", "12345, python, 2 MiB", "NVRM: loading kernel module",
                    "NVRM: Xid (PCI:0000:01:00): 31", "Xid 1190", "NVRM: 0x620", "PCI ID 0x62"):
            with self.subTest(row=row):
                self.assertFalse(hrg._has_gpu_reset_signal(row))

    def test_kernel_journal_fault_short_circuits_gpu_probe(self):
        journal = Mock(returncode=0, stdout=io.StringIO())
        journal.poll.return_value = 0
        journal.communicate.return_value = ("NVRM: Xid (PCI:0000:01:00): 154, reset required", None)
        with patch.object(hrg, "Popen", return_value=journal) as popen, patch.object(hrg, "_run_nvidia_smi") as smi:
            with self.assertRaises(hrg.HostResourceGuardError) as caught:
                hrg._default_gpu_probe()
        self.assertEqual(caught.exception.code, "GPU_NEEDS_RESET")
        self.assertIn("--boot", popen.call_args.args[0])
        journal.communicate.assert_called_once_with(timeout=hrg.KERNEL_JOURNAL_TIMEOUT_S)
        smi.assert_not_called()
        self.assertTrue(journal.stdout.closed)

    def test_journal_timeout_uses_nonblocking_kmsg(self):
        journal = Mock(stdout=io.StringIO())
        journal.poll.return_value = None
        journal.communicate.side_effect = subprocess.TimeoutExpired("journalctl", hrg.KERNEL_JOURNAL_TIMEOUT_S)
        with patch.object(hrg, "Popen", return_value=journal), patch.multiple(
            hrg.os, open=Mock(return_value=99), read=Mock(return_value=b"4,1,12,-;NVRM: error 0x62\n"), close=Mock(),
        ):
            self.assertTrue(hrg._kernel_gpu_reset_signal())
            hrg.os.open.assert_called_once_with("/dev/kmsg", hrg.os.O_RDONLY | hrg.os.O_NONBLOCK)
            hrg.os.close.assert_called_once_with(99)
        journal.kill.assert_called_once_with()
        journal.wait.assert_called_once_with(timeout=hrg.KERNEL_JOURNAL_TIMEOUT_S)
        self.assertTrue(journal.stdout.closed)

    def test_unreadable_kernel_sources_fail_open(self):
        with patch.object(hrg, "Popen", side_effect=FileNotFoundError), patch.object(hrg.os, "open", side_effect=PermissionError):
            self.assertFalse(hrg._kernel_gpu_reset_signal())


if __name__ == "__main__":
    unittest.main()
