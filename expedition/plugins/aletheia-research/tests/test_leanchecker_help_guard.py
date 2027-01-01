#!/usr/bin/env python3
"""Fail-closed ban tests for `leanchecker --help`/`-h` (Lean 4.37.1 17.7 GiB OOM leak).

NEVER invokes the real leanchecker: a marker stub named `leanchecker` is placed first
in PATH, and every banned-case test asserts the marker file was NOT created (proving
the guard refuses before spawning anything).
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PLUG = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PLUG / "scripts"))
sys.path.insert(0, str(PLUG / "hooks"))
import host_resource_guard as hrg  # noqa: E402
import hygiene_core as hc  # noqa: E402

GUARD = PLUG / "scripts" / "host_resource_guard.py"


class ExecBanTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.locks = self.root / "locks"
        self.locks.mkdir()
        self.meminfo = self.root / "meminfo"
        self.meminfo.write_text("MemTotal: 33554432 kB\nMemAvailable: 32582912 kB\n", encoding="utf-8")
        self.psi = self.root / "psi"
        self.psi.write_text("some avg10=0.00 avg60=0.00 avg300=0.00 total=0\n", encoding="utf-8")
        self.bin_dir = self.root / "bin"
        self.bin_dir.mkdir()
        self.marker = self.root / "LEANCHECKER_WAS_SPAWNED"
        stub = self.bin_dir / "leanchecker"
        stub.write_text(f"#!/bin/sh\ntouch '{self.marker}'\n", encoding="utf-8")
        stub.chmod(0o755)
        self.env = dict(os.environ)
        self.env["PATH"] = str(self.bin_dir) + os.pathsep + self.env.get("PATH", "")

    def run_guard(self, *cmd):
        return subprocess.run(
            [sys.executable, "-I", "-B", str(GUARD),
             "--lock-dir", str(self.locks), "--meminfo-file", str(self.meminfo),
             "--psi-file", str(self.psi), "--skip-proc-scan",
             "--exec", "--", *cmd],
            capture_output=True, text=True, timeout=20, check=False, env=self.env,
        )

    def assert_banned(self, *cmd):
        proc = self.run_guard(*cmd)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("LEANCHECKER_HELP_OOM", proc.stderr)
        self.assertIn("leanchecker --fresh", proc.stderr)
        self.assertFalse(self.marker.exists(), "guard spawned leanchecker before refusing")

    def test_direct_help_banned(self):
        self.assert_banned("leanchecker", "--help")

    def test_direct_dash_h_banned(self):
        self.assert_banned("leanchecker", "-h")

    def test_absolute_path_help_banned(self):
        self.assert_banned(str(self.bin_dir / "leanchecker"), "--help")

    def test_shell_wrapper_help_banned(self):
        self.assert_banned("sh", "-c", "leanchecker --help")

    def test_shell_wrapper_dash_h_banned(self):
        self.assert_banned("bash", "-c", "leanchecker -h")

    def test_echo_fresh_not_false_positive(self):
        proc = self.run_guard("/bin/echo", "leanchecker --fresh Demo")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("leanchecker --fresh Demo", proc.stdout)
        self.assertFalse(self.marker.exists())

    def test_unit_helper(self):
        self.assertIsNotNone(hrg._leanchecker_help_oom_message(["leanchecker", "--help"]))
        self.assertIsNotNone(hrg._leanchecker_help_oom_message(["/x/leanchecker", "-h"]))
        self.assertIsNotNone(hrg._leanchecker_help_oom_message(["sh", "-c", "leanchecker --help"]))
        self.assertIsNone(hrg._leanchecker_help_oom_message(["leanchecker", "--fresh", "Demo"]))
        self.assertIsNone(hrg._leanchecker_help_oom_message(["leanchecker", "Demo"]))
        self.assertIsNone(hrg._leanchecker_help_oom_message(["/bin/echo", "leanchecker --fresh Demo"]))
        self.assertIsNone(hrg._leanchecker_help_oom_message([]))


class HygieneCoreBanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = hc.load_policy()

    def violations(self, cmd):
        return hc.classify_command(cmd, self.policy, os.path.expanduser("~")).violations

    def test_help_blocked(self):
        for cmd in (
            "leanchecker --help",
            "leanchecker -h",
            "[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --help",
            'sh -c "leanchecker --help"',
            "bash -c 'leanchecker -h'",
            "leanchecker --fresh Demo --help",
        ):
            with self.subTest(cmd=cmd):
                found = self.violations(cmd)
                self.assertTrue(found, cmd)
                self.assertIn("leanchecker --fresh", found[0])

    def test_allowed_invocations_clean(self):
        for cmd in (
            "leanchecker --fresh Demo",
            "leanchecker Demo",
            "/bin/echo 'leanchecker --fresh Demo'",
        ):
            with self.subTest(cmd=cmd):
                self.assertEqual(self.violations(cmd), [])

    def test_unit_helper(self):
        self.assertIsNotNone(hc.check_leanchecker_help("leanchecker --help"))
        self.assertIsNotNone(hc.check_leanchecker_help('sh -c "leanchecker -h"'))
        self.assertIsNone(hc.check_leanchecker_help("leanchecker --fresh Demo"))
        self.assertIsNone(hc.check_leanchecker_help("leanchecker Demo"))
        self.assertIsNone(hc.check_leanchecker_help("echo leanchecker"))


if __name__ == "__main__":
    unittest.main()
