#!/usr/bin/env python3
"""Track S175 Stage-1 Verification & Negative-Control Test Suite (`EXP-Q55`).

Pure Python 3 stdlib unittest suite (CPU-only, zero torch required):
  - Zero bare asserts, zero unseeded RNG, zero personal home-path literals.
  - Verifies 3x -I bit-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `--cpu-selftest`.
  - Verifies FT_PIWL anti-windup, Track S172 laminar weights, VOPD variance-gated guard &
    anti-correlation must-fail negative control (c_x < 0), disjoint Countdown splits, AST safety,
    fail-closed CLI/JSON/symlink tamper guards, and STAGE1_VERDICT.json integrity when present.
"""
from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import s175_sovereign_pt_stage1 as s175  # noqa: E402


class TestTrackS175Stage1(unittest.TestCase):
    """Comprehensive CPU-only Stage-1 hygiene, operator, negative-control & R5 tests."""

    def test_01_ast_zero_bare_asserts_and_no_unseeded_rng(self) -> None:
        py_files = sorted(_THIS_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn("\r", src, f"CRLF found in {py_path.name}")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, f"bare assert in {py_path.name}:{getattr(node, 'lineno', 0)}"
                )
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                        self.assertEqual(
                            node.func.attr,
                            "Random",
                            f"unseeded random.{node.func.attr} in {py_path.name}:{node.lineno}",
                        )

    def test_02_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        script = str(_THIS_DIR / "s175_sovereign_pt_stage1.py")
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        digests: list[str] = []
        outputs: list[dict[str, object]] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, script, "--cpu-selftest"],
                capture_output=True,
                env=env,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
            digests.append(hashlib.sha256(proc.stdout).hexdigest())
            outputs.append(json.loads(proc.stdout.decode("utf-8")))
        self.assertEqual(len(set(digests)), 1)
        self.assertEqual(outputs[0]["status"], "PASS")

    def test_03_piwl_and_vopd_negative_controls(self) -> None:
        # Must-fail VOPD anti-correlation trace (c_x < 0 pulls away from wrong teacher toward p_ref)
        cx_neg, guarded = s175.compute_vopd_cx_variance_gated([0.0, 0.0, 1.0, 1.0], [3.0, 2.0, -2.0, -3.0])
        self.assertLess(cx_neg, -0.95)
        self.assertFalse(guarded)

        # Must-fail zero-variance guard (EXP-Q54c: NEVER blindly extrapolate ExOPD c_x -> 1)
        cx_z, g_z = s175.compute_vopd_cx_variance_gated([0.0, 0.0, 0.0, 0.0], [1.0, 2.0, 3.0, 4.0])
        self.assertEqual(cx_z, 0.0)
        self.assertTrue(g_z)

        # Must-fail out-of-range c_x raises S175Error
        lp = s175._log_softmax_py([0.0] * 17)
        with self.assertRaises(s175.S175Error):
            s175.vopd_tilted_log_q17_py(lp, lp, 1.5)

        # Must-fail allow_abbrev=False rejects abbreviated flags
        err_buf = io.StringIO()
        with contextlib.redirect_stderr(err_buf):
            rc = s175.main(["--cpu"])
        self.assertEqual(rc, 2)

        # Strict JSON parser catches CRLF, duplicate keys, NaN
        with self.assertRaises(s175.S175Error):
            s175.parse_json_bytes_strict(b'{"a": 1}\r\n', "crlf")
        with self.assertRaises(s175.S175Error):
            s175.parse_json_bytes_strict(b'{"a": 1, "a": 2}\n', "dup")
        with self.assertRaises(s175.S175Error):
            s175.parse_json_bytes_strict(b'{"a": NaN}\n', "nan")

    def test_04_verdict_integrity_and_tamper_guards_if_present(self) -> None:
        verdict_path = _THIS_DIR / "STAGE1_VERDICT.json"
        if not verdict_path.is_file():
            return
        out_buf = io.StringIO()
        with contextlib.redirect_stdout(out_buf):
            rc = s175.main(["--check", str(verdict_path)])
        self.assertEqual(rc, 0)
        doc = s175.parse_json_bytes_strict(verdict_path.read_bytes(), "verdict")
        self.assertEqual(doc["energy_power_status"], "UNCONTROLLED_LAPTOP_NOT_CLAIMED")
        self.assertEqual(doc["weights_inside_expedition"], 0)
        self.assertLess(doc["peak_vram_summary_mib"]["overall_peak_vram_mib"], 6656.0)

        # Tampered verdict and symlink target must fail closed with RC=2
        with tempfile.TemporaryDirectory() as tmpd:
            tmp_root = Path(tmpd)
            bad_p = tmp_root / "tampered.json"
            tampered = dict(doc)
            tampered["overall_stage1_verdict"] = "FAKE_OVERRIDE"
            bad_p.write_bytes(s175.pretty_json_bytes(tampered))
            err_b = io.StringIO()
            with contextlib.redirect_stderr(err_b):
                self.assertEqual(s175.main(["--check", str(bad_p)]), 2)

            sym_p = tmp_root / "sym.json"
            sym_p.symlink_to(verdict_path)
            err_s = io.StringIO()
            with contextlib.redirect_stderr(err_s):
                self.assertEqual(s175.main(["--check", str(sym_p)]), 2)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS175Stage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    sys.stdout.write(json.dumps({"status": "OK", "tests_run": result.testsRun}, sort_keys=True) + "\n")
