#!/usr/bin/env python3
"""Stage-1 deterministic unit, AST governance, 3x -I parity, and R5 tests for Track S182c."""

from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
MAIN_SCRIPT = TRACK_DIR / "s182c_siliqwen_revfunctor.py"
PREREG_FILE = TRACK_DIR / "PREREG_W22_SILIQWEN_REVFUNCTOR.json"

sys.path.insert(0, str(TRACK_DIR))
import s182c_siliqwen_revfunctor as s182c


class TestS182cStage1(unittest.TestCase):
    """Fail-closed static, mathematical, and R5 adversarial tests (zero bare asserts)."""

    def test_zero_bare_asserts_and_clean_ast(self) -> None:
        py_files = sorted(TRACK_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for fp in py_files:
            src = fp.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(fp))
            bare = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare, [], f"bare assert found in {fp.name}: {bare}")
            self.assertNotIn("\r\n", src, f"CRLF detected in {fp.name}")
            self.assertIsNone(s182c.HOST_USER_LEAK_RE.search(src), f"host user leak in {fp.name}")

    def test_zero_symlinks_zero_weights_and_prereg_strict_json(self) -> None:
        for p in TRACK_DIR.iterdir():
            self.assertFalse(p.is_symlink(), f"symlink forbidden: {p.name}")
            self.assertNotIn(p.suffix, {".pt", ".pth", ".bin", ".safetensors", ".onnx"}, f"weights forbidden: {p.name}")
        anc = s182c.verify_prereg_and_anchors()
        self.assertEqual(anc["n_ancestors_verified"], 10)
        self.assertEqual(anc["n_external_verified"], 7)

    def test_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        modes = (
            [sys.executable, "-I", "-B", str(MAIN_SCRIPT), "--cpu-selftest"],
            [sys.executable, "-I", "-O", "-B", str(MAIN_SCRIPT), "--cpu-selftest"],
            [sys.executable, "-I", "-B", "-W", "error", str(MAIN_SCRIPT), "--cpu-selftest"],
        )
        digests: list[str] = []
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
        for cmd in modes:
            proc = subprocess.run(cmd, cwd=str(TRACK_DIR), env=env, capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, f"failed {cmd}: {proc.stderr}")
            digests.append(hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest())
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["status"], "PASS")
            self.assertLessEqual(payload["gauge_algebra"]["g14_fp64_max_err"], 1e-12)
        self.assertEqual(len(set(digests)), 1, f"3x -I stdout hashes diverged: {digests}")

    def test_r5_adversarial_must_fail_cases(self) -> None:
        # 1. Duplicate JSON key & NaN constant must fail closed
        with tempfile.TemporaryDirectory() as tmpd:
            td = Path(tmpd)
            dup_p = td / "dup.json"
            dup_p.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaises(s182c.S182cFailure):
                s182c.load_json_strict(dup_p, "dup")

            nan_p = td / "nan.json"
            nan_p.write_text('{"a": NaN}\n', encoding="utf-8")
            with self.assertRaises(s182c.S182cFailure):
                s182c.load_json_strict(nan_p, "nan")

            # 2. Symlink input rejection
            sym_p = td / "sym.json"
            sym_p.symlink_to(PREREG_FILE)
            with self.assertRaises(s182c.S182cFailure):
                s182c.load_json_strict(sym_p, "sym")

            # 3. Staged verdict tamper rejection (upload_authorized=true or weights!=0)
            bad_v = td / "bad_verdict.json"
            bad_v.write_text(
                json.dumps(
                    {
                        "schema": s182c.SCHEMA_VERDICT,
                        "prereg_sha256": s182c.sha256_file(PREREG_FILE),
                        "energy_power_status": s182c.ENERGY_CLAIM,
                        "weights_inside_expedition": 1,
                        "total_secded_syndromes": 0,
                        "zero_backprop_activations": True,
                        "staged_release": {"upload_authorized": True},
                        "overall_stage1_verdict": "PROMOTE_TO_STAGE2",
                        "verdict_sha256": "0" * 64,
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(s182c.S182cFailure):
                s182c.check_verdict(bad_v)

        # 4. Kill-gate must-fail checks (KG-SQ1, KG-SQ2, KG-SQ3)
        k1 = s182c.evaluate_stage1_kill_gates(**s182c._synthetic_gate_inputs(q1_good=False, q2_hoist_good=True, q3_good=True))
        self.assertEqual(k1["KG-SQ1"]["verdict"], "KILL_FALSIFIED")
        k2 = s182c.evaluate_stage1_kill_gates(**s182c._synthetic_gate_inputs(q1_good=True, q2_hoist_good=False, q3_good=True))
        self.assertEqual(k2["KG-SQ2"]["verdict"], "KILL_FALSIFIED")
        k3 = s182c.evaluate_stage1_kill_gates(**s182c._synthetic_gate_inputs(q1_good=True, q2_hoist_good=True, q3_good=False))
        self.assertEqual(k3["KG-SQ3"]["verdict"], "KILL_FALSIFIED")


def run_deterministic() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS182cStage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=1)
    res = runner.run(suite)
    out: dict[str, Any] = {
        "schema": "aletheia.s182c.stage1_tests.v1",
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "skipped": len(res.skipped),
        "passed": res.wasSuccessful(),
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(run_deterministic())
