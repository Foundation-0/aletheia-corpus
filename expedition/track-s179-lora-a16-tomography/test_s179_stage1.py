#!/usr/bin/env python3
"""Track S179 Stage-1 Verification & Negative-Control Test Suite (`EXP-Q73a/b/c` + `EXP-Q73d`).

Pure Python 3 stdlib unittest suite (CPU-only, zero torch required):
  - Zero bare asserts, zero unseeded RNG, zero CRLF, zero personal home-path literals.
  - 3x -I bit-identical parity on `--cpu-selftest`.
  - Exact A16 [16, 11, 4] lattice decoder checks, SVD-init algebra, Spearman + sign-flip controls.
  - Must-fail negative controls on all gates, prereg/amendment registration order, CLI, JSON/symlinks,
    and STAGE1_VERDICT.json tamper checks when present.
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

import s179_gpu_tomography as s179  # noqa: E402
import s175d_1p5b_lora_es as s175d  # noqa: E402


class TestTrackS179Stage1(unittest.TestCase):
    """CPU-only Stage-1 hygiene, operator, negative-control, and verdict checks."""

    def test_01_ast_hygiene_zero_bare_asserts_no_unseeded_rng(self) -> None:
        home_str = str(Path.home())
        py_files = sorted(_THIS_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 4)
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn("\r", src, f"CRLF in {py_path.name}")
            self.assertNotIn(home_str, src, f"home path literal in {py_path.name}")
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
        script = str(_THIS_DIR / "s179_gpu_tomography.py")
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

    def test_03_parent_prereg_unmutated_and_amendment_locked(self) -> None:
        locked = s179.verify_locked_inputs()
        self.assertEqual(locked["prereg_sha256"], s179.PREREG_SHA256)
        self.assertEqual(locked["mechanism_prep_sha256"], s179.MECH_SHA256)
        self.assertEqual(locked["amend"]["parent_preregistration"]["mutated_by_this_amendment"], False)
        self.assertEqual(locked["amend"]["status"], "LOCKED_BEFORE_ANY_GPU_EXECUTION")

    def test_04_lattice_svd_stats_and_gate_negative_controls(self) -> None:
        cws = s179.a16_codewords_py()
        self.assertEqual(len(cws), 2048)
        with self.assertRaises(s179.S179Error):
            s179.a16_nearest_point_py([0.0] * 15, cws)
        with self.assertRaises(s179.S179Error):
            s179.verify_svd_init_algebra_py(m=2, k=8, r=4)
        with self.assertRaises(s179.S179Error):
            s179.spearman_rho([1.0, 2.0], [1.0, 2.0])
        with self.assertRaises(s179.S179Error):
            s179.mc_signflip_p_1sided([0.1, 0.2], n_perm=1000)

        # Strict 3/3 seed check in Q73b cannot pass when only mean >= 0.015
        g_b = s179.gate_q73b(
            {
                "seed_gt_b2": [0.47, 0.48, 0.47],
                "seed_gt_b3": [0.51, 0.49, 0.50],
                "gt_b2": 0.4733,
                "gt_b3": 0.5000,
                "pass_b2": 0.09,
                "pass_b3": 0.07,
                "wt2_b2": 2.67,
                "wt2_b3": 2.70,
                "drift_b2": 0.03,
                "drift_b3": 0.06,
                "gain_b2": 0.06,
                "gain_b3": 0.034,
                "gain_b4": 0.05,
                "drift_b4": 0.05,
                "b1_primary_gain": 0.0372,
                "b1_primary_drift": 0.0768,
                "b1_sensitivity_gain": 0.0465,
                "b1_sensitivity_drift": 0.0757,
            }
        )
        self.assertNotEqual(g_b["verdict"], "SNR_COMPONENT_CONFIRMED")
        self.assertGreater(g_b["primary_b1_from_pinned_verdict"]["diag_mean_gt_b3_minus_b2"], 0.02)

        # CLI negative controls: abbreviated flags fail closed
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(s179.main(["--cpu"]), 2)
            self.assertEqual(s179.main(["--run-live-gpu", "p9"]), 2)

    def test_05_verdict_integrity_and_tamper_guards_if_present(self) -> None:
        vp = _THIS_DIR / "STAGE1_VERDICT.json"
        if not vp.is_file():
            return
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(s179.main(["--check", str(vp)]), 0)
        doc = s175d.parse_json_bytes_strict(vp.read_bytes(), "verdict")
        self.assertEqual(doc["energy_power_status"], "UNCONTROLLED_LAPTOP_NOT_CLAIMED")
        self.assertEqual(doc["weights_inside_expedition"], 0)
        self.assertTrue(doc["zero_backprop_activations"])
        self.assertTrue(doc["governance"]["governance_pass"])
        self.assertEqual(doc["governance"]["total_secded_syndromes"], 0)
        for ph, gv in doc["governance"]["per_phase"].items():
            self.assertTrue(gv["within_12min_budget"], ph)
            self.assertTrue(gv["vram_under_cap"], ph)
            self.assertGreater(gv["run_started_utc"], doc["amend1_registered_utc"], ph)

        with tempfile.TemporaryDirectory() as tmpd:
            root = Path(tmpd)
            bad = root / "tampered.json"
            tampered = dict(doc)
            tampered["mechanism_attribution"] = "FAKE_OVERRIDE"
            bad.write_bytes(s175d.pretty_json_bytes(tampered))
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(s179.main(["--check", str(bad)]), 2)

            sym = root / "sym.json"
            sym.symlink_to(vp)
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(s179.main(["--check", str(sym)]), 2)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS179Stage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    res = runner.run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    sys.stdout.write(json.dumps({"status": "OK", "tests_run": res.testsRun}, sort_keys=True) + "\n")
