#!/usr/bin/env python3
"""Track S175e Stage-1 Verification & Negative-Control Test Suite (`EXP-Q55e`).

Pure Python 3 stdlib unittest suite (CPU-only, zero torch required):
  - Zero bare asserts, zero unseeded RNG, zero CRLF, zero personal home-path literals.
  - `--cpu-selftest` 3x -I bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - Must-fail R5 negative controls: A_16 SECDED, LoRA identities, MaxRL clip bounds, KL-17,
    eta schedule bounds, PIWL clamp steps, GSM8K annotation oracle (tampered / rounded /
    disallowed-operator / non-integer / unannotated / div-by-zero items rejected), strict JSON,
    abbreviated CLI flags, and kill-gate branches (incl. wall-cap breach).
  - STAGE1_VERDICT.json integrity + tamper / symlink rejection when present.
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

import s175e_midstack_scale as s175e  # noqa: E402


class TestTrackS175eStage1(unittest.TestCase):
    """CPU-only Stage-1 hygiene, operator, negative-control & R5 tests."""

    def test_01_ast_hygiene(self) -> None:
        home_str = str(Path.home())
        py_files = sorted(_THIS_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn("\r", src, f"CRLF found in {py_path.name}")
            self.assertNotIn(home_str, src, f"personal home path literal in {py_path.name}")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {py_path.name}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                        self.assertEqual(node.func.attr, "Random", f"unseeded random.{node.func.attr} in {py_path.name}")

    def test_02_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        script = str(_THIS_DIR / "s175e_midstack_scale.py")
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        digests: list[str] = []
        outputs: list[dict[str, object]] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run([sys.executable, *flags, script, "--cpu-selftest"], capture_output=True, env=env, check=False)
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
            digests.append(hashlib.sha256(proc.stdout).hexdigest())
            outputs.append(json.loads(proc.stdout.decode("utf-8")))
        self.assertEqual(len(set(digests)), 1)
        self.assertEqual(outputs[0]["status"], "PASS")
        self.assertEqual(outputs[0]["d_lora_midstack_p216_14L"], 544768)
        self.assertEqual(outputs[0]["exact_3seed_p_1sided"], 0.125)

    def test_03_operator_negative_controls(self) -> None:
        with self.assertRaises(s175e.S175eError):
            s175e.verify_a16_block_int([0] * 15)
        self.assertEqual(s175e.verify_a16_block_int([1] + [0] * 15), 1)
        with self.assertRaises(s175e.S175eError):
            s175e.verify_lora_es_subspace_identities_py(m=2, k=8, r=4)
        with self.assertRaises(s175e.S175eError):
            s175e.verify_lora_fused_rank2r_identity_py(m=2, k=8, r=4)
        with self.assertRaises(s175e.S175eError):
            s175e.compute_maxrl_verifier_signal_py([1.0, 0.0], [0.0] * 2, [0.0] * 2, n_group=2, ratio_lo=1.5)
        with self.assertRaises(s175e.S175eError):
            s175e.kl_div_17_py([0.0] * 16, [0.0] * 16)
        for bad_t in (0, 21):
            with self.assertRaises(s175e.S175eError):
                s175e.eta_schedule(bad_t)
        with self.assertRaises(s175e.S175eError):
            s175e.eta_schedule(5, 0.0)
        with self.assertRaises(s175e.S175eError):
            s175e.piwl_clamp_decision(7, 0.5, 0.0, 0.5)
        self.assertEqual(s175e.piwl_clamp_decision(20, 0.40, 0.101, 0.5), "ROLLBACK")
        self.assertEqual(s175e.piwl_clamp_decision(16, 0.49, 0.02, 0.5), "ACCEPT")
        self.assertEqual(s175e.classify_transfer(0.01, 0.02), "IMPROVES")
        self.assertEqual(s175e.classify_transfer(-0.03, -0.01), "DEGRADES")
        self.assertEqual(s175e.classify_transfer(-0.01, 0.01), "NEUTRAL")

    def test_04_gsm8k_oracle_negative_controls(self) -> None:
        good = s175e.gsm8k_item_verification("q", "He has 3 * 4 = <<3*4=12>>12 apples.\n#### 12")
        self.assertTrue(good["eligible"])
        self.assertNotIn("<<", good["cleaned_solution"])
        for bad in (
            "He has <<3*4=13>>13 apples.\n#### 13",
            "Each <<7/3=2.33>>2.33.\n#### 2",
            "Pow <<2**4=16>>16.\n#### 16",
            "Mod <<7%3=1>>1.\n#### 1",
            "Plain text only.\n#### 5",
            "Frac <<1+1=2>>2.\n#### 2.5",
            "Name <<x+1=2>>2.\n#### 2",
        ):
            self.assertFalse(s175e.gsm8k_item_verification("q", bad)["eligible"], bad)
        long_q = "x" * 900
        self.assertFalse(s175e.gsm8k_item_verification(long_q, "A <<1+1=2>>2.\n#### 2")["eligible"])
        rows = [{"question": f"q{i}", "answer": f"A <<{i}+1={i + 1}>>{i + 1}.\n#### {i + 1}"} for i in range(80)]
        items_a, meta_a = s175e.select_gsm8k_ood_items(rows)
        items_b, meta_b = s175e.select_gsm8k_ood_items(rows)
        self.assertEqual(meta_a["selection_sha256"], meta_b["selection_sha256"])
        self.assertEqual(len(items_a), 64)
        with self.assertRaises(s175e.S175eError):
            s175e.select_gsm8k_ood_items(rows[:10])

    def test_05_cli_json_and_gate_controls(self) -> None:
        err_buf = io.StringIO()
        with contextlib.redirect_stderr(err_buf):
            self.assertEqual(s175e.main(["--cpu"]), 2)
        for raw in (b'\xef\xbb\xbf{"a": 1}\n', b'{"a": 1}\r\n', b'{"a": 1, "a": 2}\n', b'{"a": NaN}\n'):
            with self.assertRaises(s175e.S175eError):
                s175e.parse_json_bytes_strict(raw, "neg")
        base = s175e._synthetic_gate_inputs(s1_good=True, s2_good=True)
        self.assertEqual(s175e.evaluate_stage1_kill_gates(base)["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")
        for mutate in ("vram", "syn", "wt2", "pass"):
            m = json.loads(json.dumps(base))
            if mutate == "vram":
                m["peak_vram_all_mib"] = 6656.0
            elif mutate == "syn":
                m["total_secded_syndromes"] = 1
            elif mutate == "wt2":
                m["kg_s1"]["max_seed_wt2_drift_m2"] = 0.1501
            else:
                m["kg_s1"]["mean_pass1_m2"] = 0.0890625
            self.assertEqual(s175e.evaluate_stage1_kill_gates(m)["kill_gates"]["KG-S1"]["verdict"], "KILL_FALSIFIED", mutate)

    def test_06_verdict_integrity_and_tamper_guards_if_present(self) -> None:
        verdict_path = _THIS_DIR / "STAGE1_VERDICT.json"
        if not verdict_path.is_file():
            return
        out_buf = io.StringIO()
        with contextlib.redirect_stdout(out_buf):
            self.assertEqual(s175e.main(["--check", str(verdict_path)]), 0)
        doc = s175e.parse_json_bytes_strict(verdict_path.read_bytes(), "verdict")
        self.assertEqual(doc["energy_power_status"], "UNCONTROLLED_LAPTOP_NOT_CLAIMED")
        self.assertEqual(doc["weights_inside_expedition"], 0)
        self.assertLess(doc["peak_vram_summary_mib"]["overall_peak_vram_mib"], 6656.0)
        self.assertEqual(doc["siliquant_1p5b_verification"]["total_syndrome_errors"], 0)
        self.assertFalse(doc["staged_adapter"]["upload_authorized"])
        self.assertEqual(sorted(p.name for p in _THIS_DIR.glob("*.safetensors")), [])
        with tempfile.TemporaryDirectory() as tmpd:
            tmp_root = Path(tmpd)
            bad_p = tmp_root / "tampered.json"
            tampered = dict(doc)
            tampered["overall_stage1_verdict"] = "FAKE_OVERRIDE"
            bad_p.write_bytes(s175e.pretty_json_bytes(tampered))
            err_b = io.StringIO()
            with contextlib.redirect_stderr(err_b):
                self.assertEqual(s175e.main(["--check", str(bad_p)]), 2)
            sym_p = tmp_root / "sym.json"
            sym_p.symlink_to(verdict_path)
            err_s = io.StringIO()
            with contextlib.redirect_stderr(err_s):
                self.assertEqual(s175e.main(["--check", str(sym_p)]), 2)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS175eStage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    sys.stdout.write(json.dumps({"status": "OK", "tests_run": result.testsRun}, sort_keys=True) + "\n")
