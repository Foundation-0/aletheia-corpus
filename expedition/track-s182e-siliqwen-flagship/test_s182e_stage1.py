#!/usr/bin/env python3
"""Pure-CPU synthetic and R5 fail-closed Stage-1 test suite for Track S182e (EXP-Q79)."""
from __future__ import annotations

import ast
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import s182e_siliqwen_flagship as s182e  # noqa: E402

HOST_USER_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class TestS182eStage1CPU(unittest.TestCase):
    def test_01_ast_hygiene_and_zero_weight_top_level(self) -> None:
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for p in py_files:
            raw_bytes = p.read_bytes()
            self.assertNotIn(b"\r", raw_bytes, f"CRLF detected in {p.name}")
            src = raw_bytes.decode("utf-8")
            self.assertIsNone(HOST_USER_RE.search(src), f"Hardcoded host user path in {p.name}")
            tree = ast.parse(src, filename=str(p))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
            if p.name == "s182e_siliqwen_flagship.py":
                top_imports: set[str] = set()
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        top_imports.update(alias.name.split(".")[0] for alias in stmt.names)
                    elif isinstance(stmt, ast.ImportFrom) and stmt.module:
                        top_imports.add(stmt.module.split(".")[0])
                forbidden = {"torch", "transformers", "safetensors", "pyarrow", "numpy"} & top_imports
                self.assertEqual(forbidden, set(), f"Heavy import at top level: {forbidden}")

        for p in sorted(HERE.rglob("*")):
            self.assertFalse(p.is_symlink(), f"Symlink found inside track dir: {p}")
            if p.suffix in (".json", ".md"):
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn("\r", txt)
                self.assertIsNone(HOST_USER_RE.search(txt), f"Hardcoded host user path in {p.name}")

    def test_02_help_contains_host_resource_guard_header(self) -> None:
        cp = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "s182e_siliqwen_flagship.py"), "--help"],
            capture_output=True,
            text=True,
            check=True,
            env={**os.environ, "CUDA_VISIBLE_DEVICES": ""},
        )
        self.assertIn("host_resource_guard.py", cp.stdout)
        self.assertIn("--min-mem-gib 12", cp.stdout)
        self.assertIn("--require-gpu-idle", cp.stdout)

    def test_03_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        script = str(HERE / "s182e_siliqwen_flagship.py")
        modes = [
            [sys.executable, "-I", "-B", script, "--cpu-selftest"],
            [sys.executable, "-I", "-O", "-B", script, "--cpu-selftest"],
            [sys.executable, "-I", "-B", "-W", "error", script, "--cpu-selftest"],
        ]
        outputs: list[bytes] = []
        env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
        for cmd in modes:
            cp = subprocess.run(cmd, capture_output=True, check=True, env=env)
            outputs.append(cp.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])
        payload = json.loads(outputs[0].decode("utf-8"))
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["schema"], s182e.SCHEMA_SELFTEST)
        self.assertEqual(payload["track_id"], s182e.TRACK_ID)
        self.assertEqual(payload["queue_id"], s182e.QUEUE_ID)

    def test_04_quadlpt_mxfp8_gauge_and_kl_invariants(self) -> None:
        rng = random.Random(182999)
        scores = [100.0 if i < 16 else 1.0 for i in range(256)]
        perm = s182e.make_quad_lpt_perm_py(scores, group_size=128, block_w=4)
        self.assertEqual(sorted(perm), list(range(256)))
        g0 = sum(scores[perm[i]] for i in range(128))
        g1 = sum(scores[perm[i]] for i in range(128, 256))
        self.assertLess(abs(g0 - g1), 1e-9)

        cws = s182e.build_c16_codewords_py()
        w128 = [rng.gauss(0.0, 0.07) for _ in range(128)]
        y128, sc = s182e.quantize_a16_group_ball_py(w128, cws)
        self.assertGreater(sc, 0.0)
        self.assertLessEqual(sum(v * v for v in y128), s182e.BALL_BOUND_45_G128)

        cliff = s182e.compute_l0_l27_cliff_bpw_stats()
        self.assertEqual(cliff["n_matrices"], 14)
        self.assertEqual(cliff["two_layer_weights"], 93585408)
        self.assertEqual(cliff["delta_bytes"], 35418068)
        self.assertAlmostEqual(cliff["mxfp8_bpw"], 8.25, places=6)
        self.assertAlmostEqual(cliff["delta_bpw_over_1p544b"], 0.18355, delta=0.0001)

        gauge = s182e.verify_gauge_group_algebra_py()
        self.assertLess(gauge["g1_to_g4_exact_max_abs_err"], 1e-12)
        self.assertTrue(gauge["o_proj_axis_required_after_h128"])

        p = [0.5, 0.25, 0.125, 0.0625, 0.03, 0.02, 0.0125]
        z_exact = [math.log(v) for v in p]
        z_shift = [z_exact[i] + (0.35 if i == 0 else -0.1) for i in range(len(p))]
        self.assertAlmostEqual(s182e.coarse_kl_top_tail_py(p, z_exact, top_k=4), 0.0, places=12)
        self.assertGreater(s182e.coarse_kl_top_tail_py(p, z_shift, top_k=4), 1e-3)

    def test_05_balanced_fitness_and_step4_clamp_behavior(self) -> None:
        base_gsm = 0.510
        f_base = s182e.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.510, 0.20, 0.01, 0.01, base_gsm=base_gsm)
        f_gsm_reg = s182e.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.520, 0.20, 0.01, 0.01, base_gsm=base_gsm)
        f_wt2_reg = s182e.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.510, 0.20, 0.01, 0.09, base_gsm=base_gsm)
        self.assertLess(f_gsm_reg, f_base)
        self.assertLess(f_wt2_reg, f_base)

        d4 = s182e.ood_clamp_decision(
            step=4, cd_cal=0.580, gsm_cal=0.511, wt2val_kl=0.02, best_cd_cal=0.610, base_gsm_cal=0.510
        )
        self.assertEqual(d4["action"], "SAVE_BEST")
        self.assertFalse(d4["should_rollback"])

        d8_wt2_bad = s182e.ood_clamp_decision(
            step=8, cd_cal=0.540, gsm_cal=0.510, wt2val_kl=0.12, best_cd_cal=0.580, base_gsm_cal=0.510
        )
        self.assertEqual(d8_wt2_bad["action"], "ROLLBACK_OOD_OR_WT2")
        self.assertTrue(d8_wt2_bad["should_rollback"])

    def test_06_r5_strict_json_and_verdict_tamper_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dup = td_p / "dup.json"
            dup.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaises(s182e.S182eFailure):
                s182e.load_json_strict(dup, "dup")

            nan_p = td_p / "nan.json"
            nan_p.write_text('{"x": NaN}\n', encoding="utf-8")
            with self.assertRaises(s182e.S182eFailure):
                s182e.load_json_strict(nan_p, "nan")

            sym = td_p / "sym.json"
            sym.symlink_to(HERE / "PREREG_W22_SILIQWEN_FLAGSHIP.json")
            with self.assertRaises(s182e.S182eFailure):
                s182e.load_json_strict(sym, "sym")

            # Construct synthetic valid verdict, verify PASS, then tamper and assert FAIL
            anc = s182e.verify_prereg_and_anchors()
            g_in = s182e._synthetic_gate_inputs(sq1_good=True, sq2_good=True, sq3_good=True)
            kg = s182e.evaluate_stage1_kill_gates(**g_in)
            verdict_ok = {
                "schema": s182e.SCHEMA_VERDICT,
                "track_id": s182e.TRACK_ID,
                "queue_id": s182e.QUEUE_ID,
                "prereg_id": s182e.PREREG_ID,
                "prereg_sha256": anc["prereg_sha256"],
                "energy_power_status": s182e.ENERGY_CLAIM,
                "weights_inside_expedition": 0,
                "total_secded_syndromes": 0,
                "zero_backprop_activations": True,
                "static_arms": {
                    "F0_Shipped_QuadLPT": g_in["f0_metrics"],
                    "F1_QuadLPT_G1G4_Base": g_in["f1_metrics"],
                    "F1b_QuadLPT_G1G4_CliffL0L27": g_in["f1_metrics"],
                },
                "f1b_cliff_ablation": g_in["f1b_cliff"],
                "f2_seed_results": g_in["f2_seeds"],
                "f3_seed_results": g_in["f3_seeds"],
                "f3b_cliff_ablation": g_in["f3b_cliff"],
                "staged_release": {"upload_authorized": False},
                "kill_gates": kg,
                "overall_stage1_verdict": kg["overall_stage1_verdict"],
            }
            verdict_ok["verdict_sha256"] = s182e.sha256_bytes(s182e.canonical_json_bytes(verdict_ok))
            vp = td_p / "verdict.json"
            s182e.write_json_strict(vp, verdict_ok)
            chk = s182e.check_verdict(vp)
            self.assertEqual(chk["status"], "PASS")

            for field, val in [("upload_authorized", True), ("weights_inside_expedition", 1)]:
                bad = json.loads(json.dumps(verdict_ok))
                if field == "upload_authorized":
                    bad["staged_release"]["upload_authorized"] = val
                else:
                    bad[field] = val
                s182e.write_json_strict(vp, bad)
                with self.assertRaises(s182e.S182eFailure):
                    s182e.check_verdict(vp)

    def test_07_r5_kill_gate_must_fail_mutations(self) -> None:
        base_ok = s182e._synthetic_gate_inputs(sq1_good=True, sq2_good=True, sq3_good=True)
        self.assertEqual(s182e.evaluate_stage1_kill_gates(**base_ok)["overall_stage1_verdict"], "PASS")

        mutations = [
            ("allow_wt2_only_sg_star", True),
            ("gauge_max_fp32_err", 1e-3),
            ("tie_word_embeddings", False),
            ("hoist_parity_max_diff", 1e-3),
            ("hoist_speedup_min", 1.15),
            ("peak_vram_mib", 7000.0),
            ("gpu_wall_s", 750.0),
            ("sidecar_bytes_total", 4),
            ("zero_backprop_activations", False),
            ("reload_max_abs_diff", 1e-4),
        ]
        for key, bad_val in mutations:
            mut = json.loads(json.dumps(base_ok))
            mut[key] = bad_val
            res = s182e.evaluate_stage1_kill_gates(**mut)
            self.assertEqual(res["overall_stage1_verdict"], "FAIL", f"Mutation {key}={bad_val!r} did not fail gate")

        # GSM8K > +0.003 regression must fail KG-SQ3 even if CD <= 0.45
        mut_gsm = json.loads(json.dumps(base_ok))
        for r in mut_gsm["f3_seeds"]:
            r["ood_gsm8k_gold_nll"] = mut_gsm["f0_metrics"]["ood_gsm8k_gold_nll"] + 0.0035
        self.assertEqual(s182e.evaluate_stage1_kill_gates(**mut_gsm)["KG-SQ3"]["status"], "FAIL")

        # F3 CD > 0.45 must fail KG-SQ3
        mut_cd = json.loads(json.dumps(base_ok))
        for r in mut_cd["f3_seeds"]:
            r["countdown_test_gt_nll"] = 0.455
        self.assertEqual(s182e.evaluate_stage1_kill_gates(**mut_cd)["KG-SQ3"]["status"], "FAIL")


if __name__ == "__main__":
    unittest.main(verbosity=2)
