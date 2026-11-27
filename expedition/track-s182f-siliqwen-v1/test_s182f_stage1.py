#!/usr/bin/env python3
"""Pure-CPU synthetic and R5 fail-closed Stage-1 test suite for Track S182f (EXP-Q79b)."""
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
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import s182f_siliqwen_v1 as s182f  # noqa: E402

HOST_USER_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class TestS182fStage1CPU(unittest.TestCase):
    def test_01_ast_hygiene_and_outer_scope_imports(self) -> None:
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        lazy_names = {"torch", "F", "pq", "save_file", "load_file", "safe_open", "AutoModelForCausalLM", "AutoTokenizer", "Qwen2Config"}
        for p in py_files:
            raw_bytes = p.read_bytes()
            self.assertNotIn(b"\r", raw_bytes, f"CRLF detected in {p.name}")
            src = raw_bytes.decode("utf-8")
            self.assertIsNone(HOST_USER_RE.search(src), f"Hardcoded host user path in {p.name}")
            tree = ast.parse(src, filename=str(p))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
            if p.name == "s182f_siliqwen_v1.py":
                top_imports: set[str] = set()
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        top_imports.update(alias.name.split(".")[0] for alias in stmt.names)
                    elif isinstance(stmt, ast.ImportFrom) and stmt.module:
                        top_imports.add(stmt.module.split(".")[0])
                forbidden = {"torch", "transformers", "safetensors", "pyarrow", "numpy"} & top_imports
                self.assertEqual(forbidden, set(), f"Heavy import at top level: {forbidden}")

                # Invariant 9(b): check every function using lazy heavy symbols imports or binds them locally
                for fn in [n for n in tree.body if isinstance(n, ast.FunctionDef)]:
                    imported_local: set[str] = set()
                    arg_names = {a.arg for a in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs}
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Import):
                            for al in sub.names:
                                imported_local.add(al.asname or al.name.split(".")[0])
                        elif isinstance(sub, ast.ImportFrom):
                            for al in sub.names:
                                imported_local.add(al.asname or al.name)
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id in lazy_names:
                            if sub.id not in imported_local and sub.id not in arg_names:
                                self.fail(f"Function {fn.name} uses lazy symbol {sub.id!r} without importing it")

        for p in sorted(HERE.rglob("*")):
            self.assertFalse(p.is_symlink(), f"Symlink found inside track dir: {p}")
            self.assertNotEqual(p.name, "__pycache__", f"Bytecode dir found: {p}")
            if p.suffix in (".json", ".md"):
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn("\r", txt)
                self.assertIsNone(HOST_USER_RE.search(txt), f"Hardcoded host user path in {p.name}")

    def test_02_help_contains_host_resource_guard_header(self) -> None:
        cp = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "s182f_siliqwen_v1.py"), "--help"],
            capture_output=True,
            text=True,
            check=True,
            env={**os.environ, "CUDA_VISIBLE_DEVICES": ""},
        )
        self.assertIn("host_resource_guard.py", cp.stdout)
        self.assertIn("--min-mem-gib 12", cp.stdout)
        self.assertIn("--require-gpu-idle", cp.stdout)

    def test_03_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        script = str(HERE / "s182f_siliqwen_v1.py")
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
        self.assertEqual(payload["schema"], s182f.SCHEMA_SELFTEST)
        self.assertEqual(payload["track_id"], s182f.TRACK_ID)
        self.assertEqual(payload["queue_id"], s182f.QUEUE_ID)

    def test_04_quadlpt_mxfp8_gauge_and_kl_invariants(self) -> None:
        rng = random.Random(182999)
        scores = [100.0 if i < 16 else 1.0 for i in range(256)]
        perm = s182f.make_quad_lpt_perm_py(scores, group_size=128, block_w=4)
        self.assertEqual(sorted(perm), list(range(256)))
        g0 = sum(scores[perm[i]] for i in range(128))
        g1 = sum(scores[perm[i]] for i in range(128, 256))
        self.assertLess(abs(g0 - g1), 1e-9)

        cws = s182f.build_c16_codewords_py()
        w128 = [rng.gauss(0.0, 0.07) for _ in range(128)]
        y128, sc = s182f.quantize_a16_group_ball_py(w128, cws)
        self.assertGreater(sc, 0.0)
        self.assertLessEqual(sum(v * v for v in y128), s182f.BALL_BOUND_45_G128)

        cliff = s182f.compute_l0_l27_cliff_bpw_stats()
        self.assertEqual(cliff["n_matrices"], 14)
        self.assertEqual(cliff["two_layer_weights"], 93585408)
        self.assertEqual(cliff["delta_bytes_vs_shipped"], 35418068)
        self.assertAlmostEqual(cliff["mxfp8_bpw"], 8.25, places=6)
        self.assertAlmostEqual(cliff["delta_bpw_over_1p544b"], 0.18355, delta=0.0001)

        gauge = s182f.verify_gauge_group_algebra_py()
        self.assertLess(gauge["g1_to_g4_exact_max_abs_err"], 1e-12)
        self.assertTrue(gauge["o_proj_axis_required_after_h128"])

        p = [0.5, 0.25, 0.125, 0.0625, 0.03, 0.02, 0.0125]
        z_exact = [math.log(v) for v in p]
        z_shift = [z_exact[i] + (0.35 if i == 0 else -0.1) for i in range(len(p))]
        self.assertAlmostEqual(s182f.coarse_kl_top_tail_py(p, z_exact, top_k=4), 0.0, places=12)
        self.assertGreater(s182f.coarse_kl_top_tail_py(p, z_shift, top_k=4), 1e-3)

    def test_05_mxfp8_runtime_patch_and_bos_preflight(self) -> None:
        ext = s182f.resolve_external_files()
        sil_dir = ext["siliquant_dir"]
        patched_ms = s182f.build_mxfp8_modeling_source((sil_dir / "modeling_siliquant.py").read_text(encoding="utf-8"))
        patched_sdq = s182f.build_mxfp8_dequant_source((sil_dir / "siliquant_dequant.py").read_text(encoding="utf-8"))
        for name, txt in (("modeling_siliquant.py", patched_ms), ("siliquant_dequant.py", patched_sdq)):
            self.assertNotIn("\r", txt)
            self.assertIsNone(HOST_USER_RE.search(txt), f"Leak in patched {name}")
            tree = ast.parse(txt, filename=name)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in patched {name}")
        self.assertIn("class SiliquantMXFP8Linear", patched_ms)
        self.assertIn("siliquant_mxfp8_layer_map", patched_ms)
        self.assertIn("dequantize_mxfp8_weight", patched_sdq)

        class _FakeTok:
            def __init__(self, bos_token_id: int | None, emit_bos: bool) -> None:
                self.bos_token_id = bos_token_id
                self._emit_bos = emit_bos

            def encode(self, _text: str, add_special_tokens: bool = True) -> list[int]:
                if add_special_tokens and self._emit_bos and self.bos_token_id is not None:
                    return [int(self.bos_token_id), 10, 20]
                return [10, 20]

        ok_qwen = s182f.validate_tokenizer_bos_policy(_FakeTok(None, False))
        self.assertIsNone(ok_qwen["bos_token_id"])
        ok_bos = s182f.validate_tokenizer_bos_policy(_FakeTok(2, True))
        self.assertEqual(ok_bos["first_token_id"], 2)
        with self.assertRaises(s182f.S182fFailure):
            s182f.validate_tokenizer_bos_policy(_FakeTok(2, False))

    def test_06_balanced_fitness_step4_record_only_and_winner_pick(self) -> None:
        base_gsm = 0.510
        f_base = s182f.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.510, 0.20, 0.01, 0.01, base_gsm=base_gsm)
        f_gsm_reg = s182f.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.520, 0.20, 0.01, 0.01, base_gsm=base_gsm)
        f_wt2_reg = s182f.mixed_flagship_fitness_py(0.44, 0.15, 0.01, 0.510, 0.20, 0.01, 0.09, base_gsm=base_gsm)
        self.assertLess(f_gsm_reg, f_base)
        self.assertLess(f_wt2_reg, f_base)

        d4 = s182f.ood_clamp_decision(
            step=4, cd_cal=0.580, gsm_cal=0.530, wt2val_kl=0.02, best_cd_cal=0.610, base_gsm_cal=0.510
        )
        self.assertEqual(d4["action"], "RECORD_ONLY")
        self.assertFalse(d4["should_rollback"])

        d8_ok = s182f.ood_clamp_decision(
            step=8, cd_cal=0.540, gsm_cal=0.512, wt2val_kl=0.02, best_cd_cal=0.610, base_gsm_cal=0.510
        )
        self.assertEqual(d8_ok["action"], "SAVE_BEST")
        self.assertFalse(d8_ok["should_rollback"])

        d12_wt2_bad = s182f.ood_clamp_decision(
            step=12, cd_cal=0.530, gsm_cal=0.510, wt2val_kl=0.12, best_cd_cal=0.540, base_gsm_cal=0.510
        )
        self.assertEqual(d12_wt2_bad["action"], "ROLLBACK_OOD_OR_WT2")
        self.assertTrue(d12_wt2_bad["should_rollback"])

    def test_07_r5_strict_json_and_verdict_tamper_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dup = td_p / "dup.json"
            dup.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaises(s182f.S182fFailure):
                s182f.load_json_strict(dup, "dup")

            nan_p = td_p / "nan.json"
            nan_p.write_text('{"x": NaN}\n', encoding="utf-8")
            with self.assertRaises(s182f.S182fFailure):
                s182f.load_json_strict(nan_p, "nan")

            sym = td_p / "sym.json"
            sym.symlink_to(HERE / "PREREG_W22_SILIQWEN_V1.json")
            with self.assertRaises(s182f.S182fFailure):
                s182f.load_json_strict(sym, "sym")

            anc = s182f.verify_prereg_and_anchors()
            g_in = s182f._synthetic_gate_inputs(v1_good=True, v2_hoist_good=True, v3_good=True)
            kg = s182f.evaluate_stage1_kill_gates(**g_in)
            verdict_ok: dict[str, Any] = {
                "schema": s182f.SCHEMA_VERDICT,
                "track_id": s182f.TRACK_ID,
                "queue_id": s182f.QUEUE_ID,
                "prereg_id": s182f.PREREG_ID,
                "prereg_sha256": anc["prereg_sha256"],
                "energy_power_status": s182f.ENERGY_CLAIM,
                "weights_inside_expedition": 0,
                "total_secded_syndromes": 0,
                "zero_backprop_activations": True,
                "static_arms": {
                    "V0_Shipped_45bpw": g_in["v0_metrics"],
                    "V1_SuperBase_F1b": g_in["v1_metrics"],
                },
                "v2_seed_results": g_in["v2_seeds"],
                "v3_seed_results": g_in["v3_seeds"],
                "staged_release": {"upload_authorized": False},
                "kill_gates": kg,
                "overall_stage1_verdict": kg["overall_stage1_verdict"],
            }
            verdict_ok["verdict_sha256"] = s182f.sha256_bytes(s182f.canonical_json_bytes(verdict_ok))
            vp = td_p / "verdict.json"
            s182f.write_json_strict(vp, verdict_ok)
            chk = s182f.check_verdict(vp)
            self.assertEqual(chk["status"], "PASS")

            for field, val in [("upload_authorized", True), ("weights_inside_expedition", 1)]:
                bad = json.loads(json.dumps(verdict_ok))
                if field == "upload_authorized":
                    bad["staged_release"]["upload_authorized"] = val
                else:
                    bad[field] = val
                s182f.write_json_strict(vp, bad)
                with self.assertRaises(s182f.S182fFailure):
                    s182f.check_verdict(vp)

    def test_08_r5_kill_gate_must_fail_mutations(self) -> None:
        base_ok = s182f._synthetic_gate_inputs(v1_good=True, v2_hoist_good=True, v3_good=True)
        self.assertEqual(s182f.evaluate_stage1_kill_gates(**base_ok)["overall_stage1_verdict"], "PASS")

        mutations = [
            ("allow_wt2_only_sg_star", True),
            ("gauge_max_fp32_err", 1e-3),
            ("tie_word_embeddings", False),
            ("lm_head_omitted_from_safetensors", False),
            ("staged_model_safetensors_bytes", 1791659039),
            ("hoist_parity_max_diff", 1e-3),
            ("hoist_speedup_min", 1.15),
            ("peak_vram_mib", 7000.0),
            ("gpu_wall_s", 590.0),
            ("sidecar_bytes_total", 4),
            ("zero_backprop_activations", False),
            ("reload_max_abs_diff", 1e-4),
            ("post_torch_allocated_mib", 2.0),
        ]
        for key, bad_val in mutations:
            mut = json.loads(json.dumps(base_ok))
            mut[key] = bad_val
            res = s182f.evaluate_stage1_kill_gates(**mut)
            self.assertEqual(res["overall_stage1_verdict"], "FAIL", f"Mutation {key}={bad_val!r} did not fail gate")

        mut_gsm = json.loads(json.dumps(base_ok))
        for r in mut_gsm["v3_seeds"]:
            r["ood_gsm8k_gold_nll"] = mut_gsm["v0_metrics"]["ood_gsm8k_gold_nll"] + 0.0005
        self.assertEqual(s182f.evaluate_stage1_kill_gates(**mut_gsm)["KG-V3"]["status"], "FAIL")

        mut_wt2 = json.loads(json.dumps(base_ok))
        for r in mut_wt2["v3_seeds"]:
            r["wt2_test_nll"] = mut_wt2["v0_metrics"]["wt2_test_nll"] + 0.001
        self.assertEqual(s182f.evaluate_stage1_kill_gates(**mut_wt2)["KG-V3"]["status"], "FAIL")


if __name__ == "__main__":
    unittest.main(verbosity=2)
