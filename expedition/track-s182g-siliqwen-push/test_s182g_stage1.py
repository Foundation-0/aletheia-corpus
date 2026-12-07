#!/usr/bin/env python3
"""Pure-CPU synthetic and R5 fail-closed Stage-1 test suite for Track S182g (EXP-Q79c)."""
from __future__ import annotations

import ast
import json
import os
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

import s182g_siliqwen_push as s182g  # noqa: E402

HOST_USER_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class TestS182gStage1CPU(unittest.TestCase):
    def test_01_ast_hygiene_and_outer_scope_imports(self) -> None:
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        lazy_names = {
            "torch",
            "F",
            "pq",
            "save_file",
            "load_file",
            "safe_open",
            "AutoModelForCausalLM",
            "AutoTokenizer",
            "apply_rotary_pos_emb",
        }
        for p in py_files:
            raw_bytes = p.read_bytes()
            self.assertNotIn(b"\r", raw_bytes, f"CRLF detected in {p.name}")
            src = raw_bytes.decode("utf-8")
            self.assertIsNone(HOST_USER_RE.search(src), f"Hardcoded host user path in {p.name}")
            tree = ast.parse(src, filename=str(p))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
            if p.name == "s182g_siliqwen_push.py":
                top_imports: set[str] = set()
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        top_imports.update(alias.name.split(".")[0] for alias in stmt.names)
                    elif isinstance(stmt, ast.ImportFrom) and stmt.module:
                        top_imports.add(stmt.module.split(".")[0])
                forbidden = {"torch", "transformers", "safetensors", "pyarrow", "numpy"} & top_imports
                self.assertEqual(forbidden, set(), f"Heavy import at top level: {forbidden}")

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
            [sys.executable, "-I", "-B", str(HERE / "s182g_siliqwen_push.py"), "--help"],
            capture_output=True,
            text=True,
            check=True,
            env={**os.environ, "CUDA_VISIBLE_DEVICES": ""},
        )
        self.assertIn("host_resource_guard.py", cp.stdout)
        self.assertIn("--min-mem-gib 12", cp.stdout)
        self.assertIn("--require-gpu-idle", cp.stdout)

    def test_03_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        script = str(HERE / "s182g_siliqwen_push.py")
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
        self.assertEqual(payload["schema"], s182g.SCHEMA_SELFTEST)
        self.assertEqual(payload["track_id"], s182g.TRACK_ID)
        self.assertEqual(payload["queue_id"], s182g.QUEUE_ID)

    def test_04_gauge_covariant_mult_schedule_and_bos_preflight(self) -> None:
        self.assertAlmostEqual(s182g.compute_gauge_lora_multiplier_py(0.0035), 1.0, places=9)
        self.assertAlmostEqual(s182g.compute_gauge_lora_multiplier_py(0.0210), 6.0, places=9)
        self.assertEqual(s182g.compute_gauge_lora_multiplier_py(0.0500), 10.0)
        with self.assertRaises(s182g.S182gFailure):
            s182g.compute_gauge_lora_multiplier_py(0.0)

        class _FakeTok:
            def __init__(self, bos_token_id: int | None, emit_bos: bool) -> None:
                self.bos_token_id = bos_token_id
                self._emit_bos = emit_bos

            def encode(self, _text: str, add_special_tokens: bool = True) -> list[int]:
                if add_special_tokens and self._emit_bos and self.bos_token_id is not None:
                    return [int(self.bos_token_id), 10, 20]
                return [10, 20]

        ok_qwen = s182g.validate_tokenizer_bos_policy(_FakeTok(None, False))
        self.assertIsNone(ok_qwen["bos_token_id"])
        ok_bos = s182g.validate_tokenizer_bos_policy(_FakeTok(2, True))
        self.assertEqual(ok_bos["first_token_id"], 2)
        with self.assertRaises(s182g.S182gFailure):
            s182g.validate_tokenizer_bos_policy(_FakeTok(2, False))

    def test_05_push_fitness_and_ood_clamp_guards(self) -> None:
        f_ok = s182g.mixed_push_fitness_py(0.45, 0.20, 0.01, 0.50, 0.20, 0.01, 0.004, base_gsm=0.50)
        f_gsm = s182g.mixed_push_fitness_py(0.45, 0.20, 0.01, 0.51, 0.20, 0.01, 0.004, base_gsm=0.50)
        f_wt2 = s182g.mixed_push_fitness_py(0.45, 0.20, 0.01, 0.50, 0.20, 0.01, 0.015, base_gsm=0.50)
        self.assertLess(f_gsm, f_ok)
        self.assertLess(f_wt2, f_ok)

        d4 = s182g.ood_clamp_decision(
            step=4,
            cd_cal=0.58,
            gsm_cal=0.52,
            wt2val_kl=0.01,
            wt2val_drift=0.003,
            best_cd_cal=0.62,
            best_cal_score=0.62,
            base_gsm_cal=0.50,
        )
        self.assertEqual(d4["action"], "RECORD_ONLY")
        self.assertFalse(d4["should_rollback"])

        d16_ok = s182g.ood_clamp_decision(
            step=16,
            cd_cal=0.52,
            gsm_cal=0.501,
            wt2val_kl=0.010,
            wt2val_drift=0.002,
            best_cd_cal=0.58,
            best_cal_score=0.58,
            base_gsm_cal=0.50,
        )
        self.assertEqual(d16_ok["action"], "SAVE_BEST")
        self.assertFalse(d16_ok["should_rollback"])

        d24_bad = s182g.ood_clamp_decision(
            step=24,
            cd_cal=0.49,
            gsm_cal=0.501,
            wt2val_kl=0.012,
            wt2val_drift=0.007,
            best_cd_cal=0.52,
            best_cal_score=0.52,
            base_gsm_cal=0.50,
        )
        self.assertEqual(d24_bad["action"], "ROLLBACK_OOD_OR_WT2")
        self.assertTrue(d24_bad["should_rollback"])

    def test_06_r5_strict_json_and_verdict_tamper_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dup = td_p / "dup.json"
            dup.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaises(s182g.S182gFailure):
                s182g.load_json_strict(dup, "dup")

            nan_p = td_p / "nan.json"
            nan_p.write_text('{"x": NaN}\n', encoding="utf-8")
            with self.assertRaises(s182g.S182gFailure):
                s182g.load_json_strict(nan_p, "nan")

            sym = td_p / "sym.json"
            sym.symlink_to(HERE / "PREREG_W22_SILIQWEN_PUSH.json")
            with self.assertRaises(s182g.S182gFailure):
                s182g.load_json_strict(sym, "sym")

            anc = s182g.verify_prereg_and_anchors()
            g_in = s182g._synthetic_gate_inputs(p1_good=True, p2_hoist_good=True, p3_good=True)
            kg = s182g.evaluate_stage1_kill_gates(**g_in)
            verdict_ok: dict[str, Any] = {
                "schema": s182g.SCHEMA_VERDICT,
                "track_id": s182g.TRACK_ID,
                "queue_id": s182g.QUEUE_ID,
                "prereg_id": s182g.PREREG_ID,
                "prereg_sha256": anc["prereg_sha256"],
                "energy_power_status": s182g.ENERGY_CLAIM,
                "weights_inside_expedition": 0,
                "total_secded_syndromes": 0,
                "zero_backprop_activations": True,
                "static_arms": {
                    "V0_Shipped_45bpw": g_in["v0_metrics"],
                    "V1_SuperBase_F1b": g_in["v1_metrics"],
                },
                "push_seed_results": g_in["push_seeds"],
                "staged_release": {"upload_authorized": False},
                "kill_gates": kg,
                "overall_stage1_verdict": kg["overall_stage1_verdict"],
            }
            verdict_ok["verdict_sha256"] = s182g.sha256_bytes(s182g.canonical_json_bytes(verdict_ok))
            vp = td_p / "verdict.json"
            s182g.write_json_strict(vp, verdict_ok)
            chk = s182g.check_verdict(vp)
            self.assertEqual(chk["status"], "PASS")
            self.assertEqual(chk["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")

            for field, val in [("upload_authorized", True), ("weights_inside_expedition", 1)]:
                bad = json.loads(json.dumps(verdict_ok))
                if field == "upload_authorized":
                    bad["staged_release"]["upload_authorized"] = val
                else:
                    bad[field] = val
                s182g.write_json_strict(vp, bad)
                with self.assertRaises(s182g.S182gFailure):
                    s182g.check_verdict(vp)

    def test_07_r5_kill_gate_must_fail_mutations(self) -> None:
        base_ok = s182g._synthetic_gate_inputs(p1_good=True, p2_hoist_good=True, p3_good=True)
        self.assertEqual(s182g.evaluate_stage1_kill_gates(**base_ok)["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")

        mutations = [
            ("allow_wt2_only_sg_star", True),
            ("gauge_max_fp32_err", 1e-3),
            ("tie_word_embeddings", False),
            ("lm_head_omitted_from_safetensors", False),
            ("staged_model_safetensors_bytes", 1791659039),
            ("hoist_parity_max_diff", 1e-3),
            ("hoist_speedup_min", 1.15),
            ("peak_vram_mib", 6200.0),
            ("gpu_wall_s", 610.0),
            ("sidecar_bytes_total", 4),
            ("zero_backprop_activations", False),
            ("reload_max_abs_diff", 1e-4),
            ("post_torch_allocated_mib", 2.0),
        ]
        for key, bad_val in mutations:
            mut = json.loads(json.dumps(base_ok))
            mut[key] = bad_val
            res = s182g.evaluate_stage1_kill_gates(**mut)
            self.assertNotEqual(res["overall_stage1_verdict"], "PROMOTE_TO_STAGE2", f"Mutation {key}={bad_val!r} passed!")

        # Must fail KG-P3 if CD Pass@1 <= V0 (e.g. 0.0703 < 0.09375)
        mut_pass = json.loads(json.dumps(base_ok))
        for r in mut_pass["push_seeds"]:
            r["countdown_test_pass1"] = 0.0703125
        self.assertEqual(s182g.evaluate_stage1_kill_gates(**mut_pass)["KG-P3"]["status"], "FAIL")

        # Must fail KG-P3 if WT2 PPL > 14.02
        mut_wt2 = json.loads(json.dumps(base_ok))
        for r in mut_wt2["push_seeds"]:
            r["wt2_test_ppl"] = 14.035
        self.assertEqual(s182g.evaluate_stage1_kill_gates(**mut_wt2)["KG-P3"]["status"], "FAIL")

        # Must fail KG-P3 if GSM NLL > 0.630
        mut_gsm = json.loads(json.dumps(base_ok))
        for r in mut_gsm["push_seeds"]:
            r["ood_gsm8k_gold_nll"] = 0.635
        self.assertEqual(s182g.evaluate_stage1_kill_gates(**mut_gsm)["KG-P3"]["status"], "FAIL")


if __name__ == "__main__":
    unittest.main(verbosity=2)
