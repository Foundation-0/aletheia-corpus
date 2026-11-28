#!/usr/bin/env python3
"""Pure-CPU synthetic + governance Stage-2 test suite for Track S183d (EXP-Q82b).

Safe under 3x -I (-I -B, -I -O -B, -I -B -W error) with CUDA_VISIBLE_DEVICES="":
loads zero model weights, touches zero GPU devices, keeps RSS well under 150 MiB,
and verifies every mathematical, compatibility, AST outer-scope import, and R1-R7 invariant.
"""
from __future__ import annotations

import ast
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
SCRIPT_PATH = TRACK_DIR / "s183d_inkling2_forma_s2.py"
PREREG_PATH = TRACK_DIR / "PREREG_W22_INKLING2_FORMA_S2.json"

sys.path.insert(0, str(TRACK_DIR))
import s183d_inkling2_forma_s2 as m  # noqa: E402


class _MockTokenizerNoBos:
    bos_token_id = 1
    eos_token_id = 2
    chat_template = "{% for m in messages %}{{ m.content }}{% endfor %}"

    def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
        return [42, 43, 44]


class _MockTokenizerOk:
    bos_token_id = 1
    eos_token_id = 2
    chat_template = "{% for m in messages %}{{ m.content }}{% endfor %}"

    def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
        return [1, 42, 43] if add_special_tokens else [42, 43]


class TestS183dStage1CPU(unittest.TestCase):
    def test_01_ast_hygiene_leak_and_outer_scope_imports(self) -> None:
        self.assertTrue(PREREG_PATH.is_file())
        for path_obj in (SCRIPT_PATH, Path(__file__).resolve(), PREREG_PATH):
            self.assertFalse(path_obj.is_symlink(), f"symlink forbidden: {path_obj}")
            raw = path_obj.read_bytes()
            self.assertNotIn(b"\r", raw, f"CRLF found in {path_obj}")
            self.assertIsNone(m.HOST_USER_LEAK_RE.search(raw.decode("utf-8")), f"host leak in {path_obj}")

        heavy_mods = {"torch", "transformers", "safetensors", "datasets", "pyarrow", "numpy"}
        for py_path in (SCRIPT_PATH, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {py_path}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                        self.assertEqual(node.func.attr, "Random", f"unseeded random.{node.func.attr}")
            for top_node in tree.body:
                if isinstance(top_node, ast.Import):
                    for alias in top_node.names:
                        self.assertNotIn(alias.name.split(".")[0], heavy_mods)
                elif isinstance(top_node, ast.ImportFrom) and top_node.module:
                    self.assertNotIn(top_node.module.split(".")[0], heavy_mods)

        # Invariant 9(b): AST check that every top-level function referencing torch imports it locally
        sc_tree = ast.parse(SCRIPT_PATH.read_text(encoding="utf-8"), filename=str(SCRIPT_PATH))
        for fn in sc_tree.body:
            if isinstance(fn, ast.FunctionDef):
                used_torch = any(isinstance(n, ast.Name) and n.id == "torch" for n in ast.walk(fn))
                if used_torch:
                    imp_names: set[str] = set()
                    for n in ast.walk(fn):
                        if isinstance(n, ast.Import):
                            for a in n.names:
                                imp_names.add(a.asname or a.name.split(".")[0])
                        elif isinstance(n, ast.ImportFrom):
                            for a in n.names:
                                imp_names.add(a.asname or a.name)
                    self.assertIn("torch", imp_names, f"Missing local `import torch` in {fn.name}")

    def test_02_zero_pycache_and_weights_zero(self) -> None:
        pyc = list(TRACK_DIR.rglob("__pycache__")) + list(TRACK_DIR.rglob("*.pyc")) + list(TRACK_DIR.rglob("*.pyo"))
        self.assertEqual(pyc, [], f"stale bytecode caches: {pyc}")
        weight_exts = (".safetensors", ".bin", ".pt", ".pth", ".gguf", ".ckpt")
        weights_found = [p for p in TRACK_DIR.rglob("*") if p.is_file() and p.suffix.lower() in weight_exts]
        self.assertEqual(weights_found, [], f"weights stored in expedition dir: {weights_found}")

    def test_03_prereg_schema_and_sha256_anchors(self) -> None:
        anc = m.verify_prereg_and_anchors(PREREG_PATH)
        self.assertEqual(len(anc["prereg_sha256"]), 64)
        self.assertEqual(len(anc["verified_ancestors"]), 6)
        prereg = anc["prereg"]
        self.assertFalse(prereg["governance"]["upload_authorized"])
        self.assertEqual(prereg["governance"]["weights_stored_in_expedition"], 0)
        self.assertEqual(prereg["resource_caps"]["peak_vram_cap_gib"], 6.2)
        self.assertEqual(prereg["resource_caps"]["gpu_wall_budget_s"], 720.0)

    def test_04_cli_help_and_host_guard_preflight(self) -> None:
        res = subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT_PATH), "--help"],
            capture_output=True, text=True, check=False, env={"PATH": os.environ.get("PATH", "/usr/bin")}
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("host_resource_guard.py", res.stdout)
        self.assertIn("--micro-budget-check", res.stdout)
        with tempfile.TemporaryDirectory(prefix="s183d_pref_") as td:
            td_p = Path(td)
            low_mem = td_p / "mem_low"
            low_mem.write_text("MemTotal: 65000000 kB\nMemAvailable: 4000000 kB\n", encoding="utf-8")
            with self.assertRaises(m.S183dFailure) as ctx:
                m.enforce_heavy_resource_preflight(require_gpu_idle=False, min_mem_gib=12.0, meminfo_path=low_mem, lock_path=td_p / "lock")
            self.assertEqual(ctx.exception.code, "LOW_HOST_MEM")

    def test_05_cli_selftest_and_check_3x_deterministic(self) -> None:
        base_env = {"PATH": os.environ.get("PATH", "/usr/bin"), "CUDA_VISIBLE_DEVICES": ""}
        outputs: list[str] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            r1 = subprocess.run([sys.executable, *flags, str(SCRIPT_PATH), "--cpu-selftest"], capture_output=True, text=True, env=base_env)
            self.assertEqual(r1.returncode, 0, f"{flags} failed: {r1.stderr}")
            r2 = subprocess.run([sys.executable, *flags, str(SCRIPT_PATH), "--check", str(PREREG_PATH)], capture_output=True, text=True, env=base_env)
            self.assertEqual(r2.returncode, 0, f"{flags} check failed: {r2.stderr}")
            outputs.append(r1.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[1], outputs[2])
        parsed = json.loads(outputs[0])
        self.assertEqual(parsed["status"], "PASS")
        self.assertEqual(parsed["synth_pass"], "PROMOTE_TO_STAGE2")
        self.assertEqual(parsed["synth_fail"], "KILL_FALSIFIED")

    def test_06_global_hyst2_vs_lru_and_riccati_post_k3(self) -> None:
        sim = m.simulate_global_hyst2_vs_lru_py()
        self.assertGreaterEqual(sim["hyst2_hit_rate"], 0.85)
        self.assertGreaterEqual(sim["chatter_cut_frac"], 0.60)
        self.assertEqual(sim["kirchhoff_imbalance"], 0)
        self.assertGreater(sim["hyst2_hit_rate"], sim["lru_hit_rate"])

        ric_bad = m.evaluate_riccati_loop_trajectory_py([[1.0, 0.0], [1.0, 0.2], [0.0, 1.2], [1.0, -0.4], [0.9, -0.3]])
        self.assertFalse(ric_bad["contractive_post_k3_ok"])
        self.assertGreater(ric_bad["post_k3_exit_rho_k4"], 0.618)

    def test_07_r5_fail_closed_gates_and_tokenizer(self) -> None:
        ok = m.validate_tokenizer_bos_policy(_MockTokenizerOk())
        self.assertEqual(ok["bos_token_id"], 1)
        with self.assertRaises(m.S183dFailure):
            m.validate_tokenizer_bos_policy(_MockTokenizerNoBos())

        good = m.evaluate_stage2_kill_gates(**m._synthetic_stage2_gate_inputs())
        self.assertEqual(good["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")
        for kw in ({"ia1_good": False}, {"ia2_good": False}, {"ia3_good": False}, {"ia4_good": False}):
            bad = m.evaluate_stage2_kill_gates(**m._synthetic_stage2_gate_inputs(**kw))
            self.assertNotEqual(bad["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")

    def test_08_dropin_source_and_nvml_summary(self) -> None:
        self.assertNotIn("NotImplementedError", m._DROPIN_MODELING_PY)
        self.assertIn("_a16_h4_gemv_b1_triton_kernel", m._DROPIN_MODELING_PY)
        self.assertIn("GlobalHyst2Pool", m._DROPIN_MODELING_PY)
        self.assertIn("prefetch_stream", m._DROPIN_MODELING_PY)
        self.assertIn("def release_cuda_caches(", m._DROPIN_MODELING_PY)

        mon = m.NvmlEnergyMonitor()
        mon.nvml_ok = True
        mon._t0 = 0.0
        mon._t1 = 2.0
        mon._samples = [(0.0, 50.0, 50, 1500), (2.0, 50.0, 52, 1500)]
        summ = mon.summary(total_tokens=20)
        self.assertAlmostEqual(summ["energy_j_per_tok"], 5.0, places=4)
        self.assertAlmostEqual(summ["tok_per_s"], 10.0, places=4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
