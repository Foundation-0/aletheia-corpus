#!/usr/bin/env python3
"""Pure-CPU synthetic + governance Stage-1 test suite for Track S183c (EXP-Q82).

Safe under 3x -I (-I -B, -I -O -B, -I -B -W error) with CUDA_VISIBLE_DEVICES="":
loads zero model weights, touches zero GPU devices, keeps RSS well under 150 MiB,
and verifies every mathematical, compatibility, and Aletheia R1-R7 / CS-04 invariant.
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
SCRIPT_PATH = TRACK_DIR / "s183c_inkling2_forma.py"
PREREG_PATH = TRACK_DIR / "PREREG_W22_INKLING2_FORMA.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_INKLING2_FORMA.md"

sys.path.insert(0, str(TRACK_DIR))
import s183c_inkling2_forma as m  # noqa: E402


class _MockTokenizerNoBos:
    bos_token_id = 1
    eos_token_id = 2
    chat_template = "{% for m in messages %}{{ m.content }}{% endfor %}"

    def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
        return [42, 43, 44]  # Missing BOS!


class _MockTokenizerOk:
    bos_token_id = 1
    eos_token_id = 2
    chat_template = "{% for m in messages %}{{ m.content }}{% endfor %}"

    def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
        if add_special_tokens:
            return [1, 42, 43]
        return [42, 43]


class _MockTokenizerNoTemplate:
    bos_token_id = 1
    eos_token_id = 2
    chat_template = ""

    def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
        return [1, 42]


class TestS183cStage1CPU(unittest.TestCase):
    def test_01_ast_hygiene_and_leak_audit(self) -> None:
        self.assertTrue(ARCH_PATH.is_file())
        self.assertTrue(PREREG_PATH.is_file())
        for path_obj in (SCRIPT_PATH, Path(__file__).resolve(), PREREG_PATH, ARCH_PATH):
            self.assertFalse(path_obj.is_symlink(), f"symlink forbidden: {path_obj}")
            raw = path_obj.read_bytes()
            self.assertNotIn(b"\r", raw, f"CRLF found in {path_obj}")
            text = raw.decode("utf-8")
            self.assertIsNone(m.HOST_USER_LEAK_RE.search(text), f"host username leak in {path_obj}")

        # Zero bare asserts + zero unseeded RNG + zero top-level heavy imports
        heavy_mods = {"torch", "transformers", "safetensors", "datasets", "pyarrow", "numpy"}
        for py_path in (SCRIPT_PATH, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {py_path}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                        self.assertEqual(node.func.attr, "Random", f"unseeded random.{node.func.attr} in {py_path}")
            for top_node in tree.body:
                if isinstance(top_node, ast.Import):
                    for alias in top_node.names:
                        self.assertNotIn(alias.name.split(".")[0], heavy_mods)
                elif isinstance(top_node, ast.ImportFrom) and top_node.module:
                    self.assertNotIn(top_node.module.split(".")[0], heavy_mods)

    def test_02_zero_pycache_and_weights_zero(self) -> None:
        pyc = list(TRACK_DIR.rglob("__pycache__")) + list(TRACK_DIR.rglob("*.pyc")) + list(TRACK_DIR.rglob("*.pyo"))
        self.assertEqual(pyc, [], f"found stale bytecode caches: {pyc}")
        weight_exts = (".safetensors", ".bin", ".pt", ".pth", ".gguf", ".ckpt")
        weights_found = [p for p in TRACK_DIR.rglob("*") if p.is_file() and p.suffix.lower() in weight_exts]
        self.assertEqual(weights_found, [], f"weights stored in expedition track dir: {weights_found}")

    def test_03_prereg_schema_and_sha256_anchors(self) -> None:
        anc = m.verify_prereg_and_anchors(PREREG_PATH)
        self.assertEqual(len(anc["prereg_sha256"]), 64)
        self.assertEqual(len(anc["verified_ancestors"]), 16)
        prereg = m.load_json_strict(PREREG_PATH, "prereg")
        self.assertFalse(prereg["governance"]["upload_authorized"])
        self.assertEqual(prereg["governance"]["weights_stored_in_expedition"], 0)
        self.assertIn("$HOME/", prereg["model"]["weights_staging_dir"])

    def test_04_cli_help_and_host_guard_preflight(self) -> None:
        res = subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT_PATH), "--help"],
            capture_output=True, text=True, check=False, env={"PATH": os.environ.get("PATH", "/usr/bin")}
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("host_resource_guard.py", res.stdout)
        self.assertIn("--min-mem-gib 12 --require-gpu-idle", res.stdout)

        with tempfile.TemporaryDirectory(prefix="s183c_pref_") as td:
            td_p = Path(td)
            good_mem = td_p / "mem_ok"
            good_mem.write_text("MemTotal:       65000000 kB\nMemAvailable:   32000000 kB\n", encoding="utf-8")
            low_mem = td_p / "mem_low"
            low_mem.write_text("MemTotal:       65000000 kB\nMemAvailable:    4000000 kB\n", encoding="utf-8")
            lock_f = td_p / "lock"
            ok = m.enforce_heavy_resource_preflight(require_gpu_idle=False, min_mem_gib=12.0, meminfo_path=good_mem, lock_path=lock_f)
            self.assertGreaterEqual(ok["mem_avail_gib"], 12.0)
            self.assertEqual(ok["gpu_pids"], [])
            with self.assertRaises(m.S183cFailure) as ctx:
                m.enforce_heavy_resource_preflight(require_gpu_idle=False, min_mem_gib=12.0, meminfo_path=low_mem, lock_path=lock_f)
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

    def test_06_catalog_168_and_wire_budget_exact(self) -> None:
        cat = m.build_168_loop_tensor_catalog()
        self.assertEqual(cat["n_tensors"], 168)
        self.assertEqual(cat["total_params"], 116785152)
        self.assertEqual(cat["bf16_bytes"], 233570304)
        self.assertEqual(cat["eta_voronoi"], 0)
        budget = m.compute_forma_wire_budget_exact()
        h1 = budget["variants"]["S183b_H1_Base"]
        ex45 = budget["variants"]["FormA_Exit45"]
        ex8 = budget["variants"]["FormA_ExitMXFP8"]
        self.assertLessEqual(h1["total_text_wire_gib"], 10.1)
        self.assertLessEqual(ex45["compute_wire_gib"], 10.1)
        self.assertGreaterEqual(ex45["hyst2_weighted_zipf1_hit"], 0.90)
        self.assertGreaterEqual(ex8["hyst2_weighted_zipf1_hit"], 0.90)

    def test_07_a16_plotkin_nvfp4_mxfp8_and_gauges_exact(self) -> None:
        cws = m.enumerate_c16_11_4_codewords_py()
        self.assertEqual(len(cws), 2048)
        for cw in cws[:16]:
            self.assertEqual(m.check_a16_syndrome_py(cw), 0)
        fl = m.dequant_nvfp4_block16_py([0x21] * 8, 0x38, 1.0, 1.0)
        self.assertEqual(len(fl), 16)
        self.assertAlmostEqual(fl[0], 0.5)
        self.assertAlmostEqual(fl[1], 1.0)
        mx = m.dequant_mxfp8_block32_py([0x38] * 32, 127)
        self.assertEqual(len(mx), 32)
        self.assertTrue(all(abs(v - 1.0) < 1e-12 for v in mx))
        g = m.verify_inkling2_gauges_py()
        self.assertLess(g["sliding_max_abs_err"], 1e-12)
        self.assertLess(g["full_dynamic_max_abs_err"], 1e-12)

    def test_08_hyst2_vs_lru_and_kirchhoff(self) -> None:
        sim = m.simulate_hyst2_vs_lru_py()
        self.assertGreaterEqual(sim["hyst2_hit_rate"], 0.85)
        self.assertGreaterEqual(sim["chatter_cut_frac"], 0.60)
        self.assertEqual(sim["kirchhoff_imbalance"], 0)
        self.assertGreater(sim["hyst2_hit_rate"], sim["lru_hit_rate"])

    def test_09_fpsolve_nullspace_and_riccati_collapse_cure(self) -> None:
        rep = m.simulate_l17_collapse_repair_py()
        self.assertGreater(rep["soft_keep_leak_rel"], 0.01)
        self.assertLessEqual(rep["exact_keep_leak_rel"], 1e-10)
        self.assertLess(rep["unrepaired_min_cos"], 0.25)
        self.assertGreater(rep["unrepaired_max_rho"], 0.618)
        self.assertGreaterEqual(rep["repaired_min_cos"], 0.85)
        self.assertLess(rep["repaired_max_rho"], 0.618)
        self.assertLess(rep["repaired_max_sr"], 1.5)

    def test_10_plastic_qmc_d4_looroll_ftpiwl_and_ood(self) -> None:
        pairs = m.plastic_phid_qmc_pairs_py(16, 8, seed=18301)
        self.assertEqual(len(pairs), 8)
        self.assertEqual(len(pairs[0]), 16)
        self.assertEqual(len(m.d4_24cell_pairs_py()), 12)
        est = m.loo_roll_estimator_py([1.0, 0.2, 0.8, 0.4], pairs[:4], 0.0025)
        self.assertEqual(len(est), 16)
        self.assertTrue(all(math.isfinite(v) for v in est))
        i_clamp = m.ft_piwl_anti_windup_step_py(65000, 5000, -65536, 65536)
        self.assertEqual(i_clamp, 65536)
        i_freeze = m.ft_piwl_anti_windup_step_py(65536, 5000, -65536, 65536)
        self.assertEqual(i_freeze, 65536)
        i_rev = m.ft_piwl_anti_windup_step_py(65536, -536, -65536, 65536)
        self.assertEqual(i_rev, 65000)

        # N4/N5: Riccati gate & OOD clamp rollback checks
        bad_fit = m.mixed_ood_fitness_py(1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, base_gsm=1.0, rho_hat=0.75)
        self.assertLess(bad_fit, -1e5)
        rec = m.ood_clamp_decision(
            step=0, cd_cal=2.0, gsm_cal=2.0, wt2val_kl=0.1, wt2val_drift=0.1,
            best_cd_cal=1.0, base_gsm_cal=1.0, rho_hat=0.4,
        )
        self.assertFalse(rec["should_rollback"])
        self.assertEqual(rec["action"], "RECORD_ONLY")
        reb = m.ood_clamp_decision(
            step=3, cd_cal=0.9, gsm_cal=1.0, wt2val_kl=0.05, wt2val_drift=0.01,
            best_cd_cal=1.0, base_gsm_cal=1.0, rho_hat=0.4,
        )
        self.assertTrue(reb["should_rollback"])

    def test_11_tokenizer_bos_preflight_and_r5_fail_closed_gates(self) -> None:
        ok = m.validate_tokenizer_bos_policy(_MockTokenizerOk())
        self.assertEqual(ok["bos_token_id"], 1)
        with self.assertRaises(m.S183cFailure):
            m.validate_tokenizer_bos_policy(_MockTokenizerNoBos())
        with self.assertRaises(m.S183cFailure):
            m.validate_tokenizer_bos_policy(_MockTokenizerNoTemplate())

        # Positive gate verdict
        good = m.evaluate_stage1_kill_gates(**m._synthetic_gate_inputs())
        self.assertEqual(good["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")
        # Mutate each gate + governance to verify fail-closed R5 behavior
        for kw in (
            {"ia1_good": False},
            {"ia2_good": False},
            {"ia3_good": False},
            {"ia4_good": False},
        ):
            bad = m.evaluate_stage1_kill_gates(**m._synthetic_gate_inputs(**kw))
            self.assertNotEqual(bad["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")
        gov_bad_exp = m._synthetic_gate_inputs()
        gov_bad_exp["governance"]["weights_stored_in_expedition"] = 1
        self.assertNotEqual(m.evaluate_stage1_kill_gates(**gov_bad_exp)["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")
        gov_bad_up = m._synthetic_gate_inputs()
        gov_bad_up["governance"]["upload_authorized"] = True
        self.assertNotEqual(m.evaluate_stage1_kill_gates(**gov_bad_up)["overall_stage1_verdict"], "PROMOTE_TO_STAGE2")

    def test_12_dropin_modeling_source_no_notimplemented_or_stale_mapping(self) -> None:
        self.assertNotIn("NotImplementedError", m._DROPIN_MODELING_PY)
        self.assertIn("def _load_single_expert(", m._DROPIN_MODELING_PY)
        self.assertIn("_PackedExpertStorage", m._DROPIN_MODELING_PY)
        self.assertIn("mxfp8_w13_weight", m._DROPIN_MODELING_PY)
        self.assertIn("def release_cuda_caches(", m._DROPIN_MODELING_PY)

    def test_13_countdown_gsm8k_nvml_and_prereg_amendment(self) -> None:
        from fractions import Fraction

        ok_cd, rew_cd = m.verify_countdown_completion("(25 * 4) + (12 - 3) = 109", [25, 4, 12, 3], 109)
        self.assertTrue(ok_cd)
        self.assertEqual(rew_cd, 1.0)
        bad_reuse, _ = m.verify_countdown_completion("(25 * 4) + 25 = 125", [25, 4, 12, 3], 125)
        self.assertFalse(bad_reuse)
        bad_ast, _ = m.verify_countdown_completion("__import__('os').system('true')", [25, 4, 12, 3], 0)
        self.assertFalse(bad_ast)

        gold = m.gsm8k_extract_gold_fraction("Work... #### 1,234")
        self.assertEqual(gold, Fraction(1234, 1))
        ok_gsm, rew_gsm = m.verify_gsm8k_completion("Answer #### 1234", gold)
        self.assertTrue(ok_gsm)
        self.assertEqual(rew_gsm, 1.0)
        bad_gsm, _ = m.verify_gsm8k_completion("Answer #### 1235", gold)
        self.assertFalse(bad_gsm)

        mon = m.NvmlEnergyMonitor()
        mon.nvml_ok = True
        mon._t0 = 0.0
        mon._t1 = 2.0
        mon._samples = [(0.0, 100.0, 50, 1500), (1.0, 200.0, 55, 1600), (2.0, 100.0, 52, 1550)]
        summ = mon.summary(total_tokens=150)
        self.assertTrue(summ["nvml_ok"])
        self.assertAlmostEqual(summ["total_j"], 300.0, places=4)
        self.assertAlmostEqual(summ["nvml_avg_power_w"], 150.0, places=4)
        self.assertAlmostEqual(summ["nvml_peak_power_w"], 200.0, places=4)
        self.assertAlmostEqual(summ["energy_j_per_tok"], 2.0, places=4)
        self.assertAlmostEqual(summ["tok_per_s"], 75.0, places=4)
        self.assertEqual(summ["disclaimer"], m.ENERGY_DISCLAIMER)

        prereg = m.load_json_strict(PREREG_PATH, "prereg")
        amend = prereg["governance"]["pre_run_amendment"]
        self.assertTrue(amend["original_prereg_sha256"].startswith("7df297d4"))
        self.assertEqual(prereg["model"]["weights_staging_dir"], "$HOME/hf-releases/staging-siliinkling-2-mini-forma")


if __name__ == "__main__":
    unittest.main(verbosity=2)
