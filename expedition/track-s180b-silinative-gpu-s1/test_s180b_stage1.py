#!/usr/bin/env python3
"""Track S180b (EXP-Q74d) R1-R5 Must-Fail & CPU Verification Test Suite.

Zero bare asserts, zero unseeded RNG, pure Python 3 stdlib, LF-only,
deterministic across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import copy
from pathlib import Path
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s180b_gpu as mod  # noqa: E402


class TestS180bStage1(unittest.TestCase):
    """Fail-closed R1-R5 tests for Track S180b pure C++20/CUDA benchmark gates."""

    def test_01_ast_purity_zero_asserts_zero_unseeded_rng(self) -> None:
        for fname in ("verify_s180b_gpu.py", "test_s180b_stage1.py"):
            stats = mod.verify_python_ast_no_assert_no_unseeded(TRACK_DIR.joinpath(fname))
            self.assertEqual(stats["bare_asserts"], 0)
            self.assertEqual(stats["unseeded_rng"], 0)

    def test_02_r5_strict_json_and_symlink_refusals(self) -> None:
        with self.assertRaises(mod.S180bGateError) as c_empty:
            mod.parse_strict_json_bytes(b"   \n", "empty")
        self.assertEqual(c_empty.exception.code, "EMPTY_JSON")

        with self.assertRaises(mod.S180bGateError) as c_bom:
            mod.parse_strict_json_bytes(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S180bGateError) as c_crlf:
            mod.parse_strict_json_bytes(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S180bGateError) as c_dup:
            mod.parse_strict_json_bytes(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S180bGateError) as c_nan:
            mod.parse_strict_json_bytes(b'{"x":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S180bGateError) as c_ovf:
            mod.parse_strict_json_bytes(b'{"x":1e999}', "ovf")
        self.assertEqual(c_ovf.exception.code, "JSON_NONFINITE_FLOAT")

        with tempfile.TemporaryDirectory(prefix="s180b_sym_") as td:
            root = Path(td)
            real_f = root.joinpath("real.txt")
            real_f.write_text("ok\n", encoding="utf-8")
            sym_f = root.joinpath("sym.txt")
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S180bGateError) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

    def test_03_r5_ptxas_sass_and_hygiene_must_fail_controls(self) -> None:
        good_k = {
            f"k{i}": {
                "stack_bytes": 0,
                "spill_store_bytes": 0,
                "spill_load_bytes": 0,
                "registers": 64,
                "smem_bytes": 4176,
            }
            for i in range(mod.EXPECTED_KERNEL_COUNT)
        }
        good_s = {"ldl_insns": 0, "stl_insns": 0}
        ok = mod.validate_ptxas_and_sass(good_k, good_s)
        self.assertEqual(ok["zero_spill_kernels"], mod.EXPECTED_KERNEL_COUNT)

        bad_cnt = dict(good_k)
        del bad_cnt["k0"]
        with self.assertRaises(mod.S180bGateError) as c_cnt:
            mod.validate_ptxas_and_sass(bad_cnt, good_s)
        self.assertEqual(c_cnt.exception.code, "PTXAS_KERNEL_COUNT")

        bad_stack = {k: dict(v) for k, v in good_k.items()}
        bad_stack["k0"]["stack_bytes"] = 8
        with self.assertRaises(mod.S180bGateError) as c_st:
            mod.validate_ptxas_and_sass(bad_stack, good_s)
        self.assertEqual(c_st.exception.code, "PTXAS_NONZERO_STACK")

        bad_sp_s = {k: dict(v) for k, v in good_k.items()}
        bad_sp_s["k1"]["spill_store_bytes"] = 4
        with self.assertRaises(mod.S180bGateError) as c_sps:
            mod.validate_ptxas_and_sass(bad_sp_s, good_s)
        self.assertEqual(c_sps.exception.code, "PTXAS_SPILL_STORE")

        bad_sp_l = {k: dict(v) for k, v in good_k.items()}
        bad_sp_l["k2"]["spill_load_bytes"] = 4
        with self.assertRaises(mod.S180bGateError) as c_spl:
            mod.validate_ptxas_and_sass(bad_sp_l, good_s)
        self.assertEqual(c_spl.exception.code, "PTXAS_SPILL_LOAD")

        bad_smem = {k: dict(v) for k, v in good_k.items()}
        bad_smem["k3"]["smem_bytes"] = 20481
        with self.assertRaises(mod.S180bGateError) as c_sm:
            mod.validate_ptxas_and_sass(bad_smem, good_s)
        self.assertEqual(c_sm.exception.code, "PTXAS_SMEM_OVERFLOW")

        with self.assertRaises(mod.S180bGateError) as c_ldl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 1, "stl_insns": 0})
        self.assertEqual(c_ldl.exception.code, "SASS_LDL_PRESENT")

        with self.assertRaises(mod.S180bGateError) as c_stl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 0, "stl_insns": 1})
        self.assertEqual(c_stl.exception.code, "SASS_STL_PRESENT")

        with tempfile.TemporaryDirectory(prefix="s180b_elf_") as td:
            elf_p = Path(td).joinpath("dummy_elf")
            elf_p.write_bytes(b"\x7fELF\x02\x01\x01\x00")
            with self.assertRaises(mod.S180bGateError) as c_elf:
                mod.check_clean_dir_hygiene(Path(td))
            self.assertEqual(c_elf.exception.code, "ELF_PRESENT")

    def test_04_r5_prereg_gate_evaluator_must_fail_controls(self) -> None:
        prereg = mod.parse_strict_json_bytes(mod.read_regular_bytes_nofollow(mod.PREREG_PATH), label="prereg")
        good_ptx = {
            "summary": {
                "total_kernels": 16,
                "zero_spill_kernels": 16,
                "max_stack_bytes": 0,
                "max_spill_store_bytes": 0,
                "max_spill_load_bytes": 0,
                "max_smem_bytes": 20480,
                "ldl_insns": 0,
                "stl_insns": 0,
            }
        }
        good_gpu = {
            "schema": "aletheia.s180b.gpu_bench.v1",
            "energy_power_status": mod.ENERGY_POLICY,
            "kg_cu1": {
                "secded_codewords_checked": 2048,
                "secded_clean_sec_count": 0,
                "secded_clean_ded_count": 0,
                "secded_clean_max_err": 1e-6,
                "sec_positions_healed": 16,
                "sec_healed_max_err": 1e-6,
                "ded_pairs_caught": 3,
                "ded_safehalt_triggered": True,
                "parity_shapes": [
                    {"out_dim": m, "in_dim": k, "fp32_r8_max_err": 1e-6, "fp32_r32_max_err": 1e-6}
                    for m, k in prereg["gates"]["KG-CU1"]["g_align_3_fp32_parity_shapes"]
                ],
                "woodbury_random_vectors": 10000,
                "woodbury_random_max_norm2_drift": 1e-6,
                "woodbury_random_max_fp64_err": 1e-6,
                "woodbury_corners": [
                    {"name": c, "norm2_drift": 1e-6, "fp64_err": 1e-6, "pass": True}
                    for c in prereg["gates"]["KG-CU1"]["g_align_2_singular_corner_cases"]
                ],
            },
            "kg_cu2": {
                "shapes": [
                    {"graph_speedup_s180_r8_vs_unfused_r8": 1.30, "graph_speedup_s180b_r32_vs_unfused_r32": 1.30}
                    for _ in range(7)
                ],
                "woodbury_vs_euclidean": [
                    {"d_model": 512, "graph_overhead_frac": 0.05},
                    {"d_model": 1536, "graph_overhead_frac": 0.05},
                ],
            },
            "kg_cu3": {
                "arena_slab_bytes": 1240064,
                "state_snapshot_bytes": 610308,
                "host_heap_delta_bytes": 0,
                "device_free_vram_delta_bytes": 0,
                "boot_contract_median_ms": 1.0,
                "decode_clean_sec": 0,
                "decode_clean_ded": 0,
                "plc_continue_ok": True,
                "plc_rmp_ok": True,
                "plc_piwl_ok": True,
                "plc_overrun_safehalt_ok": True,
                "plc_live_gpu_ded_safehalt_ok": True,
                "decode_6l_tok_per_s": 1200.0,
            },
        }
        ok = mod.evaluate_gpu_results_against_prereg(prereg, good_gpu, good_ptx)
        self.assertEqual(ok["overall_stage1_disposition"], "PROMOTE_ALL_TO_STAGE2")

        # Must-fail KG-CU1 controls
        b_sec = copy.deepcopy(good_gpu)
        b_sec["kg_cu1"]["sec_positions_healed"] = 15
        with self.assertRaises(mod.S180bGateError) as c1:
            mod.evaluate_gpu_results_against_prereg(prereg, b_sec, good_ptx)
        self.assertEqual(c1.exception.code, "CU1_SEC_HEAL")

        b_err = copy.deepcopy(good_gpu)
        b_err["kg_cu1"]["parity_shapes"][0]["fp32_r8_max_err"] = 2e-5
        with self.assertRaises(mod.S180bGateError) as c2:
            mod.evaluate_gpu_results_against_prereg(prereg, b_err, good_ptx)
        self.assertEqual(c2.exception.code, "CU1_FP32_R8_ERR")

        b_wb = copy.deepcopy(good_gpu)
        b_wb["kg_cu1"]["woodbury_random_max_norm2_drift"] = 2e-5
        with self.assertRaises(mod.S180bGateError) as c3:
            mod.evaluate_gpu_results_against_prereg(prereg, b_wb, good_ptx)
        self.assertEqual(c3.exception.code, "CU1_WB_NORM")

        # Must-fail KG-CU2 honest kill controls
        b_sp = copy.deepcopy(good_gpu)
        b_sp["kg_cu2"]["shapes"][5]["graph_speedup_s180_r8_vs_unfused_r8"] = 1.10
        b_sp["kg_cu2"]["shapes"][5]["graph_speedup_s180b_r32_vs_unfused_r32"] = 1.14
        ev_sp = mod.evaluate_gpu_results_against_prereg(prereg, b_sp, good_ptx)
        self.assertEqual(ev_sp["arm_verdicts"]["KG-CU2"], "KILL_FALSIFIED")

        b_ov = copy.deepcopy(good_gpu)
        b_ov["kg_cu2"]["woodbury_vs_euclidean"][0]["graph_overhead_frac"] = 0.16
        ev_ov = mod.evaluate_gpu_results_against_prereg(prereg, b_ov, good_ptx)
        self.assertEqual(ev_ov["arm_verdicts"]["KG-CU2"], "KILL_FALSIFIED")

        # Must-fail KG-CU3 controls
        b_mlc = copy.deepcopy(good_gpu)
        b_mlc["kg_cu3"]["host_heap_delta_bytes"] = 64
        with self.assertRaises(mod.S180bGateError) as c4:
            mod.evaluate_gpu_results_against_prereg(prereg, b_mlc, good_ptx)
        self.assertEqual(c4.exception.code, "CU3_HOST_MALLOC")

        b_boot = copy.deepcopy(good_gpu)
        b_boot["kg_cu3"]["boot_contract_median_ms"] = 2.1
        with self.assertRaises(mod.S180bGateError) as c5:
            mod.evaluate_gpu_results_against_prereg(prereg, b_boot, good_ptx)
        self.assertEqual(c5.exception.code, "CU3_BOOT_SLOW")

        b_plc = copy.deepcopy(good_gpu)
        b_plc["kg_cu3"]["plc_live_gpu_ded_safehalt_ok"] = False
        with self.assertRaises(mod.S180bGateError) as c6:
            mod.evaluate_gpu_results_against_prereg(prereg, b_plc, good_ptx)
        self.assertEqual(c6.exception.code, "CU3_PLC_FAIL")

    def test_05_full_cpu_verification_and_verdict_consistency(self) -> None:
        res = mod.run_cpu_verification(require_existing_verdict=True)
        self.assertTrue(res["verdict_checked"])
        self.assertEqual(res["arena_exact"]["total_slab_bytes"], 1240064)
        self.assertEqual(res["arena_exact"]["state_snapshot_bytes"], 610308)
        self.assertEqual(res["ptxas_summary"]["total_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(res["ptxas_summary"]["zero_spill_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(res["ptxas_summary"]["max_stack_bytes"], 0)
        self.assertEqual(res["ptxas_summary"]["max_spill_store_bytes"], 0)
        self.assertEqual(res["ptxas_summary"]["max_spill_load_bytes"], 0)
        self.assertLessEqual(res["ptxas_summary"]["max_smem_bytes"], mod.MAX_SMEM_BYTES)
        self.assertEqual(res["ptxas_summary"]["ldl_insns"], 0)
        self.assertEqual(res["ptxas_summary"]["stl_insns"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
