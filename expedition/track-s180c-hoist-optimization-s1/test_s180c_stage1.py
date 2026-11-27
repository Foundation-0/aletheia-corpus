#!/usr/bin/env python3
"""Track S180c (EXP-Q74e) R1-R5 Must-Fail & CPU Verification Test Suite.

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

import verify_s180c_hoist as mod  # noqa: E402


class TestS180cStage1(unittest.TestCase):
    """Fail-closed R1-R5 tests for Track S180c Timescale-Hoisting Optimization."""

    def test_01_ast_purity_zero_asserts_zero_unseeded_rng(self) -> None:
        for fname in ("verify_s180c_hoist.py", "test_s180c_stage1.py"):
            stats = mod.verify_python_ast_no_assert_no_unseeded(TRACK_DIR.joinpath(fname))
            self.assertEqual(stats["bare_asserts"], 0)
            self.assertEqual(stats["unseeded_rng"], 0)

    def test_02_r5_strict_json_and_symlink_refusals(self) -> None:
        with self.assertRaises(mod.S180cGateError) as c_empty:
            mod.parse_strict_json_bytes(b"   \n", "empty")
        self.assertEqual(c_empty.exception.code, "EMPTY_JSON")

        with self.assertRaises(mod.S180cGateError) as c_bom:
            mod.parse_strict_json_bytes(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S180cGateError) as c_crlf:
            mod.parse_strict_json_bytes(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S180cGateError) as c_dup:
            mod.parse_strict_json_bytes(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S180cGateError) as c_nan:
            mod.parse_strict_json_bytes(b'{"x":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S180cGateError) as c_ovf:
            mod.parse_strict_json_bytes(b'{"x":1e999}', "ovf")
        self.assertEqual(c_ovf.exception.code, "JSON_NONFINITE_FLOAT")

        with tempfile.TemporaryDirectory(prefix="s180c_sym_") as td:
            root = Path(td)
            real_f = root.joinpath("real.txt")
            real_f.write_text("ok\n", encoding="utf-8")
            sym_f = root.joinpath("sym.txt")
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S180cGateError) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

    def test_03_r5_ptxas_sass_and_hygiene_must_fail_controls(self) -> None:
        good_k = {
            f"k{i}": {
                "stack_bytes": 0,
                "spill_store_bytes": 0,
                "spill_load_bytes": 0,
                "registers": 48,
                "smem_bytes": 4096,
            }
            for i in range(mod.EXPECTED_KERNEL_COUNT)
        }
        good_k["silinative_a16_h4_hoisted_u4_fp32_gemv_sm86"] = {
            "stack_bytes": 0,
            "spill_store_bytes": 0,
            "spill_load_bytes": 0,
            "registers": 48,
            "smem_bytes": 4096,
        }
        del good_k["k0"]
        good_s = {"ldl_insns": 0, "stl_insns": 0}
        ok = mod.validate_ptxas_and_sass(good_k, good_s)
        self.assertEqual(ok["zero_spill_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(ok["hoisted_a16_fp32_registers"], 48)

        bad_regs = {k: dict(v) for k, v in good_k.items()}
        bad_regs["silinative_a16_h4_hoisted_u4_fp32_gemv_sm86"]["registers"] = 64
        with self.assertRaises(mod.S180cGateError) as c_reg:
            mod.validate_ptxas_and_sass(bad_regs, good_s)
        self.assertEqual(c_reg.exception.code, "PTXAS_HOISTED_REGS")

        bad_stack = {k: dict(v) for k, v in good_k.items()}
        bad_stack["k1"]["stack_bytes"] = 8
        with self.assertRaises(mod.S180cGateError) as c_st:
            mod.validate_ptxas_and_sass(bad_stack, good_s)
        self.assertEqual(c_st.exception.code, "PTXAS_NONZERO_STACK")

        bad_sp_s = {k: dict(v) for k, v in good_k.items()}
        bad_sp_s["k1"]["spill_store_bytes"] = 4
        with self.assertRaises(mod.S180cGateError) as c_sps:
            mod.validate_ptxas_and_sass(bad_sp_s, good_s)
        self.assertEqual(c_sps.exception.code, "PTXAS_SPILL_STORE")

        bad_sp_l = {k: dict(v) for k, v in good_k.items()}
        bad_sp_l["k2"]["spill_load_bytes"] = 4
        with self.assertRaises(mod.S180cGateError) as c_spl:
            mod.validate_ptxas_and_sass(bad_sp_l, good_s)
        self.assertEqual(c_spl.exception.code, "PTXAS_SPILL_LOAD")

        bad_smem = {k: dict(v) for k, v in good_k.items()}
        bad_smem["k3"]["smem_bytes"] = 20481
        with self.assertRaises(mod.S180cGateError) as c_sm:
            mod.validate_ptxas_and_sass(bad_smem, good_s)
        self.assertEqual(c_sm.exception.code, "PTXAS_SMEM_OVERFLOW")

        with self.assertRaises(mod.S180cGateError) as c_ldl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 1, "stl_insns": 0})
        self.assertEqual(c_ldl.exception.code, "SASS_LDL_PRESENT")

        with self.assertRaises(mod.S180cGateError) as c_stl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 0, "stl_insns": 1})
        self.assertEqual(c_stl.exception.code, "SASS_STL_PRESENT")

        with tempfile.TemporaryDirectory(prefix="s180c_elf_") as td:
            elf_p = Path(td).joinpath("dummy_elf")
            elf_p.write_bytes(b"\x7fELF\x02\x01\x01\x00")
            with self.assertRaises(mod.S180cGateError) as c_elf:
                mod.check_clean_dir_hygiene(Path(td))
            self.assertEqual(c_elf.exception.code, "ELF_PRESENT")

    def test_04_r5_prereg_gate_evaluator_must_fail_controls(self) -> None:
        prereg = mod.parse_strict_json_bytes(mod.read_regular_bytes_nofollow(mod.PREREG_PATH), label="prereg")
        good_ptx = {
            "summary": {
                "total_kernels": mod.EXPECTED_KERNEL_COUNT,
                "zero_spill_kernels": mod.EXPECTED_KERNEL_COUNT,
                "hoisted_a16_fp32_registers": 48,
                "max_stack_bytes": 0,
                "max_spill_store_bytes": 0,
                "max_spill_load_bytes": 0,
                "max_smem_bytes": 20480,
                "ldl_insns": 0,
                "stl_insns": 0,
            }
        }
        good_gpu = {
            "schema": "aletheia.s180c.gpu_bench.v1",
            "energy_power_status": mod.ENERGY_POLICY,
            "kg_h1": {
                "woodbury_constant_buffer_bytes": 256,
                "woodbury_random_vectors": 10000,
                "woodbury_random_max_norm2_drift": 1e-7,
                "woodbury_random_max_fp64_err": 1e-7,
                "woodbury_corners": [
                    {"name": c, "norm2_drift": 1e-7, "fp64_err": 1e-7, "pass": True}
                    for c in prereg["gates"]["KG-H1"]["woodbury_singular_corner_cases"]
                ],
                "woodbury_bench": [
                    {"d_model": 512, "graph_hoisted_overhead_frac": 0.10, "graph_batch16_hoisted_overhead_frac": 0.08},
                    {"d_model": 1536, "graph_hoisted_overhead_frac": 0.15, "graph_batch16_hoisted_overhead_frac": 0.12},
                ],
                "a16_shapes": [
                    {"out_dim": m, "in_dim": k, "hoisted_fp32_max_err": 1e-7}
                    for m, k in prereg["gates"]["KG-H1"]["g_align_3_parity_shapes"]
                ],
            },
            "kg_h2": {
                "arena_slab_bytes": 1240064,
                "state_snapshot_bytes": 610308,
                "host_heap_delta_bytes": 0,
                "device_free_vram_delta_bytes": 0,
                "boot_contract_median_ms": 0.52,
                "decode_clean_sec": 0,
                "decode_clean_ded": 0,
                "plc_checks_ok": True,
                "decode_6l_tok_per_s": 1875.0,
                "decode_6l_median_ms": 0.533,
            },
            "kg_h3_cuda": {
                "n_perturbations_2p": 16,
                "max_abs_err_across_2p": 0.0,
                "graph_speedup_x": 1.46,
            },
            "kg_h3_qwen15b_real": {
                "total_secded_syndromes": 0,
                "n_perturbations_2p": 16,
                "max_logit_abs_err_across_2p": 0.0,
                "speedup_x": 1.45,
            },
        }
        ok = mod.evaluate_gpu_results_against_prereg(prereg, good_gpu, good_ptx)
        self.assertEqual(ok["overall_stage1_disposition"], "PROMOTE_ALL_TO_STAGE2")

        # Must-fail KG-H1 controls
        b_ov = copy.deepcopy(good_gpu)
        b_ov["kg_h1"]["woodbury_bench"][1]["graph_hoisted_overhead_frac"] = 0.26
        with self.assertRaises(mod.S180cGateError) as c1:
            mod.evaluate_gpu_results_against_prereg(prereg, b_ov, good_ptx)
        self.assertEqual(c1.exception.code, "H1_WB_OVERHEAD")

        b_wb = copy.deepcopy(good_gpu)
        b_wb["kg_h1"]["woodbury_random_max_norm2_drift"] = 2e-5
        with self.assertRaises(mod.S180cGateError) as c2:
            mod.evaluate_gpu_results_against_prereg(prereg, b_wb, good_ptx)
        self.assertEqual(c2.exception.code, "H1_WB_NORM")

        # Must-fail KG-H2 controls
        b_toks = copy.deepcopy(good_gpu)
        b_toks["kg_h2"]["decode_6l_tok_per_s"] = 1750.0
        with self.assertRaises(mod.S180cGateError) as c3:
            mod.evaluate_gpu_results_against_prereg(prereg, b_toks, good_ptx)
        self.assertEqual(c3.exception.code, "H2_TOKS_SLOW")

        b_boot = copy.deepcopy(good_gpu)
        b_boot["kg_h2"]["boot_contract_median_ms"] = 1.05
        with self.assertRaises(mod.S180cGateError) as c4:
            mod.evaluate_gpu_results_against_prereg(prereg, b_boot, good_ptx)
        self.assertEqual(c4.exception.code, "H2_BOOT_SLOW")

        # Must-fail KG-H3 controls
        b_h3_sp = copy.deepcopy(good_gpu)
        b_h3_sp["kg_h3_qwen15b_real"]["speedup_x"] = 1.30
        with self.assertRaises(mod.S180cGateError) as c5:
            mod.evaluate_gpu_results_against_prereg(prereg, b_h3_sp, good_ptx)
        self.assertEqual(c5.exception.code, "H3_QWEN_SPEEDUP")

        b_h3_err = copy.deepcopy(good_gpu)
        b_h3_err["kg_h3_qwen15b_real"]["max_logit_abs_err_across_2p"] = 2e-5
        with self.assertRaises(mod.S180cGateError) as c6:
            mod.evaluate_gpu_results_against_prereg(prereg, b_h3_err, good_ptx)
        self.assertEqual(c6.exception.code, "H3_QWEN_PARITY")

    def test_05_full_cpu_verification_and_verdict_consistency(self) -> None:
        res = mod.run_cpu_verification(require_existing_verdict=True)
        self.assertTrue(res["verdict_checked"])
        self.assertEqual(res["arena_exact"]["total_slab_bytes"], 1240064)
        self.assertEqual(res["arena_exact"]["state_snapshot_bytes"], 610308)
        self.assertEqual(res["ptxas_summary"]["total_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(res["ptxas_summary"]["zero_spill_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertLessEqual(res["ptxas_summary"]["hoisted_a16_fp32_registers"], mod.MAX_HOISTED_A16_REGS)
        self.assertEqual(res["ptxas_summary"]["max_stack_bytes"], 0)
        self.assertEqual(res["ptxas_summary"]["max_spill_store_bytes"], 0)
        self.assertEqual(res["ptxas_summary"]["max_spill_load_bytes"], 0)
        self.assertLessEqual(res["ptxas_summary"]["max_smem_bytes"], mod.MAX_SMEM_BYTES)
        self.assertEqual(res["ptxas_summary"]["ldl_insns"], 0)
        self.assertEqual(res["ptxas_summary"]["stl_insns"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
