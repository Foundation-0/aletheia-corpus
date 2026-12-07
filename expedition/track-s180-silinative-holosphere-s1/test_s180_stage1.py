#!/usr/bin/env python3
"""Track S180 (EXP-Q74a/b/c) R5 Must-Fail & Parity Verification Suite.

Zero bare asserts, zero floats, zero ast.Div (/), pure Python 3 stdlib,
deterministic across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s180_silinative as mod  # noqa: E402


class TestS180SiliNativeStage1(unittest.TestCase):
    """Fail-closed R5 tests for pure-Q math, G-ALIGN-1/2/3, SECDED, PLC, and ptxas gate."""

    def test_01_ast_purity_zero_asserts_zero_floats_zero_div(self) -> None:
        for fname in ("verify_s180_silinative.py", "test_s180_stage1.py"):
            stats = mod.verify_python_source_ast_purity(TRACK_DIR.joinpath(fname))
            self.assertEqual(stats["bare_asserts"], 0)
            self.assertEqual(stats["float_consts"], 0)
            self.assertEqual(stats["div_nodes"], 0)
            self.assertEqual(stats["float_calls"], 0)

    def test_02_r5_strict_json_rational_and_symlink_refusals(self) -> None:
        with self.assertRaises(mod.S180OracleError) as c_empty:
            mod.parse_strict_json_bytes(b"   \n", "empty")
        self.assertEqual(c_empty.exception.code, "EMPTY_JSON")

        with self.assertRaises(mod.S180OracleError) as c_bom:
            mod.parse_strict_json_bytes(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S180OracleError) as c_crlf:
            mod.parse_strict_json_bytes(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S180OracleError) as c_dup:
            mod.parse_strict_json_bytes(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S180OracleError) as c_flt:
            mod.parse_strict_json_bytes(b'{"x":0.5}', "flt")
        self.assertEqual(c_flt.exception.code, "JSON_FLOAT_FORBIDDEN")

        with self.assertRaises(mod.S180OracleError) as c_nan:
            mod.parse_strict_json_bytes(b'{"x":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S180OracleError) as c_zdiv:
            mod.parse_rational_q("1/0")
        self.assertEqual(c_zdiv.exception.code, "BAD_Q_FORMAT")

        with self.assertRaises(mod.S180OracleError) as c_qflt:
            mod.parse_rational_q("1.25")
        self.assertEqual(c_qflt.exception.code, "BAD_Q_FORMAT")

        self.assertFalse(mod.is_exact_int(True))
        self.assertEqual(mod.parse_rational_q("7/3"), Fraction(7, 3))

        with tempfile.TemporaryDirectory(prefix="s180_sym_") as td:
            root = Path(td)
            real_f = root.joinpath("real.txt")
            real_f.write_text("ok\n", encoding="utf-8")
            sym_f = root.joinpath("sym.txt")
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S180OracleError) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

    def test_03_r5_a16_secded_sec_and_ded_controls(self) -> None:
        res = mod.verify_a16_secded_exhaustive()
        self.assertEqual(res["exhaustive_codewords_checked"], 2048)

        odd16 = mod.a16_encode_data11(0x123)
        w64 = mod.pack_a16_block16([((odd16 >> j) & 1) * 5 - 2 for j in range(16)])
        self.assertEqual(mod.a16_lop3_popc_syndrome_q(w64), 0)

        # Single bit flip at j=9 -> SEC heals bit-identically
        healed, status, syn = mod.a16_repair_sec_or_fail_ded(w64 ^ (1 << (4 * 9)))
        self.assertEqual(status, "SEC_HEALED")
        self.assertEqual(syn >> 1, 9)
        self.assertEqual(healed, w64)

        # Double bit flip -> DED detected, never mis-corrected
        _, ded_status, ded_syn = mod.a16_repair_sec_or_fail_ded(w64 ^ (1 << 0) ^ (1 << (4 * 14)))
        self.assertEqual(ded_status, "DED_DETECTED")
        self.assertEqual(ded_syn & 1, 0)
        self.assertNotEqual(ded_syn, 0)

    def test_04_r5_g_align_1_2_3_and_must_fail_mutants(self) -> None:
        g1 = mod.verify_g_align_1_bulk_plus_needle_q()
        self.assertGreater(mod.parse_rational_q(g1["mse_reduction_ratio_q"]), Fraction(1, 1))

        g2 = mod.verify_g_align_2_cayley_woodbury_q()
        self.assertTrue(g2["singular_corner_4x4_zero"])
        self.assertEqual(g2["generic_y_norm2_q"], g2["generic_x_norm2_q"])
        self.assertEqual(g2["singular_corner_y_norm2_q"], g2["singular_corner_x_norm2_q"])
        self.assertGreaterEqual(mod.parse_rational_q(g2["singular_corner_det_m_q"]), Fraction(1, 1))

        # Must-fail mutant: additive Euclidean perturbation B A^T x breaks exact norm preservation vs Cayley-Woodbury
        a_bad = [[Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)] for _ in range(8)]
        b_ok = [[Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)] for _ in range(8)]
        x8 = [Fraction(1, 1)] * 8
        add_delta = [
            x8[i] + sum(b_ok[i][k] * sum(a_bad[j][k] * x8[j] for j in range(8)) for k in range(4))
            for i in range(8)
        ]
        self.assertNotEqual(sum(v * v for v in add_delta), sum(v * v for v in x8))

        # Must-fail mutant: singular 4x4 matrix defeats pivoted linear solver
        x4 = [Fraction(1, 1), Fraction(2, 1), Fraction(-1, 1), Fraction(3, 1)]
        zero_corner = [[Fraction(0, 1) for _ in range(4)] for _ in range(4)]
        with self.assertRaises(mod.S180OracleError) as c_sing:
            mod.solve_linear_system_pivoted_q(zero_corner, x4)
        self.assertEqual(c_sing.exception.code, "SINGULAR_MATRIX")

        # Verify PLC 30 kHz SafeHalt negative controls directly
        gov = {
            "slew_kr_q16": 3,
            "current_val_q16": 0,
            "piwl_integ_q16": 0,
            "piwl_lim_min_q16": -10,
            "piwl_lim_max_q16": 10,
            "scan_deadline_ns": mod.PLC_SCAN_DEADLINE_NS,
            "halt_count": 0,
            "safe_halted": False,
        }
        self.assertEqual(
            mod.run_plc_scan_cycle_step_q(dict(gov), target_q16=10, err_q16=0, elapsed_ns=33334, ded_count=0),
            "SAFE_HALT_DEADLINE_OVERRUN",
        )
        self.assertEqual(
            mod.run_plc_scan_cycle_step_q(dict(gov), target_q16=10, err_q16=0, elapsed_ns=100, ded_count=1),
            "SAFE_HALT_DED_ROLLBACK",
        )

        g3 = mod.verify_g_align_3_shared_h4_frame_q()
        self.assertEqual(g3["exact_max_abs_diff_q"], "0/1")

        # Must-fail mutant: wrong Hadamard scale (half_scale=False) breaks H_4 involution
        e0 = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
        wrong_h4 = mod.hadamard4_apply_q(mod.hadamard4_apply_q(e0, half_scale=False), half_scale=False)
        self.assertNotEqual(list(wrong_h4), e0)

    def test_05_r5_ptxas_sass_and_hygiene_must_fail_controls(self) -> None:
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

        # Must-fail 1: nonzero stack frame
        bad_stack = {k: dict(v) for k, v in good_k.items()}
        bad_stack["k0"]["stack_bytes"] = 8
        with self.assertRaises(mod.S180OracleError) as c_st:
            mod.validate_ptxas_and_sass(bad_stack, good_s)
        self.assertEqual(c_st.exception.code, "PTXAS_NONZERO_STACK")

        # Must-fail 2: nonzero spill stores
        bad_sp_s = {k: dict(v) for k, v in good_k.items()}
        bad_sp_s["k1"]["spill_store_bytes"] = 4
        with self.assertRaises(mod.S180OracleError) as c_sps:
            mod.validate_ptxas_and_sass(bad_sp_s, good_s)
        self.assertEqual(c_sps.exception.code, "PTXAS_SPILL_STORE")

        # Must-fail 3: nonzero spill loads
        bad_sp_l = {k: dict(v) for k, v in good_k.items()}
        bad_sp_l["k2"]["spill_load_bytes"] = 4
        with self.assertRaises(mod.S180OracleError) as c_spl:
            mod.validate_ptxas_and_sass(bad_sp_l, good_s)
        self.assertEqual(c_spl.exception.code, "PTXAS_SPILL_LOAD")

        # Must-fail 4: SMEM overflow (> 20,480 B)
        bad_smem = {k: dict(v) for k, v in good_k.items()}
        bad_smem["k3"]["smem_bytes"] = 20481
        with self.assertRaises(mod.S180OracleError) as c_sm:
            mod.validate_ptxas_and_sass(bad_smem, good_s)
        self.assertEqual(c_sm.exception.code, "PTXAS_SMEM_OVERFLOW")

        # Must-fail 5: SASS LDL / STL instructions
        with self.assertRaises(mod.S180OracleError) as c_ldl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 1, "stl_insns": 0})
        self.assertEqual(c_ldl.exception.code, "SASS_LDL_PRESENT")
        with self.assertRaises(mod.S180OracleError) as c_stl:
            mod.validate_ptxas_and_sass(good_k, {"ldl_insns": 0, "stl_insns": 1})
        self.assertEqual(c_stl.exception.code, "SASS_STL_PRESENT")

        # Must-fail 6: ELF file inside clean dir check
        with tempfile.TemporaryDirectory(prefix="s180_elf_") as td:
            elf_p = Path(td).joinpath("dummy_elf")
            elf_p.write_bytes(b"\x7fELF\x02\x01\x01\x00")
            with self.assertRaises(mod.S180OracleError) as c_elf:
                mod.check_clean_dir_hygiene(Path(td))
            self.assertEqual(c_elf.exception.code, "ELF_PRESENT")

    def test_06_full_stage1_oracle_and_live_nvcc_gate(self) -> None:
        res = mod.run_all_checks(include_nvcc=True)
        self.assertEqual(res["overall_stage1_disposition"], "PROMOTE_ALL_TO_STAGE2")
        ptx = res["exp_q74b_secded_and_ptxas"]["ptxas_compile_gate"]["summary"]
        self.assertEqual(ptx["total_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(ptx["zero_spill_kernels"], mod.EXPECTED_KERNEL_COUNT)
        self.assertEqual(ptx["max_stack_bytes"], 0)
        self.assertEqual(ptx["max_spill_store_bytes"], 0)
        self.assertEqual(ptx["max_spill_load_bytes"], 0)
        self.assertLessEqual(ptx["max_smem_bytes"], mod.MAX_SMEM_BYTES)
        self.assertEqual(ptx["ldl_insns"], 0)
        self.assertEqual(ptx["stl_insns"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
