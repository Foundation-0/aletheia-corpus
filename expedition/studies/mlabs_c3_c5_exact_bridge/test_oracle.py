#!/usr/bin/env python3
"""Comprehensive exact-Q unit, boundary, and R5 mutation-kill test suite for oracle.py.

Zero bare `assert` statements, zero `float` literals, zero `STAGE1_VERDICT.json`
disk-parity coupling (so `aletheia mutate` never triggers `NULL_MUTANT_KILLED`),
runs identically under `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import oracle  # noqa: E402


class TestMLabsC3C5BridgeOracle(unittest.TestCase):
    def _assert_bridge_err(self, code: str, fn: object) -> None:
        with self.assertRaises(oracle.BridgeError) as ctx:
            fn()  # type: ignore[operator]
        self.assertEqual(ctx.exception.code, code)

    def test_01_strict_int_exact_q_json_and_atomic_io_guards(self) -> None:
        rogue_f = json.loads("1.5")

        # Exact boundary at MAX_INT_BITS = 3321
        max_ok = (1 << oracle.MAX_INT_BITS) - 1
        self.assertEqual(oracle.require_strict_int(max_ok, "ok"), max_ok)
        self._assert_bridge_err("INT_BIT_LIMIT", lambda: oracle.require_strict_int(1 << oracle.MAX_INT_BITS, "big"))
        self._assert_bridge_err("TYPE_NOT_INT", lambda: oracle.require_strict_int(True, "bool"))
        self._assert_bridge_err("TYPE_NOT_INT", lambda: oracle.require_strict_int("5", "str"))

        # Exact-Q type & division guards
        self.assertEqual(oracle.require_exact_q(3, "i"), Fraction(3))
        self.assertEqual(oracle.require_exact_q(Fraction(3, 5), "q"), Fraction(3, 5))
        self._assert_bridge_err("TYPE_NOT_EXACT_Q", lambda: oracle.require_exact_q(rogue_f, "f"))
        self._assert_bridge_err("TYPE_NOT_EXACT_Q", lambda: oracle.require_exact_q(True, "b"))
        self.assertEqual(oracle.frac_div(Fraction(3, 2), Fraction(2, 5)), Fraction(15, 4))
        self._assert_bridge_err("ZERO_DIVISOR", lambda: oracle.frac_div(Fraction(1), Fraction(0)))
        self._assert_bridge_err("TYPE_NOT_EXACT_Q", lambda: oracle.frac_div(rogue_f, Fraction(1)))

        # Encoder-side finite-float, key-type, unsupported-type, and nesting-depth guards (exact depth 64 passes, 65 fails)
        self.assertEqual(oracle.canonical_json_bytes({"a": [1, True, None, "ok"]}), b'{"a":[1,true,null,"ok"]}\n')
        self._assert_bridge_err("FLOAT_FORBIDDEN", lambda: oracle.canonical_json_bytes({"x": rogue_f}))
        self._assert_bridge_err("JSON_UNSUPPORTED_TYPE", lambda: oracle.canonical_json_bytes({"x": (1, 2)}))
        self._assert_bridge_err("JSON_KEY_NOT_STR", lambda: oracle.canonical_json_bytes({1: "bad"}))
        ok64: object = 0
        for _ in range(64):
            ok64 = [ok64]
        self.assertTrue(len(oracle.canonical_json_bytes(ok64)) > 128)
        deep: object = 0
        for _ in range(65):
            deep = [deep]
        self._assert_bridge_err("JSON_DEPTH_LIMIT", lambda: oracle.canonical_json_bytes(deep))

        # Strict JSON loading (including RecursionError / deep nesting)
        parsed = oracle.load_strict_json(b'{"a":1,"b":[true,false,null]}')
        self.assertEqual(parsed, {"a": 1, "b": [True, False, None]})
        self._assert_bridge_err("CRLF_FORBIDDEN", lambda: oracle.load_strict_json(b'{"a":1}\r\n'))
        self._assert_bridge_err("UTF8_INVALID", lambda: oracle.load_strict_json(b"\xff\xfe"))
        self._assert_bridge_err("DUP_JSON_KEY", lambda: oracle.load_strict_json(b'{"a":1,"a":2}'))
        self._assert_bridge_err("FLOAT_FORBIDDEN", lambda: oracle.load_strict_json(b'{"a":1.0}'))
        self._assert_bridge_err("NONFINITE_JSON", lambda: oracle.load_strict_json(b'{"a":NaN}'))
        tok_1000_ok = b'{"a":1' + (b"0" * 999) + b"}"
        self.assertEqual(oracle.load_strict_json(tok_1000_ok)["a"], 10 ** 999)
        self._assert_bridge_err("INT_DIGIT_LIMIT", lambda: oracle.load_strict_json(b'{"a":1' + (b"0" * 1000) + b"}"))
        self._assert_bridge_err("INT_BIT_LIMIT", lambda: oracle.load_strict_json(b'{"a":' + (b"9" * 1000) + b"}"))
        self._assert_bridge_err("JSON_DECODE_ERROR", lambda: oracle.load_strict_json(b"{bad"))
        self._assert_bridge_err("JSON_DEPTH_LIMIT", lambda: oracle.load_strict_json((b"[" * 66) + b"0" + (b"]" * 66)))
        self._assert_bridge_err("JSON_DECODE_ERROR", lambda: oracle.load_strict_json((b"[" * 100000) + b"0" + (b"]" * 100000)))

        # Safe read & atomic write guards (regular file, directory reject, symlink reject, missing file)
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            reg = td / "out.bin"
            oracle.atomic_write_bytes(reg, b"hello\n")
            self.assertEqual(oracle.safe_read_bytes(reg), b"hello\n")
            self._assert_bridge_err("IO_READ_ERROR", lambda: oracle.safe_read_bytes(td / "missing.bin"))
            self._assert_bridge_err("IO_NOT_REGULAR", lambda: oracle.safe_read_bytes(td))
            sym = td / "link.bin"
            os.symlink(str(reg), str(sym))
            self._assert_bridge_err("IO_SYMLINK_FORBIDDEN", lambda: oracle.atomic_write_bytes(sym, b"bad"))
            self._assert_bridge_err("IO_READ_ERROR", lambda: oracle.safe_read_bytes(sym))
            self._assert_bridge_err("IO_WRITE_ERROR", lambda: oracle.atomic_write_bytes(td / "no_dir" / "x.bin", b"x"))

        # Strict type equality
        self.assertTrue(oracle.strict_json_eq({"k": [1, True]}, {"k": [1, True]}))
        self.assertFalse(oracle.strict_json_eq(True, 1))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"a": 2}))
        self.assertFalse(oracle.strict_json_eq([1, 2], [1]))
        self.assertFalse(oracle.strict_json_eq([1, 2], [1, 3]))

    def test_02_c5_rne_binade_bf16_carry_and_hadamard_peaks(self) -> None:
        # Exact single-binade boundary at p = 2 (cap=4, upper=8) and p = 3 (cap=8, upper=16)
        self.assertEqual(oracle.rne_binade_exact(2, 0), 0)
        self.assertEqual(oracle.rne_binade_exact(2, 4), 4)
        self.assertEqual(oracle.rne_binade_exact(2, 5), 4)
        self.assertEqual(oracle.rne_binade_exact(2, 6), 6)
        self.assertEqual(oracle.rne_binade_exact(2, 7), 8)
        self.assertEqual(oracle.rne_binade_exact(3, 12), 12)
        self._assert_bridge_err("C5_INVALID_PRECISION", lambda: oracle.rne_binade_exact(1, 0))
        self._assert_bridge_err("C5_NEGATIVE_VALUE", lambda: oracle.rne_binade_exact(2, -1))
        self._assert_bridge_err("C5_VALUE_EXCEEDS_BINADE", lambda: oracle.rne_binade_exact(2, 8))

        # Genuine BF16 sub-unity RNE multiply & carry-scan recurrence (tie-to-even 509->508, freeze 511->512, decay 510)
        self.assertEqual(oracle.rne_div_grid(1, 4), 0)
        self.assertEqual(oracle.rne_div_grid(3, 4), 1)
        self.assertEqual(oracle.rne_div_grid(2, 4), 0)  # even tie 0.5 -> 0
        self.assertEqual(oracle.rne_div_grid(6, 4), 2)  # odd tie 1.5 -> 2
        self._assert_bridge_err("C5_BAD_RNE_GRID", lambda: oracle.rne_div_grid(-1, 4))
        self._assert_bridge_err("C5_BAD_RNE_GRID", lambda: oracle.rne_div_grid(1, 0))

        self.assertEqual(oracle.sub_unity_mul_rne(1, 8, 7), 8)  # exact boundary f == 1
        self.assertEqual(oracle.sub_unity_mul_rne(7, 512, 509), 508)  # tie rounds to even 508 != 509!
        self.assertEqual(oracle.sub_unity_mul_rne(7, 512, 511), 512)  # tie rounds to even 512!
        self.assertEqual(oracle.sub_unity_mul_rne(7, 512, 510), 510)
        self.assertEqual(oracle.sub_unity_mul_rne(7, 510, 510), 508)
        self._assert_bridge_err("C5_INVALID_FRAC_BITS", lambda: oracle.sub_unity_mul_rne(0, 4, 4))
        self._assert_bridge_err("C5_SUBUNITY_RANGE", lambda: oracle.sub_unity_mul_rne(7, 513, 511))
        self._assert_bridge_err("C5_SUBUNITY_RANGE", lambda: oracle.sub_unity_mul_rne(7, 512, 513))

        sim511 = oracle.simulate_bf16_carry_scan(511, 512)
        self.assertTrue(sim511["frozen_at_unity"])
        self.assertTrue(sim511["rel_err_gt_170pct"])
        self.assertEqual(sim511["final_units"], 512)
        dec510 = oracle.check_bf16_carry_no_freeze(510, 2)
        self.assertFalse(dec510["frozen_at_unity"])
        self.assertEqual(dec510["final_units"], 508)
        self._assert_bridge_err("C5_BF16_CARRY_FROZEN", lambda: oracle.check_bf16_carry_no_freeze(511, 512))
        self._assert_bridge_err("C5_BAD_CARRY_PARAMS", lambda: oracle.simulate_bf16_carry_scan(0, 1))
        self._assert_bridge_err("C5_BAD_CARRY_PARAMS", lambda: oracle.simulate_bf16_carry_scan(511, 0))

        # W_max boundary 1..64 exact, exact 2^53 equality, 0 invalid, 65 fails
        self.assertTrue(oracle.check_wmax_f64_exact(1)["exact_in_f64"])
        self.assertTrue(oracle.check_wmax_f64_exact(64)["exact_in_f64"])
        self.assertTrue(oracle.check_wmax_f64_exact(1, f16_max_units=1 << 46)["exact_in_f64"])
        self._assert_bridge_err("C5_INVALID_WMAX", lambda: oracle.check_wmax_f64_exact(0))
        self._assert_bridge_err("C5_WMAX_EXCEEDS_F64_CLIFF", lambda: oracle.check_wmax_f64_exact(65))

        # BF16 scale-256 associativity pass vs fail
        oracle.check_bf16_scale256_assoc(100, 20, 30)
        self._assert_bridge_err("C5_BF16_NON_ASSOCIATIVE", lambda: oracle.check_bf16_scale256_assoc(256, 1, 1))

        # INT8 Hadamard matrix peak derivation & sphere guard
        peaks = oracle.compute_int8_hadamard_peaks()
        self.assertEqual(peaks["block_h2_peak"], 78)
        self.assertEqual(peaks["wht8_peak"], 156)
        self.assertEqual(peaks["block_h4_vnni_peak"], 28)
        self.assertTrue(peaks["cs_block_h2_cap_below_80"])
        self._assert_bridge_err(
            "C5_EBG32_SPHERE_EXCEEDED",
            lambda: oracle.compute_int8_hadamard_peaks(v_h2=(60, 0, 0, 0, 0, 0, 0, 0)),
        )
        self.assertEqual(oracle.check_int8_mxu_fit(0), 0)
        self.assertEqual(oracle.check_int8_mxu_fit(127), 127)
        self._assert_bridge_err("C5_NEGATIVE_PEAK", lambda: oracle.check_int8_mxu_fit(-1))
        self._assert_bridge_err("C5_INT8_OVERFLOW", lambda: oracle.check_int8_mxu_fit(128))
        self._assert_bridge_err("C5_INT8_OVERFLOW", lambda: oracle.check_int8_mxu_fit(156))

    def test_03_c5_secded_folded_parity_u64_bw16(self) -> None:
        cw0 = oracle.encode_secded16(0)
        cw_max = oracle.encode_secded16(2047)
        self.assertEqual(oracle.secded16_heal(cw0), (cw0, "CLEAN"))
        self.assertEqual(oracle.secded16_heal(cw_max), (cw_max, "CLEAN"))
        self.assertEqual(oracle.secded16_heal(cw_max ^ (1 << 7)), (cw_max, "SEC"))
        self.assertEqual(oracle.secded16_heal(cw_max ^ (1 << 0)), (cw_max, "SEC"))
        dbl = cw_max ^ (1 << 2) ^ (1 << 9)
        self.assertEqual(oracle.secded16_heal(dbl), (dbl, "DED"))
        self._assert_bridge_err("C5_INVALID_MSG11", lambda: oracle.encode_secded16(-1))
        self._assert_bridge_err("C5_INVALID_MSG11", lambda: oracle.encode_secded16(2048))

        self._assert_bridge_err("C5_BAD_NIBBLE_LEN", lambda: oracle.folded_upper_parity_bit((0,) * 15))
        cov = oracle.check_upper_bit_coverage(use_folded_parity=True)
        self.assertEqual(cov["lsb_caught"], 0)
        self.assertEqual(cov["folded_caught"], 48)
        self.assertEqual(cov["per_epoch_bitplane_partition"], [0, 16, 16, 16])
        self.assertEqual(cov["four_epoch_union"], 48)
        self._assert_bridge_err("C5_UPPER_PARITY_BLIND", lambda: oracle.check_upper_bit_coverage(use_folded_parity=False))

        self.assertEqual(oracle.check_u64_inverse(use_transpose=True)["max_err"], 0)
        self._assert_bridge_err("C5_U64_NON_INVOLUTIVE", lambda: oracle.check_u64_inverse(use_transpose=False))

        self.assertTrue(oracle.check_bw16_membership((2, 2) + (0,) * 14)["in_bw16_int"])
        self._assert_bridge_err("C5_BW16_BAD_DIM", lambda: oracle.check_bw16_membership((0,) * 15))
        self._assert_bridge_err("C5_BW16_RM14_FAIL", lambda: oracle.check_bw16_membership((1,) + (0,) * 15))
        self._assert_bridge_err("C5_BW16_D16_PARITY_FAIL", lambda: oracle.check_bw16_membership((2,) + (0,) * 15))

    def test_04_c3_schur_hermitian_g507_gram_farkas_krein_goodhart(self) -> None:
        rogue_f = json.loads("1.5")

        # 2x2 Schur boundaries
        self._assert_bridge_err("C3_SCHUR_NEG_PIVOT", lambda: oracle.check_schur2_psd(4, 0, -1))
        self._assert_bridge_err("C3_SCHUR_RANGE_INCLUSION_FAIL", lambda: oracle.check_schur2_psd(1, 3, 0))
        self._assert_bridge_err("C3_SCHUR_SINGULAR_NEG_A", lambda: oracle.check_schur2_psd(-1, 0, 0))
        self.assertTrue(oracle.check_schur2_psd(0, 0, 0)["singular_pivot"])
        self.assertEqual(oracle.check_schur2_psd(4, 2, 1)["schur_det"], 0)
        self._assert_bridge_err("C3_SCHUR_COMPLEMENT_NEG", lambda: oracle.check_schur2_psd(1, 2, 1))

        # Symmetric inertia: all branches + shape/symmetry/float guards
        self.assertEqual(oracle.exact_symmetric_inertia_q([[0, 0], [0, 2]])[:3], (1, 1, 0))
        p, z, neg, wit = oracle.exact_symmetric_inertia_q([[0, 1], [1, 0]])
        self.assertEqual((p, z, neg), (1, 0, 1))
        self.assertIsNotNone(wit)
        self.assertEqual(oracle.exact_symmetric_inertia_q([[0, 0], [0, 0]])[:3], (0, 2, 0))
        p2, z2, neg2, wit2 = oracle.exact_symmetric_inertia_q([[2, 4], [4, 2]])
        self.assertEqual((p2, z2, neg2), (1, 0, 1))
        self.assertIsNotNone(wit2)
        self._assert_bridge_err("C3_MATRIX_BAD_SHAPE", lambda: oracle.exact_symmetric_inertia_q([]))
        self._assert_bridge_err("C3_MATRIX_BAD_SHAPE", lambda: oracle.exact_symmetric_inertia_q([[1, 0], [0]]))
        self._assert_bridge_err("C3_MATRIX_NOT_SYMMETRIC", lambda: oracle.exact_symmetric_inertia_q([[1, 2], [3, 1]]))
        self._assert_bridge_err("TYPE_NOT_EXACT_Q", lambda: oracle.exact_symmetric_inertia_q([[rogue_f]]))

        # 3x3 Hermitian Z[i] Schur complement & all guards
        herm_ok = [
            [(5, 0), (1, 0), (1, 0)],
            [(1, 0), (5, 0), (0, 1)],
            [(1, 0), (0, -1), (2, 0)],
        ]
        hres = oracle.check_hermitian_3x3_schur_psd(herm_ok)
        self.assertEqual(hres["schur_det"], 76)
        self.assertEqual(hres["real6_inertia"], [6, 0, 0])
        self._assert_bridge_err("C3_HERMITIAN_BAD_SHAPE", lambda: oracle.check_hermitian_3x3_schur_psd(herm_ok + [[(0, 0), (0, 0), (1, 0)]]))
        self._assert_bridge_err("C3_HERMITIAN_BAD_SHAPE", lambda: oracle.check_hermitian_3x3_schur_psd([[(1, 0)], [(1, 0)], [(1, 0)]]))
        # Schur sweep classifier whitelist check (unexpected code re-raised)
        self.assertEqual(oracle._classify_schur_sweep_error(oracle.BridgeError("C3_SCHUR_RANGE_INCLUSION_FAIL", "m")), "range")
        self.assertEqual(oracle._classify_schur_sweep_error(oracle.BridgeError("C3_SCHUR_NEG_PIVOT", "m")), "indefinite")
        self._assert_bridge_err("UNEXPECTED_ERR", lambda: oracle._classify_schur_sweep_error(oracle.BridgeError("UNEXPECTED_ERR", "m")))
        self._assert_bridge_err(
            "C3_HERMITIAN_BAD_ENTRY",
            lambda: oracle.check_hermitian_3x3_schur_psd([[(1,), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]]),  # type: ignore[list-item]
        )
        self._assert_bridge_err(
            "C3_HERMITIAN_NOT_HERMITIAN",
            lambda: oracle.check_hermitian_3x3_schur_psd([[(5, 1), (0, 0), (0, 0)], [(0, 0), (5, 0), (0, 0)], [(0, 0), (0, 0), (2, 0)]]),
        )
        self._assert_bridge_err(
            "C3_HERMITIAN_NOT_HERMITIAN",
            lambda: oracle.check_hermitian_3x3_schur_psd([[(5, 0), (1, 1), (0, 0)], [(1, 1), (5, 0), (0, 0)], [(0, 0), (0, 0), (2, 0)]]),
        )
        self._assert_bridge_err(
            "C3_HERMITIAN_BAD_PIVOT",
            lambda: oracle.check_hermitian_3x3_schur_psd([[(5, 0), (0, 0), (0, 0)], [(0, 0), (5, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)]]),
        )
        self._assert_bridge_err(
            "C3_HERMITIAN_NOT_PSD",
            lambda: oracle.check_hermitian_3x3_schur_psd([[(1, 0), (3, 1), (1, 0)], [(3, -1), (1, 0), (0, 1)], [(1, 0), (0, -1), (2, 0)]]),
        )

        # G5-07 real cross-polytope rank computation & guards
        g32 = oracle.compute_g5_07_cross_polytope_rank([[3, 0], [0, 2]])
        self.assertEqual((g32["actual_rank"], g32["formula_rank"], g32["formula_matches"]), (0, 1, False))
        g33 = oracle.compute_g5_07_cross_polytope_rank([[3, 0], [0, 3]])
        self.assertEqual((g33["actual_rank"], g33["formula_rank"], g33["formula_matches"]), (1, 2, False))
        gn3 = oracle.compute_g5_07_cross_polytope_rank([[3, 0, 0], [0, 2, 0], [0, 0, 2]])
        self.assertEqual((gn3["actual_rank"], gn3["formula_rank"], gn3["formula_matches"]), (1, 1, True))
        self._assert_bridge_err("C3_G507_BAD_SHAPE", lambda: oracle.compute_g5_07_cross_polytope_rank([[3]]))
        self._assert_bridge_err("C3_G507_BAD_SHAPE", lambda: oracle.compute_g5_07_cross_polytope_rank([[3, 0], [0]]))

        # Stacked Gram boundaries + non-zero positive & singular checks + shape/symmetry guards
        eye2 = [[1, 0], [0, 1]]
        self.assertTrue(oracle.check_stacked_gram_psd(eye2, eye2, 1, 1)["psd"])
        self.assertEqual(oracle.check_stacked_gram_psd([[2, 2], [2, 2]], [[1, 0], [0, 2]], 7, 1)["inertia"], [1, 1, 0])
        self._assert_bridge_err("C3_GRAM_BAD_DEN", lambda: oracle.check_stacked_gram_psd(eye2, eye2, 1, 0))
        self._assert_bridge_err("C3_GRAM_BAD_SHAPE", lambda: oracle.check_stacked_gram_psd([], [], 1, 1))
        self._assert_bridge_err("C3_GRAM_BAD_SHAPE", lambda: oracle.check_stacked_gram_psd([[1, 0], [0]], eye2, 1, 1))
        self._assert_bridge_err("C3_GRAM_NOT_SYMMETRIC", lambda: oracle.check_stacked_gram_psd([[1, 2], [0, 1]], eye2, 1, 1))
        self._assert_bridge_err("C3_GRAM_NOT_PSD", lambda: oracle.check_stacked_gram_psd(eye2, eye2, 99, 100))

        # Farkas ray guards + shape/float guards
        a_m = [[1], [-1]]
        self._assert_bridge_err("C3_FARKAS_BAD_SHAPE", lambda: oracle.check_farkas_refutes_primal([], [], [], []))
        self._assert_bridge_err("C3_FARKAS_BAD_SHAPE", lambda: oracle.check_farkas_refutes_primal(a_m, [-1], [1, 1], [0]))
        self._assert_bridge_err("C3_FARKAS_BAD_SHAPE", lambda: oracle.check_farkas_refutes_primal([[1], [-1, 0]], [-1, 0], [1, 1], [0]))
        self._assert_bridge_err("TYPE_NOT_EXACT_Q", lambda: oracle.check_farkas_refutes_primal([[rogue_f], [-1]], [-1, 0], [1, 1], [0]))
        self._assert_bridge_err("C3_FARKAS_RAY_NEG", lambda: oracle.check_farkas_refutes_primal(a_m, [-1, 0], [-1, 1], [0]))
        self._assert_bridge_err("C3_FARKAS_ATY_NONZERO", lambda: oracle.check_farkas_refutes_primal(a_m, [-1, 0], [2, 1], [0]))
        self._assert_bridge_err("C3_FARKAS_BTY_NONNEG", lambda: oracle.check_farkas_refutes_primal(a_m, [0, 0], [1, 1], [0]))
        with self.assertRaises(oracle.BridgeError) as fctx:
            oracle.check_farkas_refutes_primal(a_m, [-1, 0], [1, 1], [0])
        self.assertEqual(fctx.exception.code, "C3_FARKAS_REFUTED")
        self.assertIn("violated 1 constraints", fctx.exception.message)

        # Krein BRIDGE_12 split vs scalar blindness & metric guard
        ns = oracle.compute_krein_bridge12_inertia((3, 1, 1))
        self.assertEqual(ns["ul_inertia"], [2, 0, 1])
        self.assertEqual(ns["lu_inertia"], [1, 0, 2])
        self._assert_bridge_err("C3_KREIN_SCALAR_BLIND", lambda: oracle.compute_krein_bridge12_inertia((1, 1, 1)))
        self._assert_bridge_err("C3_KREIN_BAD_METRIC", lambda: oracle.compute_krein_bridge12_inertia((1, 1)))  # type: ignore[arg-type]

        # Anti-Goodhart exact sharp rational threshold & parameter guards
        self.assertTrue(oracle.check_anti_goodhart_holdout(1, 1, 2, 1, 2, 1)["bound_holds"])
        self.assertTrue(oracle.check_anti_goodhart_holdout(10, 1, 10, 1, 100, 66)["bound_holds"])
        self.assertTrue(oracle.check_anti_goodhart_holdout(10, 1, 10, 1, 100, 70)["bound_holds"])
        self._assert_bridge_err("C3_HOLDOUT_BOUND_EXCEEDED", lambda: oracle.check_anti_goodhart_holdout(10, 1, 10, 1, 100, 65))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(0, 1, 10, 1, 100, 70))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(10, 0, 10, 1, 100, 70))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(10, 10, 10, 1, 100, 70))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(10, 1, 10, 0, 100, 70))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(10, 1, 10, 100, 100, 70))
        self._assert_bridge_err("C3_HOLDOUT_BAD_PARAMS", lambda: oracle.check_anti_goodhart_holdout(10, 1, 10, 1, 100, 0))

        # G5-10 valuation bound & HoloEmit opcode guard
        self.assertTrue(oracle.check_g5_10_valuation_bound(1, 2, 2)["bound_holds"])
        self._assert_bridge_err("C3_VALUATION_DROP", lambda: oracle.check_g5_10_valuation_bound(0, 2, 2))
        self._assert_bridge_err("C3_VALUATION_DROP", lambda: oracle.check_g5_10_valuation_bound(1, 1, 2))
        oracle.check_holoemit_opcode_supported("lop3")
        self._assert_bridge_err("HOLOEMIT_UNSUPPORTED_OP", lambda: oracle.check_holoemit_opcode_supported("mma.sync"))

    def test_05_lean_static_lexer_and_tamper_rejection(self) -> None:
        # Nested comment + line comment + string + char literal + ident prime + raw string + interpolated string
        sample = (
            'a /- outer /- inner -/ still -/ W\' -- line\n'
            'c "str \\"sorry\\" end" \'x\' \'\\\'\' r"sorry" r#"sorry"# '
            's!"lit_sorry {kept_expr} tail_sorry" d'
        )
        stripped = oracle.strip_lean_comments_and_strings(sample)
        self.assertNotIn("sorry", stripped)
        self.assertIn("W'", stripped)
        self.assertIn("{kept_expr}", stripped)
        self.assertIn(" d", stripped)
        # Forbidden token hidden inside s!"...{sorry}..." MUST survive stripping and be caught!
        interp_evil = 'def bad := s!"ok {sorry} end"\n'
        self.assertIn("sorry", oracle.strip_lean_comments_and_strings(interp_evil))

        lean_src = Path(__file__).resolve().parent / "lean"
        res = oracle.verify_lean_static(lean_src)
        self.assertEqual(res["public_theorem_count"], oracle.EXPECTED_LEAN_THEOREM_COUNT)
        self.assertEqual(res["verify_axioms_covered"], oracle.EXPECTED_LEAN_THEOREM_COUNT)

        with tempfile.TemporaryDirectory() as tmp:
            t1 = Path(tmp) / "t1"
            shutil.copytree(lean_src, t1, ignore=shutil.ignore_patterns(".lake"))
            (t1 / "lean-toolchain").unlink()
            self._assert_bridge_err("LEAN_MISSING_TOOLCHAIN", lambda: oracle.verify_lean_static(t1))

            t2 = Path(tmp) / "t2"
            shutil.copytree(lean_src, t2, ignore=shutil.ignore_patterns(".lake"))
            (t2 / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            self._assert_bridge_err("LEAN_WRONG_TOOLCHAIN", lambda: oracle.verify_lean_static(t2))

            t3 = Path(tmp) / "t3"
            shutil.copytree(lean_src, t3, ignore=shutil.ignore_patterns(".lake"))
            (t3 / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.36.0\r\n")
            self._assert_bridge_err("CRLF_FORBIDDEN", lambda: oracle.verify_lean_static(t3))

            t4 = Path(tmp) / "t4"
            shutil.copytree(lean_src, t4, ignore=shutil.ignore_patterns(".lake"))
            (t4 / "lake-manifest.json").write_text('{"packages": ["mathlib"]}\n', encoding="utf-8")
            self._assert_bridge_err("LEAN_NONEMPTY_PACKAGES", lambda: oracle.verify_lean_static(t4))

            t5 = Path(tmp) / "t5"
            shutil.copytree(lean_src, t5, ignore=shutil.ignore_patterns(".lake"))
            p5 = t5 / "MLabsC3C5Bridge/C5MantissaCliffs.lean"
            p5.write_text(p5.read_text(encoding="utf-8") + '\ndef evil := s!"ok {sorry}"\n', encoding="utf-8")
            self._assert_bridge_err("LEAN_FORBIDDEN_TOKEN", lambda: oracle.verify_lean_static(t5))

            t6 = Path(tmp) / "t6"
            shutil.copytree(lean_src, t6, ignore=shutil.ignore_patterns(".lake"))
            vp = t6 / "VerifyAxioms.lean"
            lines = [ln for ln in vp.read_text(encoding="utf-8").splitlines() if ln.strip()]
            vp.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")
            self._assert_bridge_err("LEAN_VERIFY_AXIOMS_COVERAGE", lambda: oracle.verify_lean_static(t6))

            t7 = Path(tmp) / "t7"
            shutil.copytree(lean_src, t7, ignore=shutil.ignore_patterns(".lake"))
            p7 = t7 / "MLabsC3C5Bridge/C5MantissaCliffs.lean"
            p7.write_text(p7.read_text(encoding="utf-8") + "\ntheorem extra_dummy : 0 = 0 := rfl\n", encoding="utf-8")
            self._assert_bridge_err("LEAN_THEOREM_COUNT_MISMATCH", lambda: oracle.verify_lean_static(t7))

            t8 = Path(tmp) / "t8"
            shutil.copytree(lean_src, t8, ignore=shutil.ignore_patterns(".lake"))
            (t8 / "lake-manifest.json").unlink()
            self._assert_bridge_err("LEAN_MISSING_MANIFEST", lambda: oracle.verify_lean_static(t8))

            t9 = Path(tmp) / "t9"
            shutil.copytree(lean_src, t9, ignore=shutil.ignore_patterns(".lake"))
            (t9 / "MLabsC3C5Bridge.lean").unlink()
            self._assert_bridge_err("LEAN_MISSING_SOURCE", lambda: oracle.verify_lean_static(t9))

            t10 = Path(tmp) / "t10"
            shutil.copytree(lean_src, t10, ignore=shutil.ignore_patterns(".lake"))
            raw10 = (t10 / "MLabsC3C5Bridge.lean").read_bytes().replace(b"\n", b"\r\n")
            (t10 / "MLabsC3C5Bridge.lean").write_bytes(raw10)
            self._assert_bridge_err("CRLF_FORBIDDEN", lambda: oracle.verify_lean_static(t10))

    def test_06_full_c5_c3_r5_live_validator_and_report_rendering(self) -> None:
        r5 = oracle.run_r5_controls()
        self.assertEqual(r5["passed"], 16)
        self.assertEqual(r5["total"], 16)
        self._assert_bridge_err("R5_CONTROL_SURVIVED", lambda: oracle._expect_bridge_error("X", lambda: None))
        self._assert_bridge_err(
            "R5_WRONG_ERROR_CODE",
            lambda: oracle._expect_bridge_error("EXPECTED_A", lambda: oracle.require_ok(False, "GOT_B", "m")),
        )

        study_dir = Path(__file__).resolve().parent
        verdict = oracle.build_verdict(study_dir, run_live_lean=False)
        self.assertTrue(verdict["payload"]["overall_pass"])
        self.assertEqual(verdict["payload"]["axiom_verification_mode"], "static_only")
        self.assertFalse(verdict["payload"]["live_lean_verified"])
        self.assertEqual(verdict["payload"]["kill_gates"]["KG5_LEAN_LIVE_ZERO_AXIOM"], "NOT_RUN_IN_STATIC_MODE")
        rep = oracle.render_stage1_report(verdict)
        self.assertIn("NOT RUN IN STATIC MODE", rep)
        self.assertIn(str(oracle.EXPECTED_LEAN_THEOREM_COUNT), rep)
        self.assertEqual(len(verdict["payload_sha256"]), 64)

        # Live-Lean result validator pass & fail branches (enforces exact theorem-name set + zero warnings)
        expected_thms = oracle._collect_expected_theorems(study_dir / "lean")
        self.assertEqual(len(expected_thms), oracle.EXPECTED_LEAN_THEOREM_COUNT)
        ok_ax = "\n".join(f"'MLabsC3C5Bridge.{name}' does not depend on any axioms" for name in expected_thms)
        live_ok = oracle.validate_live_lean_results(0, "", 0, "", 0, ok_ax, "", 0, "", expected_thms)
        self.assertEqual(live_ok["zero_axiom_theorem_count"], oracle.EXPECTED_LEAN_THEOREM_COUNT)
        self.assertTrue(live_ok["theorem_name_set_exact_match"])
        self._assert_bridge_err("LEAN_BUILD_FAIL", lambda: oracle.validate_live_lean_results(1, "err", 0, "", 0, ok_ax, "", 0, "", expected_thms))
        self._assert_bridge_err("LEAN_WARNING_FAIL", lambda: oracle.validate_live_lean_results(0, "", 1, "warn", 0, ok_ax, "", 0, "", expected_thms))
        self._assert_bridge_err("LEAN_WARNING_FAIL", lambda: oracle.validate_live_lean_results(0, "", 0, "unused var", 0, ok_ax, "", 0, "", expected_thms))
        self._assert_bridge_err("LEAN_AXIOM_CMD_FAIL", lambda: oracle.validate_live_lean_results(0, "", 0, "", 1, ok_ax, "err", 0, "", expected_thms))
        self._assert_bridge_err("LEAN_AXIOM_CMD_FAIL", lambda: oracle.validate_live_lean_results(0, "", 0, "", 0, ok_ax, "warn", 0, "", expected_thms))
        # Fake names ('T0'..'T279') MUST be rejected!
        fake_ax = "\n".join(f"'MLabsC3C5Bridge.T{i}' does not depend on any axioms" for i in range(oracle.EXPECTED_LEAN_THEOREM_COUNT))
        self._assert_bridge_err("LEAN_NONZERO_AXIOM", lambda: oracle.validate_live_lean_results(0, "", 0, "", 0, fake_ax, "", 0, "", expected_thms))
        bad_ax = ok_ax.replace(
            f"'MLabsC3C5Bridge.{expected_thms[0]}' does not depend on any axioms",
            f"'MLabsC3C5Bridge.{expected_thms[0]}' depends on axioms: [propext]",
        )
        self._assert_bridge_err("LEAN_NONZERO_AXIOM", lambda: oracle.validate_live_lean_results(0, "", 0, "", 0, bad_ax, "", 0, "", expected_thms))
        self._assert_bridge_err("LEANCHECKER_FAIL", lambda: oracle.validate_live_lean_results(0, "", 0, "", 0, ok_ax, "", 1, "err", expected_thms))
        self._assert_bridge_err("LEANCHECKER_FAIL", lambda: oracle.validate_live_lean_results(0, "", 0, "", 0, ok_ax, "", 0, "stderr", expected_thms))
        with tempfile.TemporaryDirectory() as tmp:
            self._assert_bridge_err("LEAN_SUBPROCESS_ERROR", lambda: oracle.verify_lean_live(Path(tmp) / "missing_lean", expected_thms))

        # Disk-parity & overall_pass validator pass & fail branches (pure in-memory, zero disk coupling)
        v_bytes = oracle.canonical_json_bytes(verdict)
        r_bytes = rep.encode("utf-8")
        oracle.validate_verdict_and_disk_parity(verdict, v_bytes, r_bytes, v_bytes, r_bytes)
        bad_v = {"payload_sha256": verdict["payload_sha256"], "payload": dict(verdict["payload"], overall_pass=False)}
        self._assert_bridge_err("OVERALL_KILL_GATE_FAIL", lambda: oracle.validate_verdict_and_disk_parity(bad_v, v_bytes, r_bytes))
        self._assert_bridge_err(
            "VERDICT_DISK_MISMATCH",
            lambda: oracle.validate_verdict_and_disk_parity(verdict, v_bytes, r_bytes, b'{"tampered":1}\n', r_bytes),
        )
        self._assert_bridge_err(
            "REPORT_DISK_MISMATCH",
            lambda: oracle.validate_verdict_and_disk_parity(verdict, v_bytes, r_bytes, v_bytes, b"tampered\n"),
        )


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestMLabsC3C5BridgeOracle)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
