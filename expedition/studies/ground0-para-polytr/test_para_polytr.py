#!/usr/bin/env python3
"""Unit tests and R5 negative controls for verify_para_polytr.py.

Zero bare `assert` statements, zero float arithmetic, zero external dependencies.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import verify_para_polytr as vp


class TestGround0ParaPolyTr(unittest.TestCase):
    def test_verify_all_exact_parity_with_lean(self) -> None:
        res = vp.verify_all()
        self.assertTrue(res["overall_pass"])
        self.assertEqual(res["gd_lens"]["r_init"], "2")
        self.assertEqual(res["gd_lens"]["r_next"], "0")
        self.assertEqual(res["nash_operator"]["pd_unique_nash"], [1, 1])
        self.assertEqual(res["nash_operator"]["coord_nash_count"], 2)
        self.assertEqual(res["nash_operator"]["matching_pennies_nash_count"], 0)
        self.assertEqual(res["pcwsc_bridge"]["benign_output"], [1, 1])
        self.assertEqual(res["pcwsc_bridge"]["target_output"], [7, -5])
        self.assertEqual(res["polytr"]["depth1_poly_prod_mediators"], 1)
        self.assertEqual(res["polytr"]["rem720_y1_to_tp11_homs"], 0)
        self.assertGreater(res["polytr"]["rem720_y2_to_tp10_total_homs"], 0)
        self.assertEqual(res["polytr"]["rem720_y2_factoring_mediators"], 0)
        self.assertGreater(res["polytr"]["thm821_depth2_bijection_count"], 0)
        self.assertEqual(res["polytr"]["coprod_universal"]["depth2_y1_y2_to_y1_homs"], 2)
        self.assertEqual(res["polytr"]["coprod_universal"]["depth2_y1_y2_to_2pos_homs"], 8)
        self.assertEqual(res["polytr"]["coprod_universal"]["depth2_pairs_verified"], 10)
        self.assertTrue(res["polytr"]["coprod_universal"]["beta_and_uniqueness_verified"])
        self.assertEqual(res["pcwsc_seq_drift"]["telescopic_exact"], "217/240")
        self.assertEqual(res["pcwsc_seq_drift"]["closed_exact"], "217/240")
        self.assertEqual(res["obstruction_2x3"]["eval_norm_sq"], 91809)
        self.assertTrue(res["obstruction_3x5"]["exceeds_threshold"])

    # --- R5 Negative Controls (Domain-Valid Semantic Rejections) ---

    def test_r5_tampered_para_lens_fails_composition(self) -> None:
        good = vp.affine_scalar_lens()
        bad_unit = vp.ParaLens(
            fwd=lambda _p, a: a + Fraction(1, 1),
            bwd=lambda _p, _a, c: (None, c),
        )
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_para_lens_laws(good, good, good, id_lens=bad_unit)
        self.assertEqual(ctx.exception.code, "ERR_PARA_COMPOSITION_MISMATCH")

    def test_r5_gd_overshoot_step_fails_strict_descent(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_gd_step(
                w=[Fraction(1, 1), Fraction(2, 1)],
                x=[Fraction(1, 1), Fraction(1, 1)],
                y=Fraction(1, 1),
                alpha=Fraction(3, 2),
            )
        self.assertEqual(ctx.exception.code, "ERR_GD_STEP_NON_DESCENT")

    def test_r5_invalid_nash_profiles_rejected(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx1:
            vp.verify_nash_operator(pd_claimed=(0, 0), mp_claimed=None)
        self.assertEqual(ctx1.exception.code, "ERR_NASH_INVALID_PROFILE")

        for prof in ((0, 0), (0, 1), (1, 0), (1, 1)):
            with self.assertRaises(vp.VerificationError) as ctx2:
                vp.verify_nash_operator(pd_claimed=(1, 1), mp_claimed=prof)
            self.assertEqual(ctx2.exception.code, "ERR_NASH_INVALID_PROFILE")

    def test_r5_pcwsc_without_null_proj_leaks_benign_drift(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_pcwsc_bridge(use_null_proj=False)
        self.assertEqual(ctx.exception.code, "ERR_PCWSC_BENIGN_DRIFT_NONZERO")

    def test_r5_polytr_false_product_mediator_rejected(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_polytr_obstruction_and_closure(require_y2_mediator_exists=True)
        self.assertEqual(ctx.exception.code, "ERR_POLYTR_FALSE_PRODUCT_MEDIATOR")

    def test_r5_polytr_tampered_coprod_mediator_rejected(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_polytr_coprod_universal(tamper_mediator=True)
        self.assertEqual(ctx.exception.code, "ERR_POLYTR_COPROD_MEDIATOR")

    def test_r5_underreported_drift_bound_rejected(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.verify_pcwsc_seq_drift(claimed_bound=Fraction(216, 240))
        self.assertEqual(ctx.exception.code, "ERR_DRIFT_BOUND_VIOLATION")

    def test_r5_full_rank_blocks_nullspace_and_non_orth_rejected(self) -> None:
        I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        with self.assertRaises(vp.VerificationError) as ctx1:
            vp.verify_obstruction_duality(I3, k_dim=3, drift_threshold=100)
        self.assertEqual(ctx1.exception.code, "ERR_NULLSPACE_FULL_RANK_IMPOSSIBLE")

        cal_2x3 = [[1, 1, 0], [0, 1, 1]]
        with self.assertRaises(vp.VerificationError) as ctx2:
            vp.verify_obstruction_duality(cal_2x3, k_dim=3, drift_threshold=100, custom_nullvec=[1, 0, 0])
        self.assertEqual(ctx2.exception.code, "ERR_CAL_NOT_INVISIBLE")

    def test_r5_strict_int_rejects_bool(self) -> None:
        with self.assertRaises(vp.VerificationError) as ctx:
            vp.require_strict_int(True, "flag")
        self.assertEqual(ctx.exception.code, "ERR_TYPE_STRICT_INT")

    def test_ast_hygiene_zero_floats_zero_divs_zero_bare_asserts(self) -> None:
        base = Path(__file__).resolve().parent
        for fname in ("verify_para_polytr.py", "test_para_polytr.py"):
            src = base.joinpath(fname).read_text(encoding="utf-8")
            self.assertNotIn("\r", src)
            tree = ast.parse(src)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert)
                self.assertNotIsInstance(node, ast.Div)
                if isinstance(node, ast.AugAssign):
                    self.assertNotIsInstance(node.op, ast.Div)
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float)

    def test_cli_bit_exact_json(self) -> None:
        script = str(Path(__file__).resolve().parent.joinpath("verify_para_polytr.py"))
        p1 = subprocess.run([sys.executable, "-I", "-B", script, "--check"], capture_output=True, text=True, check=False)
        p2 = subprocess.run([sys.executable, "-I", "-O", "-B", script, "--check"], capture_output=True, text=True, check=False)
        p3 = subprocess.run([sys.executable, "-I", "-B", "-W", "error", script, "--check"], capture_output=True, text=True, check=False)
        self.assertEqual(p1.returncode, 0)
        self.assertEqual(p2.returncode, 0)
        self.assertEqual(p3.returncode, 0)
        self.assertEqual(p1.stderr, "")
        self.assertEqual(p2.stderr, "")
        self.assertEqual(p3.stderr, "")
        self.assertEqual(p1.stdout, p2.stdout)
        self.assertEqual(p1.stdout, p3.stdout)
        parsed = json.loads(p1.stdout)
        self.assertTrue(parsed["overall_pass"])


if __name__ == "__main__":
    unittest.main()
