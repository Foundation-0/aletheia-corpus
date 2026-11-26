#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial tamper-refusal suite for Track S144."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_s144_eastasia_egypt_maya as mod


class TestS144EastAsiaEgyptMaya(unittest.TestCase):
    def test_01_ast_zero_floats_zero_math_zero_asserts(self) -> None:
        src = (HERE / "verify_s144_eastasia_egypt_maya.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in S144 verifier")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found in S144 verifier: {node.value!r}")
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names]
                if "math" in names or getattr(node, "module", None) == "math":
                    self.fail("math module imported in S144 pure-Z/Q verifier")

    def test_02_primitive_guards_egcd_and_json_tree(self) -> None:
        # check_int & check_pos_int exact boundaries
        self.assertEqual(mod.check_int(0, "z"), 0)
        self.assertEqual(mod.check_int(-mod.MAX_INT_ABS, "z"), -mod.MAX_INT_ABS)
        self.assertEqual(mod.check_int(mod.MAX_INT_ABS, "z"), mod.MAX_INT_ABS)
        for bad in (True, False, 1.0, "1", mod.MAX_INT_ABS + 1, -(mod.MAX_INT_ABS + 1)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.check_int(bad, "z")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(mod.check_pos_int(1, "p"), 1)
        self.assertEqual(mod.check_pos_int(mod.MAX_INT_ABS, "p"), mod.MAX_INT_ABS)
        for bad in (0, -1, True, 1.5, mod.MAX_INT_ABS + 1):
            with self.assertRaises(mod.S144Error) as cm:
                mod.check_pos_int(bad, "p")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")

        # check_frac & check_pos_frac exact boundaries
        self.assertEqual(mod.check_frac(0, "f"), Fraction(0, 1))
        self.assertEqual(mod.check_frac(-mod.MAX_INT_ABS, "f"), Fraction(-mod.MAX_INT_ABS, 1))
        self.assertEqual(mod.check_frac(Fraction(-mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1), "f"), Fraction(-mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1))
        self.assertEqual(mod.check_pos_frac(Fraction(1, mod.MAX_INT_ABS), "f"), Fraction(1, mod.MAX_INT_ABS))
        for bad in (True, 0.5, "1/2", mod.MAX_INT_ABS + 1, -(mod.MAX_INT_ABS + 1), Fraction(mod.MAX_INT_ABS + 1, 1), Fraction(1, mod.MAX_INT_ABS + 1)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.check_frac(bad, "f")
            self.assertEqual(cm.exception.code, "BAD_FRAC")
        for bad in (0, -1, Fraction(0, 1), Fraction(-1, 2)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.check_pos_frac(bad, "f")
            self.assertEqual(cm.exception.code, "BAD_POS_FRAC")

        # int_egcd (including negative input sign normalization), int_gcd, int_lcm
        g, u, v = mod.int_egcd(-12, -18)
        self.assertEqual(g, 6)
        self.assertEqual(-12 * u + -18 * v, 6)
        g2, u2, v2 = mod.int_egcd(35, 15)
        self.assertEqual(g2, 5)
        self.assertEqual(35 * u2 + 15 * v2, 5)
        self.assertEqual(mod.int_gcd(260, 365), 5)
        self.assertEqual(mod.int_lcm(260, 365), 18980)

        # validate_json_tree_no_floats exact depth & type guards
        mod.validate_json_tree_no_floats({"a": [1, "s", True, None]}, max_depth=2)
        mod.validate_json_tree_no_floats(0, max_depth=0)
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_json_tree_no_floats([1], max_depth=0)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_json_tree_no_floats({"f": 0.25})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

    def test_03_e1_fangcheng_and_guards(self) -> None:
        e1 = mod.certify_e1_fangcheng()
        self.assertTrue(e1["passed"])
        self.assertEqual(e1["problem_1_grain"]["solution"], ["37/4", "17/4", "11/4"])
        self.assertEqual(e1["problem_1_grain"]["residuals"], ["0/1", "0/1", "0/1"])
        self.assertFalse(e1["problem_1_grain"]["has_negative_inputs"])
        self.assertEqual(e1["problem_8_signed_rods"]["solution"], ["1200/1", "500/1", "300/1"])
        self.assertEqual(e1["problem_8_signed_rods"]["residuals"], ["0/1", "0/1", "0/1"])
        self.assertTrue(e1["problem_8_signed_rods"]["has_negative_inputs"])
        self.assertTrue(e1["problem_8_signed_rods"]["has_negative_intermediate"])
        self.assertEqual(e1["problem_8_signed_rods"]["forward_elimination_divisions"], 0)
        self.assertEqual(e1["row_swap_control"]["row_swaps"], 1)
        self.assertTrue(e1["singular_refusal_verified"])

        # Boundary matrix dimension 1 and MAX_MATRIX_DIM allowed
        one = mod.fangcheng_solve_z([[5]], [10])
        self.assertEqual(one["solution"], ["2/1"])
        eye_max = [[1 if i == j else 0 for j in range(mod.MAX_MATRIX_DIM)] for i in range(mod.MAX_MATRIX_DIM)]
        sol_max = mod.fangcheng_solve_z(eye_max, [1] * mod.MAX_MATRIX_DIM)
        self.assertTrue(sol_max["zero_residual"])
        self.assertEqual(sol_max["elimination_ops"], 0)

        # Negative b_vec alone sets has_negative_inputs
        neg_b = mod.fangcheng_solve_z([[2]], [-6])
        self.assertEqual(neg_b["solution"], ["-3/1"])
        self.assertTrue(neg_b["has_negative_inputs"])

        # R5 refusals (including dict inputs that would succeed without isinstance list/tuple guards!)
        bad_cases = (
            ({0: [1]}, [1]),
            ([[1]], {0: 1}),
            ([], []),
            ([[1] * (mod.MAX_MATRIX_DIM + 1)] * (mod.MAX_MATRIX_DIM + 1), [1] * (mod.MAX_MATRIX_DIM + 1)),
            ([[1, 0], [0, 1]], [1]),
            ([{0: 1}], [1]),
            ([[1, 2]], [3]),
        )
        for a_bad, b_bad in bad_cases:
            with self.assertRaises(mod.S144Error) as cm:
                mod.fangcheng_solve_z(a_bad, b_bad)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MATRIX")

        with self.assertRaises(mod.S144Error) as cm:
            mod.fangcheng_solve_z([[0, 0], [0, 1]], [1, 1])
        self.assertEqual(cm.exception.code, "SINGULAR_SYSTEM")

    def test_04_e2_dayan_maya_crt_and_guards(self) -> None:
        e2 = mod.certify_e2_dayan_maya_crt()
        self.assertTrue(e2["passed"])
        self.assertEqual(e2["sunzi_coprime_baseline"]["solution"], 23)
        self.assertEqual(e2["sunzi_coprime_baseline"]["lcm_modulus"], 105)
        self.assertEqual(e2["qin_dayan_noncoprime_four_moduli"]["solution"], 353)
        self.assertEqual(e2["qin_dayan_noncoprime_four_moduli"]["lcm_modulus"], 360)
        self.assertEqual(e2["qin_dayan_noncoprime_granary"]["solution"], 24600)
        self.assertEqual(e2["qin_dayan_noncoprime_granary"]["lcm_modulus"], 246510)
        maya = e2["maya_dresden_multiclock"]
        self.assertEqual(maya["venus_haab_lcm"], 2920)
        self.assertEqual(maya["calendar_round_lcm"], 18980)
        self.assertEqual(maya["grand_sync_lcm"], 37960)
        self.assertEqual(maya["phase_space_compression_ratio"], 1460)
        self.assertEqual(maya["reachable_date_witness"]["solution"], 12345)
        self.assertTrue(maya["forbidden_triple_rejected"])

        # Single congruence, negative remainder, and _verify_crt_witness both-arm coverage
        self.assertEqual(mod.dayan_crt_solve([(-1, 7)]), (6, 7))
        self.assertTrue(mod._verify_crt_witness([(2, 3), (3, 5)], 8, 15)["matched_expected"])
        self.assertFalse(mod._verify_crt_witness([(2, 3), (3, 5)], 7, 15)["matched_expected"])
        self.assertFalse(mod._verify_crt_witness([(2, 3), (3, 5)], 8, 30)["matched_expected"])

        # R5 refusals (including dict {0: (1, 3)} that would succeed without isinstance guard!)
        for bad in ({0: (1, 3)}, [], ["not_pair"], [(1,)], [(1, 2, 3)], [(1, 3), "bad_second"], [(1, 3), (2,)]):
            with self.assertRaises(mod.S144Error) as cm:
                mod.dayan_crt_solve(bad)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_CONGRUENCES")
        with self.assertRaises(mod.S144Error) as cm:
            mod.dayan_crt_solve([(1, 4), (2, 6)])
        self.assertEqual(cm.exception.code, "INCOMPATIBLE_CONGRUENCES")

    def test_05_e3_zu_chongzhi_pi_and_guards(self) -> None:
        e3 = mod.certify_e3_zu_chongzhi_pi()
        self.assertTrue(e3["passed"])
        self.assertEqual(e3["shared_cf_prefix"], [3, 7, 15, 1, 292])
        self.assertEqual(e3["convergents"], ["3/1", "22/7", "333/106", "355/113", "103993/33102"])
        self.assertTrue(e3["beats_all_other_fractions_up_to_16603"])
        self.assertEqual(e3["denominators_checked"], 16603)
        self.assertEqual(e3["closest_runner_up"], "51808/16491")
        self.assertEqual(e3["first_beater_fraction"], "52163/16604")
        self.assertTrue(e3["first_beater_strictly_better"])
        self.assertEqual(e3["improvement_vs_22_7_floor"], 4740)
        self.assertEqual(e3["improvement_vs_liu_hui_3927_1250_floor"], 27)
        self.assertTrue(e3["hurwitz_292_bound_ok"])
        self.assertTrue(e3["seked_44_7_equals_2_times_22_7"])

        # Confirm max_q=16604 catches 52163/16604 beating 355/113!
        e3_beaten = mod.certify_e3_zu_chongzhi_pi(max_q=16604)
        self.assertFalse(e3_beaten["beats_all_other_fractions_up_to_16603"])
        self.assertFalse(e3_beaten["passed"])

        # Continued fraction terminating early (den == 0 branch) & max_terms truncation branch
        self.assertEqual(mod.continued_fraction_prefix(Fraction(355, 113), 10), [3, 7, 16])
        self.assertEqual(mod.continued_fraction_prefix(Fraction(355, 113), 2), [3, 7])
        self.assertEqual(mod.convergents_from_cf([-1, 2]), [Fraction(-1, 1), Fraction(-1, 2)])

        # interval_abs_error_bounds all 3 branches (< lo, > hi, inside [lo, hi]) + boundary equality lo == hi
        self.assertEqual(mod.interval_abs_error_bounds(Fraction(1, 1), Fraction(2, 1), Fraction(4, 1)), (Fraction(1, 1), Fraction(3, 1)))
        self.assertEqual(mod.interval_abs_error_bounds(Fraction(5, 1), Fraction(2, 1), Fraction(4, 1)), (Fraction(1, 1), Fraction(3, 1)))
        self.assertEqual(mod.interval_abs_error_bounds(Fraction(2, 1), Fraction(2, 1), Fraction(4, 1)), (Fraction(0, 1), Fraction(2, 1)))
        self.assertEqual(mod.interval_abs_error_bounds(Fraction(4, 1), Fraction(2, 1), Fraction(4, 1)), (Fraction(0, 1), Fraction(2, 1)))
        self.assertEqual(mod.interval_abs_error_bounds(Fraction(3, 1), Fraction(3, 1), Fraction(3, 1)), (Fraction(0, 1), Fraction(0, 1)))

        # R5 refusals
        for bad_cf in ("not_seq", [], [3, 0], [3, -1]):
            with self.assertRaises(mod.S144Error) as cm:
                mod.convergents_from_cf(bad_cf)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_CF")
        with self.assertRaises(mod.S144Error) as cm:
            mod.interval_abs_error_bounds(Fraction(3, 1), Fraction(4, 1), Fraction(2, 1))
        self.assertEqual(cm.exception.code, "BAD_INTERVAL")

        # Hit p_scaled inside [q_lo, q_hi] branch by mocking PI_LO_NUM / PI_HI_NUM wide
        with mock.patch.object(mod, "PI_LO_NUM", 310 * 10**15), mock.patch.object(mod, "PI_HI_NUM", 320 * 10**15):
            res_wide = mod.certify_e3_zu_chongzhi_pi(max_q=10)
            self.assertFalse(res_wide["beats_all_other_fractions_up_to_16603"])

    def test_06_e4_dougong_hysteresis_and_guards(self) -> None:
        e4 = mod.certify_e4_dougong_hysteresis()
        self.assertTrue(e4["passed"])
        self.assertTrue(e4["dougong_coulomb_eta_4_3"]["in_15_to_30_pct_band"])
        self.assertTrue(e4["dougong_coulomb_eta_3_2"]["in_15_to_30_pct_band"])
        self.assertTrue(e4["dougong_coulomb_eta_5_3"]["in_15_to_30_pct_band"])
        self.assertTrue(e4["dougong_hardened_alpha_1_10_eta_2"]["in_15_to_30_pct_band"])
        self.assertEqual(e4["conservative_elastic_limit"]["e_diss_shoelace"], "0/1")
        self.assertFalse(e4["conservative_elastic_limit"]["in_15_to_30_pct_band"])
        self.assertEqual(e4["rat_ncap_s127_elastic_cycle_dw"], "0/1")
        self.assertEqual(e4["machu_picchu_housner_rocking"]["restitution_r"], "289/400")
        self.assertEqual(e4["machu_picchu_housner_rocking"]["impact_energy_loss_fraction"], "111/400")

        # High ductility eta=2, alpha=0 -> zeta ~ 31.83% (> 30% upper bound -> tests both BoolOp arms of band check!)
        high_eta = mod.dougong_hysteresis_cycle(Fraction(10, 1), Fraction(1, 1), Fraction(2, 1), Fraction(0, 1))
        self.assertFalse(high_eta["in_15_to_30_pct_band"])
        self.assertEqual(high_eta["area_residual"], "0/1")

        # Shoelace triangle exact area
        tri = ((Fraction(0, 1), Fraction(0, 1)), (Fraction(4, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(3, 1)))
        self.assertEqual(mod.shoelace_polygon_area(tri), Fraction(6, 1))

        # R5 refusals
        for bad_poly in ("bad", [(Fraction(0, 1), Fraction(0, 1)), (Fraction(1, 1), Fraction(1, 1))]):
            with self.assertRaises(mod.S144Error) as cm:
                mod.shoelace_polygon_area(bad_poly)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_POLY")
        with self.assertRaises(mod.S144Error) as cm:
            mod.dougong_hysteresis_cycle(Fraction(10, 1), Fraction(2, 1), Fraction(2, 1))
        self.assertEqual(cm.exception.code, "NO_SLIP")
        for bad_alpha in (Fraction(-1, 10), Fraction(11, 10)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.dougong_hysteresis_cycle(Fraction(10, 1), Fraction(1, 1), Fraction(2, 1), bad_alpha)
            self.assertEqual(cm.exception.code, "BAD_ALPHA")
        for bad_b, bad_h in ((Fraction(1, 1), Fraction(1, 1)), (Fraction(2, 1), Fraction(1, 1))):
            with self.assertRaises(mod.S144Error) as cm:
                mod.housner_rocking_restitution(bad_b, bad_h)
            self.assertEqual(cm.exception.code, "NON_SLENDER_BLOCK")

    def test_07_e5_rhind_egyptian_and_guards(self) -> None:
        e5 = mod.certify_e5_rhind_egyptian()
        self.assertTrue(e5["passed"])
        self.assertEqual(e5["table_count"], 19)
        self.assertTrue(e5["all_unit_sums_exact"])
        self.assertTrue(e5["greedy_2_over_odd_always_2_terms_proved"])
        self.assertEqual(e5["rhind_wins_max_denom_count"], 14)
        self.assertEqual(e5["rhind_ties_max_denom_count"], 4)
        self.assertEqual(e5["rhind_losses_max_denom_n"], [13])
        self.assertEqual(e5["rhind_fewer_terms_on_2_over_n_count"], 0)
        self.assertEqual(len(e5["general_fraction_fewer_terms_and_smaller_max"]), 2)
        self.assertEqual(e5["general_fraction_fewer_terms_and_smaller_max"][0]["greedy_denoms"], [5, 27, 945])
        self.assertEqual(e5["general_fraction_fewer_terms_and_smaller_max"][1]["greedy_denoms"], [5, 29, 1233, 3039345])

        # R5 refusals
        for bad_n, bad_d in ((2, 2), (3, 2)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.greedy_egyptian_fraction(bad_n, bad_d)
            self.assertEqual(cm.exception.code, "NOT_PROPER_FRAC")
        for bad_denoms in ("bad", []):
            with self.assertRaises(mod.S144Error) as cm:
                mod.verify_unit_fraction_sum(Fraction(1, 2), bad_denoms)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_UNIT_FRACS")
        for bad_order in ((4, 4), (6, 3)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.verify_unit_fraction_sum(Fraction(1, 2), bad_order)
            self.assertEqual(cm.exception.code, "NON_INCREASING_DENOMS")
        self.assertFalse(mod.verify_unit_fraction_sum(Fraction(1, 2), (3, 4)))

        # Monkeypatch corrupt RHIND_2_OVER_N to verify failure branches in certify_e5
        corrupt_table = ((5, (3, 16)),) + mod.RHIND_2_OVER_N[1:]
        with mock.patch.object(mod, "RHIND_2_OVER_N", corrupt_table):
            bad_e5 = mod.certify_e5_rhind_egyptian()
            self.assertFalse(bad_e5["all_unit_sums_exact"])
            self.assertFalse(bad_e5["passed"])
        # Mock greedy_egyptian_fraction to trigger fewer-terms & lemma failure branches
        with mock.patch.object(mod, "greedy_egyptian_fraction", return_value=(3, 16, 240)):
            bad_g = mod.certify_e5_rhind_egyptian()
            self.assertFalse(bad_g["greedy_2_over_odd_always_2_terms_proved"])
            self.assertGreater(bad_g["rhind_fewer_terms_on_2_over_n_count"], 0)
            self.assertFalse(bad_g["passed"])

    def test_08_e6_moscow_seked_and_guards(self) -> None:
        e6 = mod.certify_e6_moscow_seked()
        self.assertTrue(e6["passed"])
        self.assertEqual(e6["moscow_problem_14"]["v_prism"], "24/1")
        self.assertEqual(e6["moscow_problem_14"]["v_wedges"], "24/1")
        self.assertEqual(e6["moscow_problem_14"]["v_corners"], "8/1")
        self.assertEqual(e6["moscow_problem_14"]["v_moscow"], "56/1")
        self.assertEqual(e6["moscow_problem_14"]["residual"], "0/1")
        self.assertEqual(e6["great_pyramid_seked_5_5"]["slope_rise_over_run"], "14/11")
        self.assertEqual(e6["great_pyramid_seked_5_5"]["perimeter_to_height"], "44/7")
        self.assertEqual(e6["great_pyramid_seked_5_5"]["overturning_margin_g"], "22/7")
        self.assertTrue(e6["monotonic_overturning_ladder_verified"])

        # R5 refusals for both BoolOp arms of 0 <= b <= a
        for bad_b in (Fraction(-1, 1), Fraction(5, 1)):
            with self.assertRaises(mod.S144Error) as cm:
                mod.moscow_frustum_dissection(Fraction(6, 1), Fraction(4, 1), bad_b)
            self.assertEqual(cm.exception.code, "BAD_FRUSTUM_BASES")

    def test_09_certificate_tamper_refusal_and_cli(self) -> None:
        cert = mod.build_certificate()
        mod.validate_certificate_payload(cert)
        self.assertTrue(cert["all_passed"])
        self.assertEqual(len(cert["certificate_sha256"]), 64)

        # Non-dict cert
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_TYPE")

        # Key tamper
        bad_keys = copy.deepcopy(cert)
        bad_keys["extra"] = 1
        with self.assertRaises(mod.S144Error) as cm:
            mod.validate_certificate_payload(bad_keys)
        self.assertEqual(cm.exception.code, "BAD_CERT_KEYS")

        # Schema, prereg, zero_floats, all_passed tampers
        for field, val, code in (
            ("schema", "wrong", "BAD_SCHEMA"),
            ("prereg_w18_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("all_passed", False, "GATES_NOT_ALL_PASSED"),
        ):
            t = copy.deepcopy(cert)
            t[field] = val
            with self.assertRaises(mod.S144Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, code)

        # Sub-gate tamper (non-dict and passed=False -> both BoolOp arms)
        for bad_sub in ("not_dict", {"passed": False}):
            t = copy.deepcopy(cert)
            t["e1_fangcheng"] = bad_sub
            with self.assertRaises(mod.S144Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "GATE_FAILED")

        # payload_sha256 tamper (non-str and wrong digest -> both BoolOp arms)
        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["payload_sha256"] = bad_sha
            with self.assertRaises(mod.S144Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "PAYLOAD_SHA_MISMATCH")

        # certificate_sha256 tamper (non-str and wrong digest -> both BoolOp arms)
        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["certificate_sha256"] = bad_sha
            with self.assertRaises(mod.S144Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "CERT_SHA_MISMATCH")

        # Build-time monkeypatch refusal when any sub-gate fails
        with mock.patch.object(mod, "certify_e1_fangcheng", return_value={"passed": False}):
            with self.assertRaises(mod.S144Error) as cm:
                mod.build_certificate()
            self.assertEqual(cm.exception.code, "GATES_NOT_ALL_PASSED")

        # CLI standalone, write, check, and live recompute mismatch + unreadable file
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "cert.json"
            buf = io.StringIO()
            with mock.patch("sys.stdout", buf):
                rc = mod.main(["--standalone"])
            self.assertEqual(rc, 0)
            standalone_obj = json.loads(buf.getvalue())
            self.assertEqual(standalone_obj["certificate_sha256"], cert["certificate_sha256"])

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                rc_w = mod.main(["--write", str(out_path)])
            self.assertEqual(rc_w, 0)
            self.assertEqual(json.loads(buf_w.getvalue())["status"], "WRITTEN")

            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                rc_c = mod.main(["--check", str(out_path)])
            self.assertEqual(rc_c, 0)
            self.assertEqual(json.loads(buf_c.getvalue())["status"], "PASS")

            # Live recompute mismatch: valid self-consistent hashes, but mutated inner content
            forged = copy.deepcopy(cert)
            forged["e1_fangcheng"]["singular_refusal_verified"] = False
            payload = {k: v for k, v in forged.items() if k not in ("payload_sha256", "certificate_sha256")}
            forged["payload_sha256"] = hashlib.sha256(mod._canonical_json_bytes(payload)).hexdigest()
            body = {k: v for k, v in forged.items() if k != "certificate_sha256"}
            forged["certificate_sha256"] = hashlib.sha256(mod._canonical_json_bytes(body)).hexdigest()
            forged_path = Path(tmp) / "forged.json"
            forged_path.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(mod.S144Error) as cm:
                mod.check_certificate_file(forged_path)
            self.assertEqual(cm.exception.code, "LIVE_RECOMPUTE_MISMATCH")

            # Unreadable / missing file via CLI returns exit code 2
            err_buf = io.StringIO()
            with mock.patch("sys.stderr", err_buf):
                rc_err = mod.main(["--check", str(Path(tmp) / "missing.json")])
            self.assertEqual(rc_err, 2)
            self.assertIn("READ_OR_JSON_ERR", err_buf.getvalue())


if __name__ == "__main__":
    unittest.main()
