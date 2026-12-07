#!/usr/bin/env python3
"""Track S170 Stage-1 Test Suite (R4/R5, AST Zero-Float & Fail-Closed Suite).

Pure Python 3 stdlib unittest suite with ZERO bare asserts, ZERO float literals,
ZERO ast.Div (/), ZERO unseeded RNG, and bit-identical 3x -I verification.
"""

from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import s170_pilot_valve_stage1 as s170  # noqa: E402


class TestTrackS170Stage1(unittest.TestCase):
    """Comprehensive Stage-1 Rapid Kill-Gate & AST Hygiene Tests."""

    def test_01_ast_zero_float_zero_assert_zero_unseeded_rng(self) -> None:
        forbidden_imports = {"math", "cmath", "decimal", "numpy", "scipy", "torch", "statistics"}
        # decimal.Decimal is allowed strictly for exact lossless Decimal->Fraction JSON parsing in s170_pilot_valve_stage1
        allowed_decimal = {"decimal"}
        py_files = sorted(_THIS_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {py_path.name}:{getattr(node, 'lineno', 0)}")
                self.assertNotIsInstance(node, ast.Div, f"ast.Div (/) in {py_path.name}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    self.assertNotEqual(type(node.value), float, f"float literal in {py_path.name}:{node.lineno}")
                elif isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name not in allowed_decimal:
                            self.assertNotIn(alias.name.split(".")[0], forbidden_imports)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    mod_top = node.module.split(".")[0]
                    if mod_top not in allowed_decimal:
                        self.assertNotIn(mod_top, forbidden_imports)
                elif isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name):
                        self.assertNotEqual(node.func.id, "float")
                    elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                        if node.func.value.id == "random":
                            self.assertEqual(node.func.attr, "Random", "only random.Random(seed) allowed")

    def test_02_cpu_precheck_and_fail_closed_guards(self) -> None:
        pre = s170.run_cpu_math_vs_impl_precheck()
        self.assertTrue(pre["passed"])
        self.assertTrue(pre["within_200ms_budget"])

        with self.assertRaises(s170.S170Error):
            s170.require_int(True, "bool_as_int")
        with self.assertRaises(s170.S170Error):
            s170.q_div(Fraction(1, 1), Fraction(0, 1))
        with self.assertRaises(s170.S170Error):
            s170.parse_q_str("1/0", "zero_den")
        with self.assertRaises(s170.S170Error):
            s170.parse_q_str("1.5", "float_str")
        with self.assertRaises(s170.S170Error):
            s170.solve_coupled_pilot_valve_fanout(0)
        with self.assertRaises(s170.S170Error):
            s170.parse_json_bytes_strict(b'{"a": 1.25}\n', "float_json")
        with self.assertRaises(s170.S170Error):
            s170.parse_json_bytes_strict(b'{"a": 1, "a": 2}\n', "dup_key")
        with self.assertRaises(s170.S170Error):
            s170.parse_json_bytes_strict(b'{"a": 1}\r\n', "crlf_json")
        with self.assertRaises(s170.S170Error):
            s170.mat_solve_q([[Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(1, 1)]], [Fraction(1, 1), Fraction(1, 1)])

        # allow_abbrev=False rejects abbreviated CLI option
        err_buf = io.StringIO()
        with contextlib.redirect_stderr(err_buf):
            rc_abbr = s170.main(["--stand"])
        self.assertEqual(rc_abbr, 2)

    def test_03_exp_q62a_pilot_valve_kirchhoff_braess_duato(self) -> None:
        res = s170.run_exp_q62a()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")
        self.assertEqual(len(res["fanout_kirchhoff_sweep"]), 5)
        expected_p = {1: "6/7", 2: "3/4", 3: "2/3", 6: "1/2", 16: "3/11"}
        expected_surge = {1: False, 2: False, 3: False, 6: True, 16: True}
        for row in res["fanout_kirchhoff_sweep"]:
            k = row["fanout_k"]
            self.assertEqual(row["p_rail_q"], expected_p[k])
            self.assertTrue(row["b_ext_kcl_exact"])
            self.assertTrue(row["b_closed_all_zero"])
            self.assertTrue(row["tellegen_exact"])
            self.assertTrue(row["logical_subgraph_shadow_detected"])
            self.assertEqual(row["surge_trips_unbuffered_margin"], expected_surge[k])

        self.assertEqual(res["off_state_pilot_valve_control"]["i_tot_q"], "0/1")
        ops = res["wheatstone_cech_braess_duato"]
        self.assertTrue(ops["wheatstone_kcl_exact"])
        self.assertEqual(ops["wheatstone_omega_pot_q"], "0/1")
        self.assertEqual(ops["wheatstone_omega_loop_q"], "5/6")
        self.assertEqual(ops["braess_degradation_ratio_q"], "4/3")
        self.assertTrue(ops["braess_guard_blocked"])
        self.assertEqual(ops["braess_guarded_latency_q"], "3/2")
        self.assertTrue(ops["farkas_adaptive_va_has_cycle"])
        self.assertTrue(ops["duato_escape_ve_acyclic_empty_cone"])
        self.assertEqual(ops["ring_duato_ve_trapped_packets"], 0)
        self.assertEqual(res["gains_vs_open_loop_topk"]["seeded_drop_rate_reduction_q"], "1/1")
        self.assertEqual(res["gains_vs_open_loop_topk"]["real_corpus_drop_rate_reduction_q"], "1/1")
        self.assertEqual(res["gains_vs_open_loop_topk"]["real_corpus_rail_droop_reduction_q"], "1/2")

    def test_04_exp_q62b_three_timescale_and_negative_controls(self) -> None:
        res = s170.run_exp_q62b()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")
        env = res["timescale_envelope"]
        self.assertEqual(env["sep_tier1_over_tier2_q"], "256/1")
        self.assertEqual(env["sep_tier2_over_tier3_q"], "1875/16")
        self.assertEqual(env["nvml_over_razor_period_ratio_q"], "3000/1")
        self.assertEqual(env["tier1_fc_tau_q"], "1/10")

        tac = res["telegrapher_avp_and_carry_closure"]
        self.assertEqual(tac["avp_matched_gamma_q"], "0/1")
        self.assertEqual(tac["upper_nibble_lsb_only_missed"], 48)
        self.assertEqual(tac["upper_nibble_folded_parity_caught"], 48)
        self.assertEqual(tac["weft_16b_post_rollback_drift_q"], "0/1")

        dac = res["dual_axis_carry_regimes"]
        self.assertEqual(dac["beta_0_carry_last"]["max_drift_from_1_q"], "3/2")
        self.assertEqual(dac["beta_min_11_20"]["max_drift_from_1_q"], "72051579/68181865")
        self.assertTrue(dac["s164_pinned_parity_exact"])

        neg = res["negative_controls"]
        self.assertEqual(neg["chatter_40tick"]["bangbang_switches"], 39)
        self.assertEqual(neg["chatter_40tick"]["hysteresis_switches"], 0)
        self.assertEqual(neg["petra_glitch_66_72_66"]["filtered_peak_c_q"], "135/2")
        self.assertTrue(res["pinned_real_silicon_replay"]["s115_h15c_zoh_g5_rejected_all_3_seeds"])

    def test_05_exp_q62c_diodicity_float_valve_siphon(self) -> None:
        res = s170.run_exp_q62c()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")
        self.assertEqual(res["optifab_c4_upwind_skew_frob_sq_q"], "2/1")
        self.assertEqual(res["symmetric_m_matrix_skew_frob_sq_q"], "0/1")
        self.assertEqual(res["ibn_nafis_al_jazari45_reverse_leak_q"], "0/1")
        self.assertEqual(res["darcy_forchheimer_sweep"][4]["diodicity_q"], "3/1")
        for row in res["darcy_forchheimer_sweep"]:
            self.assertEqual(row["stokes_control_di_q"], "1/1")
            self.assertGreater(s170.parse_q_str(row["diodicity_q"], "di"), Fraction(1, 1))

        fv = res["float_valve_contraction"]
        self.assertEqual(fv["h_star_q"], "4/1")
        self.assertEqual(fv["lipschitz_l_q"], "1/4")
        self.assertTrue(fv["dense_grid_banach_verified"])
        self.assertEqual(fv["trace_h0_2_q"], ["2/1", "7/2", "31/8", "127/32", "511/128", "2047/512"])
        self.assertTrue(res["negative_controls"]["unregulated_drains_below_h_min"])
        self.assertTrue(res["negative_controls"]["overgain_alternating_limit_cycle"])
        self.assertEqual(res["concentric_siphon_hysteresis"]["delta_h_q"], "4/1")

    def test_06_verdict_file_check_tamper_and_3x_isolated_parity(self) -> None:
        verdict_path = _THIS_DIR.joinpath("STAGE1_VERDICT.json")
        if verdict_path.is_file():
            out_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf):
                rc_ok = s170.main(["--check", str(verdict_path)])
            self.assertEqual(rc_ok, 0)
            raw = verdict_path.read_bytes()
            doc = s170.parse_json_bytes_strict(raw, "verdict_check")
            s170.validate_verdict_doc(doc)
            # Tampered SHA must fail closed (RC=2)
            with tempfile.TemporaryDirectory() as tmpd:
                bad_p = Path(tmpd).joinpath("bad_verdict.json")
                tampered = dict(doc)
                tampered["seed"] = 999
                bad_p.write_bytes(s170.pretty_json_bytes(tampered))
                err_buf = io.StringIO()
                with contextlib.redirect_stderr(err_buf):
                    rc_bad = s170.main(["--check", str(bad_p)])
                self.assertEqual(rc_bad, 2)

        script = str(_THIS_DIR.joinpath("s170_pilot_valve_stage1.py"))
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        digests: list[str] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, script, "--precheck-only"],
                capture_output=True,
                env=env,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
            digests.append(hashlib.sha256(proc.stdout).hexdigest())
        self.assertEqual(len(set(digests)), 1)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS170Stage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    sys.stdout.write(json.dumps({"status": "OK", "tests_run": result.testsRun}, sort_keys=True) + "\n")
