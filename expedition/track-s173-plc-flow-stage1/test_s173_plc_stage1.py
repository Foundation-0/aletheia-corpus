#!/usr/bin/env python3
"""Track S173 Stage-1 Test Suite (`EXP-Q64a`, `EXP-Q64b`, AST Zero-Float & R4/R5 Fail-Closed).

Pure Python 3 stdlib unittest suite with ZERO bare asserts, ZERO float literals,
ZERO float() calls, ZERO ast.Div (/), ZERO unseeded RNG, and 3x -I bit-identical parity.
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

import s173_plc_flow_stage1 as s173  # noqa: E402


class TestTrackS173Stage1(unittest.TestCase):
    """Comprehensive Stage-1 PLC Flow-Control Kill-Gate & AST Hygiene Tests."""

    def test_01_ast_zero_float_zero_div_zero_assert_zero_unseeded_rng(self) -> None:
        forbidden_imports = {"math", "cmath", "numpy", "scipy", "torch", "statistics"}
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
                        self.assertNotIn(alias.name.split(".")[0], forbidden_imports)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], forbidden_imports)
                elif isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name):
                        self.assertNotEqual(node.func.id, "float")
                    elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                        if node.func.value.id == "random":
                            self.assertEqual(node.func.attr, "Random", "only random.Random(seed) allowed")

    def test_02_cpu_precheck_and_fail_closed_guards(self) -> None:
        pre = s173.run_cpu_math_vs_impl_precheck()
        self.assertTrue(pre["passed"])
        self.assertTrue(pre["within_200ms_budget"])

        with self.assertRaises(s173.S173Error):
            s173.require_int(True, "bool_as_int")
        with self.assertRaises(s173.S173Error):
            s173.q_div(Fraction(1, 1), Fraction(0, 1))
        with self.assertRaises(s173.S173Error):
            s173.parse_q_str("1/0", "zero_den")
        with self.assertRaises(s173.S173Error):
            s173.parse_q_str("1.25", "float_str")
        with self.assertRaises(s173.S173Error):
            s173.parse_json_bytes_strict(b'{"a": 1.25}\n', "float_json")
        with self.assertRaises(s173.S173Error):
            s173.parse_json_bytes_strict(b'{"a": 1, "a": 2}\n', "dup_key")
        with self.assertRaises(s173.S173Error):
            s173.parse_json_bytes_strict(b'{"a": 1}\r\n', "crlf_json")
        with self.assertRaises(s173.S173Error):
            s173.oscat_sel2_of_3_q(Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(-1, 10), Fraction(0, 1))
        with self.assertRaises(s173.S173Error):
            s173.OscatFtRampQ(kr=Fraction(0, 1), kf=Fraction(1, 1), dt=Fraction(1, 1))

        # allow_abbrev=False rejects abbreviated CLI options
        err_buf = io.StringIO()
        with contextlib.redirect_stderr(err_buf):
            rc_abbr = s173.main(["--precheck"])
        self.assertEqual(rc_abbr, 2)

    def test_03_exp_q64a_anti_windup_hyst_override(self) -> None:
        res = s173.run_exp_q64a()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")
        pin = res["pinned_s167_audit"]
        self.assertEqual(pin["qwen15b_28layer_oob_reverts"], 4413737)
        self.assertEqual(pin["qwen15b_total_a16_blocks"], 81887232)

        for key in ("b45_r2_5213", "b30_r2_651"):
            rev = res["anti_windup_boundary_reversal"][key]
            self.assertGreaterEqual(s173.parse_q_str(rev["repeated_revert_reduction_q"], key), Fraction(4, 5))
            self.assertGreater(rev["recovery_speedup_steps"], 0)
            self.assertEqual(rev["plc_piwl_tangential"]["final_syndrome_errors"], 0)
            self.assertEqual(rev["plc_piwl_tangential"]["final_oob_groups"], 0)

            obl = res["anti_windup_oblique_tangential_o_aw1"][key]
            self.assertTrue(obl["piwl_beats_naive_zero_loss"])
            self.assertTrue(obl["piwl_beats_s167_loss"])
            self.assertEqual(obl["plc_piwl_tangential"]["syndrome_errors"], 0)

            s7 = res["anti_windup_7seed_s167_stress"][key]
            self.assertGreaterEqual(s173.parse_q_str(s7["repeated_revert_reduction_q"], key), Fraction(4, 5))
            self.assertTrue(s7["objective_preserved_or_improved"])

        hyst = res["hyst_and_pump_dwell"]
        self.assertGreaterEqual(s173.parse_q_str(hyst["exp_q61b_draft_k"]["chatter_reduction_q"], "hq"), Fraction(3, 4))
        self.assertGreaterEqual(s173.parse_q_str(hyst["moe_routing"]["chatter_reduction_q"], "hm"), Fraction(3, 4))
        self.assertTrue(hyst["o_hs1_emergency_bypass"]["immediate_zero_cycle_trip_off"])
        self.assertTrue(res["override_loop_exp_q62a"]["takeover_spike_eliminated"])

    def test_04_exp_q64b_scan_cycle_auctioneer_ramp_tmr(self) -> None:
        res = s173.run_exp_q64b()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")

        sc = res["scan_cycle_and_watchdog"]
        self.assertEqual(sc["atomic_read_compute_commit_torn_reads"], 0)
        self.assertEqual(sc["non_atomic_mid_scan_torn_reads"], 1)
        self.assertTrue(sc["watchdog_safehalt_triggered"])

        auct = res["tracked_auctioneer_30khz"]
        self.assertTrue(auct["zero_safety_violations"])
        self.assertTrue(auct["bumpless_release_le_1_unit"])
        self.assertTrue(auct["strictly_beats_untracked_overshoot"])
        self.assertTrue(auct["o_ov1_discrete_ded_rollback_verified"])

        rmp = res["ft_rmp_fanout_and_bypass"]
        self.assertTrue(rmp["k6_fanout"]["unramped_trips_vmin"])
        self.assertTrue(rmp["k6_fanout"]["ramped_stays_within_margin"])
        self.assertTrue(rmp["k16_fanout"]["unramped_trips_vmin"])
        self.assertTrue(rmp["k16_fanout"]["ramped_stays_within_margin"])
        self.assertTrue(rmp["rmp_next_lockout_tl2"]["lockout_held_two_ticks"])
        self.assertTrue(rmp["ded_emergency_bypass_o_hs1"]["zero_cycle_fault_halt"])

        tmr = res["sel2_of_3_and_sop21_rollback"]
        self.assertTrue(tmr["all_single_faults_isolated"])
        self.assertTrue(tmr["three_way_fails_closed_w4"])
        self.assertTrue(tmr["monoculture_breaks_tmr_detected"])
        self.assertTrue(tmr["sop21_beremiz_atomic_swap"]["good_swap_committed"])
        self.assertTrue(tmr["sop21_beremiz_atomic_swap"]["bad_swap_rolled_back"])

        s115 = res["pinned_s115_telemetry_replay"]
        self.assertEqual(s115["arms_replayed"], 36)
        self.assertTrue(s115["strictly_below_110w_cliff"])
        self.assertTrue(s115["h15b_within_1_6_bw_limit"])

    def test_05_verdict_file_check_tamper_symlink_and_3x_isolated_parity(self) -> None:
        verdict_path = _THIS_DIR.joinpath("STAGE1_VERDICT.json")
        if verdict_path.is_file():
            out_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf):
                rc_ok = s173.main(["--check", str(verdict_path)])
            self.assertEqual(rc_ok, 0)
            raw = verdict_path.read_bytes()
            doc = s173.parse_json_bytes_strict(raw, "verdict_check")
            s173.validate_verdict_doc(doc)

            with tempfile.TemporaryDirectory() as tmpd:
                tmp_root = Path(tmpd)
                bad_p = tmp_root.joinpath("bad_verdict.json")
                tampered = dict(doc)
                tampered["seed"] = 999
                bad_p.write_bytes(s173.pretty_json_bytes(tampered))
                err_buf = io.StringIO()
                with contextlib.redirect_stderr(err_buf):
                    rc_bad = s173.main(["--check", str(bad_p)])
                self.assertEqual(rc_bad, 2)

                # Symlink target must fail closed
                sym_p = tmp_root.joinpath("sym_verdict.json")
                sym_p.symlink_to(verdict_path)
                err_buf2 = io.StringIO()
                with contextlib.redirect_stderr(err_buf2):
                    rc_sym = s173.main(["--check", str(sym_p)])
                self.assertEqual(rc_sym, 2)

        script = str(_THIS_DIR.joinpath("s173_plc_flow_stage1.py"))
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
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS173Stage1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    sys.stdout.write(json.dumps({"status": "OK", "tests_run": result.testsRun}, sort_keys=True) + "\n")
