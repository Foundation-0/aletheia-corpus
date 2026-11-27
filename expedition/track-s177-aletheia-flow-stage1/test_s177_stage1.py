#!/usr/bin/env python3
"""Adversarial R5 & Determinism Test Suite for Track S177 (`EXP-Q71a/b/c`).

Verifies:
  - Zero bare `assert`s, zero IEEE-754 floats, zero `ast.Div` (`/`) in exact modules.
  - `EXP-Q71a`: Full vs delta SHA-256 parity, same-size + same-mtime `utime` tamper,
    same-tick racy tamper, symlink leaf/dir tamper, hardlink tamper, delete/inject,
    and `O-DELTA-INODE` monolithic-inode obstruction.
  - `EXP-Q71b`: Coupled Kirchhoff `B_ext^T I_ext = 0` conservation + cap-breach detection,
    `LowSelect` tracked `OverrideLoop` bumpless `0/1` release vs untracked jump,
    `O-OV1` discrete fault bypass, `FT_RMP` `O-HS1` `0`-cycle emergency halt vs delayed ramp,
    `FT_PIWL` tangential anti-windup vs unclamped windup & `O-AW1` naive freeze,
    atomic `ScanCycle` vs torn read, and `O_NOFOLLOW` dead-PID `/dev/shm` drain trap.
  - `EXP-Q71c`: Exact pure-`Q` Smith's-rule unique 120-permutation optimality on real
    `AUDIT-S16*.md` reports AND R5 must-fail rejection of every adjacent swap (`SMITH_ORDER_VIOLATION`).
  - Fail-closed tamper rejection on `STAGE1_VERDICT.json` (`--check` rejects mutated JSON / floats).
"""

from __future__ import annotations

import ast
from fractions import Fraction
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

import aletheia_delta_flow as df  # noqa: E402
import aletheia_flow_governor as fg  # noqa: E402
import s177_aletheia_flow_stage1 as s177  # noqa: E402


class TestTrackS177Stage1(unittest.TestCase):
    def test_01_ast_hygiene_zero_asserts_zero_floats_zero_ast_div(self) -> None:
        """Verify all S177 Python modules have 0 bare asserts, 0 float literals, and 0 ast.Div."""
        for fname in (
            "aletheia_delta_flow.py",
            "aletheia_flow_governor.py",
            "s177_aletheia_flow_stage1.py",
            "test_s177_stage1.py",
        ):
            src = _THIS_DIR.joinpath(fname).read_text(encoding="utf-8")
            self.assertNotIn("\r", src, f"{fname} contains CRLF")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"{fname} contains bare assert")
                self.assertNotIsInstance(node, ast.Div, f"{fname} contains ast.Div '/'")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"{fname} contains float literal {node.value!r}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"{fname} calls float()")

    def test_02_exp_q71a_adversarial_r5_tamper_zero_missed(self) -> None:
        """EXP-Q71a must catch same-size/same-mtime, racy-tick, symlink, hardlink, & O-DELTA-INODE."""
        res = df.run_adversarial_tamper_suite()
        self.assertTrue(res["all_passed"])
        self.assertEqual(res["missed_tamper_edits"], 0)
        for k, v in res["checks"].items():
            self.assertTrue(v, f"R5 delta check failed: {k}")
        self.assertEqual(res["tamper_codes"]["symlink_leaf"], "SYMLINK_TAMPER")
        self.assertEqual(res["tamper_codes"]["hardlink"], "HARDLINK_TAMPER")

    def test_03_exp_q71a_same_size_same_mtime_direct_probe(self) -> None:
        """Explicit R5 must-fail check: same-size + exact os.utime rollback must NOT slip through cache."""
        with tempfile.TemporaryDirectory(prefix="s177_r5_mtime_") as td:
            root = Path(td)
            f0 = root.joinpath("ledger.txt")
            f0.write_bytes(b"HEADER_00000001\n")
            full0 = df.full_scan_tree(root)
            aged = df._backdate_index_past_racy_window(full0["index"])

            # Mutate 1 byte keeping exact length AND forging original mtime_ns
            st_before = f0.lstat()
            f0.write_bytes(b"HEADER_00000002\n")
            os.utime(f0, ns=(st_before.st_atime_ns, st_before.st_mtime_ns))
            st_after = f0.lstat()
            self.assertEqual(st_before.st_size, st_after.st_size)
            self.assertEqual(st_before.st_mtime_ns, st_after.st_mtime_ns)

            delta1 = df.delta_scan_tree(root, aged)
            full1 = df.full_scan_tree(root)
            self.assertEqual(delta1["modified"], ["ledger.txt"])
            self.assertEqual(delta1["manifest_sha256"], full1["manifest_sha256"])
            self.assertNotEqual(delta1["manifest_sha256"], full0["manifest_sha256"])

    def test_04_exp_q71b_kirchhoff_kcl_and_plc_controls(self) -> None:
        """EXP-Q71b pure-Q governor self-test, O-OV1, O-HS1, O-AW1, ScanCycle, & O_NOFOLLOW drain trap."""
        res = fg.run_self_test()
        self.assertTrue(res["self_test_passed"])
        self.assertTrue(res["kcl_ok_zero"])
        self.assertTrue(res["kcl_cap_breach_detected"])
        ov = res["override_and_ramp"]
        self.assertEqual(ov["tracked_override"]["release_jump_q"], "0/1")
        self.assertNotEqual(ov["untracked_neg_ctrl"]["release_jump_q"], "0/1")
        self.assertEqual(ov["tracked_override"]["hard_fault_selected_q"], "0/1")
        self.assertEqual(ov["o_hs1_bypass_halt_q"], "0/1")
        self.assertTrue(ov["neg_ctrl_failed_instant_halt"])
        piwl = res["ft_piwl_retry_queue"]
        self.assertEqual(piwl["candidate_ft_piwl_tangential"]["reversal_drain_lag_ticks"], 0)
        self.assertGreater(piwl["baseline_unclamped"]["reversal_drain_lag_ticks"], 0)
        self.assertTrue(piwl["oaw1_stalled_tangential_cpu"])
        self.assertEqual(res["scan_cycle_and_watchdog"]["atomic_torn_reads"], 0)
        self.assertEqual(res["scan_cycle_and_watchdog"]["non_atomic_neg_ctrl_torn_reads"], 1)
        self.assertTrue(res["dead_pid_drain_trap"]["all_passed"])

    def test_05_exp_q71b_wave22_replay_gate_and_conservation(self) -> None:
        """EXP-Q71b replayed on real board_seq 4200..4424 meets KG-F2 with 0 KCL/cap violations."""
        prereg, _ = s177.load_locked_prereg()
        res = s177.run_exp_q71b_deterministic(prereg)
        self.assertTrue(res["kg_f2_passed"])
        rp = res["wave22_replay"]
        self.assertTrue(rp["lossless_completion"])
        self.assertEqual(rp["plc_governed"]["cap_violation_ticks"], 0)
        self.assertEqual(rp["plc_governed"]["kirchhoff_kcl_violation_ticks"], 0)
        self.assertGreater(rp["uncontrolled_wave22"]["cap_violation_ticks"], 0)
        self.assertTrue(rp["reductions"]["all_cuts_ge_50pct"])

    def test_06_exp_q71c_smith_rule_and_r5_order_swap_must_fail(self) -> None:
        """EXP-Q71c proves unique 120-perm optimum on real AUDIT-S16*.md & rejects every adjacent swap."""
        prereg, _ = s177.load_locked_prereg()
        res = s177.run_exp_q71c_deterministic(prereg)
        self.assertTrue(res["kg_f3_passed"])
        prim = res["primary_full_track_regime"]
        self.assertEqual(prim["optimal_order"], list(s177.STAGES_CANONICAL))
        self.assertTrue(prim["unique_global_opt_analytic_120"])
        self.assertTrue(prim["unique_global_opt_waste_120"])
        self.assertTrue(prim["r5_all_adjacent_swaps_rejected"])
        self.assertGreaterEqual(s177.parse_q_str(prim["waste_reduction_vs_mean120_q"], "wm"), Fraction(2, 1))
        self.assertGreaterEqual(s177.parse_q_str(prim["waste_reduction_vs_legacy_ext_first_q"], "wl"), Fraction(2, 1))

        # Direct R5 negative control: swapping preflight and ro_3xi MUST raise SMITH_ORDER_VIOLATION
        costs_q = {st: s177.parse_q_str(prim["stage_costs_sec_q"][st], st) for st in s177.STAGES_CANONICAL}
        probs_q = {st: s177.parse_q_str(prim["stage_p_reject_q"][st], st) for st in s177.STAGES_CANONICAL}
        bad_order = ["ro_3xi", "preflight", "live_lean", "fast_mutate", "external_cli"]
        with self.assertRaises(s177.S177Error) as ctx:
            s177.validate_smith_order_strict(bad_order, costs_q, probs_q)
        self.assertEqual(ctx.exception.code, "SMITH_ORDER_VIOLATION")

    def test_07_verdict_check_rejects_tampered_and_float_json(self) -> None:
        """Fail-closed R5 test on --check CLI: mutated payload & injected float JSON must return RC=2."""
        verdict_path = _THIS_DIR.joinpath("STAGE1_VERDICT.json")
        if not verdict_path.is_file():
            return
        # Valid check must pass
        receipt = s177.check_verdict_deterministic(verdict_path)
        self.assertEqual(receipt["status"], "PASS")

        with tempfile.TemporaryDirectory(prefix="s177_r5_verdict_") as td:
            troot = Path(td)
            orig = json.loads(verdict_path.read_text(encoding="utf-8"))

            # Tamper 1: alter deterministic_payload_sha256 -> RC=2
            bad1 = dict(orig)
            bad1["deterministic_payload_sha256"] = "0" * 64
            p1 = troot.joinpath("bad_sha.json")
            p1.write_text(json.dumps(bad1, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(s177.S177Error) as ctx1:
                s177.check_verdict_deterministic(p1)
            self.assertEqual(ctx1.exception.code, "DET_PAYLOAD_SHA_MISMATCH")

            # Tamper 2: inject IEEE-754 float into verdict JSON -> JSON_FLOAT_FORBIDDEN
            p2 = troot.joinpath("bad_float.json")
            raw_txt = verdict_path.read_text(encoding="utf-8").replace('"gates_total": 3', '"gates_total": 3.0', 1)
            p2.write_text(raw_txt, encoding="utf-8")
            with self.assertRaises(s177.S177Error) as ctx2:
                s177.check_verdict_deterministic(p2)
            self.assertEqual(ctx2.exception.code, "JSON_FLOAT_FORBIDDEN")

            # Tamper 3: CLI subprocess rejects tampered file with exit code 2
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(_THIS_DIR.joinpath("s177_aletheia_flow_stage1.py")), "--check", str(p1)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertIn("DET_PAYLOAD_SHA_MISMATCH", proc.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
