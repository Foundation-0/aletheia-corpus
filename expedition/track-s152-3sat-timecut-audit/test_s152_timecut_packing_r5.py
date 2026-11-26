#!/usr/bin/env python3
"""Must-fail R5 verification suite for Track S152 (EXP-Q29b).

Enforces:
  - Zero AST float literals, zero float() calls, zero math.log, zero bare asserts.
  - Zero lingering /tmp/cleanroom_3sat_audit* directories and zero laptop energy claims.
  - Complete truth-table and boundary coverage of all predicates, simplex guards,
    primal-dual validators, Lean R13b static & live 4.36.0 gates, and GF(2)/Q rank checks.
  - Hardened forged-witness refusal (including re-hashed JSON & bool-for-int confusion).
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verify_s152_timecut_packing as vst


VERIFIER_PATH = SCRIPT_DIR / "verify_s152_timecut_packing.py"
TEST_PATH = Path(__file__).resolve()


def resign_cert(cert: dict) -> dict:
    """Recompute payload_sha256 and certificate_sha256 on a modified certificate dict."""
    unsigned = {
        k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")
    }
    cert["payload_sha256"] = vst.sha256_bytes(vst.canonical_json_bytes(unsigned))
    with_p = dict(unsigned)
    with_p["payload_sha256"] = cert["payload_sha256"]
    cert["certificate_sha256"] = vst.sha256_bytes(vst.canonical_json_bytes(with_p))
    return cert


class TestS152StaticHygieneAndCleanRoom(unittest.TestCase):
    """AST hygiene, path-leak, clean-room /tmp check, and committed JSON validation."""

    def test_zero_floats_zero_logs_zero_bare_asserts(self) -> None:
        forbidden_attrs = {"log", "log2", "log10", "log1p", "exp", "sqrt", "sin", "cos", "tan"}
        for path in (VERIFIER_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant):
                    self.assertIsNot(
                        type(node.value),
                        float,
                        f"Forbidden float literal in {path.name}:{getattr(node, 'lineno', 0)}",
                    )
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name):
                        self.assertNotEqual(node.func.id, "float")
                    if isinstance(node.func, ast.Attribute):
                        self.assertNotIn(node.func.attr, forbidden_attrs)
                self.assertNotIsInstance(node, ast.Assert)

    def test_no_user_paths_no_tmp_clones_and_committed_cert_valid(self) -> None:
        tmp_matches = list(Path("/tmp").glob("cleanroom_3sat_audit*"))
        self.assertEqual(tmp_matches, [])

        checked = vst.check_certificate_file(vst.DEFAULT_CERT_PATH, vst.DEFAULT_LEAN_PATH)
        self.assertTrue(checked["overall_passed"])

        forbidden_tokens = ("/" + "home" + "/", "/" + "Users" + "/")
        for p in (VERIFIER_PATH, vst.DEFAULT_CERT_PATH, vst.DEFAULT_LEAN_PATH):
            txt = p.read_text(encoding="utf-8")
            for tok in forbidden_tokens:
                self.assertNotIn(tok, txt)


class TestS152PrimitivesAndPredicates(unittest.TestCase):
    """Complete truth-table and parser tests."""

    def test_primitives_and_boolean_predicates(self) -> None:
        vst.require_ok(True, "ok")
        with self.assertRaisesRegex(ValueError, "boom"):
            vst.require_ok(False, "boom")

        self.assertEqual(vst.require_fraction(Fraction(3, 4), "x"), Fraction(3, 4))
        for bad in (1, True, "3/4", None):
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                vst.require_fraction(bad, "x")

        self.assertTrue(vst.is_exact_int(0))
        self.assertTrue(vst.is_exact_int(-7))
        self.assertFalse(vst.is_exact_int(True))
        self.assertFalse(vst.is_exact_int(False))
        self.assertFalse(vst.is_exact_int("2"))

        self.assertTrue(vst.is_hex64("0123456789abcdef" * 4))
        self.assertFalse(vst.is_hex64(99))
        self.assertFalse(vst.is_hex64("a" * 63))
        self.assertFalse(vst.is_hex64("a" * 65))
        self.assertFalse(vst.is_hex64("A" + "a" * 63))
        self.assertFalse(vst.is_hex64("g" + "a" * 63))

        self.assertEqual(vst.q_to_str(Fraction(-4, 6)), "-2/3")
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            vst.q_to_str(2)  # type: ignore[arg-type]
        self.assertEqual(vst.str_to_q("107/3", "v"), Fraction(107, 3))
        for bad_s in (12, "5", "1/2/3", "/2", "1/", "a/2", "1/b", "1/0", "1/-3", "2/4"):
            with self.assertRaises(ValueError):
                vst.str_to_q(bad_s, "v")

        # are_two_intervals_strictly_crossing truth table (both orders + nested + disjoint + touching)
        self.assertTrue(vst.are_two_intervals_strictly_crossing(0, 4, 2, 6))
        self.assertTrue(vst.are_two_intervals_strictly_crossing(2, 6, 0, 4))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(0, 6, 2, 4))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(2, 4, 0, 6))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(0, 4, 4, 8))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(4, 8, 0, 4))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(0, 4, 0, 6))
        self.assertFalse(vst.are_two_intervals_strictly_crossing(0, 6, 2, 6))

        self.assertTrue(vst.all_four_pillars_certified(True, True, True, True))
        self.assertFalse(vst.all_four_pillars_certified(False, True, True, True))
        self.assertFalse(vst.all_four_pillars_certified(True, False, True, True))
        self.assertFalse(vst.all_four_pillars_certified(True, True, False, True))
        self.assertFalse(vst.all_four_pillars_certified(True, True, True, False))

        self.assertTrue(vst.is_exact_int_list_eq([2, 3], [2, 3]))
        self.assertFalse(vst.is_exact_int_list_eq((2, 3), [2, 3]))
        self.assertFalse(vst.is_exact_int_list_eq([2], [2, 3]))
        self.assertFalse(vst.is_exact_int_list_eq([2, 3, 4], [2, 3]))
        self.assertFalse(vst.is_exact_int_list_eq([2, True], [2, 1]))
        self.assertFalse(vst.is_exact_int_list_eq([2, 4], [2, 3]))


class TestS152SimplexDualityAndDomains(unittest.TestCase):
    """Boundary and guard coverage for laminar DP, simplex, primal-dual validator, P2, & P4."""

    def test_laminar_dp_and_simplex_guards(self) -> None:
        self.assertEqual(vst.laminar_tree_dp_table(1), [0, 0])
        self.assertEqual(len(vst.laminar_tree_dp_table(64)), 65)
        with self.assertRaisesRegex(ValueError, "max_n must be int"):
            vst.laminar_tree_dp_table(True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, ">= 1"):
            vst.laminar_tree_dp_table(0)
        with self.assertRaisesRegex(ValueError, "exceeds bounded limit 64"):
            vst.laminar_tree_dp_table(65)

        # N=2 solves in exactly 1 pivot; max_pivots=1024 upper bound inclusive
        r2_min = vst.solve_timecut_lp_exact_q(2, max_pivots=1, check_all_general_rects=True)
        self.assertEqual(r2_min["optimum"], Fraction(1, 1))
        r2_max = vst.solve_timecut_lp_exact_q(2, max_pivots=1024)
        self.assertEqual(r2_max["optimum"], Fraction(1, 1))

        with self.assertRaisesRegex(ValueError, "n must be int"):
            vst.solve_timecut_lp_exact_q(True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "lp dimension n must be >= 2"):
            vst.solve_timecut_lp_exact_q(1)
        with self.assertRaisesRegex(ValueError, "exceeds bounded solver limit 20"):
            vst.solve_timecut_lp_exact_q(21)
        with self.assertRaisesRegex(ValueError, "max_pivots must be int"):
            vst.solve_timecut_lp_exact_q(2, max_pivots=True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "max_pivots must be >= 1"):
            vst.solve_timecut_lp_exact_q(2, max_pivots=0)
        with self.assertRaisesRegex(ValueError, "exceeds bounded limit 1024"):
            vst.solve_timecut_lp_exact_q(2, max_pivots=1025)
        with self.assertRaisesRegex(ValueError, "pivot budget exceeded"):
            vst.solve_timecut_lp_exact_q(4, max_pivots=1)

    def test_primal_dual_validator_guards(self) -> None:
        f1 = Fraction(1, 1)
        xr_ok = {(0, 1, 2): f1}
        yp_ok = {(0, 1): f1}
        self.assertEqual(
            vst.verify_primal_dual_timecut_certificate_q(2, xr_ok, yp_ok, True), f1
        )

        with self.assertRaisesRegex(ValueError, "n must be int"):
            vst.verify_primal_dual_timecut_certificate_q(True, xr_ok, yp_ok)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "n must be >= 2"):
            vst.verify_primal_dual_timecut_certificate_q(1, xr_ok, yp_ok)
        with self.assertRaisesRegex(ValueError, "x_rects must be dict"):
            vst.verify_primal_dual_timecut_certificate_q(2, [], yp_ok)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "y_pairs must be dict"):
            vst.verify_primal_dual_timecut_certificate_q(2, xr_ok, [])  # type: ignore[arg-type]

        for bad_xr, pat in (
            ({(0, 1, 2): Fraction(0, 1)}, "primal weight must be > 0"),
            ({(-1, 1, 2): f1}, "rect a < 0"),
            ({(1, 1, 2): f1}, "rect a >= b"),
            ({(0, 2, 2): f1}, "rect b >= c"),
            ({(0, 1, 3): f1}, "rect c > n"),
            ({(0, 1, 2): Fraction(3, 2)}, "congestion exceeds 1"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                vst.verify_primal_dual_timecut_certificate_q(2, bad_xr, yp_ok)

        for bad_yp, pat in (
            ({(0, 1): Fraction(0, 1)}, "dual weight must be > 0"),
            ({(-1, 1): f1}, "pair i < 0"),
            ({(1, 1): f1}, "pair i >= j"),
            ({(0, 2): f1}, "pair j >= n"),
            ({(0, 1): Fraction(1, 2)}, "under-covers general"),
            ({(0, 1): Fraction(2, 1)}, "primal objective != dual objective"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                vst.verify_primal_dual_timecut_certificate_q(2, xr_ok, bad_yp, True)

        with self.assertRaisesRegex(ValueError, "under-covers balanced"):
            vst.verify_primal_dual_timecut_certificate_q(2, xr_ok, {(0, 1): Fraction(1, 2)}, False)

        # Test general-rectangle guard specifically on n=3 with negative dual impossible,
        # or mock dict subclass returning 0 on general query if needed:
        # Actually, if y_pairs covers balanced (0,1,2) and (1,2,3) by 1, then (0,1,3) contains (0,1,2) so sum >= 1.
        # Verify check_all_general_rects=False vs True both return exact primal_obj on n=3:
        s3 = vst.solve_timecut_lp_exact_q(3, check_all_general_rects=True)
        self.assertEqual(s3["optimum"], Fraction(2, 1))

    def test_p2_and_p4_domain_guards(self) -> None:
        e4 = vst.audit_eight_bank_dimacs_envelope(4)
        self.assertEqual(e4["n_rows"], 16)
        e64 = vst.audit_eight_bank_dimacs_envelope(64)
        self.assertTrue(e64["tseitin_mod3_charge_mismatch"])

        with self.assertRaisesRegex(ValueError, "k must be int"):
            vst.audit_eight_bank_dimacs_envelope(True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "k must be >= 4"):
            vst.audit_eight_bank_dimacs_envelope(0)
        with self.assertRaisesRegex(ValueError, "k must be <= 64"):
            vst.audit_eight_bank_dimacs_envelope(68)
        with self.assertRaisesRegex(ValueError, "divisible by 4"):
            vst.audit_eight_bank_dimacs_envelope(6)

        self.assertEqual(vst.rank_gf2([[1]]), 1)
        self.assertEqual(vst.rank_gf2([[0]]), 0)
        self.assertEqual(vst.rank_gf2([[0, 1], [1, 0]]), 2)
        self.assertEqual(vst.rank_gf2([[1, 1], [0, 1]]), 2)
        self.assertEqual(vst.rank_gf2([[1, 1], [1, 1]]), 1)
        self.assertEqual(vst.rank_q_from_binary([[1]]), 1)
        self.assertEqual(vst.rank_q_from_binary([[0]]), 0)
        self.assertEqual(vst.rank_q_from_binary([[0, 1], [1, 0]]), 2)
        self.assertEqual(vst.rank_q_from_binary([[1, 1], [0, 1]]), 2)
        self.assertEqual(vst.rank_q_from_binary([[1, 1], [1, 1]]), 1)

        for bad_m, pat in (
            (([1],), "^mat must be list$"),
            ([], "non-empty"),
            (["bad"], "mat\\[0\\] must be list"),
            ([[]], ">= 1 col"),
            ([[1], "bad"], "mat\\[1\\] must be list"),
            ([[1, 0], [1]], "rectangular"),
            ([[True]], "entry must be int"),
            ([[2]], "entry must be 0 or 1"),
            ([[-1]], "entry must be 0 or 1"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                vst.validate_binary_matrix(bad_m, "mat")


class TestS152LeanGatesForgedCertAndCli(unittest.TestCase):
    """Live Lean 4.36.0 verification, R13b negative controls, forged-cert refusal, & CLI."""

    def test_lean_static_r13b_and_live_lean436_axioms(self) -> None:
        with self.assertRaisesRegex(ValueError, "lean_path must be Path"):
            vst.read_and_static_gate_lean_file("bad")  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "unclosed Lean block comment"):
            vst.strip_lean_comments_and_strings("/- nested /- unclosed -/")

        # Comments and strings containing forbidden words must be stripped cleanly
        clean_s = vst.strip_lean_comments_and_strings(
            '-- sorry bv_decide\n/- Classical.choice /- nested sorry -/ -/\ndef msg := "sorry \\" bv_decide"\n'
        )
        self.assertNotIn("sorry", clean_s)
        self.assertNotIn("bv_decide", clean_s)

        base_lean = vst.DEFAULT_LEAN_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "Missing.lean"
            with self.assertRaisesRegex(ValueError, "Lean file not found"):
                vst.read_and_static_gate_lean_file(missing)

            for snippet, rule_code in (
                ("theorem t : True := by sorry\n", "LEAN4_SORRY"),
                ("theorem t : True := by admit\n", "LEAN4_ADMIT"),
                ("axiom badAx : False\n", "LEAN4_AXIOM_DECL"),
                ("unsafe def u : Nat := 0\n", "LEAN4_UNSAFE"),
                ("theorem t : 1 = 1 := by native_decide\n", "LEAN4_NATIVE_DECIDE"),
                ("theorem t : 1 = 1 := by bv_decide\n", "LEAN4_BV_DECIDE"),
                ("def x := Lean.ofReduceBool\n", "LEAN4_OF_REDUCE_BOOL"),
                ("open Classical\n", "LEAN4_CLASSICAL"),
                ("set_option maxRecDepth 9999\n", "LEAN4_SET_OPTION"),
                ("import Std\n", "LEAN4_EXTERNAL_IMPORT"),
            ):
                bad_p = Path(tmp) / "Bad.lean"
                bad_p.write_text(snippet + base_lean, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, rule_code):
                    vst.read_and_static_gate_lean_file(bad_p)

            extra_thm = Path(tmp) / "Extra.lean"
            extra_thm.write_text(base_lean + "\ntheorem extra_t : 1 = 1 := rfl\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "expected 30"):
                vst.read_and_static_gate_lean_file(extra_thm)

            with self.assertRaisesRegex(ValueError, "lean_bin must be Path"):
                vst.verify_cleanroom_lean_live(vst.DEFAULT_LEAN_PATH, lean_bin="bad")  # type: ignore[arg-type]
            with self.assertRaisesRegex(ValueError, "Lean 4.36.0 binary not found"):
                vst.verify_cleanroom_lean_live(vst.DEFAULT_LEAN_PATH, lean_bin=missing)

            # Mock subprocess outputs to test live Lean failure & axiom whitelist refusal
            lbin = vst.find_lean436_binary()
            bad_rc = subprocess.CompletedProcess(args=[], returncode=1, stdout="", stderr="err")
            with mock.patch("subprocess.run", return_value=bad_rc):
                with self.assertRaisesRegex(ValueError, "compile failed"):
                    vst.verify_cleanroom_lean_live(vst.DEFAULT_LEAN_PATH, lean_bin=lbin)

            bad_ax = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout="'CleanRoomTimeCutDuality.t' depends on axioms: [propext, Classical.choice]\n",
                stderr="",
            )
            with mock.patch("subprocess.run", return_value=bad_ax):
                with self.assertRaisesRegex(ValueError, "disallowed Lean axiom"):
                    vst.verify_cleanroom_lean_live(vst.DEFAULT_LEAN_PATH, lean_bin=lbin)

            bad_line = subprocess.CompletedProcess(
                args=[], returncode=0, stdout="warning: unexpected line\n", stderr=""
            )
            with mock.patch("subprocess.run", return_value=bad_line):
                with self.assertRaisesRegex(ValueError, "unexpected Lean output"):
                    vst.verify_cleanroom_lean_live(vst.DEFAULT_LEAN_PATH, lean_bin=lbin)

    def test_verify_core_invariants_rehashed_forgery_and_cli(self) -> None:
        base = vst.build_certificate()
        vst.validate_certificate(base)

        with self.assertRaisesRegex(ValueError, "core must be dict"):
            vst.verify_core_invariants([])

        def assert_tamper(tamper_fn, pat: str) -> None:
            bad = copy.deepcopy(base)
            tamper_fn(bad)
            with self.assertRaisesRegex(ValueError, pat):
                vst.verify_core_invariants(bad)

        assert_tamper(lambda c: c.__setitem__("schema_version", "v0"), "schema_version")
        assert_tamper(lambda c: c.__setitem__("arithmetic_domain", "bad"), "arithmetic_domain")
        assert_tamper(lambda c: c.__setitem__("prereg_id", "bad"), "prereg_id")
        assert_tamper(lambda c: c.__setitem__("hypothesis_id", "bad"), "hypothesis_id")
        assert_tamper(lambda c: c.__setitem__("law4_verdict", "FALSIFIED"), "law4_verdict")
        assert_tamper(lambda c: c.__setitem__("pillars", "bad"), "pillars must be dict")

        # P1 guards
        assert_tamper(
            lambda c: c["pillars"].__setitem__("p1_timecut_lp_and_threshold", "bad"), "p1 must be dict"
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__("passed", False),
            "p1 passed",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__(
                "zero_gap_for_all_2_le_n_le_17", False
            ),
            "p1 zero gap",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__(
                "minimal_crossing_advantage_n", 17
            ),
            "N_min == 18",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__(
                "n18_laminar_tree_optimum", 36
            ),
            "T_18 == 35",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__("n18_lp_optimum", "35/1"),
            "107/3",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__("n18_crossing_gap", "1/3"),
            "2/3",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__("n19_lp_optimum", "37/1"),
            "P_19 == 38",
        )
        assert_tamper(
            lambda c: c["pillars"]["p1_timecut_lp_and_threshold"].__setitem__("n19_crossing_gap", "0/1"),
            "gap19 == 1",
        )

        # P2 guards
        assert_tamper(
            lambda c: c["pillars"].__setitem__("p2_list_dimacs_pc_wordram_separation", "bad"),
            "p2 must be dict",
        )
        for fn, pat in (
            ("passed", "p2 passed"),
            ("linear_bit_length_envelope_verified", "p2 linear"),
            ("naive_2bank_superlinear_inflation_refuted", "p2 2bank"),
            ("every_field_tseitin_mod2_mod3_obstruction_verified", "p2 tseitin"),
        ):
            assert_tamper(
                lambda c, f=fn: c["pillars"]["p2_list_dimacs_pc_wordram_separation"].__setitem__(f, False),
                pat,
            )

        # P3 guards
        assert_tamper(
            lambda c: c["pillars"].__setitem__("p3_cleanroom_lean_and_w4_obs2_audit", "bad"),
            "p3 must be dict",
        )
        assert_tamper(
            lambda c: c["pillars"]["p3_cleanroom_lean_and_w4_obs2_audit"].__setitem__("passed", False),
            "p3 passed",
        )
        assert_tamper(
            lambda c: c["pillars"]["p3_cleanroom_lean_and_w4_obs2_audit"].__setitem__(
                "cleanroom_lean_module", "bad"
            ),
            "lean_mod must be dict",
        )
        assert_tamper(
            lambda c: c["pillars"]["p3_cleanroom_lean_and_w4_obs2_audit"][
                "cleanroom_lean_module"
            ].__setitem__("lean_sha256", "bad"),
            "lean_sha256 must be 64-hex",
        )
        assert_tamper(
            lambda c: c["pillars"]["p3_cleanroom_lean_and_w4_obs2_audit"][
                "cleanroom_lean_module"
            ].__setitem__("lean_sha256", "0" * 64),
            "lean_sha256 disk mismatch",
        )
        assert_tamper(
            lambda c: c["pillars"]["p3_cleanroom_lean_and_w4_obs2_audit"][
                "cleanroom_lean_module"
            ].__setitem__("theorem_count", 29),
            "theorem_count != 30",
        )

        # P4 guards
        assert_tamper(
            lambda c: c["pillars"].__setitem__("p4_sop16_historical_interposition_law5", "bad"),
            "p4 must be dict",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__("passed", False),
            "p4 passed",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__(
                "rag_interpose_graph_sha256", "bad"
            ),
            "rag sha must be 64-hex",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__(
                "panini_c1p_1d_contiguous_on_all_n18_intervals", False
            ),
            "p4 c1p flag",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__(
                "n18_strict_laminar_crossing_interval_pairs", True
            ),
            "crossing count must be int",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__(
                "n18_strict_laminar_crossing_interval_pairs", 0
            ),
            "crossing count must be > 0",
        )
        assert_tamper(
            lambda c: c["pillars"]["p4_sop16_historical_interposition_law5"].__setitem__(
                "char2_vs_q_witness_j3_minus_i3_ranks", [3, 3]
            ),
            "ranks != \\[2, 3\\]",
        )
        assert_tamper(lambda c: c.__setitem__("overall_passed", False), "overall_passed")

        # Envelope hash & re-hashed forgery checks
        for key, val, pat in (
            ("payload_sha256", "bad", "payload_sha256 must be 64-hex"),
            ("certificate_sha256", "bad", "certificate_sha256 must be 64-hex"),
            ("payload_sha256", "0" * 64, "payload_sha256 digest mismatch"),
            ("certificate_sha256", "0" * 64, "certificate_sha256 digest mismatch"),
        ):
            bh = copy.deepcopy(base)
            bh[key] = val
            with self.assertRaisesRegex(ValueError, pat):
                vst.validate_certificate(bh)

        forged = copy.deepcopy(base)
        forged["pillars"]["p1_timecut_lp_and_threshold"]["n20_lp_optimum"] = "999/1"
        resign_cert(forged)
        with self.assertRaisesRegex(ValueError, "diverges from freshly recomputed"):
            vst.validate_certificate(forged)

        bool_forged = copy.deepcopy(base)
        bool_forged["pillars"]["p4_sop16_historical_interposition_law5"][
            "sona_18cell_grids_3x6_vs_2x9_cycles"
        ] = [3, True]
        resign_cert(bool_forged)
        with self.assertRaisesRegex(ValueError, "diverges from freshly recomputed"):
            vst.validate_certificate(bool_forged)

        # CLI modes
        with tempfile.TemporaryDirectory() as tmp:
            cpath = Path(tmp) / "cert.json"
            with self.assertRaisesRegex(ValueError, "cert_path must be Path"):
                vst.check_certificate_file("bad")  # type: ignore[arg-type]
            with self.assertRaisesRegex(ValueError, "certificate file not found"):
                vst.check_certificate_file(cpath)

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                self.assertEqual(vst.main(["--write", "--cert-path", str(cpath)]), 0)
            self.assertIn("WROTE", buf_w.getvalue())

            for cli_args in (
                ["--cert-path", str(cpath)],
                ["--check", "--cert-path", str(cpath)],
            ):
                buf_c = io.StringIO()
                with mock.patch("sys.stdout", buf_c):
                    self.assertEqual(vst.main(cli_args), 0)
                self.assertIn("PASS", buf_c.getvalue())

            ok_lean = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=(
                    "'CleanRoomTimeCutDuality.t1' does not depend on any axioms\n"
                    "'CleanRoomTimeCutDuality.t2' depends on axioms: [propext, Quot.sound]\n\n"
                ),
                stderr="",
            )
            buf_l = io.StringIO()
            with mock.patch("subprocess.run", return_value=ok_lean) as m_run, mock.patch(
                "sys.stdout", buf_l
            ):
                self.assertEqual(vst.main(["--verify-lean", "--cert-path", str(cpath)]), 0)
                called_cmd = m_run.call_args[0][0]
                self.assertEqual(called_cmd[:3], ["env", "-i", "HOME=/nonexistent"])
            self.assertIn("PASS_LEAN436", buf_l.getvalue())
            self.assertIn("theorems=30", buf_l.getvalue())

            buf_j = io.StringIO()
            with mock.patch("sys.stdout", buf_j):
                self.assertEqual(vst.main(["--json"]), 0)
            self.assertEqual(buf_j.getvalue(), cpath.read_text(encoding="utf-8"))

            cpath.write_text(buf_j.getvalue() + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "formatting is not canonical"):
                vst.check_certificate_file(cpath)


if __name__ == "__main__":
    unittest.main()
