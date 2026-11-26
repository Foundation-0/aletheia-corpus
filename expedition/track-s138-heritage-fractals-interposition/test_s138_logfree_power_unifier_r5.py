#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial tamper-refusal suite for Track S138 oracle."""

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

import verify_s138_logfree_power_unifier as mod


class TestS138LogFreePowerUnifier(unittest.TestCase):
    def test_01_ast_zero_floats_zero_logs_zero_asserts(self) -> None:
        src = (HERE / "verify_s138_logfree_power_unifier.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in S138 oracle")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found in S138 oracle: {node.value!r}")
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names]
                if "math" in names or getattr(node, "module", None) == "math":
                    self.fail("math module imported in S138 log-free oracle")

    def test_02_primitive_guards_and_json_tree(self) -> None:
        self.assertEqual(mod.check_pos_int(1, "a"), 1)
        self.assertEqual(mod.check_pos_int(mod.MAX_INT_ABS, "a"), mod.MAX_INT_ABS)
        for bad in (0, -1, True, 1.5, mod.MAX_INT_ABS + 1):
            with self.assertRaises(mod.S138Error) as cm:
                mod.check_pos_int(bad, "x")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")

        self.assertEqual(mod.check_int(0, "z"), 0)
        self.assertEqual(mod.check_int(-mod.MAX_INT_ABS, "z"), -mod.MAX_INT_ABS)
        for bad in (True, 1.0, mod.MAX_INT_ABS + 1, -(mod.MAX_INT_ABS + 1)):
            with self.assertRaises(mod.S138Error) as cm:
                mod.check_int(bad, "x")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(mod.check_pos_frac(3, "f"), Fraction(3, 1))
        self.assertEqual(mod.check_pos_frac(Fraction(2, 3), "f"), Fraction(2, 3))
        self.assertEqual(mod.check_pos_frac(Fraction(mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1), "f"), Fraction(mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1))
        self.assertEqual(mod.check_pos_frac(mod.MAX_INT_ABS, "f"), Fraction(mod.MAX_INT_ABS, 1))
        for bad in (0, -2, True, 0.5, "1/2", Fraction(0, 1), Fraction(-1, 2), Fraction(mod.MAX_INT_ABS + 1, 1), Fraction(1, mod.MAX_INT_ABS + 1), mod.MAX_INT_ABS + 1):
            with self.assertRaises(mod.S138Error) as cm:
                mod.check_pos_frac(bad, "f")
            self.assertEqual(cm.exception.code, "BAD_POS_FRAC")

        mod.validate_json_tree_no_floats({"a": [1, "s", False, None]}, max_depth=4)
        mod.validate_json_tree_no_floats([[[[1]]]], max_depth=4)
        with self.assertRaises(mod.S138Error) as cm:
            mod.validate_json_tree_no_floats([[[[1]]]], max_depth=3)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.S138Error) as cm:
            mod.validate_json_tree_no_floats({"f": 0.1})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.S138Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.S138Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

    def test_03_cmp_power_and_exponent_in_bracket_guards(self) -> None:
        self.assertEqual(mod.cmp_power(4, 1, 2, 1, 2, 1), 0)
        self.assertEqual(mod.cmp_power(5, 1, 2, 1, 2, 1), 1)
        self.assertEqual(mod.cmp_power(3, 1, 2, 1, 2, 1), -1)
        # Negative exponent branch
        self.assertEqual(mod.cmp_power(1, 4, 2, 1, -2, 1), 0)
        self.assertEqual(mod.cmp_power(1, 3, 2, 1, -2, 1), 1)
        self.assertEqual(mod.cmp_power(1, 5, 2, 1, -2, 1), -1)
        # Boundary exponent MAX_EXP allowed, MAX_EXP + 1 rejected
        self.assertEqual(mod.cmp_power(1, 1, 1, 1, mod.MAX_EXP, mod.MAX_EXP), 0)
        self.assertEqual(mod.cmp_power(1, 1, 1, 1, -mod.MAX_EXP, 1), 0)
        with self.assertRaises(mod.S138Error) as cm:
            mod.cmp_power(1, 1, 1, 1, mod.MAX_EXP + 1, 1)
        self.assertEqual(cm.exception.code, "EXP_TOO_LARGE")
        with self.assertRaises(mod.S138Error) as cm:
            mod.cmp_power(1, 1, 1, 1, 1, mod.MAX_EXP + 1)
        self.assertEqual(cm.exception.code, "EXP_TOO_LARGE")

        xs = [Fraction(2, 1), Fraction(4, 1)]
        ys = [Fraction(4, 1), Fraction(16, 1)]
        self.assertTrue(mod.exponent_in_bracket(xs, ys, 2, 1, 2, 1, "window"))
        self.assertFalse(mod.exponent_in_bracket(xs, ys, 3, 1, 4, 1, "window"))
        self.assertFalse(mod.exponent_in_bracket(xs, ys, 0, 1, 1, 1, "window"))
        with self.assertRaises(mod.S138Error) as cm:
            mod.exponent_in_bracket([Fraction(2, 1)], [Fraction(4, 1)], 1, 1, 2, 1, "window")
        self.assertEqual(cm.exception.code, "BAD_SERIES")
        with self.assertRaises(mod.S138Error) as cm:
            mod.exponent_in_bracket(xs, [Fraction(4, 1)], 1, 1, 2, 1, "window")
        self.assertEqual(cm.exception.code, "BAD_SERIES")
        with self.assertRaises(mod.S138Error) as cm:
            mod.exponent_in_bracket(xs, ys, 1, 1, 2, 1, "bogus")
        self.assertEqual(cm.exception.code, "BAD_MODE")
        with self.assertRaises(mod.S138Error) as cm:
            mod.exponent_in_bracket(xs, ys, 3, 1, 2, 1, "window")
        self.assertEqual(cm.exception.code, "BAD_BRACKET")
        with self.assertRaises(mod.S138Error) as cm:
            mod.exponent_in_bracket([Fraction(4, 1), Fraction(4, 1)], ys, 1, 1, 2, 1, "window")
        self.assertEqual(cm.exception.code, "NON_INC_X")

    def test_04_tet_fns_and_cancellation_guards(self) -> None:
        # Octave boundary & top step (r = 2/1 -> k_lo == n_tet)
        self.assertEqual(mod.nearest_tet_step_z(1, 1, 12), (0, 0))
        self.assertEqual(mod.nearest_tet_step_z(2, 1, 12), (12, 12))
        with self.assertRaises(mod.S138Error) as cm:
            mod.nearest_tet_step_z(3, 4, 12)
        self.assertEqual(cm.exception.code, "RATIO_OUT_OF_OCTAVE")
        with self.assertRaises(mod.S138Error) as cm:
            mod.nearest_tet_step_z(5, 2, 12)
        self.assertEqual(cm.exception.code, "RATIO_OUT_OF_OCTAVE")

        # FNS & dyadic surrogate guards
        self.assertEqual(mod.dyadic_log2_surrogate_q(Fraction(1, 1)), (0, Fraction(0, 1)))
        with self.assertRaises(mod.S138Error) as cm:
            mod.dyadic_log2_surrogate_q(Fraction(1, 2))
        self.assertEqual(cm.exception.code, "S_LT_ONE")
        self.assertEqual(mod.fns_logfree_escape_q(0, Fraction(4, 1)), (1, Fraction(1, 1)))
        with self.assertRaises(mod.S138Error) as cm:
            mod.fns_logfree_escape_q(-1, Fraction(4, 1))
        self.assertEqual(cm.exception.code, "NEG_NESC")
        with self.assertRaises(mod.S138Error) as cm:
            mod.fns_logfree_escape_q(1, Fraction(7, 2))
        self.assertEqual(cm.exception.code, "NOT_ESCAPED")
        with self.assertRaises(mod.S138Error) as cm:
            mod.mandelbrot_escape_q(Fraction(0, 1), Fraction(0, 1), max_iter=5)
        self.assertEqual(cm.exception.code, "NO_ESCAPE")

        # Cancellation kappa guards (including kappa < 1 -> bit_loss == 0)
        k_small, b_small = mod.cancellation_kappa_q(Fraction(1, 3))
        self.assertEqual((k_small, b_small), (Fraction(1, 2), 0))
        with self.assertRaises(mod.S138Error) as cm:
            mod.cancellation_kappa_q(Fraction(1, 1))
        self.assertEqual(cm.exception.code, "X_GE_ONE")

    def test_05_full_certificate_values_and_pillars(self) -> None:
        cert = mod.build_certificate()
        self.assertTrue(cert["all_passed"])
        self.assertTrue(cert["p1_fractals_pr58"]["passed"])
        self.assertTrue(cert["p2_farabi_53tet"]["passed"])
        self.assertTrue(cert["p3_fns_logfree"]["passed"])
        self.assertTrue(cert["p4_cancellation_law"]["passed"])
        # Verify key numerical anchors
        p2 = cert["p2_farabi_53tet"]["ratios"]
        self.assertEqual(p2[0]["k53_nearest"], 7)  # 12/11 -> 7/53
        self.assertEqual(p2[1]["k53_nearest"], 16)  # 27/22 -> 16/53
        self.assertEqual(p2[2]["k53_nearest"], 6)  # 88/81 -> 6/53
        self.assertEqual(p2[3]["k53_nearest"], 9)  # 9/8 -> 9/53
        self.assertEqual(p2[4]["k53_nearest"], 22)  # 4/3 -> 22/53
        self.assertEqual(p2[5]["k53_nearest"], 31)  # 3/2 -> 31/53
        self.assertEqual(cert["p4_cancellation_law"]["biruni_nandana"]["kappa_3place"], "215989/11")

    def test_06_validate_payload_tamper_and_monkeypatch_refusal(self) -> None:
        base = mod.build_certificate()
        with self.assertRaises(mod.S138Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_ROOT")
        for k in list(base.keys()):
            c = copy.deepcopy(base)
            del c[k]
            with self.assertRaises(mod.S138Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, "MISSING_KEY")
        for k, bad_v, code in [
            ("schema", "bad", "BAD_SCHEMA"),
            ("prereg_w17_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLAGS"),
            ("zero_logs", False, "BAD_ZERO_FLAGS"),
            ("p1_fractals_pr58", [], "BAD_SECTION"),
            ("all_passed", False, "ALL_PASSED_FALSE"),
            ("payload_sha256", 123, "PAYLOAD_SHA_MISMATCH"),
            ("payload_sha256", "0" * 64, "PAYLOAD_SHA_MISMATCH"),
            ("certificate_sha256", 123, "CERT_SHA_MISMATCH"),
            ("certificate_sha256", "0" * 64, "CERT_SHA_MISMATCH"),
        ]:
            c = copy.deepcopy(base)
            c[k] = bad_v
            with self.assertRaises(mod.S138Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, code)

        for sec in ("p1_fractals_pr58", "p2_farabi_53tet", "p3_fns_logfree", "p4_cancellation_law"):
            c = copy.deepcopy(base)
            c[sec]["passed"] = 1
            with self.assertRaises(mod.S138Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, "BAD_PASS_FLAG")
            c2 = copy.deepcopy(base)
            c2[sec]["passed"] = False
            with self.assertRaises(mod.S138Error) as cm:
                mod.validate_certificate_payload(c2)
            self.assertEqual(cm.exception.code, "PILLAR_FAILED")

        # Monkeypatch in-memory build fail-closed check
        for fn_name in (
            "certify_p1_fractals_pr58_unifier",
            "certify_p2_farabi_53tet_vs_12tet",
            "certify_p3_fns_logfree_escape_kernel",
            "certify_p4_unified_cancellation_law",
        ):
            tampered = copy.deepcopy(getattr(mod, fn_name)())
            tampered["passed"] = False
            with mock.patch.object(mod, fn_name, return_value=tampered):
                with self.assertRaises(mod.S138Error) as cm:
                    mod.build_certificate()
                self.assertEqual(cm.exception.code, "PILLAR_FAILED")

    def test_07_cli_and_recompute_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "cert.json"
            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                self.assertEqual(mod.main(["--write", str(p)]), 0)
            buf_s = io.StringIO()
            with mock.patch("sys.stdout", buf_s):
                self.assertEqual(mod.main([]), 0)
            self.assertEqual(p.read_text(encoding="utf-8"), buf_s.getvalue())
            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                self.assertEqual(mod.main(["--check", str(p)]), 0)

            forged = json.loads(p.read_text(encoding="utf-8"))
            forged["p4_cancellation_law"]["biruni_nandana"]["kappa_3place"] = "1/1"
            payload = {k: forged[k] for k in forged if k not in ("payload_sha256", "certificate_sha256")}
            forged["payload_sha256"] = hashlib.sha256(mod._canonical_json_bytes(payload)).hexdigest()
            body = dict(payload)
            body["payload_sha256"] = forged["payload_sha256"]
            forged["certificate_sha256"] = hashlib.sha256(mod._canonical_json_bytes(body)).hexdigest()
            fp = Path(td) / "forged.json"
            fp.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(mod.S138Error) as cm:
                mod.check_certificate_file(fp)
            self.assertEqual(cm.exception.code, "LIVE_RECOMPUTE_MISMATCH")

            bad = Path(td) / "bad.json"
            bad.write_text("{corrupt", encoding="utf-8")
            err = io.StringIO()
            with mock.patch("sys.stderr", err):
                self.assertEqual(mod.main(["--check", str(bad)]), 2)
            self.assertIn("READ_OR_JSON_ERR", err.getvalue())


if __name__ == "__main__":
    unittest.main()
