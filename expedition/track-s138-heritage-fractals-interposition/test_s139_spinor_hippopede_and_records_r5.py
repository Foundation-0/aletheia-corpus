#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial tamper-refusal suite for Track S139 oracle."""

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

import verify_s139_spinor_hippopede_and_records as mod


class TestS139SpinorHippopedeAndRecords(unittest.TestCase):
    def test_01_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        src = (HERE / "verify_s139_spinor_hippopede_and_records.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in S139 oracle")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found in S139 oracle: {node.value!r}")

    def test_02_frac_quat_and_json_guards(self) -> None:
        self.assertEqual(mod.check_frac(2, "a"), Fraction(2, 1))
        self.assertEqual(mod.check_frac(mod.MAX_INT_ABS, "a"), Fraction(mod.MAX_INT_ABS, 1))
        self.assertEqual(mod.check_frac(-mod.MAX_INT_ABS, "a"), Fraction(-mod.MAX_INT_ABS, 1))
        self.assertEqual(mod.check_frac(Fraction(mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1), "a"), Fraction(mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1))
        for bad, code in [
            (True, "BAD_FRAC"),
            (0.5, "BAD_FRAC"),
            ("1/2", "BAD_FRAC"),
            (mod.MAX_INT_ABS + 1, "INT_RANGE"),
            (-(mod.MAX_INT_ABS + 1), "INT_RANGE"),
            (Fraction(mod.MAX_INT_ABS + 1, 1), "FRAC_RANGE"),
            (Fraction(1, mod.MAX_INT_ABS + 1), "FRAC_RANGE"),
        ]:
            with self.assertRaises(mod.S139Error) as cm:
                mod.check_frac(bad, "x")
            self.assertEqual(cm.exception.code, code)

        self.assertEqual(mod.check_quat([0, 1, 2, 3], "q"), (Fraction(0, 1), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)))
        for bad_q in ({0, 1, 2, 3}, [0, 1, 2], (0, 1, 2, 3, 4)):
            with self.assertRaises(mod.S139Error) as cm:
                mod.check_quat(bad_q, "q")
            self.assertEqual(cm.exception.code, "BAD_QUAT")

        mod.validate_json_tree_no_floats({"a": [1, "s", True, None]}, max_depth=4)
        mod.validate_json_tree_no_floats([[[[1]]]], max_depth=4)
        with self.assertRaises(mod.S139Error) as cm:
            mod.validate_json_tree_no_floats([[[[1]]]], max_depth=3)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.S139Error) as cm:
            mod.validate_json_tree_no_floats({"f": 0.25})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.S139Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.S139Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

    def test_03_quaternion_spinor_and_schur_guards(self) -> None:
        i_q = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        j_q = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
        non_pure = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        u_i = mod.cayley_su2_q(i_q)
        self.assertEqual(mod.q_norm_sq(u_i), Fraction(1, 1))
        with self.assertRaises(mod.S139Error) as cm:
            mod.cayley_su2_q(non_pure)
        self.assertEqual(cm.exception.code, "NON_PURE_IMAG")
        with self.assertRaises(mod.S139Error) as cm:
            mod.bch_order3_strang_defect_q(non_pure, j_q)
        self.assertEqual(cm.exception.code, "NON_PURE_IMAG")
        with self.assertRaises(mod.S139Error) as cm:
            mod.bch_order3_strang_defect_q(i_q, non_pure)
        self.assertEqual(cm.exception.code, "NON_PURE_IMAG")

        # Schur complement positive variance guard
        with self.assertRaises(mod.S139Error) as cm:
            mod.schur_complement_2x2_from_3x3(Fraction(1, 4), Fraction(0, 1), Fraction(1, 4), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
        self.assertEqual(cm.exception.code, "NONPOS_C")
        with self.assertRaises(mod.S139Error) as cm:
            mod.schur_complement_2x2_from_3x3(Fraction(1, 4), Fraction(0, 1), Fraction(1, 4), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 4))
        self.assertEqual(cm.exception.code, "NONPOS_C")

    def test_04_full_certificate_exact_witnesses(self) -> None:
        cert = mod.build_certificate()
        self.assertTrue(cert["all_passed"])
        b1 = cert["b1_spinor_hippopede"]
        self.assertTrue(b1["passed"])
        self.assertEqual(b1["c3_bch_ij"], ["0/1", "1/3", "1/6", "0/1"])
        self.assertEqual(b1["c3_bch_norm_sq"], "5/36")
        self.assertTrue(b1["collinear_c3_zero"])

        b2 = cert["b2_opposing_pair_unification"]
        self.assertTrue(b2["passed"])
        self.assertEqual(b2["al_tusi_planar_curl_avg"], "0/1")
        self.assertEqual(b2["al_tusi_s2_hippopede_px"], "288/3125")
        self.assertEqual(b2["ratncap_balanced_torque"], "0/1")
        self.assertEqual(b2["ratncap_cross_hessian_h_ant"], "0/1")
        self.assertEqual(b2["s131_2dplane_orth_retention"], "1/1")

        b3 = cert["b3_readable_records_schur"]
        self.assertTrue(b3["passed"])
        self.assertEqual(b3["dephasing_gamma"], "1/1")
        self.assertEqual(b3["rho_off_diag_after_decoherence"], "0/1")
        self.assertEqual(b3["passive_obs_l1"], "0/1")
        self.assertEqual(b3["ate_confounded"], "0/1")
        self.assertEqual(b3["ate_causal"], "9/25")
        self.assertEqual(b3["readable_record_obs_l1"], "9/25")
        self.assertEqual(b3["schur_trace_drop_readable"], "81/1250")
        self.assertEqual(b3["pont_beta_sq_t1_h3_4"], "112/31")
        self.assertEqual(b3["pont_beta_sq_t2_h3_4"], "256/31")
        self.assertEqual(b3["pont_delta_beta_sq_record"], "144/31")
        self.assertEqual(b3["pont_delta_beta_sq_white"], "0/1")

    def test_05_validate_payload_tamper_and_monkeypatch_refusal(self) -> None:
        base = mod.build_certificate()
        with self.assertRaises(mod.S139Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_ROOT")
        for k in list(base.keys()):
            c = copy.deepcopy(base)
            del c[k]
            with self.assertRaises(mod.S139Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, "MISSING_KEY")
        for k, bad_v, code in [
            ("schema", "bad", "BAD_SCHEMA"),
            ("prereg_w17_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("b1_spinor_hippopede", [], "BAD_SECTION"),
            ("all_passed", False, "ALL_PASSED_FALSE"),
            ("payload_sha256", 123, "PAYLOAD_SHA_MISMATCH"),
            ("payload_sha256", "0" * 64, "PAYLOAD_SHA_MISMATCH"),
            ("certificate_sha256", 123, "CERT_SHA_MISMATCH"),
            ("certificate_sha256", "0" * 64, "CERT_SHA_MISMATCH"),
        ]:
            c = copy.deepcopy(base)
            c[k] = bad_v
            with self.assertRaises(mod.S139Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, code)

        for sec in ("b1_spinor_hippopede", "b2_opposing_pair_unification", "b3_readable_records_schur"):
            c = copy.deepcopy(base)
            c[sec]["passed"] = 1
            with self.assertRaises(mod.S139Error) as cm:
                mod.validate_certificate_payload(c)
            self.assertEqual(cm.exception.code, "BAD_PASS_FLAG")
            c2 = copy.deepcopy(base)
            c2[sec]["passed"] = False
            with self.assertRaises(mod.S139Error) as cm:
                mod.validate_certificate_payload(c2)
            self.assertEqual(cm.exception.code, "BRIDGE_FAILED")

        for fn_name in (
            "certify_b1_spinor_hippopede",
            "certify_b2_opposing_pair_unification",
            "certify_b3_readable_records_vs_decoherence",
        ):
            tampered = copy.deepcopy(getattr(mod, fn_name)())
            tampered["passed"] = False
            with mock.patch.object(mod, fn_name, return_value=tampered):
                with self.assertRaises(mod.S139Error) as cm:
                    mod.build_certificate()
                self.assertEqual(cm.exception.code, "BRIDGE_FAILED")

    def test_06_cli_and_recompute_tamper(self) -> None:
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
            forged["b3_readable_records_schur"]["pont_delta_beta_sq_record"] = "999/1"
            payload = {k: forged[k] for k in forged if k not in ("payload_sha256", "certificate_sha256")}
            forged["payload_sha256"] = hashlib.sha256(mod._canonical_json_bytes(payload)).hexdigest()
            body = dict(payload)
            body["payload_sha256"] = forged["payload_sha256"]
            forged["certificate_sha256"] = hashlib.sha256(mod._canonical_json_bytes(body)).hexdigest()
            fp = Path(td) / "forged.json"
            fp.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(mod.S139Error) as cm:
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
