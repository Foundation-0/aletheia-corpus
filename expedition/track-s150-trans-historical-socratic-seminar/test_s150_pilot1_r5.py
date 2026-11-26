#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial tamper-refusal suite for S150 Pilot 1."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

TRACK_DIR = Path(__file__).resolve().parent
CWD_DIR = Path.cwd()
if (CWD_DIR / "verify_s150_pilot1_theorems.py").is_file():
    sys.path.insert(0, str(CWD_DIR))
else:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s150_pilot1_theorems as mod


class TestS150Pilot1Theorems(unittest.TestCase):
    def test_01_ast_zero_floats_zero_logs_zero_asserts(self) -> None:
        src = Path(mod.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in verify_s150_pilot1_theorems.py")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found: {node.value!r}")
            if isinstance(node, ast.ImportFrom) and node.module == "math":
                for alias in node.names:
                    self.assertIn(alias.name, ("gcd", "isqrt"))

    def test_02_primitive_json_and_privacy_guards(self) -> None:
        self.assertEqual(mod.check_int(0, "x"), 0)
        self.assertEqual(mod.check_int(-mod.MAX_INT_ABS, "x"), -mod.MAX_INT_ABS)
        self.assertEqual(mod.check_int(mod.MAX_INT_ABS, "x"), mod.MAX_INT_ABS)
        for bad in (True, 1.5, "1", mod.MAX_INT_ABS + 1, -(mod.MAX_INT_ABS + 1)):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.check_int(bad, "x")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(mod.check_pos_int(1, "p"), 1)
        for bad in (0, -2):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.check_pos_int(bad, "p")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")

        mod.validate_json_tree_no_floats({"a": [1, "s", False, None]}, max_depth=2)
        mod.validate_json_tree_no_floats(0, max_depth=0)
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_json_tree_no_floats([1], max_depth=0)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_json_tree_no_floats({"f": 0.5})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

        mod.assert_clean_public_text("clean public theorem")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.assert_clean_public_text(123)  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_TEXT")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.assert_clean_public_text("[REDACTED_SECRET:private_org_ref]")
        self.assertEqual(cm.exception.code, "PRIVACY_VIOLATION")
        polluted = "using " + mod.FORBIDDEN_MODEL_TOKENS[0]
        mod.assert_clean_public_text(polluted, check_model_pollution=False)
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.assert_clean_public_text(polluted, check_model_pollution=True)
        self.assertEqual(cm.exception.code, "MODEL_POLLUTION")

    def test_03_t1_fricke_signature_and_guards(self) -> None:
        t1 = mod.certify_t1_fricke_signature_unified()
        self.assertTrue(t1["passed"])
        self.assertEqual(t1["definite_hurwitz_odd_d1"]["D"], 1)
        self.assertEqual(t1["definite_hurwitz_odd_d1"]["F_cleared"], 7048)
        self.assertEqual(t1["definite_lipschitz_d2"]["F_cleared"], 14080)
        self.assertTrue(t1["definite_so3_kernel_ij"]["so3_invisible_kernel"])
        self.assertEqual(t1["split_5_3"]["kappa"], -41)
        self.assertEqual(t1["split_5_3"]["overshoot"], 144)
        self.assertTrue(t1["split_8_3_palindromic"]["palindromic"])

        # Definite guards (both BoolOp arms for len/type, uniform parity, non-zero norm)
        for bad_a, bad_b in (({0: 1, 1: 1, 2: 1, 3: 1}, (2, 0, 0, 0)), ((2, 0, 0), (2, 0, 0, 0)), ((2, 0, 0, 0), {0: 1, 1: 1, 2: 1, 3: 1}), ((2, 0, 0, 0), (2, 0, 0))):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_fricke_definite(bad_a, bad_b)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_QUAT")
        for bad_a, bad_b in (((1, 2, 0, 0), (2, 0, 0, 0)), ((2, 0, 0, 0), (1, 2, 0, 0))):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_fricke_definite(bad_a, bad_b)
            self.assertEqual(cm.exception.code, "BAD_HURWITZ_PARITY")
        for bad_a, bad_b in (((0, 0, 0, 0), (2, 0, 0, 0)), ((2, 0, 0, 0), (0, 0, 0, 0))):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_fricke_definite(bad_a, bad_b)
            self.assertEqual(cm.exception.code, "ZERO_QUAT")

        # Split guard
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.verify_fricke_split(6, 4)
        self.assertEqual(cm.exception.code, "NOT_COPRIME")

    def test_04_t2_crt_valve_seal_and_guards(self) -> None:
        t2 = mod.certify_t2_crt_valve_seal()
        self.assertTrue(t2["passed"])
        self.assertEqual(t2["r2_seat6_repaired_witness"]["root"], 15)
        self.assertEqual(t2["noncoprime_crt_witness"]["root"], 13)
        self.assertFalse(t2["r1_inconsistent_refutation"]["solvable"])
        self.assertFalse(t2["noncoprime_stride_refutation"]["stride_single_cycle"])
        self.assertEqual(t2["tight_rational_band_witness"]["root"], 123)

        # Boundary LCM == MAX_CRT_LCM allowed (single trivial check) & LCM > MAX_CRT_LCM rejected
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.verify_crt_valve_seal([mod.MAX_CRT_LCM + 1], [0], 1, [], (0, 1), (1, 1), 0)
        self.assertEqual(cm.exception.code, "LCM_TOO_LARGE")
        ok_max = mod.verify_crt_valve_seal([mod.MAX_CRT_LCM], [0], 2, [], (0, 1), (1, 1), 0)
        self.assertFalse(ok_max["stride_single_cycle"])

        # R5 refusals covering every BoolOp arm
        for bad_m, bad_r in (({0: 3}, [0]), ([], []), ([3], {0: 0}), ([3, 5], [0])):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_crt_valve_seal(bad_m, bad_r, 1, [(0, 1)], (0, 1), (1, 1), 0)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_CRT")
        for bad_init in (True, 2, -1):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_crt_valve_seal([3], [0], 1, [(0, 1)] * 3, (0, 1), (1, 1), bad_init)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_INIT")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.verify_crt_valve_seal([3], [0], 1, [(0, 1)] * 3, (1, 1), (1, 1), 0)
        self.assertEqual(cm.exception.code, "BAD_BAND")
        for bad_lv in ({0: (0, 1), 1: (0, 1), 2: (0, 1)}, [(0, 1)]):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_crt_valve_seal([3], [0], 1, bad_lv, (0, 1), (1, 1), 0)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_LEVELS")

        # Monkeypatch _egcd to trigger CRT_FOLD_MISMATCH guard cleanly
        with mock.patch.object(mod, "_egcd", return_value=(1, 0, 0)):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_crt_valve_seal([2, 3], [1, 2], 1, [(0, 1)] * 6, (0, 1), (1, 1), 0)
            self.assertEqual(cm.exception.code, "CRT_FOLD_MISMATCH")

    def test_05_t3_schur_witt_fold_mirror_and_guards(self) -> None:
        t3 = mod.certify_t3_unified_schur_witt_fold()
        self.assertTrue(t3["passed"])
        self.assertTrue(t3["block_drop_refutation_3334"]["block_drop_1x1_q_congruent"])
        self.assertTrue(t3["explicit_q_witness_3334_verified"])
        self.assertTrue(t3["mirror_billiard_2_3_refutation"]["single_shear_false_at_coprime"])

        # Additional branches: pivot swap in _mat_det_and_inv, s=D=0 block drop, negative square, m=2 block, non-even M gf2
        swap_res = mod.verify_schur_block_system([[0, 1], [1, 0]], [[1], [1]], [[0]])
        self.assertTrue(swap_res["q_congruence_exact"])
        zero_drop = mod.verify_schur_block_system([[1]], [[0]], [[0]])
        self.assertTrue(zero_drop["block_drop_1x1_q_congruent"])
        s0_d1 = mod.verify_schur_block_system([[1]], [[1]], [[1]])
        self.assertFalse(s0_d1["block_drop_1x1_q_congruent"])
        m2_res = mod.verify_schur_block_system([[1]], [[1, 0]], [[2, 0], [0, 3]])
        self.assertTrue(m2_res["q_congruence_exact"])
        self.assertFalse(m2_res["block_drop_1x1_q_congruent"])

        # _is_rational_square exact coverage (neg, zero boundary -> kills M029, square, non-square num/den)
        self.assertFalse(mod._is_rational_square(Fraction(-1, 4)))
        self.assertTrue(mod._is_rational_square(Fraction(0, 1)))
        self.assertTrue(mod._is_rational_square(Fraction(9, 16)))
        self.assertFalse(mod._is_rational_square(Fraction(2, 9)))
        self.assertFalse(mod._is_rational_square(Fraction(9, 2)))

        # Block & mirror R5 guards
        for bad_a, bad_b, bad_d in (({0: [1]}, [[1]], [[1]]), ([], [], [[1]]), ([[1]], [[1]], {0: [1]}), ([[1]], [[1]], []), ([[1]], {0: [1]}, [[1]]), ([[1]], [[1], [2]], [[1]])):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_schur_block_system(bad_a, bad_b, bad_d)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_BLOCK")
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.verify_schur_block_system([[0]], [[1]], [[1]])
        self.assertEqual(cm.exception.code, "SINGULAR_PIVOT")

        # Mirror boundary MAX_MIRROR_DIM allowed & both BoolOp arms of single_shear_false_at_coprime
        m_1_3 = mod.verify_mirror_billiard(1, 3)
        self.assertFalse(m_1_3["single_shear_false_at_coprime"])
        m_4_6 = mod.verify_mirror_billiard(4, 6)
        self.assertEqual(m_4_6["curves"], 2)
        self.assertFalse(m_4_6["single_shear_false_at_coprime"])
        self.assertEqual(mod.verify_mirror_billiard(1, mod.MAX_MIRROR_DIM)["curves"], 1)
        self.assertEqual(mod.verify_mirror_billiard(mod.MAX_MIRROR_DIM, 1)["curves"], 1)
        for bad_p, bad_q in ((mod.MAX_MIRROR_DIM + 1, 1), (1, mod.MAX_MIRROR_DIM + 1)):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_mirror_billiard(bad_p, bad_q)
            self.assertEqual(cm.exception.code, "MIRROR_TOO_LARGE")

    def test_06_live_transcripts_ablation_certificate_and_cli(self) -> None:
        cert = mod.build_certificate(TRACK_DIR)
        mod.validate_certificate_payload(cert)
        self.assertTrue(cert["all_passed"])
        self.assertEqual(cert["live_pilot1_transcripts"]["total_turns"], 63)
        self.assertEqual(cert["live_pilot1_transcripts"]["total_pass_witness"], 51)
        self.assertEqual(cert["live_pilot1_transcripts"]["total_repairs"], 20)
        self.assertEqual(cert["live_pilot1_transcripts"]["total_cross_seat_compositions"], 30)
        self.assertEqual(cert["ablation_s150b_summary"]["arm_count"], 5)
        self.assertEqual(cert["ablation_s150b_summary"]["matched_turn_budget_per_arm"], 21)

        # Missing transcript & missing dossier & budget mismatch guards
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_live_pilot1_transcripts(tmp_dir)
            self.assertEqual(cm.exception.code, "PILOT1_MISSING")
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.build_ablation_s150b_prompts(tmp_dir)
            self.assertEqual(cm.exception.code, "DOSSIER_MISSING")

            # Half-present live_pilot1 (session present, turns missing -> kills 2nd BoolOp arm!)
            lp = tmp_dir / "live_pilot1"
            lp.mkdir()
            shutil.copy(TRACK_DIR / "live_pilot1/topic1_continuum_session.json", lp / "topic1_continuum_session.json")
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_live_pilot1_transcripts(tmp_dir)
            self.assertEqual(cm.exception.code, "PILOT1_MISSING")

            # Tampered transcript_sha256 & valid-rehashed-but-wrong-metric
            shutil.copytree(TRACK_DIR / "live_pilot1", tmp_dir / "lp2")
            sp = tmp_dir / "lp2/topic1_continuum_session.json"
            s_obj = json.loads(sp.read_text(encoding="utf-8"))
            s_bad = copy.deepcopy(s_obj)
            s_bad["transcript_sha256"] = "0" * 64
            (lp / "topic1_continuum_session.json").write_text(json.dumps(s_bad), encoding="utf-8")
            shutil.copy(TRACK_DIR / "live_pilot1/topic1_continuum_turns.json", lp / "topic1_continuum_turns.json")
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_live_pilot1_transcripts(tmp_dir)
            self.assertEqual(cm.exception.code, "TRANSCRIPT_SHA_MISMATCH")

            # Valid self-hash but wrong expected digest -> hits 2nd BoolOp arm of TRANSCRIPT_SHA_MISMATCH
            s_rehash = copy.deepcopy(s_obj)
            s_rehash["turn_count"] = 20
            b = {k: v for k, v in s_rehash.items() if k != "transcript_sha256"}
            s_rehash["transcript_sha256"] = hashlib.sha256(mod.canonical_json_bytes(b)).hexdigest()
            (lp / "topic1_continuum_session.json").write_text(json.dumps(s_rehash), encoding="utf-8")
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.verify_live_pilot1_transcripts(tmp_dir)
            self.assertEqual(cm.exception.code, "TRANSCRIPT_SHA_MISMATCH")

            # Metric mismatch with mocked expected SHA
            fake_specs = ((
                "topic1_continuum",
                "live_pilot1/topic1_continuum_session.json",
                "live_pilot1/topic1_continuum_turns.json",
                s_rehash["transcript_sha256"],
                16, 5, 5, 9, 2, 3,
            ),)
            with mock.patch.object(mod, "PILOT1_EXPECTED_SESSIONS", fake_specs):
                with self.assertRaises(mod.Pilot1Error) as cm:
                    mod.verify_live_pilot1_transcripts(tmp_dir)
                self.assertEqual(cm.exception.code, "PILOT1_METRIC_MISMATCH")

        with mock.patch.object(mod, "MATCHED_TURN_BUDGET", 20):
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.build_ablation_s150b_prompts(TRACK_DIR)
            self.assertEqual(cm.exception.code, "BUDGET_MISMATCH")

        # Certificate tamper refusals
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_TYPE")
        bad_k = copy.deepcopy(cert)
        bad_k["extra"] = 1
        with self.assertRaises(mod.Pilot1Error) as cm:
            mod.validate_certificate_payload(bad_k)
        self.assertEqual(cm.exception.code, "BAD_CERT_KEYS")
        for field, val, code in (
            ("schema", "wrong", "BAD_SCHEMA"),
            ("prereg_w19_amendment1_sha256", "0" * 64, "BAD_PREREG"),
            ("prereg_w19_amendment2_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("all_passed", False, "GATES_NOT_ALL_PASSED"),
        ):
            t = copy.deepcopy(cert)
            t[field] = val
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, code)
        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["payload_sha256"] = bad_sha
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "PAYLOAD_SHA_MISMATCH")
        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["certificate_sha256"] = bad_sha
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "CERT_SHA_MISMATCH")

        # CLI standalone, write, check, emit-ablation, forged mismatch, missing file rc=2
        with tempfile.TemporaryDirectory() as tmp:
            tp = Path(tmp)
            cp = tp / "cert.json"
            ap = tp / "ablation.json"
            buf = io.StringIO()
            with mock.patch("sys.stdout", buf):
                self.assertEqual(mod.main(["--track-dir", str(TRACK_DIR), "--standalone"]), 0)
            self.assertEqual(json.loads(buf.getvalue())["certificate_sha256"], cert["certificate_sha256"])

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                self.assertEqual(mod.main(["--track-dir", str(TRACK_DIR), "--write", str(cp)]), 0)
            self.assertEqual(json.loads(buf_w.getvalue())["status"], "WRITTEN")

            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                self.assertEqual(mod.main(["--track-dir", str(TRACK_DIR), "--check", str(cp)]), 0)
            self.assertEqual(json.loads(buf_c.getvalue())["status"], "PASS")

            buf_a = io.StringIO()
            with mock.patch("sys.stdout", buf_a):
                self.assertEqual(mod.main(["--track-dir", str(TRACK_DIR), "--emit-ablation", str(ap)]), 0)
            self.assertEqual(json.loads(buf_a.getvalue())["status"], "EMITTED")

            forged = copy.deepcopy(cert)
            forged["ablation_s150b_summary"]["arm_count"] = 99
            p = {k: v for k, v in forged.items() if k not in ("payload_sha256", "certificate_sha256")}
            forged["payload_sha256"] = hashlib.sha256(mod.canonical_json_bytes(p)).hexdigest()
            b = {k: v for k, v in forged.items() if k != "certificate_sha256"}
            forged["certificate_sha256"] = hashlib.sha256(mod.canonical_json_bytes(b)).hexdigest()
            fp = tp / "forged.json"
            fp.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(mod.Pilot1Error) as cm:
                mod.check_certificate_file(fp, TRACK_DIR)
            self.assertEqual(cm.exception.code, "LIVE_RECOMPUTE_MISMATCH")

            err = io.StringIO()
            with mock.patch("sys.stderr", err):
                self.assertEqual(mod.main(["--track-dir", str(TRACK_DIR), "--check", str(tp / "missing.json")]), 2)
            self.assertIn("READ_OR_JSON_ERR", err.getvalue())


if __name__ == "__main__":
    unittest.main()
