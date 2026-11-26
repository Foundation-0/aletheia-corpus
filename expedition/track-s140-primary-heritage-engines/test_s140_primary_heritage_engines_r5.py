#!/usr/bin/env python3
"""Fail-closed R5 & mutation-killing test suite for Track S140 primary heritage engines.

Enforces:
  - Zero AST float literals and zero float() calls across both verifier and test modules.
  - Zero bare assert statements (all checks survive python3 -O).
  - Full truth-table coverage of every boolean predicate (killing all and <-> or BoolOp swaps).
  - Full negative guard coverage (killing all require_ok guard-drop / negation mutants).
  - In-memory monkeypatch R5 refusal tests proving build_s140_certificate() fails closed.
  - Re-signed tamper refusal coverage on every validated certificate field and SHA-256 digest.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verify_s140_primary_heritage_engines as s140


VERIFIER_PATH = SCRIPT_DIR / "verify_s140_primary_heritage_engines.py"
TEST_PATH = Path(__file__).resolve()


def resign_cert(cert: dict) -> dict:
    """Recompute payload_sha256 and certificate_sha256 so individual field guards are isolated."""
    unsigned = {
        k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")
    }
    cert["payload_sha256"] = s140.sha256_bytes(s140.canonical_json_bytes(unsigned))
    with_p = dict(unsigned)
    with_p["payload_sha256"] = cert["payload_sha256"]
    cert["certificate_sha256"] = s140.sha256_bytes(s140.canonical_json_bytes(with_p))
    return cert


class TestS140AstAndHygieneGates(unittest.TestCase):
    """Static AST hygiene gates: zero floats, zero bare asserts, zero path leaks."""

    def test_zero_ast_floats_and_zero_bare_asserts(self) -> None:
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
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(
                        node.func.id,
                        "float",
                        f"Forbidden float() call in {path.name}:{getattr(node, 'lineno', 0)}",
                    )
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"Forbidden bare assert in {path.name}:{getattr(node, 'lineno', 0)}",
                )

    def test_no_user_path_leaks_in_source_or_certificate(self) -> None:
        forbidden_tokens = ("/" + "home" + "/", "/" + "Users" + "/")
        cert = s140.build_s140_certificate()
        cert_text = s140.format_canonical_certificate_json(cert)
        for text in (VERIFIER_PATH.read_text(encoding="utf-8"), cert_text):
            for tok in forbidden_tokens:
                self.assertNotIn(tok, text)


class TestS140PrimitivesAndPredicates(unittest.TestCase):
    """Exact truth-table and boundary coverage for primitives, helpers, and BoolOp predicates."""

    def test_require_ok_and_require_fraction(self) -> None:
        s140.require_ok(True, "ok")
        with self.assertRaisesRegex(ValueError, "boom"):
            s140.require_ok(False, "boom")

        half = Fraction(1, 2)
        self.assertEqual(s140.require_fraction(half, "half"), half)
        for bad in (1, True, "1/2", None):
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s140.require_fraction(bad, "bad")

    def test_is_exact_int_truth_table(self) -> None:
        self.assertTrue(s140.is_exact_int(0))
        self.assertTrue(s140.is_exact_int(-5))
        self.assertFalse(s140.is_exact_int(True))
        self.assertFalse(s140.is_exact_int(False))
        self.assertFalse(s140.is_exact_int("0"))
        self.assertFalse(s140.is_exact_int(Fraction(1, 1)))

    def test_is_sha256_hex_truth_table(self) -> None:
        valid = "a" * 64
        self.assertTrue(s140.is_sha256_hex(valid))
        self.assertTrue(s140.is_sha256_hex("0123456789abcdef" * 4))
        self.assertFalse(s140.is_sha256_hex(123))
        self.assertFalse(s140.is_sha256_hex("a" * 63))
        self.assertFalse(s140.is_sha256_hex("a" * 65))
        self.assertFalse(s140.is_sha256_hex("A" + "a" * 63))
        self.assertFalse(s140.is_sha256_hex("g" + "a" * 63))

    def test_is_strict_open_bracket_q_truth_table(self) -> None:
        f0 = Fraction(0, 1)
        f1 = Fraction(1, 1)
        f2 = Fraction(2, 1)
        self.assertTrue(s140.is_strict_open_bracket_q(f0, f1, f2))
        self.assertFalse(s140.is_strict_open_bracket_q(f1, f1, f2))
        self.assertFalse(s140.is_strict_open_bracket_q(f2, f1, f2))
        self.assertFalse(s140.is_strict_open_bracket_q(f0, f2, f2))
        self.assertFalse(s140.is_strict_open_bracket_q(f0, f2, f1))
        self.assertFalse(s140.is_strict_open_bracket_q(f2, f1, f0))
        with self.assertRaisesRegex(ValueError, "lo must be Fraction"):
            s140.is_strict_open_bracket_q(0, f1, f2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "val must be Fraction"):
            s140.is_strict_open_bracket_q(f0, 1, f2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "hi must be Fraction"):
            s140.is_strict_open_bracket_q(f0, f1, 2)  # type: ignore[arg-type]

    def test_is_valid_sexagesimal_tail_digit_truth_table(self) -> None:
        self.assertTrue(s140.is_valid_sexagesimal_tail_digit(0))
        self.assertTrue(s140.is_valid_sexagesimal_tail_digit(59))
        self.assertFalse(s140.is_valid_sexagesimal_tail_digit(-1))
        self.assertFalse(s140.is_valid_sexagesimal_tail_digit(60))
        self.assertFalse(s140.is_valid_sexagesimal_tail_digit(True))
        self.assertFalse(s140.is_valid_sexagesimal_tail_digit("10"))

    def test_has_strict_sign_change_bracket_q_truth_table(self) -> None:
        pos = Fraction(1, 1)
        neg = Fraction(-1, 1)
        zero = Fraction(0, 1)
        self.assertTrue(s140.has_strict_sign_change_bracket_q(pos, neg, pos))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(zero, neg, pos))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(neg, neg, pos))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(pos, zero, pos))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(pos, pos, pos))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(pos, neg, zero))
        self.assertFalse(s140.has_strict_sign_change_bracket_q(pos, neg, neg))
        with self.assertRaisesRegex(ValueError, "g0 must be Fraction"):
            s140.has_strict_sign_change_bracket_q(1, neg, pos)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "g_mid must be Fraction"):
            s140.has_strict_sign_change_bracket_q(pos, -1, pos)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "g1 must be Fraction"):
            s140.has_strict_sign_change_bracket_q(pos, neg, 1)  # type: ignore[arg-type]

    def test_is_oblique_spherical_cosines_q_truth_table(self) -> None:
        nz = Fraction(1, 3)
        neg = Fraction(-2, 5)
        z = Fraction(0, 1)
        self.assertTrue(s140.is_oblique_spherical_cosines_q(nz, neg, nz))
        self.assertFalse(s140.is_oblique_spherical_cosines_q(z, neg, nz))
        self.assertFalse(s140.is_oblique_spherical_cosines_q(nz, z, nz))
        self.assertFalse(s140.is_oblique_spherical_cosines_q(nz, neg, z))
        self.assertFalse(s140.is_oblique_spherical_cosines_q(z, z, z))
        with self.assertRaisesRegex(ValueError, "cos_big_a must be Fraction"):
            s140.is_oblique_spherical_cosines_q(1, neg, nz)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "cos_big_b must be Fraction"):
            s140.is_oblique_spherical_cosines_q(nz, 1, nz)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "cos_big_c must be Fraction"):
            s140.is_oblique_spherical_cosines_q(nz, neg, 1)  # type: ignore[arg-type]

    def test_all_four_engines_certified_truth_table(self) -> None:
        self.assertTrue(s140.all_four_engines_certified(True, True, True, True))
        self.assertFalse(s140.all_four_engines_certified(False, True, True, True))
        self.assertFalse(s140.all_four_engines_certified(True, False, True, True))
        self.assertFalse(s140.all_four_engines_certified(True, True, False, True))
        self.assertFalse(s140.all_four_engines_certified(True, True, True, False))
        self.assertFalse(s140.all_four_engines_certified(False, False, False, False))

    def test_q_serialization_and_parsing(self) -> None:
        self.assertEqual(s140.q_to_str(Fraction(-6, 8)), "-3/4")
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.q_to_str(3)  # type: ignore[arg-type]

        self.assertEqual(s140.str_to_q("-3/4", "val"), Fraction(-3, 4))
        self.assertEqual(s140.str_to_q("0/1", "val"), Fraction(0, 1))
        for bad in (123, "3", "1/2/3", "/2", "1/", "a/2", "1/b", "1/0", "1/-2", "2/4"):
            with self.assertRaises(ValueError):
                s140.str_to_q(bad, "val")

    def test_exact_sqrt_q(self) -> None:
        self.assertEqual(s140.exact_sqrt_q(Fraction(0, 1), "z"), Fraction(0, 1))
        self.assertEqual(s140.exact_sqrt_q(Fraction(25, 49), "sq"), Fraction(5, 7))
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.exact_sqrt_q(4, "bad")  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "non-negative"):
            s140.exact_sqrt_q(Fraction(-1, 4), "neg")
        with self.assertRaisesRegex(ValueError, "numerator is not a perfect square"):
            s140.exact_sqrt_q(Fraction(2, 9), "num")
        with self.assertRaisesRegex(ValueError, "denominator is not a perfect square"):
            s140.exact_sqrt_q(Fraction(9, 2), "den")


class TestS140ProvenanceVerification(unittest.TestCase):
    """Synthetic and live tests for primary-source corpus SHA-256 and UTF-8 slice guards."""

    def test_synthetic_corpus_verification_and_all_tamper_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sample_bytes = "سطر أول\nسطر ثانٍ في تسطيح الكرة\n".encode("utf-8")
            digest = hashlib.sha256(sample_bytes).hexdigest()
            rel = s140.CORPUS_NAMESPACE + "/sub/doc.md"
            target = root / "sub" / "doc.md"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(sample_bytes)

            full_len = len(sample_bytes)
            full_sha = hashlib.sha256(sample_bytes[0:full_len]).hexdigest()
            one_byte_sha = hashlib.sha256(sample_bytes[full_len - 1 : full_len]).hexdigest()

            spec = (
                {
                    "source_id": "s1",
                    "engine": "A",
                    "rel_path": rel,
                    "bytes": full_len,
                    "lines": 2,
                    "sha256": digest,
                },
            )
            sl_spec = (
                {
                    "slice_id": "sl_full",
                    "source_id": "s1",
                    "line_anchor": "L1-L2",
                    "byte_start": 0,
                    "byte_end": full_len,
                    "slice_sha256": full_sha,
                },
                {
                    "slice_id": "sl_tail",
                    "source_id": "s1",
                    "line_anchor": "L2",
                    "byte_start": full_len - 1,
                    "byte_end": full_len,
                    "slice_sha256": one_byte_sha,
                },
            )
            recs = s140.verify_corpus_against_root(root, spec, sl_spec)
            self.assertEqual(len(recs), 1)
            self.assertEqual(recs[0]["sha256"], digest)

            with self.assertRaisesRegex(ValueError, "does not exist"):
                s140.verify_corpus_against_root(root / "missing", spec, sl_spec)

            bad_rel_type = ({**spec[0], "rel_path": 123},)
            with self.assertRaisesRegex(ValueError, "rel_path must be str"):
                s140.verify_corpus_against_root(root, bad_rel_type, ())

            bad_prefix = ({**spec[0], "rel_path": "wrong/sub/doc.md"},)
            with self.assertRaisesRegex(ValueError, "must start with corpus namespace"):
                s140.verify_corpus_against_root(root, bad_prefix, ())

            bad_traverse = ({**spec[0], "rel_path": s140.CORPUS_NAMESPACE + "/../secret.md"},)
            with self.assertRaisesRegex(ValueError, "must not traverse upward"):
                s140.verify_corpus_against_root(root, bad_traverse, ())

            bad_missing = ({**spec[0], "rel_path": s140.CORPUS_NAMESPACE + "/sub/nope.md"},)
            with self.assertRaisesRegex(ValueError, "missing primary corpus file"):
                s140.verify_corpus_against_root(root, bad_missing, ())

            bad_bytes = ({**spec[0], "bytes": full_len + 1},)
            with self.assertRaisesRegex(ValueError, "byte count mismatch"):
                s140.verify_corpus_against_root(root, bad_bytes, ())

            bad_lines = ({**spec[0], "lines": 3},)
            with self.assertRaisesRegex(ValueError, "line count mismatch"):
                s140.verify_corpus_against_root(root, bad_lines, ())

            bad_sha = ({**spec[0], "sha256": "0" * 64},)
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                s140.verify_corpus_against_root(root, bad_sha, ())

            with self.assertRaisesRegex(ValueError, "unknown source_id"):
                s140.verify_corpus_against_root(root, spec, ({**sl_spec[0], "source_id": "nope"},))

            with self.assertRaisesRegex(ValueError, "byte_start must be int"):
                s140.verify_corpus_against_root(root, spec, ({**sl_spec[0], "byte_start": True},))

            with self.assertRaisesRegex(ValueError, "byte_end must be int"):
                s140.verify_corpus_against_root(root, spec, ({**sl_spec[0], "byte_end": "15"},))

            with self.assertRaisesRegex(ValueError, "byte_start must be non-negative"):
                s140.verify_corpus_against_root(root, spec, ({**sl_spec[0], "byte_start": -1},))

            with self.assertRaisesRegex(ValueError, "byte_start must be < byte_end"):
                s140.verify_corpus_against_root(root, spec, ({**sl_spec[0], "byte_start": 5, "byte_end": 5},))

            with self.assertRaisesRegex(ValueError, "byte_end exceeds source byte length"):
                s140.verify_corpus_against_root(
                    root, spec, ({**sl_spec[0], "byte_end": full_len + 1},)
                )

            with self.assertRaisesRegex(ValueError, "slice_sha256 mismatch"):
                s140.verify_corpus_against_root(
                    root, spec, ({**sl_spec[0], "slice_sha256": "f" * 64},)
                )

    def test_prereg_resolution_and_fallback(self) -> None:
        self.assertEqual(s140.resolve_prereg_sha256(), s140.PREREG_PINNED_SHA256)
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "missing.md"
            self.assertEqual(s140.resolve_prereg_sha256(missing), s140.PREREG_PINNED_SHA256)
            tampered = Path(tmp) / "tampered.md"
            tampered.write_bytes(b"corrupted")
            with self.assertRaisesRegex(ValueError, "pre-registration SHA-256 mismatch"):
                s140.resolve_prereg_sha256(tampered)

        with mock.patch.dict(s140.os.environ, {"HOME": "/nonexistent_s140_dir"}, clear=False):
            manifest = s140.build_provenance_manifest(corpus_root=None)
            self.assertEqual(len(manifest["primary_sources"]), 9)
        with mock.patch.dict(s140.os.environ, {"HOME": ""}, clear=False):
            manifest_empty = s140.build_provenance_manifest(corpus_root=None)
            self.assertEqual(len(manifest_empty["primary_sources"]), 9)


class TestS140FourClassicalEngines(unittest.TestCase):
    """Exact algebraic identities and boundary / guard refusal tests for Engines A, B, C, D."""

    def test_engine_a_identities_and_guards(self) -> None:
        x, y, z = s140.stereographic_inverse_s2_q(Fraction(0, 1), Fraction(0, 1))
        self.assertEqual((x, y, z), (Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1)))
        self.assertEqual(s140.stereographic_forward_r2_q(x, y, z), (Fraction(0, 1), Fraction(0, 1)))

        with self.assertRaisesRegex(ValueError, "u must be Fraction"):
            s140.stereographic_inverse_s2_q(0, Fraction(0, 1))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "v must be Fraction"):
            s140.stereographic_inverse_s2_q(Fraction(0, 1), 0)  # type: ignore[arg-type]

        with self.assertRaisesRegex(ValueError, "unit sphere"):
            s140.stereographic_forward_r2_q(Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
        with self.assertRaisesRegex(ValueError, "North Pole"):
            s140.stereographic_forward_r2_q(Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))
        for idx in range(3):
            args = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
            args[idx] = 0  # type: ignore[call-overload]
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s140.stereographic_forward_r2_q(*args)  # type: ignore[arg-type]

        with self.assertRaisesRegex(ValueError, "u must be Fraction"):
            s140.stereographic_conformal_metric_q(1, Fraction(0, 1))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "v must be Fraction"):
            s140.stereographic_conformal_metric_q(Fraction(0, 1), 1)  # type: ignore[arg-type]

        with self.assertRaisesRegex(ValueError, "non-degenerate circle"):
            s140.spherical_plane_circle_image_q(
                Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(1, 1)
            )
        for pos in range(4):
            c_args = [Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(0, 1)]
            c_args[pos] = 1  # type: ignore[call-overload]
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s140.spherical_plane_circle_image_q(*c_args)  # type: ignore[arg-type]

        for pos in range(3):
            w_args = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)]
            w_args[pos] = 1  # type: ignore[call-overload]
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s140.cayley_ray_and_s3_spinor_q(*w_args)  # type: ignore[arg-type]

        # Test Hamilton quaternion non-commutativity i * j = k, j * i = -k, j * k = i, k * i = j
        qi = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        qj = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
        qk = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))
        neg_qk = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1))
        self.assertEqual(s140.quat_mul_q(qi, qj), qk)
        self.assertEqual(s140.quat_mul_q(qj, qi), neg_qk)
        self.assertEqual(s140.quat_mul_q(qj, qk), qi)
        self.assertEqual(s140.quat_mul_q(qk, qi), qj)

        with self.assertRaisesRegex(ValueError, "lie on S\\^3"):
            s140.cayley_s3_inverse_q(Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        with self.assertRaisesRegex(ValueError, "South Pole"):
            s140.cayley_s3_inverse_q(Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
        for pos in range(4):
            q_args = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
            q_args[pos] = 0  # type: ignore[call-overload]
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s140.cayley_s3_inverse_q(*q_args)  # type: ignore[arg-type]

        eng_a = s140.run_engine_a()
        self.assertTrue(eng_a["passed"])

    def test_engine_b_identities_and_guards(self) -> None:
        with self.assertRaisesRegex(ValueError, "strictly positive"):
            s140.sharaf_cubic_maximum_q(Fraction(0, 1))
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.sharaf_cubic_maximum_q(3)  # type: ignore[arg-type]

        with self.assertRaisesRegex(ValueError, "strictly positive"):
            s140.sharaf_cubic_deficit_q(Fraction(0, 1), Fraction(1, 1))
        with self.assertRaisesRegex(ValueError, "x_val must be Fraction"):
            s140.sharaf_cubic_deficit_q(Fraction(3, 1), 1)  # type: ignore[arg-type]

        at_neg_root = s140.sharaf_cubic_deficit_q(Fraction(3, 1), Fraction(-1, 1))
        self.assertEqual(at_neg_root["direct_deficit"], Fraction(0, 1))
        self.assertEqual(at_neg_root["factored_deficit"], Fraction(0, 1))

        with self.assertRaisesRegex(ValueError, "strictly positive"):
            s140.sharaf_formal_h_quotient_q(Fraction(0, 1), Fraction(1, 1), Fraction(1, 2))
        with self.assertRaisesRegex(ValueError, "non-zero"):
            s140.sharaf_formal_h_quotient_q(Fraction(3, 1), Fraction(1, 1), Fraction(0, 1))
        with self.assertRaisesRegex(ValueError, "a_param must be Fraction"):
            s140.sharaf_formal_h_quotient_q(3, Fraction(1, 1), Fraction(1, 2))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "x_val must be Fraction"):
            s140.sharaf_formal_h_quotient_q(Fraction(3, 1), 1, Fraction(1, 2))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "h_step must be Fraction"):
            s140.sharaf_formal_h_quotient_q(Fraction(3, 1), Fraction(1, 1), 1)  # type: ignore[arg-type]

        with self.assertRaisesRegex(ValueError, "a_param must be strictly positive"):
            s140.sharaf_positive_root_count_q(Fraction(0, 1), Fraction(1, 1))
        with self.assertRaisesRegex(ValueError, "c_param must be strictly positive"):
            s140.sharaf_positive_root_count_q(Fraction(3, 1), Fraction(0, 1))
        with self.assertRaisesRegex(ValueError, "c_param must be Fraction"):
            s140.sharaf_positive_root_count_q(Fraction(3, 1), 1)  # type: ignore[arg-type]

        eng_b = s140.run_engine_b()
        self.assertTrue(eng_b["passed"])

    def test_engine_c_identities_and_guards(self) -> None:
        a = (Fraction(0, 1), Fraction(0, 1))
        b = (Fraction(4, 1), Fraction(0, 1))
        c = (Fraction(0, 1), Fraction(3, 1))
        res = s140.menelaus_planar_transversal_q(a, b, c, Fraction(1, 3), Fraction(2, 5))
        self.assertEqual(res["signed_product"], Fraction(-1, 1))
        self.assertEqual(res["unsigned_product"], Fraction(1, 1))
        self.assertEqual(res["collinear_det"], Fraction(0, 1))

        for bad_lam in (Fraction(0, 1), Fraction(1, 1)):
            with self.assertRaisesRegex(ValueError, "lam"):
                s140.menelaus_planar_transversal_q(a, b, c, bad_lam, Fraction(2, 5))
        for bad_mu in (Fraction(0, 1), Fraction(1, 1)):
            with self.assertRaisesRegex(ValueError, "mu"):
                s140.menelaus_planar_transversal_q(a, b, c, Fraction(1, 3), bad_mu)
        with self.assertRaisesRegex(ValueError, "parallel"):
            s140.menelaus_planar_transversal_q(a, b, c, Fraction(1, 3), Fraction(2, 3))
        with self.assertRaisesRegex(ValueError, "collinear"):
            s140.menelaus_planar_transversal_q(
                a, b, (Fraction(2, 1), Fraction(0, 1)), Fraction(1, 3), Fraction(2, 5)
            )
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.menelaus_planar_transversal_q((0, Fraction(0, 1)), b, c, Fraction(1, 3), Fraction(2, 5))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.menelaus_planar_transversal_q((Fraction(0, 1), 0), b, c, Fraction(1, 3), Fraction(2, 5))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "lam must be Fraction"):
            s140.menelaus_planar_transversal_q(a, b, c, 1, Fraction(2, 5))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "mu must be Fraction"):
            s140.menelaus_planar_transversal_q(a, b, c, Fraction(1, 3), 1)  # type: ignore[arg-type]

        p1 = (Fraction(56, 65), Fraction(0, 1), Fraction(33, 65))
        p2 = (Fraction(0, 1), Fraction(15, 17), Fraction(8, 17))
        p3 = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))
        with self.assertRaisesRegex(ValueError, "positive orientation"):
            s140.spherical_law_of_sines_q(p2, p1, p3)
        with self.assertRaisesRegex(ValueError, "positive orientation"):
            s140.spherical_law_of_sines_q(p1, p1, p3)
        with self.assertRaisesRegex(ValueError, "unit norm"):
            s140.spherical_law_of_sines_q((Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)), p2, p3)
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.spherical_law_of_sines_q((1, Fraction(0, 1), Fraction(0, 1)), p2, p3)  # type: ignore[arg-type]

        # Test det3_q on full non-sparse 3x3 matrix to kill every cofactor sign/product mutant
        m1 = (Fraction(1, 1), Fraction(2, 1), Fraction(3, 1))
        m2 = (Fraction(4, 1), Fraction(5, 1), Fraction(6, 1))
        m3 = (Fraction(7, 1), Fraction(8, 1), Fraction(10, 1))
        self.assertEqual(s140.det3_q(m1, m2, m3), Fraction(-3, 1))

        eng_c = s140.run_engine_c()
        self.assertTrue(eng_c["passed"])

    def test_engine_d_identities_and_guards(self) -> None:
        self.assertEqual(s140.sexagesimal_to_q((0,)), Fraction(0, 1))
        self.assertEqual(s140.sexagesimal_to_q((1, 59, 10)) / Fraction(60, 1), Fraction(143, 4320))
        self.assertEqual(s140.sexagesimal_to_q((2, 4, 45)) / Fraction(60, 1), Fraction(499, 14400))

        with self.assertRaisesRegex(ValueError, "must be tuple"):
            s140.sexagesimal_to_q([1, 30])  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "non-empty"):
            s140.sexagesimal_to_q(())
        with self.assertRaisesRegex(ValueError, "leading sexagesimal place must be int"):
            s140.sexagesimal_to_q((True,))
        with self.assertRaisesRegex(ValueError, "non-negative"):
            s140.sexagesimal_to_q((-1, 10))
        for bad_tail in (-1, 60, True, "5"):
            with self.assertRaisesRegex(ValueError, "fractional sexagesimal digit"):
                s140.sexagesimal_to_q((1, bad_tail))  # type: ignore[arg-type]

        for bad_x in (Fraction(0, 1), Fraction(-1, 4), Fraction(1, 2), Fraction(3, 4)):
            with self.assertRaisesRegex(ValueError, "strictly in \\(0, 1/2\\)"):
                s140.arcsin_poly_bounds_q(bad_x)
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s140.arcsin_poly_bounds_q(0)  # type: ignore[arg-type]

        eng_d = s140.run_engine_d()
        self.assertTrue(eng_d["passed"])


class TestS140CertificateTamperAndMonkeypatchR5(unittest.TestCase):
    """Comprehensive re-signed certificate tamper refusal, monkeypatch R5, and CLI tests."""

    def test_certificate_field_by_field_resigned_tamper_refusal(self) -> None:
        base = s140.build_s140_certificate()
        s140.validate_certificate_payload(base)

        with self.assertRaisesRegex(ValueError, "root must be dict"):
            s140.validate_certificate_payload([])

        def assert_resigned_tamper_fails(mutator, pattern: str) -> None:
            bad = copy.deepcopy(base)
            mutator(bad)
            resign_cert(bad)
            with self.assertRaisesRegex(ValueError, pattern):
                s140.validate_certificate_payload(bad)

        assert_resigned_tamper_fails(lambda c: c.__setitem__("track_id", "S999"), "track_id")
        assert_resigned_tamper_fails(lambda c: c.__setitem__("schema_version", "wrong"), "schema_version")
        assert_resigned_tamper_fails(lambda c: c.__setitem__("arithmetic_domain", "floats"), "arithmetic_domain")
        assert_resigned_tamper_fails(lambda c: c.__setitem__("provenance", "bad"), "provenance must be dict")
        assert_resigned_tamper_fails(
            lambda c: c["provenance"].__setitem__("corpus_namespace", "bad"), "corpus_namespace"
        )
        assert_resigned_tamper_fails(
            lambda c: c["provenance"].__setitem__("prereg_rel_path", "bad"), "prereg_rel_path"
        )
        assert_resigned_tamper_fails(
            lambda c: c["provenance"].__setitem__("prereg_sha256", "0" * 64), "prereg_sha256"
        )
        assert_resigned_tamper_fails(
            lambda c: c["provenance"]["primary_sources"].pop(), "primary_sources"
        )
        assert_resigned_tamper_fails(
            lambda c: c["provenance"]["primary_excerpt_slices"].pop(), "primary_excerpt_slices"
        )
        assert_resigned_tamper_fails(lambda c: c.__setitem__("engines", "bad"), "engines must be dict")

        # Engine A re-signed tamper cases
        assert_resigned_tamper_fails(
            lambda c: c["engines"].__setitem__("engine_a", "bad"), "engine_a must be dict"
        )
        for flag, pat in (
            ("passed", "engine_a passed"),
            ("roundtrip_bijection_verified", "roundtrip flag"),
            ("circle_preservation_verified", "circle flag"),
            ("conformal_metric_verified", "conformal flag"),
            ("cayley_s3_isomorphism_verified", "cayley flag"),
        ):
            assert_resigned_tamper_fails(
                lambda c, f=flag: c["engines"]["engine_a"].__setitem__(f, False), pat
            )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"].__setitem__("witness_points", "bad"),
            "witness_points must be list",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"]["witness_points"].pop(),
            "5 witness points",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"]["witness_points"][0].__setitem__(
                "xyz", ["1/1", "1/1", "0/1"]
            ),
            "off S\\^2",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"]["witness_points"][1].__setitem__("uv", ["2/1", "0/1"]),
            "forward mismatch",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"]["witness_points"][0].__setitem__(
                "conformal_factor", "3/1"
            ),
            "conformal mismatch",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_a"]["witness_points"][0].__setitem__(
                "cayley_spinor_s3", ["0/1", "1/1", "0/1", "0/1"]
            ),
            "equatorial spinor mismatch",
        )

        # Engine B re-signed tamper cases
        assert_resigned_tamper_fails(
            lambda c: c["engines"].__setitem__("engine_b", "bad"), "engine_b must be dict"
        )
        for flag, pat in (
            ("passed", "engine_b passed"),
            ("deficit_identity_verified", "deficit flag"),
            ("formal_derivative_verified", "derivative flag"),
            ("trichotomy_verified", "trichotomy flag"),
        ):
            assert_resigned_tamper_fails(
                lambda c, f=flag: c["engines"]["engine_b"].__setitem__(f, False), pat
            )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"].__setitem__("witness_x_max", "5/2"), "x_max formula"
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"].__setitem__("witness_m_max", "5/1"), "m_max formula"
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"].__setitem__("trichotomy_cases", "bad"),
            "trichotomy_cases must be dict",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"]["trichotomy_cases"]["c_gt_m"].__setitem__(
                "positive_roots", 1
            ),
            "c_gt_m count",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"]["trichotomy_cases"]["c_eq_m"].__setitem__(
                "positive_roots", 2
            ),
            "c_eq_m count",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_b"]["trichotomy_cases"]["c_lt_m"].__setitem__(
                "positive_roots", 1
            ),
            "c_lt_m count",
        )

        # Engine C re-signed tamper cases
        assert_resigned_tamper_fails(
            lambda c: c["engines"].__setitem__("engine_c", "bad"), "engine_c must be dict"
        )
        for flag, pat in (
            ("passed", "engine_c passed"),
            ("menelaus_transversal_verified", "menelaus flag"),
            ("spherical_law_of_sines_verified", "spherical flag"),
        ):
            assert_resigned_tamper_fails(
                lambda c, f=flag: c["engines"]["engine_c"].__setitem__(f, False), pat
            )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_c"].__setitem__("menelaus_signed_product", "1/1"),
            "menelaus signed",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_c"].__setitem__("menelaus_unsigned_product", "2/1"),
            "menelaus unsigned",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_c"].__setitem__("spherical_witnesses", "bad"),
            "spherical_witnesses must be list",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_c"]["spherical_witnesses"].pop(),
            "4 spherical witnesses",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_c"]["spherical_witnesses"][0].__setitem__(
                "common_sine_law_ratio", "1/2"
            ),
            "sine law ratio mismatch",
        )

        # Engine D re-signed tamper cases (including exact equality boundary 31/3750!)
        assert_resigned_tamper_fails(
            lambda c: c["engines"].__setitem__("engine_d", "bad"), "engine_d must be dict"
        )
        for flag, pat in (
            ("passed", "engine_d passed"),
            ("exact_ratios_verified", "exact_ratios flag"),
            ("arcsin_bracket_within_one_arcsec", "arcsin flag"),
            ("strict_improvement_over_ptolemy", "improvement flag"),
        ):
            assert_resigned_tamper_fails(
                lambda c, f=flag: c["engines"]["engine_d"].__setitem__(f, False), pat
            )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("battani_qmax_over_60", "1/24"),
            "143/4320",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("battani_eccentricity_r60", "1/24"),
            "499/14400",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("half_chord_30deg_parts", "1/1"),
            "499/480",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("ptolemy_eccentricity_r60", "1/25"),
            "1/24 mismatch",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("abs_err_battani_qmax", "31/3750"),
            "qmax error not strictly below ptolemy",
        )
        assert_resigned_tamper_fails(
            lambda c: c["engines"]["engine_d"].__setitem__("abs_err_battani_eccentricity", "31/3750"),
            "eccentricity error not strictly below ptolemy",
        )

        assert_resigned_tamper_fails(
            lambda c: c.__setitem__("overall_passed", False), "overall_passed"
        )

        # Direct SHA-256 format & digest mismatch checks (without re-signing)
        for key, val, pat in (
            ("payload_sha256", "not_hex", "payload_sha256 must be 64-hex"),
            ("certificate_sha256", "not_hex", "certificate_sha256 must be 64-hex"),
            ("payload_sha256", "0" * 64, "payload_sha256 digest mismatch"),
            ("certificate_sha256", "0" * 64, "certificate_sha256 digest mismatch"),
        ):
            bad_hash = copy.deepcopy(base)
            bad_hash[key] = val
            with self.assertRaisesRegex(ValueError, pat):
                s140.validate_certificate_payload(bad_hash)

    def test_in_memory_monkeypatch_r5_refusal(self) -> None:
        with mock.patch.object(
            s140,
            "stereographic_inverse_s2_q",
            return_value=(Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)),
        ):
            with self.assertRaises(ValueError):
                s140.build_s140_certificate()

        bad_deficit = {
            "x_max": Fraction(2, 1),
            "m_max": Fraction(4, 1),
            "f_val": Fraction(0, 1),
            "direct_deficit": Fraction(4, 1),
            "factored_deficit": Fraction(5, 1),
        }
        with mock.patch.object(s140, "sharaf_cubic_deficit_q", return_value=bad_deficit):
            with self.assertRaises(ValueError):
                s140.build_s140_certificate()

        bad_menelaus = {
            "pt_d": (Fraction(0, 1), Fraction(0, 1)),
            "pt_e": (Fraction(0, 1), Fraction(0, 1)),
            "pt_f": (Fraction(0, 1), Fraction(0, 1)),
            "nu": Fraction(1, 2),
            "collinear_det": Fraction(0, 1),
            "signed_product": Fraction(2, 1),
            "unsigned_product": Fraction(2, 1),
        }
        with mock.patch.object(s140, "menelaus_planar_transversal_q", return_value=bad_menelaus):
            with self.assertRaises(ValueError):
                s140.build_s140_certificate()

        with mock.patch.object(s140, "sexagesimal_to_q", return_value=Fraction(1, 1)):
            with self.assertRaises(ValueError):
                s140.build_s140_certificate()

    def test_cli_write_check_json_and_subprocess_parity(self) -> None:
        if s140.DEFAULT_CERT_PATH.is_file():
            checked = s140.check_certificate_file(s140.DEFAULT_CERT_PATH)
            self.assertTrue(checked["overall_passed"])

        with tempfile.TemporaryDirectory() as tmp:
            cert_file = Path(tmp) / "cert.json"
            with self.assertRaisesRegex(ValueError, "certificate file not found"):
                s140.check_certificate_file(cert_file)

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                rc_w = s140.main(["--write", "--cert-path", str(cert_file)])
            self.assertEqual(rc_w, 0)
            self.assertIn("WROTE", buf_w.getvalue())

            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                rc_c = s140.main(["--check", "--cert-path", str(cert_file)])
            self.assertEqual(rc_c, 0)
            self.assertIn("PASS", buf_c.getvalue())

            buf_j = io.StringIO()
            with mock.patch("sys.stdout", buf_j):
                rc_j = s140.main(["--json"])
            self.assertEqual(rc_j, 0)
            self.assertEqual(buf_j.getvalue(), cert_file.read_text(encoding="utf-8"))

            cert_file.write_text(buf_j.getvalue() + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "formatting is not canonical"):
                s140.check_certificate_file(cert_file)

            diverged = json.loads(buf_j.getvalue())
            diverged["engines"]["engine_b"]["trichotomy_cases"]["c_gt_m"]["c"] = "6/1"
            resign_cert(diverged)
            cert_file.write_text(s140.format_canonical_certificate_json(diverged), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "diverges from live pure-Q oracle"):
                s140.check_certificate_file(cert_file)

            cmd = [sys.executable, "-I", "-B"]
            if "error" in sys.warnoptions:
                cmd.extend(["-W", "error"])
            cmd.extend([str(VERIFIER_PATH), "--json"])
            proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
            self.assertEqual(proc.stdout, buf_j.getvalue())


if __name__ == "__main__":
    unittest.main()
