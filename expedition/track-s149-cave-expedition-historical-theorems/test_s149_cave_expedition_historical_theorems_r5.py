#!/usr/bin/env python3
"""Fail-closed R5 & 100%-mutation-killing test suite for Track S149.

Enforces:
  - Zero AST float literals, zero float() calls, zero math.log, zero bare asserts.
  - Complete truth-table coverage of every ast.BoolOp predicate.
  - Complete negative boundary & guard coverage of every require_ok check.
  - Self-certifying 2x2-hyperbolic Bunch-Kaufman congruence tests (including pure zero-diagonal).
  - Re-signed field-by-field certificate tamper refusal & in-memory monkeypatch R5 refusal.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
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

import verify_s149_cave_expedition_historical_theorems as s149


VERIFIER_PATH = SCRIPT_DIR / "verify_s149_cave_expedition_historical_theorems.py"
TEST_PATH = Path(__file__).resolve()


def resign_cert(cert: dict) -> dict:
    """Recompute payload_sha256 and certificate_sha256 to isolate individual field guards."""
    unsigned = {
        k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")
    }
    cert["payload_sha256"] = s149.sha256_bytes(s149.canonical_json_bytes(unsigned))
    with_p = dict(unsigned)
    with_p["payload_sha256"] = cert["payload_sha256"]
    cert["certificate_sha256"] = s149.sha256_bytes(s149.canonical_json_bytes(with_p))
    return cert


class TestS149AstAndHygieneGates(unittest.TestCase):
    """Static AST hygiene gates: zero floats, zero logs, zero bare asserts, zero path leaks."""

    def test_zero_floats_zero_logs_zero_bare_asserts(self) -> None:
        forbidden_attrs = {"log", "log2", "log10", "log1p", "sin", "cos", "tan", "asin", "acos", "atan", "sqrt"}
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

    def test_no_user_path_leaks(self) -> None:
        forbidden_tokens = ("/" + "home" + "/", "/" + "Users" + "/")
        cert_text = s149.format_canonical_certificate_json(s149.build_s149_certificate())
        for text in (VERIFIER_PATH.read_text(encoding="utf-8"), cert_text):
            for tok in forbidden_tokens:
                self.assertNotIn(tok, text)


class TestS149PrimitivesBoolOpsAndQs2(unittest.TestCase):
    """Truth-table coverage for all BoolOp predicates, Qs2 field arithmetic, and helpers."""

    def test_require_ok_fraction_int_hex_ceil(self) -> None:
        s149.require_ok(True, "ok")
        with self.assertRaisesRegex(ValueError, "fail_msg"):
            s149.require_ok(False, "fail_msg")

        self.assertEqual(s149.require_fraction(Fraction(3, 5), "f"), Fraction(3, 5))
        for bad in (1, True, "3/5", None):
            with self.assertRaisesRegex(ValueError, "must be Fraction"):
                s149.require_fraction(bad, "bad")

        self.assertTrue(s149.is_exact_int(0))
        self.assertTrue(s149.is_exact_int(-7))
        self.assertFalse(s149.is_exact_int(True))
        self.assertFalse(s149.is_exact_int(False))
        self.assertFalse(s149.is_exact_int("3"))

        self.assertTrue(s149.is_sha256_hex("0123456789abcdef" * 4))
        self.assertFalse(s149.is_sha256_hex(42))
        self.assertFalse(s149.is_sha256_hex("a" * 63))
        self.assertFalse(s149.is_sha256_hex("a" * 65))
        self.assertFalse(s149.is_sha256_hex("A" + "a" * 63))
        self.assertFalse(s149.is_sha256_hex("g" + "a" * 63))

        self.assertEqual(s149.ceil_q(Fraction(4, 2)), 2)
        self.assertEqual(s149.ceil_q(Fraction(5, 2)), 3)
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s149.ceil_q(2)  # type: ignore[arg-type]

        self.assertEqual(s149.q_to_str(Fraction(-2, 4)), "-1/2")
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s149.q_to_str(2)  # type: ignore[arg-type]
        self.assertEqual(s149.str_to_q("-1/2", "x"), Fraction(-1, 2))
        for bad_s in (123, "3", "1/2/3", "/2", "1/", "a/2", "1/0", "1/-2", "2/4"):
            with self.assertRaises(ValueError):
                s149.str_to_q(bad_s, "x")

    def test_strict_open_bracket_and_inertia_compatibility_truth_tables(self) -> None:
        f0, f1, f2 = Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)
        self.assertTrue(s149.is_strict_open_bracket_q(f0, f1, f2))
        self.assertFalse(s149.is_strict_open_bracket_q(f1, f1, f2))
        self.assertFalse(s149.is_strict_open_bracket_q(f0, f2, f2))
        self.assertFalse(s149.is_strict_open_bracket_q(f2, f1, f0))
        with self.assertRaisesRegex(ValueError, "lo must be Fraction"):
            s149.is_strict_open_bracket_q(0, f1, f2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "val must be Fraction"):
            s149.is_strict_open_bracket_q(f0, 1, f2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "hi must be Fraction"):
            s149.is_strict_open_bracket_q(f0, f1, 2)  # type: ignore[arg-type]

        self.assertTrue(s149.are_inertias_congruence_compatible((4, 4, 0), (4, 4, 0)))
        self.assertFalse(s149.are_inertias_congruence_compatible((3, 4, 0), (4, 4, 0)))
        self.assertFalse(s149.are_inertias_congruence_compatible((4, 3, 0), (4, 4, 0)))
        self.assertFalse(s149.are_inertias_congruence_compatible((4, 4, 1), (4, 4, 0)))

        self.assertTrue(s149.all_three_theorems_certified(True, True, True))
        self.assertFalse(s149.all_three_theorems_certified(False, True, True))
        self.assertFalse(s149.all_three_theorems_certified(True, False, True))
        self.assertFalse(s149.all_three_theorems_certified(True, True, False))

    def test_farkas_4ray_truth_table_all_branches(self) -> None:
        # 1) All 4 rays pass: constant [1, 1]
        u1 = (Fraction(1, 1), Fraction(1, 1))
        r_all = s149.farkas_4ray_log_concave_status_q((u1, u1, u1, u1))
        self.assertTrue(r_all["global_4ray_ok"])

        # 2) ray_10 fails while ray_01 passes
        r_10_fail = s149.farkas_4ray_log_concave_status_q(
            (
                (Fraction(10, 1), Fraction(10, 1)),
                (Fraction(1, 1), Fraction(2, 1)),
                (Fraction(1, 1), Fraction(10, 1)),
                (Fraction(1, 1), Fraction(1, 1)),
            )
        )
        self.assertFalse(r_10_fail["ray_10"])
        self.assertTrue(r_10_fail["ray_01"])
        self.assertFalse(r_10_fail["local_3pt_ok"])
        self.assertFalse(r_10_fail["global_4ray_ok"])

        # 3) ray_10 passes while ray_01 fails
        r_01_fail = s149.farkas_4ray_log_concave_status_q(
            (
                (Fraction(1, 1), Fraction(1, 1)),
                (Fraction(1, 1), Fraction(10, 1)),
                (Fraction(1, 1), Fraction(2, 1)),
                (Fraction(10, 1), Fraction(10, 1)),
            )
        )
        self.assertTrue(r_01_fail["ray_10"])
        self.assertFalse(r_01_fail["ray_01"])
        self.assertFalse(r_01_fail["local_3pt_ok"])

        # 4) Local 3pt both pass; ray_21 fails while ray_12 passes!
        # Take y0_lo=4, y1=[1, 3], y2=[2, 4], y3_lo=2:
        #   ray_10: 4*2 = 8 <= 9 (T); ray_01: 1*2 = 2 <= 16 (T);
        #   ray_21: 16*2 = 32 <= 27 (F!); ray_12: 4*4 = 16 <= 64 (T!)
        r_21_only = s149.farkas_4ray_log_concave_status_q(
            (
                (Fraction(4, 1), Fraction(5, 1)),
                (Fraction(1, 1), Fraction(3, 1)),
                (Fraction(2, 1), Fraction(4, 1)),
                (Fraction(2, 1), Fraction(5, 1)),
            )
        )
        self.assertTrue(r_21_only["local_3pt_ok"])
        self.assertFalse(r_21_only["ray_21"])
        self.assertTrue(r_21_only["ray_12"])
        self.assertFalse(r_21_only["nonlocal_4pt_ok"])
        self.assertFalse(r_21_only["global_4ray_ok"])

        # 5) Local 3pt both pass; ray_21 passes while ray_12 fails!
        r_12_only = s149.farkas_4ray_log_concave_status_q(
            (
                (Fraction(2, 1), Fraction(5, 1)),
                (Fraction(2, 1), Fraction(4, 1)),
                (Fraction(1, 1), Fraction(3, 1)),
                (Fraction(4, 1), Fraction(5, 1)),
            )
        )
        self.assertTrue(r_12_only["local_3pt_ok"])
        self.assertTrue(r_12_only["ray_21"])
        self.assertFalse(r_12_only["ray_12"])
        self.assertFalse(r_12_only["nonlocal_4pt_ok"])

        with self.assertRaisesRegex(ValueError, "must be tuple"):
            s149.farkas_4ray_log_concave_status_q([])  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "length 4"):
            s149.farkas_4ray_log_concave_status_q((u1, u1, u1))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "must be > 0"):
            s149.farkas_4ray_log_concave_status_q(((Fraction(0, 1), Fraction(1, 1)), u1, u1, u1))
        with self.assertRaisesRegex(ValueError, "lo <= hi"):
            s149.farkas_4ray_log_concave_status_q(((Fraction(2, 1), Fraction(1, 1)), u1, u1, u1))
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s149.farkas_4ray_log_concave_status_q(((1, Fraction(1, 1)), u1, u1, u1))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "must be Fraction"):
            s149.farkas_4ray_log_concave_status_q(((Fraction(1, 1), 1), u1, u1, u1))  # type: ignore[arg-type]

    def test_qs2_field_and_sign_branches(self) -> None:
        with self.assertRaisesRegex(ValueError, "Qs2.a must be Fraction"):
            s149.Qs2(1, Fraction(0, 1))  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "Qs2.b must be Fraction"):
            s149.Qs2(Fraction(0, 1), 1)  # type: ignore[arg-type]

        z = s149.Qs2(Fraction(0, 1), Fraction(0, 1))
        self.assertEqual(z, s149.Qs2(Fraction(0, 1), Fraction(0, 1)))
        self.assertNotEqual(z, "not_qs2")
        self.assertNotEqual(z, s149.Qs2(Fraction(1, 1), Fraction(0, 1)))
        self.assertNotEqual(z, s149.Qs2(Fraction(0, 1), Fraction(1, 1)))
        self.assertFalse(z.is_strictly_positive())
        with self.assertRaisesRegex(ValueError, "division by zero"):
            z.inv()

        # Test all 4 sign quadrants for a + b*sqrt(2):
        # 1) a <= 0, b <= 0
        self.assertFalse(s149.Qs2(Fraction(-1, 1), Fraction(-1, 1)).is_strictly_positive())
        self.assertFalse(s149.Qs2(Fraction(-1, 1), Fraction(0, 1)).is_strictly_positive())
        self.assertFalse(s149.Qs2(Fraction(0, 1), Fraction(-1, 1)).is_strictly_positive())
        # 2) a >= 0, b >= 0 (not both zero)
        self.assertTrue(s149.Qs2(Fraction(1, 1), Fraction(0, 1)).is_strictly_positive())
        self.assertTrue(s149.Qs2(Fraction(0, 1), Fraction(1, 1)).is_strictly_positive())
        # 3) a > 0, b < 0: 3 - 2*sqrt(2) > 0 (9 > 8) vs 1 - 1*sqrt(2) < 0 (1 < 2)
        self.assertTrue(s149.Qs2(Fraction(3, 1), Fraction(-2, 1)).is_strictly_positive())
        self.assertFalse(s149.Qs2(Fraction(1, 1), Fraction(-1, 1)).is_strictly_positive())
        # 4) a < 0, b > 0: -1 + 1*sqrt(2) > 0 (1 < 2) vs -3 + 2*sqrt(2) < 0 (9 > 8)
        self.assertTrue(s149.Qs2(Fraction(-1, 1), Fraction(1, 1)).is_strictly_positive())
        self.assertFalse(s149.Qs2(Fraction(-3, 1), Fraction(2, 1)).is_strictly_positive())


class TestS149LinearAlgebraProvenanceAndTheorems(unittest.TestCase):
    """Guard, boundary, 2x2-hyperbolic pivot, and provenance tamper tests."""

    def test_provenance_tamper_and_standalone_fallback(self) -> None:
        prov = s149.verify_upstream_provenance()
        self.assertEqual(len(prov["upstream_certificates"]), 7)

        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            # Standalone empty directory fallback succeeds cleanly
            prov_empty = s149.verify_upstream_provenance(troot)
            self.assertEqual(prov_empty["prereg_w19_sha256"], s149.PREREG_W19_SHA256)

            # Tampered prereg file fails closed
            bad_prereg = troot / s149.PREREG_W19_REL
            bad_prereg.parent.mkdir(parents=True, exist_ok=True)
            bad_prereg.write_bytes(b"tampered")
            with self.assertRaisesRegex(ValueError, "prereg_w19 SHA-256 mismatch"):
                s149.verify_upstream_provenance(troot)
            bad_prereg.unlink()

            # Tampered upstream certificate file fails closed
            bad_s140 = troot / s149.UPSTREAM_CERT_PINS[2]["rel_path"]
            bad_s140.parent.mkdir(parents=True, exist_ok=True)
            bad_s140.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "upstream S140 cert SHA-256 mismatch"):
                s149.verify_upstream_provenance(troot)

    def test_linear_algebra_schur_and_hyperbolic_congruence_guards(self) -> None:
        with self.assertRaisesRegex(ValueError, "non-empty"):
            s149.exact_solve_q([], [])
        with self.assertRaisesRegex(ValueError, "rhs row count"):
            s149.exact_solve_q([[Fraction(1, 1)]], [])
        with self.assertRaisesRegex(ValueError, "singular"):
            s149.exact_solve_q(
                [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]],
                [[Fraction(1, 1)], [Fraction(1, 1)]],
            )
        # Exercise row swap in exact_solve_q & exact_rank_q
        sol = s149.exact_solve_q(
            [[Fraction(0, 1), Fraction(2, 1)], [Fraction(4, 1), Fraction(0, 1)]],
            [[Fraction(6, 1)], [Fraction(8, 1)]],
        )
        self.assertEqual(sol, [[Fraction(2, 1)], [Fraction(3, 1)]])

        with self.assertRaisesRegex(ValueError, "non-empty"):
            s149.exact_rank_q([])
        self.assertEqual(s149.exact_rank_q([[Fraction(3, 1)]]), 1)
        self.assertEqual(
            s149.exact_rank_q(
                [[Fraction(0, 1), Fraction(2, 1)], [Fraction(3, 1), Fraction(0, 1)]]
            ),
            2,
        )

        # Conductance Laplacian guards
        e_ok = [(0, 1, Fraction(1, 1))]
        with self.assertRaisesRegex(ValueError, "must be int"):
            s149.build_conductance_laplacian_q(True, e_ok)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, ">= 2"):
            s149.build_conductance_laplacian_q(1, e_ok)
        with self.assertRaisesRegex(ValueError, "non-empty"):
            s149.build_conductance_laplacian_q(2, [])
        with self.assertRaisesRegex(ValueError, "conductance must be > 0"):
            s149.build_conductance_laplacian_q(2, [(0, 1, Fraction(0, 1))])
        with self.assertRaisesRegex(ValueError, "u < 0"):
            s149.build_conductance_laplacian_q(2, [(-1, 1, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "u >= n_nodes"):
            s149.build_conductance_laplacian_q(2, [(2, 1, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "v < 0"):
            s149.build_conductance_laplacian_q(2, [(0, -1, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "v >= n_nodes"):
            s149.build_conductance_laplacian_q(2, [(0, 2, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "self-loop"):
            s149.build_conductance_laplacian_q(2, [(0, 0, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "shunt conductance must be >= 0"):
            s149.build_conductance_laplacian_q(2, e_ok, [(0, Fraction(-1, 2))])
        with self.assertRaisesRegex(ValueError, "shunt node < 0"):
            s149.build_conductance_laplacian_q(2, e_ok, [(-1, Fraction(0, 1))])
        with self.assertRaisesRegex(ValueError, "shunt node >= n_nodes"):
            s149.build_conductance_laplacian_q(2, e_ok, [(2, Fraction(0, 1))])
        # Zero shunt boundary (>= 0) succeeds
        lap_zero_shunt = s149.build_conductance_laplacian_q(2, e_ok, [(0, Fraction(0, 1))])
        self.assertEqual(lap_zero_shunt[0][0], Fraction(1, 1))

        # Schur guards
        with self.assertRaisesRegex(ValueError, "dim must be >= 2"):
            s149.schur_pushforward_with_congruence_q([[Fraction(1, 1)]], (0,))
        with self.assertRaisesRegex(ValueError, "boundary must be non-empty"):
            s149.schur_pushforward_with_congruence_q(lap_zero_shunt, ())
        with self.assertRaisesRegex(ValueError, "interior must be non-empty"):
            s149.schur_pushforward_with_congruence_q(lap_zero_shunt, (0, 1))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            s149.schur_pushforward_with_congruence_q(
                s149.build_conductance_laplacian_q(3, [(0, 1, Fraction(1, 1)), (1, 2, Fraction(1, 1))]),
                (0, 0),
            )
        with self.assertRaisesRegex(ValueError, "boundary index < 0"):
            s149.schur_pushforward_with_congruence_q(lap_zero_shunt, (-1,))
        with self.assertRaisesRegex(ValueError, "boundary index >= n"):
            s149.schur_pushforward_with_congruence_q(lap_zero_shunt, (2,))

        # Congruence inertia guards + pure zero-diagonal hyperbolic 2x2 & zero-block matrices!
        with self.assertRaisesRegex(ValueError, "non-empty"):
            s149.certified_symmetric_congruence_inertia_q([])
        with self.assertRaisesRegex(ValueError, "square"):
            s149.certified_symmetric_congruence_inertia_q([[Fraction(1, 1), Fraction(0, 1)]])
        with self.assertRaisesRegex(ValueError, "symmetric"):
            s149.certified_symmetric_congruence_inertia_q(
                [[Fraction(1, 1), Fraction(2, 1)], [Fraction(3, 1), Fraction(1, 1)]]
            )
        # Pure 3x3 zero-diagonal matrix with off-diagonal at (0, 2) -> exercises 2x2 hyperbolic branch + swap!
        hyp3 = [
            [Fraction(0, 1), Fraction(0, 1), Fraction(5, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(5, 1), Fraction(0, 1), Fraction(0, 1)],
        ]
        res_hyp3 = s149.certified_symmetric_congruence_inertia_q(hyp3)
        self.assertEqual(res_hyp3["inertia"], (1, 1, 1))
        # Also off-diagonal at (1, 2) with row 0 all zero -> exercises pair=(1, 2) & trailing zero!
        hyp3_b = [
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(-3, 1)],
            [Fraction(0, 1), Fraction(-3, 1), Fraction(0, 1)],
        ]
        self.assertEqual(s149.certified_symmetric_congruence_inertia_q(hyp3_b)["inertia"], (1, 1, 1))

        # Direct congruence-certificate refusal tests (killing both P^T M P == diag and rank(P) == n)
        id2 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
        zero2 = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]
        s149.verify_congruence_certificate_q(id2, id2, [Fraction(1, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "P\\^T M P == diag"):
            s149.verify_congruence_certificate_q(id2, id2, [Fraction(2, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "must be invertible"):
            s149.verify_congruence_certificate_q(id2, zero2, [Fraction(0, 1), Fraction(0, 1)])

    def test_t2_and_t3_helper_guards(self) -> None:
        self.assertEqual(s149.pingala_nasta_bits(1, 1), (0,))
        self.assertEqual(s149.pingala_nasta_bits(1, 2), (1,))
        with self.assertRaisesRegex(ValueError, "n_syllables must be int"):
            s149.pingala_nasta_bits(True, 1)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, ">= 1"):
            s149.pingala_nasta_bits(0, 1)
        with self.assertRaisesRegex(ValueError, "k_one_based must be int"):
            s149.pingala_nasta_bits(3, True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "< 1"):
            s149.pingala_nasta_bits(3, 0)
        with self.assertRaisesRegex(ValueError, "> 2\\^n"):
            s149.pingala_nasta_bits(3, 9)

        with self.assertRaisesRegex(ValueError, "m_rows must be int"):
            s149.sona_sheaf_laplacian_nullity_q(True, 2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "n_cols must be int"):
            s149.sona_sheaf_laplacian_nullity_q(2, True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "m_rows must be >= 1"):
            s149.sona_sheaf_laplacian_nullity_q(0, 2)
        with self.assertRaisesRegex(ValueError, "n_cols must be >= 1"):
            s149.sona_sheaf_laplacian_nullity_q(2, 0)

        with self.assertRaisesRegex(ValueError, "s_param must be Fraction"):
            s149.biruni_stereographic_meridian_qs2(s149.Qs2(Fraction(1, 1)), 0)  # type: ignore[arg-type]

        f1, f2 = Fraction(1, 1), Fraction(2, 1)
        with self.assertRaisesRegex(ValueError, "eig1 must be > 0"):
            s149.stieltjes_hankel_rh4_interval_q(Fraction(0, 1), f1, Fraction(0, 1), f1)
        with self.assertRaisesRegex(ValueError, "eig2 must be > 0"):
            s149.stieltjes_hankel_rh4_interval_q(f2, Fraction(0, 1), Fraction(0, 1), f1)
        with self.assertRaisesRegex(ValueError, "eig3_lo must be >= 0"):
            s149.stieltjes_hankel_rh4_interval_q(f2, f1, Fraction(-1, 5), f1)
        with self.assertRaisesRegex(ValueError, "eig3_lo must be <= eig3_hi"):
            s149.stieltjes_hankel_rh4_interval_q(f2, f1, f2, f1)
        # Degenerate equal-eigenvalue spectrum diag(1, 1, 1) -> det_lo == 0 -> refused!
        with self.assertRaisesRegex(ValueError, "Hankel determinant"):
            s149.stieltjes_hankel_rh4_interval_q(f1, f1, f1, f1)

        with self.assertRaisesRegex(ValueError, "must be int"):
            s149.madhava_sigma_enclosures_even_n_q(True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, ">= 2"):
            s149.madhava_sigma_enclosures_even_n_q(0)
        with self.assertRaisesRegex(ValueError, "must be even"):
            s149.madhava_sigma_enclosures_even_n_q(3)


class TestS149CertificateTamperMonkeypatchAndCli(unittest.TestCase):
    """Re-signed tamper refusal on every validated field, monkeypatch R5, and CLI parity."""

    def test_resigned_certificate_tamper_refusal(self) -> None:
        base = s149.build_s149_certificate()
        s149.validate_certificate_payload(base)

        with self.assertRaisesRegex(ValueError, "root must be dict"):
            s149.validate_certificate_payload("bad")

        def assert_tamper(mutator, pat: str) -> None:
            bad = copy.deepcopy(base)
            mutator(bad)
            resign_cert(bad)
            with self.assertRaisesRegex(ValueError, pat):
                s149.validate_certificate_payload(bad)

        assert_tamper(lambda c: c.__setitem__("track_id", "S000"), "track_id")
        assert_tamper(lambda c: c.__setitem__("schema_version", "v0"), "schema_version")
        assert_tamper(lambda c: c.__setitem__("arithmetic_domain", "float"), "domain mismatch")
        assert_tamper(lambda c: c.__setitem__("provenance", "bad"), "provenance must be dict")
        assert_tamper(lambda c: c["provenance"].__setitem__("prereg_w19_sha256", "0" * 64), "prereg_w19")
        assert_tamper(
            lambda c: c["provenance"].__setitem__("cave_expedition_readme_sha256", "0" * 64),
            "cave_expedition_readme_sha256",
        )
        assert_tamper(
            lambda c: c["provenance"]["upstream_certificates"].pop(), "upstream_certificates"
        )
        assert_tamper(lambda c: c.__setitem__("theorems", "bad"), "theorems must be dict")

        # T1 tamper checks
        assert_tamper(lambda c: c["theorems"].__setitem__("t1_schur_and_gate5", "bad"), "t1 must be dict")
        for f_name, pat in (
            ("passed", "t1 passed"),
            ("haynsworth_unitriangular_additivity_verified", "haynsworth flag"),
            ("true_sylvester_congruence_h8_pair_verified", "congruence flag"),
            ("gate5_passive_hydraulic_non_congruence_verified", "gate5 flag"),
        ):
            assert_tamper(lambda c, fn=f_name: c["theorems"]["t1_schur_and_gate5"].__setitem__(fn, False), pat)
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"].__setitem__("petra_surge_unvented", "1/2"),
            "petra 1/3",
        )
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"].__setitem__("petra_surge_vented", "1/15"),
            "petra 64/1365",
        )
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"].__setitem__("casarabe_conductance", "3/2"),
            "casarabe g",
        )
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"].__setitem__("inertias_pos_neg_zero", "bad"),
            "inertias must be dict",
        )
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"]["inertias_pos_neg_zero"].__setitem__(
                "sigma_star_h8_fold_sheaf", [8, 0, 0]
            ),
            "sigma_star inertia",
        )
        assert_tamper(
            lambda c: c["theorems"]["t1_schur_and_gate5"]["inertias_pos_neg_zero"].__setitem__(
                "hydraulic_conduit_8x8", [4, 4, 0]
            ),
            "hydraulic_8x8 inertia",
        )

        # T2 tamper checks
        assert_tamper(lambda c: c["theorems"].__setitem__("t2_parity_sona_biruni", "bad"), "t2 must be dict")
        for f_name, pat in (
            ("passed", "t2 passed"),
            ("pingala_nasta3_equals_sylvester_h8", "pingala h8"),
            ("bamana_rm14_orth_a16_verified", "rm14 orth"),
            ("sona_16_grids_gcd_ker_verified", "sona gcd"),
            ("biruni_stereographic_f8_e8_identity_verified", "biruni fold"),
        ):
            assert_tamper(lambda c, fn=f_name: c["theorems"]["t2_parity_sona_biruni"].__setitem__(fn, False), pat)
        assert_tamper(
            lambda c: c["theorems"]["t2_parity_sona_biruni"].__setitem__("ifa_even_parity_e8_spinor_roots", 64),
            "128 spinor",
        )
        assert_tamper(
            lambda c: c["theorems"]["t2_parity_sona_biruni"].__setitem__("e8_total_kissing_roots", 239),
            "240 roots",
        )
        assert_tamper(
            lambda c: c["theorems"]["t2_parity_sona_biruni"].__setitem__("sona_2x2_ker_raw_to_walled", [2, 2]),
            "2x2 merge",
        )
        assert_tamper(
            lambda c: c["theorems"]["t2_parity_sona_biruni"].__setitem__("sona_2x3_ker_raw_to_walled", [1, 1]),
            "2x3 split",
        )

        # T3 tamper checks (including boundary 2/1 and 1000000!)
        assert_tamper(
            lambda c: c["theorems"].__setitem__("t3_farkas_and_madhava_hankel", "bad"), "t3 must be dict"
        )
        for f_name, pat in (
            ("passed", "t3 passed"),
            ("farabi_local_steps_pass_31_53", "farabi local"),
            ("zu_chongzhi_4ray_local_3pt_ok", "zu local"),
            ("fourier_motzkin_equivalence_verified", "fm flag"),
        ):
            assert_tamper(
                lambda c, fn=f_name: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__(fn, False), pat
            )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__(
                "farabi_global_span_pass_31_53", True
            ),
            "farabi global must be False",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__(
                "zu_chongzhi_4ray_nonlocal_4pt_ok", True
            ),
            "zu nonlocal must be False",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__("n2_ceil_ropt_2moment", 3),
            "ceil ropt == 2",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__("n2_ceil_rh4_raw_leibniz", 3),
            "ceil rh4 raw == 2",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__("n2_ceil_rh4_madhava_r2_r3", 2),
            "ceil rh4 madhava == 3",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__("n2_rh4_madhava_lower", "2/1"),
            "rh4_lo > 2",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__(
                "n20_rh4_width_tightening_floor", True
            ),
            "tightening floor must be int",
        )
        assert_tamper(
            lambda c: c["theorems"]["t3_farkas_and_madhava_hankel"].__setitem__(
                "n20_rh4_width_tightening_floor", 1000000
            ),
            "exceed 1000000",
        )

        assert_tamper(lambda c: c.__setitem__("overall_passed", False), "overall_passed")

        # Direct hash format & digest mismatches
        for key, val, pat in (
            ("payload_sha256", "bad", "payload_sha256 must be 64-hex"),
            ("certificate_sha256", "bad", "certificate_sha256 must be 64-hex"),
            ("payload_sha256", "0" * 64, "payload_sha256 digest mismatch"),
            ("certificate_sha256", "0" * 64, "certificate_sha256 digest mismatch"),
        ):
            bh = copy.deepcopy(base)
            bh[key] = val
            with self.assertRaisesRegex(ValueError, pat):
                s149.validate_certificate_payload(bh)

    def test_in_memory_monkeypatch_r5_refusal(self) -> None:
        # T1 monkeypatch: claim all inertias are (8, 0, 0) -> Gate-5 non-congruence fails closed!
        fake_in = {"inertia": (8, 0, 0), "diag": [], "p_mat": [], "certified_congruence_ok": True}
        with mock.patch.object(s149, "certified_symmetric_congruence_inertia_q", return_value=fake_in):
            with self.assertRaises(ValueError):
                s149.build_s149_certificate()

        # T2 monkeypatch: corrupt Sona sheaf kernel dimension -> fails closed!
        fake_sona = {
            "n_segments": 4,
            "loop_count": 1,
            "coboundary_rank": 3,
            "sheaf_ker_dim": 99,
            "internal_floppy_modes": 98,
        }
        with mock.patch.object(s149, "sona_sheaf_laplacian_nullity_q", return_value=fake_sona):
            with self.assertRaises(ValueError):
                s149.build_s149_certificate()

        # T3 monkeypatch: corrupt Madhava enclosure to raw enclosure -> fails closed!
        fake_enc = {
            "raw_lo": Fraction(2, 3),
            "raw_hi": Fraction(1, 1),
            "madhava_lo": Fraction(2, 3),
            "madhava_hi": Fraction(79, 100),
        }
        with mock.patch.object(s149, "madhava_sigma_enclosures_even_n_q", return_value=fake_enc):
            with self.assertRaises(ValueError):
                s149.build_s149_certificate()

    def test_cli_write_check_json_and_subprocess_parity(self) -> None:
        if s149.DEFAULT_CERT_PATH.is_file():
            checked = s149.check_certificate_file(s149.DEFAULT_CERT_PATH)
            self.assertTrue(checked["overall_passed"])

        with tempfile.TemporaryDirectory() as tmp:
            cpath = Path(tmp) / "cert.json"
            with self.assertRaisesRegex(ValueError, "certificate file not found"):
                s149.check_certificate_file(cpath)

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                self.assertEqual(s149.main(["--write", "--cert-path", str(cpath)]), 0)
            self.assertIn("WROTE", buf_w.getvalue())

            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                self.assertEqual(s149.main(["--check", "--cert-path", str(cpath)]), 0)
            self.assertIn("PASS", buf_c.getvalue())

            buf_j = io.StringIO()
            with mock.patch("sys.stdout", buf_j):
                self.assertEqual(s149.main(["--json"]), 0)
            self.assertEqual(buf_j.getvalue(), cpath.read_text(encoding="utf-8"))

            cpath.write_text(buf_j.getvalue() + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "formatting is not canonical"):
                s149.check_certificate_file(cpath)

            div = json.loads(buf_j.getvalue())
            div["theorems"]["t1_schur_and_gate5"]["ring_c13_conductance"] = "1/2"
            resign_cert(div)
            cpath.write_text(s149.format_canonical_certificate_json(div), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "diverges from live pure-Q oracle"):
                s149.check_certificate_file(cpath)

            cmd = [sys.executable, "-I", "-B"]
            if "error" in sys.warnoptions:
                cmd.extend(["-W", "error"])
            cmd.extend([str(VERIFIER_PATH), "--json"])
            proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
            self.assertEqual(proc.stdout, buf_j.getvalue())


if __name__ == "__main__":
    unittest.main()
