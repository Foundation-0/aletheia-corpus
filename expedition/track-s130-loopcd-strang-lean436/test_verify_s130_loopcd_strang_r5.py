#!/usr/bin/env python3
"""
Fast R5 Adversarial Unit & Refusal-Site Test Suite for Track S130 (`verify_s130_loopcd_strang.py`).

Pure Python 3 standard library. Zero floats in AST, zero bare asserts, zero host-path leaks.
"""
from __future__ import annotations

from fractions import Fraction
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_s130_loopcd_strang as vmod


TRACK_DIR = Path(__file__).resolve().parent


class TestS130LoopCDStrangR5(unittest.TestCase):
    def test_01_thm1_saturation_and_negative_controls(self) -> None:
        res = vmod.verify_thm1_chord_saturation_q()
        self.assertEqual(res["grid_pairs_verified"], 36)
        self.assertEqual(res["strict_monotonicity_steps"], 30)

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^STEREO_CIRCLE_FAIL:"):
            vmod.verify_thm1_chord_saturation_q(stereo_fn=lambda _s: (Fraction(0), Fraction(0)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^TAN_ALPHA_LAW_FAIL:"):
            vmod.verify_thm1_chord_saturation_q(tan_fn=lambda _s, _om: Fraction(99))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^SAT_GAP_IDENTITY_FAIL:"):
            vmod.verify_thm1_chord_saturation_q(gap_fn=lambda _s, _om: Fraction(99))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^SAT_GAP_NONPOS:"):
            vmod.verify_thm1_chord_saturation_q(
                s_grid=(Fraction(7, 4),),
                om_grid=(Fraction(1),),
                stereo_fn=lambda _s: (Fraction(3, 5), Fraction(4, 5)),
                tan_fn=lambda _s, _om: Fraction(4, 7),
                gap_fn=lambda _s, _om: Fraction(0),
            )
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^OMEGA_MONO_FAIL:"):
            vmod.verify_thm1_chord_saturation_q(om_grid=(Fraction(1), Fraction(1)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^OMEGA_MONO_FAIL:"):
            vmod.verify_thm1_chord_saturation_q(om_grid=(Fraction(1), Fraction(0)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^WITNESS_90DEG_FAIL:"):
            calls = {"n": 0}

            def _tan_bad_last(s: Fraction, om: Fraction) -> Fraction:
                calls["n"] += 1
                val = (Fraction(2) * om * s) / (Fraction(1) + (Fraction(1) + Fraction(2) * om) * s * s)
                return Fraction(1, 3) if calls["n"] == 37 else val

            vmod.verify_thm1_chord_saturation_q(tan_fn=_tan_bad_last)

    def test_02_thm2_strang_bch_and_negative_controls(self) -> None:
        res = vmod.verify_thm2_palindromic_strang_bch_q()
        self.assertEqual(res["cubic_divisibility_checks"], 9)
        self.assertEqual(res["dyadic_scales_verified"], 4)

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^CAYLEY_DENOM_NONPOS:"):
            vmod.cayley_compose_q((Fraction(1), Fraction(0), Fraction(0)), (Fraction(1), Fraction(0), Fraction(0)))

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^STRANG_T0_FAIL:"):
            vmod.verify_thm2_palindromic_strang_bch_q(
                right_defect_fn=lambda t, s, u, v, a, b: (1, 0, 0) if t == 0 else (0, 0, 0)
            )
        for idx in (0, 1, 2):
            bad_vec = tuple(1 if j == idx else 0 for j in range(3))
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^STRANG_RIGHT_CUBIC_FAIL:"):
                vmod.verify_thm2_palindromic_strang_bch_q(
                    right_defect_fn=lambda t, s, u, v, a, b, bv=bad_vec: (0, 0, 0) if t == 0 else bv
                )
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^STRANG_LEFT_QUAD_FAIL:"):
                vmod.verify_thm2_palindromic_strang_bch_q(
                    left_defect_fn=lambda t, s, u, v, a, b, bv=bad_vec: bv
                )

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^DYADIC_ER_NONPOS:"):
            vmod.verify_thm2_palindromic_strang_bch_q(su2_err_pair_fn=lambda _k: (Fraction(0), Fraction(1)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^DYADIC_HIERARCHY_FAIL:"):
            vmod.verify_thm2_palindromic_strang_bch_q(su2_err_pair_fn=lambda _k: (Fraction(2), Fraction(2)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^RIGHT_HALVING_RATIO_LOW:"):
            vmod.verify_thm2_palindromic_strang_bch_q(
                su2_err_pair_fn=lambda k: (Fraction(1, 60**k), Fraction(2, 16**k))
            )
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LEFT_HALVING_RATIO_LOW:"):
            vmod.verify_thm2_palindromic_strang_bch_q(
                su2_err_pair_fn=lambda k: (Fraction(1, 64**k), Fraction(2, 15**k))
            )
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LEFT_HALVING_RATIO_HIGH:"):
            vmod.verify_thm2_palindromic_strang_bch_q(
                su2_err_pair_fn=lambda k: (Fraction(1, 64**k), Fraction(2, 17**k))
            )

    def test_03_thm3_and_thm4_negative_controls(self) -> None:
        r3 = vmod.verify_thm3_acute_ball_floors_q()
        self.assertEqual(r3["min_spinor_denom"], "9/25")
        self.assertEqual(r3["min_cayley_denom"], "81/625")

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^ACUTE_BALL_W1_OUT:"):
            vmod.verify_thm3_acute_ball_floors_q(acute_vectors=((Fraction(1), Fraction(0), Fraction(0)),))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^SPINOR_FLOOR_FAIL:"):
            vmod.verify_thm3_acute_ball_floors_q(spinor_denom_fn=lambda _w1, _wr: Fraction(8, 25))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^CAYLEY_FLOOR_FAIL:"):
            vmod.verify_thm3_acute_ball_floors_q(cayley_denom_fn=lambda _w1, _wr: Fraction(80, 625))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^SPINOR_TIGHTNESS_FAIL:"):
            vmod.verify_thm3_acute_ball_floors_q(spinor_denom_fn=lambda _w1, _wr: Fraction(10, 25))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^CAYLEY_TIGHTNESS_FAIL:"):
            vmod.verify_thm3_acute_ball_floors_q(cayley_denom_fn=lambda _w1, _wr: Fraction(82, 625))

        r4 = vmod.verify_thm4_commutative_collapse_q()
        self.assertEqual(r4["collinear_collapse_checks"], 30)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^COLLINEAR_CROSS_NONZERO:"):
            vmod.verify_thm4_commutative_collapse_q(cross_fn=lambda _a, _b: (Fraction(1), Fraction(0), Fraction(0)))
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^COMM_QUAT_FAIL:"):
            vmod.verify_thm4_commutative_collapse_q(quat_mul_fn=lambda p, _q: p)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^COMM_LEFT_RIGHT_MISMATCH:"):
            vmod.verify_thm4_commutative_collapse_q(compose_fn=lambda a, _b: a)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^COMM_CAYLEY_SUM_MISMATCH:"):
            c_cnt = {"n": 0}

            def _bad_cayley_sum(
                a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]
            ) -> tuple[Fraction, Fraction, Fraction]:
                c_cnt["n"] += 1
                res_c = vmod.cayley_compose_q(a, b)
                return (Fraction(999), Fraction(0), Fraction(0)) if c_cnt["n"] == 11 else res_c

            vmod.verify_thm4_commutative_collapse_q(compose_fn=_bad_cayley_sum)

    def test_04_lean_lexer_and_axiom_validator_controls(self) -> None:
        cleaned = vmod.strip_lean_comments_and_strings(
            "-- sorry in line comment\n/- nested /- bv_decide -/ comment -/\ndef s := \"quote \\\" sorry\"\n"
        )
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("bv_decide", cleaned)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^UNTERMINATED_BLOCK_COMMENT:"):
            vmod.strip_lean_comments_and_strings("/- open comment")
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^UNTERMINATED_STRING_LITERAL:"):
            vmod.strip_lean_comments_and_strings('def x := "open')

        good_lines = [
            "'A.t0' does not depend on any axioms",
            "'A.t1' depends on axioms: [propext]",
            "'A.t2' depends on axioms: [propext, Quot.sound]",
        ]
        counts = vmod.validate_axiom_audit_lines(good_lines, 3)
        self.assertEqual(counts["zero_axiom_theorems"], 1)
        self.assertEqual(counts["propext_only_theorems"], 1)
        self.assertEqual(counts["propext_quot_theorems"], 1)

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^AXIOM_LINE_COUNT_FAIL:"):
            vmod.validate_axiom_audit_lines(good_lines, 4)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^UNRECOGNIZED_AXIOM_LINE:"):
            vmod.validate_axiom_audit_lines(["garbage line"], 1)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^MALFORMED_AXIOM_LBRACKET:"):
            vmod.validate_axiom_audit_lines(["'A.t' depends on axioms: propext]"], 1)
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^MALFORMED_AXIOM_RBRACKET:"):
            vmod.validate_axiom_audit_lines(["'A.t' depends on axioms: [propext"], 1)
        for bad_ax in ("Classical.choice", "Foo._native.bv_decide.ax_1", "sorryAx", "Lean.ofReduceBool"):
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^FORBIDDEN_AXIOM:"):
                vmod.validate_axiom_audit_lines([f"'A.t' depends on axioms: [propext, {bad_ax}]"], 1)

    def test_05_lean_package_and_mock_runner_negative_controls(self) -> None:
        full = vmod.run_verification(TRACK_DIR)
        self.assertEqual(full["track"], "S130")
        self.assertEqual(full["lean_verification"]["public_theorems_audited"], 38)
        self.assertEqual(len(full["payload_sha256"]), 64)

        buf = io.StringIO()
        with patch("sys.stdout", buf):
            rc = vmod.main([])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(buf.getvalue())["payload_sha256"], full["payload_sha256"])

        ax_log_text = (TRACK_DIR / "lean" / "axiom_audit.log").read_text(encoding="utf-8")

        def _ok_runner(_p: Path) -> dict[str, object]:
            return {
                "build_rc": 0,
                "build_output": "Build completed successfully.",
                "leanchecker_rc": 0,
                "leanchecker_output": "",
                "axiom_rc": 0,
                "axiom_stdout": ax_log_text,
            }

        live_mock = vmod.run_verification(TRACK_DIR, run_live_lean=True, lean_runner=_ok_runner)
        self.assertEqual(live_mock["payload_sha256"], full["payload_sha256"])
        with patch.object(vmod, "default_live_lean_runner", _ok_runner):
            live_patched = vmod.run_verification(TRACK_DIR, run_live_lean=True)
        self.assertEqual(live_patched["payload_sha256"], full["payload_sha256"])

        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LAKE_BUILD_FAIL:"):
            vmod.verify_lean_package(TRACK_DIR, lean_runner=lambda p: {**_ok_runner(p), "build_rc": 1})
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LAKE_BUILD_WARNING:"):
            vmod.verify_lean_package(TRACK_DIR, lean_runner=lambda p: {**_ok_runner(p), "build_output": "Warning: unused"})
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LEANCHECKER_FAIL:"):
            vmod.verify_lean_package(TRACK_DIR, lean_runner=lambda p: {**_ok_runner(p), "leanchecker_rc": 1})
        with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^AXIOM_AUDIT_EXEC_FAIL:"):
            vmod.verify_lean_package(TRACK_DIR, lean_runner=lambda p: {**_ok_runner(p), "axiom_rc": 1})

        with tempfile.TemporaryDirectory() as td:
            empty = Path(td) / "empty"
            empty.mkdir()
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^MISSING_LEAN_DIR:"):
                vmod.verify_lean_package(empty)

            cp = Path(td) / "cp"
            shutil.copytree(TRACK_DIR / "lean", cp / "lean")

            # Missing axiom_audit.log
            (cp / "lean" / "axiom_audit.log").unlink()
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^MISSING_AXIOM_LOG:"):
                vmod.verify_lean_package(cp)
            (cp / "lean" / "axiom_audit.log").write_text(ax_log_text, encoding="utf-8")

            # Bad toolchain
            (cp / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^BAD_TOOLCHAIN:"):
                vmod.verify_lean_package(cp)
            (cp / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")

            # Non-empty lake-manifest packages
            orig_mf = (cp / "lean" / "lake-manifest.json").read_text(encoding="utf-8")
            (cp / "lean" / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}', encoding="utf-8")
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^NONEMPTY_LAKE_PACKAGES:"):
                vmod.verify_lean_package(cp)
            (cp / "lean" / "lake-manifest.json").write_text(orig_mf, encoding="utf-8")

            # File count mismatch
            ex = cp / "lean" / "Extra.lean"
            ex.write_text("def x : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LEAN_FILE_COUNT_FAIL:"):
                vmod.verify_lean_package(cp)
            ex.unlink()

            # Static escape (bv_decide, decide +native, m!, guillemets, implemented_by)
            orig_root = (cp / "lean" / "LoopCDStrang.lean").read_text(encoding="utf-8")
            for esc_snippet in (
                "theorem bad : 1 = 1 := by bv_decide\n",
                "theorem bad : 1 = 1 := by decide +native\n",
                'def bad := m!"{sorry}"\n',
                "import«Std».Tactic.BVDecide\n",
                '@[implemented_by foo] def bar : Nat := 0\n',
            ):
                (cp / "lean" / "LoopCDStrang.lean").write_text(esc_snippet, encoding="utf-8")
                with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^LEAN_STATIC_ESCAPE:"):
                    vmod.verify_lean_package(cp)

            # Forbidden import (standard & multi-import on one line)
            for bad_imp in ("import Std.Tactic.BVDecide\n", "import LoopCDStrang Std\n"):
                (cp / "lean" / "LoopCDStrang.lean").write_text(bad_imp, encoding="utf-8")
                with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^FORBIDDEN_IMPORT:"):
                    vmod.verify_lean_package(cp)
            (cp / "lean" / "LoopCDStrang.lean").write_text(orig_root, encoding="utf-8")

            # Duplicate #print axioms (same set, wrong length)
            orig_ax_lean = (cp / "lean" / "AxiomAudit.lean").read_text(encoding="utf-8")
            (cp / "lean" / "AxiomAudit.lean").write_text(
                orig_ax_lean + "\n#print axioms LoopCDStrang.evalPoly_norm\n", encoding="utf-8"
            )
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^AXIOM_AUDIT_DUP_OR_LEN:"):
                vmod.verify_lean_package(cp)

            # Mismatched set (wrong name, length 38)
            lines_ax = [ln for ln in orig_ax_lean.splitlines() if ln.strip().startswith("#print")]
            lines_ax[0] = "#print axioms LoopCDStrang.nonexistent_thm"
            (cp / "lean" / "AxiomAudit.lean").write_text("import LoopCDStrang\n" + "\n".join(lines_ax) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^AXIOM_AUDIT_SET_MISMATCH:"):
                vmod.verify_lean_package(cp)
            (cp / "lean" / "AxiomAudit.lean").write_text(orig_ax_lean, encoding="utf-8")

            # PUB_THM_COUNT_FAIL (39 != 38 while keeping set in sync)
            sc_p = cp / "lean" / "LoopCDStrang" / "SphereChord.lean"
            sc_txt = sc_p.read_text(encoding="utf-8")
            sc_p.write_text(sc_txt.replace("end LoopCDStrang", "theorem extra_t : 1 = 1 := rfl\nend LoopCDStrang"), encoding="utf-8")
            (cp / "lean" / "AxiomAudit.lean").write_text(
                orig_ax_lean + "\n#print axioms LoopCDStrang.extra_t\n", encoding="utf-8"
            )
            with self.assertRaisesRegex(vmod.LoopCDStrangVerifyError, r"^PUB_THM_COUNT_FAIL:"):
                vmod.verify_lean_package(cp)


if __name__ == "__main__":
    unittest.main()
