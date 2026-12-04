"""Comprehensive unit, boundary, tamper, and R5 falsification suite for verify_hist0ria_ab.py.

Standalone under `python3 -I -B test_hist0ria_ab.py` (zero disk STAGE1_VERDICT.json
dependency inside --test-cmd), engineered for 100.0% `aletheia mutate --guards require`
kill rate across all trust-path guards and boundaries.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_hist0ria_ab as vha  # noqa: E402


VALID_LAKEFILE = (
    '# comment\n'
    'name = "hist0ria_ab_fusion"\n'
    'defaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n\n'
    '[[lean_lib]]\n'
    'name = "Hist0riaAB"\n\n'
    '[[lean_lib]]\n'
    'name = "VerifyAxioms"\n'
)


def _make_minimal_lean_dir(root: Path) -> Path:
    ld = root.joinpath("lean")
    sub = ld.joinpath("Hist0riaAB")
    sub.mkdir(parents=True, exist_ok=True)
    ld.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    ld.joinpath("lake-manifest.json").write_text('{"version":"1.1.0","packages":[]}\n', encoding="utf-8")
    ld.joinpath("lakefile.toml").write_text(VALID_LAKEFILE, encoding="utf-8")
    root_imports = [f"import Hist0riaAB.{m[:-5]}" for m in vha.LEAN_MODULES]
    ld.joinpath("Hist0riaAB.lean").write_text("\n".join(root_imports) + "\n", encoding="utf-8")
    for idx, mod in enumerate(vha.LEAN_MODULES, start=1):
        extra = "instance : Add ZExpr := ⟨ZExpr.add⟩\n" if mod == "IntRingNorm.lean" else ""
        sub.joinpath(mod).write_text(
            f"/- nested /- comment -/ sorry -/\n-- line sorry\n{extra}theorem t{idx} : True := trivial\n",
            encoding="utf-8",
        )
    va_lines = ["import Hist0riaAB"] + [f"#print axioms Hist0riaAB.t{i}" for i in range(1, len(vha.LEAN_MODULES) + 1)]
    ld.joinpath("VerifyAxioms.lean").write_text("\n".join(va_lines) + "\n", encoding="utf-8")
    return ld


class TestPrimitivesAndJson(unittest.TestCase):
    def test_require_and_int_fraction_boundaries(self) -> None:
        vha.require(True, "OK", "ok")
        with self.assertRaises(vha.GuardError) as ctx:
            vha.require(False, "FAIL_CODE", "boom")
        self.assertEqual(ctx.exception.code, "FAIL_CODE")

        self.assertEqual(vha.require_strict_int(0, "INT", "x"), 0)
        ok_big = (1 << vha.MAX_INT_BITS) - 1
        self.assertEqual(vha.require_strict_int(ok_big, "INT", "big"), ok_big)
        with self.assertRaises(vha.GuardError) as c_bool:
            vha.require_strict_int(True, "BAD_INT", "b")
        self.assertEqual(c_bool.exception.code, "BAD_INT")
        with self.assertRaises(vha.GuardError) as c_lim:
            vha.require_strict_int(1 << vha.MAX_INT_BITS, "BAD_INT", "big")
        self.assertEqual(c_lim.exception.code, "INT_BIT_LIMIT")

        self.assertEqual(vha.require_fraction(5, "FRAC", "a"), Fraction(5, 1))
        self.assertEqual(vha.require_fraction(ok_big, "FRAC", "a"), Fraction(ok_big, 1))
        self.assertEqual(vha.require_fraction(Fraction(ok_big, 1), "FRAC", "n"), Fraction(ok_big, 1))
        self.assertEqual(vha.require_fraction(Fraction(1, ok_big), "FRAC", "d"), Fraction(1, ok_big))
        self.assertEqual(vha.frac_str(Fraction(6, 4)), "3/2")
        with self.assertRaises(vha.GuardError) as c_ft:
            vha.require_fraction(False, "BAD_FRAC", "f")
        self.assertEqual(c_ft.exception.code, "BAD_FRAC")
        with self.assertRaises(vha.GuardError) as c_fi:
            vha.require_fraction(1 << vha.MAX_INT_BITS, "BAD_FRAC", "fi")
        self.assertEqual(c_fi.exception.code, "INT_BIT_LIMIT")
        with self.assertRaises(vha.GuardError) as c_fn:
            vha.require_fraction(Fraction(1 << vha.MAX_INT_BITS, 1), "BAD_FRAC", "fn")
        self.assertEqual(c_fn.exception.code, "INT_BIT_LIMIT")
        with self.assertRaises(vha.GuardError) as c_fd:
            vha.require_fraction(Fraction(1, 1 << vha.MAX_INT_BITS), "BAD_FRAC", "fd")
        self.assertEqual(c_fd.exception.code, "INT_BIT_LIMIT")

    def test_strict_json_and_eq_and_lf(self) -> None:
        self.assertEqual(vha.parse_strict_json('{"a":1,"b":[true,null,"x"]}'), {"a": 1, "b": [True, None, "x"]})
        with self.assertRaises(vha.GuardError) as c_ns:
            vha.parse_strict_json(123)  # type: ignore[arg-type]
        self.assertEqual(c_ns.exception.code, "JSON_NOT_STR")
        with self.assertRaises(vha.GuardError) as c_cr:
            vha.parse_strict_json('{"a":1}\r\n')
        self.assertEqual(c_cr.exception.code, "CRLF_FORBIDDEN")
        with self.assertRaises(vha.GuardError) as c_dup:
            vha.parse_strict_json('{"a":1,"a":2}')
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")
        with self.assertRaises(vha.GuardError) as c_fl:
            vha.parse_strict_json('{"a":1.25}')
        self.assertEqual(c_fl.exception.code, "JSON_FLOAT_FORBIDDEN")
        for fl_payload in ('{"a":1e999}', '{"a":1e-999}', '{"a":-0.0}', '{"a":0.0}'):
            with self.assertRaises(vha.GuardError) as c_fle:
                vha.parse_strict_json(fl_payload)
            self.assertEqual(c_fle.exception.code, "JSON_FLOAT_FORBIDDEN")
        for const_payload in ('{"a":NaN}', '{"a":Infinity}', '{"a":-Infinity}'):
            with self.assertRaises(vha.GuardError) as c_nan:
                vha.parse_strict_json(const_payload)
            self.assertEqual(c_nan.exception.code, "JSON_CONST_FORBIDDEN")
        # JSON integer digit/bit boundaries
        max_ok_int = (1 << vha.MAX_INT_BITS) - 1
        self.assertEqual(vha.parse_strict_json(f'{{"x":{max_ok_int}}}'), {"x": max_ok_int})
        self.assertEqual(vha.parse_strict_json(f'{{"x":-{max_ok_int}}}'), {"x": -max_ok_int})
        with self.assertRaises(vha.GuardError) as c_jb:
            vha.parse_strict_json(f'{{"x":{1 << vha.MAX_INT_BITS}}}')
        self.assertEqual(c_jb.exception.code, "INT_BIT_LIMIT")
        # Boundary exact digit length with valid bit length (all zeros prefix disallowed in JSON, use 10^4095 -> exceeds bit limit too; test exact digit limit overflow)
        with self.assertRaises(vha.GuardError) as c_jd:
            vha.parse_strict_json('{"x":' + ("9" * (vha.MAX_JSON_INT_DIGITS + 1)) + "}")
        self.assertEqual(c_jd.exception.code, "JSON_INT_DIGIT_LIMIT")
        with self.assertRaises(vha.GuardError) as c_bad:
            vha.parse_strict_json("{bad")
        self.assertEqual(c_bad.exception.code, "JSON_PARSE_ERROR")
        with self.assertRaises(vha.GuardError) as c_enc:
            vha.canonical_json_bytes({"bad": object()})
        self.assertEqual(c_enc.exception.code, "JSON_ENCODE_ERROR")

        self.assertTrue(vha.strict_json_eq({"a": [1, True]}, {"a": [1, True]}))
        self.assertFalse(vha.strict_json_eq(True, 1))
        self.assertFalse(vha.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(vha.strict_json_eq([1, 2], [1]))
        self.assertFalse(vha.strict_json_eq([1, 2], [1, 3]))

        with tempfile.TemporaryDirectory() as td:
            p_ok = Path(td).joinpath("ok.txt")
            p_ok.write_bytes(b"hello\n")
            self.assertEqual(vha.read_lf_text(p_ok), "hello\n")
            p_cr = Path(td).joinpath("cr.txt")
            p_cr.write_bytes(b"hello\r\n")
            with self.assertRaises(vha.GuardError) as c_rlf:
                vha.read_lf_text(p_cr)
            self.assertEqual(c_rlf.exception.code, "CRLF_FORBIDDEN")
            p_utf = Path(td).joinpath("badutf.txt")
            p_utf.write_bytes(b"\xff\xfe\n")
            with self.assertRaises(vha.GuardError) as c_utf:
                vha.read_lf_text(p_utf)
            self.assertEqual(c_utf.exception.code, "UTF8_DECODE_ERROR")
            with self.assertRaises(vha.GuardError) as c_io:
                vha.read_lf_text(Path(td).joinpath("missing.txt"))
            self.assertEqual(c_io.exception.code, "IO_READ_ERROR")

        # Subprocess wrapper guards
        with mock.patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired(["lean"], 5)):
            with self.assertRaises(vha.GuardError) as c_to:
                vha._run_subprocess(["lean"], timeout=5, stage="test_stage")
            self.assertEqual(c_to.exception.code, "SUBPROCESS_TIMEOUT")
        with mock.patch.object(subprocess, "run", side_effect=OSError("no binary")):
            with self.assertRaises(vha.GuardError) as c_se:
                vha._run_subprocess(["lean"], timeout=5, stage="test_stage")
            self.assertEqual(c_se.exception.code, "SUBPROCESS_ERROR")

        # Schema-error wrapping across core validators & Law 2b
        for fn in (
            vha.validate_core1_results,
            vha.validate_core2_results,
            vha.validate_core3_results,
            vha.validate_core4_results,
            vha.certify_law2b_must_pass,
        ):
            with self.assertRaises(vha.GuardError) as c_sch:
                fn({})
            self.assertEqual(c_sch.exception.code, "SCHEMA_ERROR")


class TestCore1NineChaptersQ2(unittest.TestCase):
    def test_qs2_operations_and_order_branches(self) -> None:
        z = vha.QS2(0, 0)
        one = vha.QS2(1, 0)
        s2 = vha.QS2(0, 1)
        self.assertFalse(z == 0)
        self.assertFalse(z.is_pos())
        self.assertTrue(one.is_pos())
        self.assertTrue(s2.is_pos())
        self.assertTrue(vha.QS2(3, -2).is_pos())  # 9 > 8
        self.assertFalse(vha.QS2(2, -2).is_pos())  # 4 < 8
        self.assertTrue(vha.QS2(-1, 1).is_pos())  # 2 > 1
        self.assertFalse(vha.QS2(-2, 1).is_pos())  # 2 < 4
        self.assertFalse(vha.QS2(-1, -1).is_pos())
        self.assertEqual(vha.QS2(1, 1).mul(vha.QS2(1, 1).inv()), one)
        with self.assertRaises(vha.GuardError) as c_div:
            z.inv()
        self.assertEqual(c_div.exception.code, "QS2_ZERO_DIV")

    def test_core1_pass_and_tamper(self) -> None:
        rec = vha.verify_core1_nine_chapters_q2()
        self.assertEqual(rec["nine_chapters_9_16_d"], 6)
        self.assertGreaterEqual(rec["primitive_triples_verified"], 315)
        self.assertEqual(rec["t_star_qs2"], ["2/1", "-1/1"])

        with self.assertRaises(vha.GuardError) as c1:
            vha.validate_nine_chapters_triple(8, 15, 16, 6)
        self.assertEqual(c1.exception.code, "NINE_CHAPTERS_PYTH")
        with self.assertRaises(vha.GuardError) as c2:
            vha.validate_nine_chapters_triple(8, 15, 17, 7)
        self.assertEqual(c2.exception.code, "NINE_CHAPTERS_WITNESS_D")
        with self.assertRaises(vha.GuardError) as c2b:
            vha.validate_liu_hui_incircle_form(8, 15, 17, 7)
        self.assertEqual(c2b.exception.code, "NINE_CHAPTERS_LIU_HUI_D")

        # Tamper t* = 2 + sqrt(2) (conjugate root of t^2 - 4t + 2 = 0, fails t* < 1)
        with self.assertRaises(vha.GuardError) as c3:
            vha.validate_silver_t_star(vha.QS2(2, 1))
        self.assertEqual(c3.exception.code, "QS2_TSTAR_BELOW_ONE")
        with self.assertRaises(vha.GuardError) as c4:
            vha.validate_silver_t_star(vha.QS2(2, -2))
        self.assertEqual(c4.exception.code, "NINE_CHAPTERS_TSTAR_MINPOLY")

        # Every field guard in validate_core1_results
        for field, bad_val, code in (
            ("primitive_triples_verified", 314, "PYTH_COUNT_LOW"),
            ("triple_mismatches", 1, "PYTH_MISMATCH"),
            ("qs2_diagonal_ok", False, "QS2_DIAG_FAIL"),
            ("tangent_sphere_mismatches", 1, "TANGENT_SPHERE_POLY"),
            ("n8_ok", False, "TANGENT_N8_WITNESS"),
            ("chemistry_brackets_ok", False, "CHEM_BRACKET_FAIL"),
            ("first_04142_ok", False, "CHEM_11124_FAIL"),
        ):
            bad = copy.deepcopy(rec)
            bad[field] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.validate_core1_results(bad)
            self.assertEqual(ctx.exception.code, code)
        # Boundary exact 315 passes
        ok_315 = copy.deepcopy(rec)
        ok_315["primitive_triples_verified"] = 315
        vha.validate_core1_results(ok_315)


class TestCore2PolygonAcceleration(unittest.TestCase):
    def test_core2_pass_and_tamper(self) -> None:
        rec = vha.verify_core2_polygon_acceleration()
        self.assertEqual(rec["crossover_k"], 13)
        self.assertEqual(rec["crossover_sides"], 49152)
        self.assertEqual(rec["kashi_max_sides"], 805306368)
        self.assertEqual(vha._isqrt_hi(9), 3)
        self.assertEqual(vha._isqrt_hi(10), 4)

        with self.assertRaises(vha.GuardError) as c_deg:
            vha.seki_rule_q(Fraction(1, 1), Fraction(2, 1), Fraction(3, 1))
        self.assertEqual(c_deg.exception.code, "SEKI_DEGENERATE_RATIO")

        for field, bad_val, code in (
            ("rule_mismatches", 1, "SEKI_LIU_HUI_RULE_FAIL"),
            ("k27_brackets_ok", False, "KASHI_K27_BRACKET_FAIL"),
            ("crossover_k", 12, "KASHI_CROSSOVER_MISMATCH"),
            ("tusi_mismatches", 1, "TUSI_CUBIC_FAIL"),
        ):
            bad = copy.deepcopy(rec)
            bad[field] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.validate_core2_results(bad)
            self.assertEqual(ctx.exception.code, code)


class TestCore3BamanaWalsh(unittest.TestCase):
    def test_core3_pass_and_tamper(self) -> None:
        rec = vha.verify_core3_bamana_walsh()
        self.assertEqual(rec["rm14_cardinality"], 32)
        self.assertEqual(rec["one_bit_perturbations_refused"], 512)
        self.assertEqual(rec["bent4_rm14_distances"], [6, 10])

        with self.assertRaises(vha.GuardError) as c_len16:
            vha.fwht16_butterfly([1] * 15)
        self.assertEqual(c_len16.exception.code, "FWHT16_LEN")
        with self.assertRaises(vha.GuardError) as c_len64:
            vha.u64_kronecker_wht([1] * 63)
        self.assertEqual(c_len64.exception.code, "U64_LEN")
        with self.assertRaises(vha.GuardError) as c_par:
            vha.validate_walsh_spectrum_affine([0] * 16)
        self.assertEqual(c_par.exception.code, "WALSH_PARSEVAL")
        with self.assertRaises(vha.GuardError) as c_bent:
            vha.verify_core3_bamana_walsh(extra_affine_claim_tt=vha.bent4_truth_table())
        self.assertEqual(c_bent.exception.code, "BAMANA_NOT_AFFINE_SPECTRUM")

        # Valid affine truth table passes extra hook
        vha.verify_core3_bamana_walsh(extra_affine_claim_tt=0)

        for field, bad_val, code in (
            ("rm14_cardinality", 31, "BAMANA_CARDINALITY"),
            ("weight_enumerator", {"0": 1, "8": 29, "16": 2}, "BAMANA_WEIGHTS"),
            ("post_a1_clone_closed", False, "POST_A1_CLONE_FAIL"),
            ("fwht_mismatches", 1, "FWHT_MISMATCH"),
            ("one_bit_perturbations_refused", 511, "PERTURB_LEAK"),
            ("bent4_ok", False, "BENT4_FLAT_SPECTRUM"),
            ("bent4_rm14_distances", [4, 12], "BENT4_RM14_DIST"),
            ("u64_parseval_and_involution", False, "U64_FAIL"),
        ):
            bad = copy.deepcopy(rec)
            bad[field] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.validate_core3_results(bad)
            self.assertEqual(ctx.exception.code, code)


class TestCore4HipparchusLaw2b(unittest.TestCase):
    def test_core4_and_law2b_boundaries(self) -> None:
        rec = vha.verify_core4_hipparchus_law2b()
        self.assertEqual(rec["hipparchus_s9"], 103049)
        self.assertEqual(rec["liu_hui_status"], "CERTIFIED_TRANSFORMED_EXACT")
        self.assertEqual(rec["shen_kuo_variant_52_status"], "REFUSED")

        # Law 2b exact boundary checks (dof=2<3 passes, dof=3 fails; null_total=10 passes, 9 fails; 1/10 passes, 2/10 fails)
        base_ok = {
            "literal_failed": True,
            "transformed_passed": True,
            "dof": 2,
            "constraints": 3,
            "null_passes": 1,
            "null_total": 10,
            "max_null_num": 1,
            "max_null_den": 10,
        }
        vha.certify_law2b_must_pass(base_ok)
        self.assertEqual(vha._capture_law2b_refusal(base_ok), "")

        for field, bad_val, code in (
            ("literal_failed", False, "LAW2B_G0_NOT_FAILED"),
            ("transformed_passed", False, "LAW2B_G1_TARGET_FAIL"),
            ("dof", 3, "LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS"),
            ("null_total", 9, "LAW2B_G1_LOW_NULL_RES"),
            ("null_passes", 2, "LAW2B_G1_NULL_EXCEEDED"),
        ):
            bad = dict(base_ok)
            bad[field] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.certify_law2b_must_pass(bad)
            self.assertEqual(ctx.exception.code, code)

        for field, bad_val, code in (
            ("recurrence_exact", False, "SCHROEDER_REC_REM"),
            ("a281000_terms", [1], "A281000_TERMS"),
            ("kirkman_faces", [1], "KIRKMAN_FACES"),
            ("plutarch_parity_even", False, "PLUTARCH_MODEL"),
            ("plutarch_model", 310955, "PLUTARCH_MODEL"),
            ("plutarch_residual", 3, "PLUTARCH_RESIDUAL"),
            ("liu_hui_true12_ok", False, "LIU_HUI_TRUE12"),
            ("liu_hui_first_fit_count", 3, "LIU_HUI_FIT_FIRST"),
            ("liu_hui_unique_rules", [], "LIU_HUI_UNIQUE_FIT"),
            ("liu_hui_null_passes", 1, "LIU_HUI_NULL_PASS"),
            ("shen_kuo_bounds_ok", False, "SHEN_KUO_BOUNDS"),
            ("shen_kuo_refusal_code", "", "SHEN_KUO_NOT_REFUSED"),
            ("plutarch_refusal_code", "", "PLUTARCH_NOT_OPEN"),
        ):
            bad = copy.deepcopy(rec)
            bad[field] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.validate_core4_results(bad)
            self.assertEqual(ctx.exception.code, code)

        bad_s9 = copy.deepcopy(rec)
        bad_s9["six_counts"]["narayana"] = 103050
        with self.assertRaises(vha.GuardError) as c_s9:
            vha.validate_core4_results(bad_s9)
        self.assertEqual(c_s9.exception.code, "HIPPARCHUS_S9_MISMATCH")


class TestLeanStaticLiveAndCli(unittest.TestCase):
    def test_strip_lean_comments_and_static_checks(self) -> None:
        src = 'def s := "a \\" /- not comment" /- outer /- inner -/ -/ -- line\nx'
        cleaned = vha.strip_lean_comments(src)
        self.assertIn('"a \\" /- not comment"', cleaned)
        self.assertNotIn("inner", cleaned)

        # Char literals (incl. '"', '\'', '\x22', '\u0022'), prime identifiers, raw & interpolated strings
        lex_src = (
            'def c1 := \'"\' /- drop1 -/\n'
            "def c2 := '\\'' -- drop2\n"
            "def c3 := '\\x22'\n"
            "def c4 := '\\u0022'\n"
            "def m' := 1\n"
            'def r0 := r"/- keep raw0 -/"\n'
            'def r1 := r#" " /- keep raw1 -/ "#\n'
            'def bar_str := bar"a \\" b" /- drop3 -/\n'
            'def si := s!"hi {1 + /- c -/ 2} \\"lit\\" { { a := 3 } }"\n'
            'def mi := myInterp!"outer {s!"in {m\'}"}"\n'
        )
        lex_keep = vha.strip_lean_comments(lex_src, keep_literals=True)
        self.assertNotIn("drop1", lex_keep)
        self.assertNotIn("drop2", lex_keep)
        self.assertNotIn("drop3", lex_keep)
        self.assertNotIn("/- c -/", lex_keep)
        self.assertIn("'\"'", lex_keep)
        self.assertIn("'\\''", lex_keep)
        self.assertIn('r"/- keep raw0 -/"', lex_keep)
        self.assertIn('r#" " /- keep raw1 -/ "#', lex_keep)
        self.assertIn("m'", lex_keep)

        # keep_literals=False exposes code inside s!"{...}" and char-literal comment bypass
        interp_attack = 'def msg := s!"hello {/- c -/ sorry} world"\n'
        self.assertIn("sorry", vha.strip_lean_comments(interp_attack, keep_literals=False))
        char_bypass = 'def c : Char := \'"\'\n-- " /-\naxiom evil : False\n-- -/\n'
        self.assertIn("axiom evil", vha.strip_lean_comments(char_bypass, keep_literals=False))

        # Unclosed comments, strings, raw strings, and interpolated strings
        with self.assertRaises(vha.GuardError) as c_unc:
            vha.strip_lean_comments("/- unclosed")
        self.assertEqual(c_unc.exception.code, "LEAN_UNCLOSED_COMMENT")
        for bad_lit in ('def s := "unclosed', 'def r := r#"unclosed"', 'def s := s!"unclosed', 'def s := s!"{x'):
            with self.assertRaises(vha.GuardError) as c_us:
                vha.strip_lean_comments(bad_lit)
            self.assertEqual(c_us.exception.code, "LEAN_UNCLOSED_STRING")

        # Real study lean dir static scan
        real_thms = vha.validate_lean_dir_static(STUDY_DIR.joinpath("lean"))
        self.assertEqual(len(real_thms), vha.EXPECTED_PUBLIC_THEOREMS)

        with tempfile.TemporaryDirectory() as td:
            ld = _make_minimal_lean_dir(Path(td))
            thms = vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(len(thms), 5)

            # Toolchain mismatch
            ld.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.12.0\n", encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_tc:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_tc.exception.code, "LEAN_TOOLCHAIN_MISMATCH")
            ld.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")

            # Manifest non-dict, missing packages, non-empty packages
            for bad_man in ("[]\n", '{"version":"1.1.0"}\n', '{"version":"1.1.0","packages":["x"]}\n'):
                ld.joinpath("lake-manifest.json").write_text(bad_man, encoding="utf-8")
                with self.assertRaises(vha.GuardError) as c_mp:
                    vha.validate_lean_dir_static(ld, expected_count=5)
                self.assertEqual(c_mp.exception.code, "LEAN_MANIFEST_PKGS")
            ld.joinpath("lake-manifest.json").write_text('{"version":"1.1.0","packages":[]}\n', encoding="utf-8")

            # lakefile.toml strict validation (syntax, keys, lean_exe, values, lean_lib entries)
            for bad_lf, exp_code in (
                ("name = [\n", "LEAN_LAKEFILE_PARSE"),
                ('name = "x"\nleanOptions = {}\n', "LEAN_LAKEFILE_KEY"),
                (VALID_LAKEFILE + '[[lean_exe]]\nname = "evil"\n', "LEAN_LAKEFILE_KEY"),
                ('name = ""\ndefaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n[[lean_lib]]\nname = "Hist0riaAB"\n[[lean_lib]]\nname = "VerifyAxioms"\n', "LEAN_LAKEFILE_VALUE"),
                ('name = 42\ndefaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n[[lean_lib]]\nname = "Hist0riaAB"\n[[lean_lib]]\nname = "VerifyAxioms"\n', "LEAN_LAKEFILE_VALUE"),
                ('name = "x"\ndefaultTargets = ["Hist0riaAB"]\n[[lean_lib]]\nname = "Hist0riaAB"\n[[lean_lib]]\nname = "VerifyAxioms"\n', "LEAN_LAKEFILE_VALUE"),
                ('name = "x"\ndefaultTargets = ["Hist0riaAB", "VerifyAxioms"]\nlean_lib = "Hist0riaAB"\n', "LEAN_LAKEFILE_KEY"),
                ('name = "x"\ndefaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n[[lean_lib]]\nname = "Hist0riaAB"\nmoreLeanArgs = ["-Dpp.all=true"]\n[[lean_lib]]\nname = "VerifyAxioms"\n', "LEAN_LAKEFILE_KEY"),
                ('name = "x"\ndefaultTargets = ["Hist0riaAB", "VerifyAxioms"]\n[[lean_lib]]\nname = "Hist0riaAB"\n[[lean_lib]]\nname = "Evil"\n', "LEAN_LAKEFILE_VALUE"),
            ):
                ld.joinpath("lakefile.toml").write_text(bad_lf, encoding="utf-8")
                with self.assertRaises(vha.GuardError) as c_lk:
                    vha.validate_lean_dir_static(ld, expected_count=5)
                self.assertEqual(c_lk.exception.code, exp_code)
            ld.joinpath("lakefile.toml").write_text(VALID_LAKEFILE, encoding="utf-8")

            # Symlink file and symlink dir rejection
            sym_file = ld.joinpath("link.lean")
            os.symlink(ld.joinpath("Hist0riaAB.lean"), sym_file)
            with self.assertRaises(vha.GuardError) as c_sf:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_sf.exception.code, "LEAN_SYMLINK_FORBIDDEN")
            sym_file.unlink()

            sym_dir = ld.joinpath("linkdir")
            os.symlink(ld.joinpath("Hist0riaAB"), sym_dir)
            with self.assertRaises(vha.GuardError) as c_sd:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_sd.exception.code, "LEAN_SYMLINK_FORBIDDEN")
            sym_dir.unlink()

            # Extra unexpected .lean file
            extra_lean = ld.joinpath("Smuggled.lean")
            extra_lean.write_text("def x := 1\n", encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_ex:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_ex.exception.code, "LEAN_FILE_SET_MISMATCH")
            extra_lean.unlink()

            # Hist0riaAB.lean root module scan (forbidden tokens, structure, disallowed/dup/missing imports)
            root_mod = ld.joinpath("Hist0riaAB.lean")
            orig_root = root_mod.read_text(encoding="utf-8")
            for bad_root, exp_code in (
                (orig_root + "opaque evil : Nat\n", "LEAN_FORBIDDEN_TOKEN"),
                (orig_root + '#eval IO.println "x"\n', "LEAN_FORBIDDEN_TOKEN"),
                (orig_root + "theorem smuggled : True := trivial\n", "LEAN_ROOT_STRUCTURE"),
                (orig_root + "import Hist0riaAB.Unknown\n", "LEAN_DISALLOWED_IMPORT"),
                (orig_root + "import Hist0riaAB.IntRingNorm\n", "LEAN_DUP_IMPORT"),
                ("import Hist0riaAB.IntRingNorm\n", "LEAN_ROOT_STRUCTURE"),
            ):
                root_mod.write_text(bad_root, encoding="utf-8")
                with self.assertRaises(vha.GuardError) as c_rt:
                    vha.validate_lean_dir_static(ld, expected_count=5)
                self.assertEqual(c_rt.exception.code, exp_code)
            root_mod.write_text(orig_root, encoding="utf-8")

            # Forbidden tokens, whitespace variants, instance allowlist, and disallowed imports in modules
            mod0 = ld.joinpath("Hist0riaAB", vha.LEAN_MODULES[0])
            mod1 = ld.joinpath("Hist0riaAB", vha.LEAN_MODULES[1])
            orig0 = mod0.read_text(encoding="utf-8")
            orig1 = mod1.read_text(encoding="utf-8")
            for bad_mod0, exp_code in (
                ("theorem t1 : True := by sorry\n", "LEAN_FORBIDDEN_TOKEN"),
                ("axiom\tevil : False\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("partial\ndef f : Nat := f\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("opaque bad : Nat\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("def x := Classical.choice\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("def x := Quot.sound\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("def x := propext\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("def x := Lean.ofReduceBool\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("def x := Lean.reduceBool\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("elab \"x\" : term => pure ()\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("syntax \"x\" : term\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("attribute [simp] t1\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("@[simp] theorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("export Nat (succ)\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("instance : Inhabited Nat := ⟨0⟩\ntheorem t1 : True := trivial\n", "LEAN_FORBIDDEN_TOKEN"),
                ("import Std.Data\ntheorem t1 : True := trivial\n", "LEAN_DISALLOWED_IMPORT"),
                ("import Hist0riaAB.Unknown\ntheorem t1 : True := trivial\n", "LEAN_DISALLOWED_IMPORT"),
            ):
                mod0.write_text(bad_mod0, encoding="utf-8")
                with self.assertRaises(vha.GuardError) as c_ft:
                    vha.validate_lean_dir_static(ld, expected_count=5)
                self.assertEqual(c_ft.exception.code, exp_code)
            mod0.write_text(orig0, encoding="utf-8")

            # ZExpr instance line placed outside IntRingNorm.lean must fail
            mod1.write_text("instance : Add ZExpr := ⟨ZExpr.add⟩\ntheorem t2 : True := trivial\n", encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_inst:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_inst.exception.code, "LEAN_FORBIDDEN_TOKEN")
            mod1.write_text(orig1, encoding="utf-8")

            # Duplicate theorem name
            mod0.write_text("theorem t2 : True := trivial\n", encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_dup:
                vha.validate_lean_dir_static(ld, expected_count=5)
            self.assertEqual(c_dup.exception.code, "LEAN_DUP_THM")

            # Count mismatch
            mod0.write_text(orig0, encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_cnt:
                vha.validate_lean_dir_static(ld, expected_count=6)
            self.assertEqual(c_cnt.exception.code, "LEAN_THM_COUNT_MISMATCH")

            # VerifyAxioms.lean forbidden token, structure, duplicate, and coverage checks
            va = ld.joinpath("VerifyAxioms.lean")
            orig_va = va.read_text(encoding="utf-8")
            for bad_va, exp_code in (
                (orig_va + "set_option pp.all true\n", "LEAN_FORBIDDEN_TOKEN"),
                ("#print axioms Hist0riaAB.t1\n", "LEAN_VERIFY_AXIOMS_STRUCTURE"),
                ("import Hist0riaAB\n", "LEAN_VERIFY_AXIOMS_STRUCTURE"),
                (orig_va + "def sneaky := 1\n", "LEAN_VERIFY_AXIOMS_STRUCTURE"),
                (orig_va + "#print axioms Hist0riaAB.t1\n", "LEAN_VERIFY_AXIOMS_DUP"),
                ("import Hist0riaAB\n#print axioms Hist0riaAB.t1\n", "LEAN_VERIFY_AXIOMS_COVERAGE"),
            ):
                va.write_text(bad_va, encoding="utf-8")
                with self.assertRaises(vha.GuardError) as c_vft:
                    vha.validate_lean_dir_static(ld, expected_count=5)
                self.assertEqual(c_vft.exception.code, exp_code)

            va.write_text(orig_va, encoding="utf-8")

            # verify_lean_suite copytree OSError wrapping
            with mock.patch.object(vha, "_run_subprocess", return_value=subprocess.CompletedProcess(["lean"], 0, "Lean (version 4.36.0)", "")):
                with mock.patch.object(shutil, "copytree", side_effect=OSError("disk full")):
                    with self.assertRaises(vha.GuardError) as c_cp:
                        vha.verify_lean_suite(STUDY_DIR.joinpath("lean"), live_lean=True)
                    self.assertEqual(c_cp.exception.code, "IO_COPY_ERROR")

    def test_validate_live_lean_outputs_all_guards(self) -> None:
        ok_kw = {
            "ver_rc": 0,
            "ver_stdout": "Lean (version 4.36.0, x86_64-unknown-linux-gnu)",
            "ver_stderr": "",
            "build_rc": 0,
            "build_stderr": "",
            "lc_main_rc": 0,
            "lc_main_stderr": "",
            "lc_va_rc": 0,
            "lc_va_stderr": "",
            "va_rc": 0,
            "va_stdout": "'Hist0riaAB.t1' does not depend on any axioms\n",
            "va_stderr": "",
            "fullenv_rc": 0,
            "fullenv_stdout": "FullEnvAudit: total=10 pub=8 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
            "fullenv_stderr": "",
            "public_thms": ["Hist0riaAB.t1"],
        }
        res = vha.validate_live_lean_outputs(**ok_kw)
        self.assertEqual(res["literal_zero_axiom_count"], 1)
        self.assertEqual(res["full_env_audit"]["total_constants"], 10)

        # Boundary checks: exact fe_pub == len(public_thms), fe_zero == len(public_thms), fe_propext == MAX_ALLOWED_PROPEXT_CONSTANTS
        boundary_kw = dict(ok_kw)
        boundary_kw["fullenv_stdout"] = (
            f"FullEnvAudit: total={1 + vha.MAX_ALLOWED_PROPEXT_CONSTANTS} pub=1 "
            f"priv={vha.MAX_ALLOWED_PROPEXT_CONSTANTS} zero=1 propext={vha.MAX_ALLOWED_PROPEXT_CONSTANTS} "
            "quot=0 choice_leaks=0 bad_other=0\n"
        )
        res_b = vha.validate_live_lean_outputs(**boundary_kw)
        self.assertEqual(res_b["full_env_audit"]["propext_only_constants"], vha.MAX_ALLOWED_PROPEXT_CONSTANTS)

        for key, bad_val, code in (
            ("ver_rc", 1, "LEAN_VERSION_FAIL"),
            ("ver_stdout", "Lean (version 4.12.0)", "LEAN_VERSION_MISMATCH"),
            ("ver_stderr", "warn\n", "LEAN_NONEMPTY_STDERR"),
            ("build_rc", 1, "LEAN_BUILD_FAIL"),
            ("build_stderr", "warn\n", "LEAN_NONEMPTY_STDERR"),
            ("lc_main_rc", 1, "LEANCHECKER_FRESH_FAIL"),
            ("lc_main_stderr", "warn\n", "LEAN_NONEMPTY_STDERR"),
            ("lc_va_rc", 1, "LEANCHECKER_FRESH_FAIL"),
            ("lc_va_stderr", "warn\n", "LEAN_NONEMPTY_STDERR"),
            ("va_rc", 1, "LEAN_VERIFY_AXIOMS_FAIL"),
            ("va_stderr", "warning: foo\n", "LEAN_NONEMPTY_STDERR"),
            ("va_stderr", 123, "LEAN_NONEMPTY_STDERR"),
            ("fullenv_rc", 1, "LEAN_FULLENV_FAIL"),
            ("fullenv_stderr", "warn\n", "LEAN_NONEMPTY_STDERR"),
            ("va_stdout", "", "LEAN_MISSING_AXIOM_LINE"),
            ("va_stdout", "unexpected noise\n", "LEAN_UNEXPECTED_VA_LINE"),
            (
                "va_stdout",
                "'Hist0riaAB.t1' depends on axioms: [Classical.choice]\n"
                "'Hist0riaAB.t1' does not depend on any axioms\n",
                "LEAN_DUP_AXIOM_LINE",
            ),
            (
                "va_stdout",
                "'Hist0riaAB.t1' does not depend on any axioms\n"
                "'Hist0riaAB.t1' does not depend on any axioms\n",
                "LEAN_DUP_AXIOM_LINE",
            ),
            (
                "va_stdout",
                "'Hist0riaAB.t1' depends on axioms: [propext]\n"
                "'Hist0riaAB.t1' depends on axioms: [propext]\n",
                "LEAN_DUP_AXIOM_LINE",
            ),
            (
                "va_stdout",
                "'Hist0riaAB.t1' does not depend on any axioms\n"
                "'Hist0riaAB.extra' does not depend on any axioms\n",
                "LEAN_EXTRA_AXIOM_LINE",
            ),
            ("va_stdout", "'Hist0riaAB.t1' depends on axioms: [Classical.choice]\n", "LEAN_FORBIDDEN_AXIOM"),
            ("va_stdout", "'Hist0riaAB.t1' depends on axioms: [Quot.sound]\n", "LEAN_FORBIDDEN_AXIOM"),
            ("va_stdout", "'Hist0riaAB.t1' depends on axioms: [propext]\n", "LEAN_NONZERO_AXIOM"),
            ("fullenv_stdout", "nothing", "LEAN_FULLENV_PARSE"),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n"
                "FullEnvAudit: total=10 pub=8 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_PARSE",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=0 pub=0 priv=0 zero=0 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_COUNT",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=5 priv=2 zero=10 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_COUNT",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=2 pub=0 priv=2 zero=2 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_PUB_LOW",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=9 propext=0 quot=0 choice_leaks=1 bad_other=0\n",
                "LEAN_FULLENV_CHOICE_LEAK",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=9 propext=0 quot=1 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_QUOT_LEAK",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=9 propext=0 quot=0 choice_leaks=0 bad_other=1\n",
                "LEAN_FULLENV_BAD_AXIOM",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=5 propext=0 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_PARTITION",
            ),
            (
                "fullenv_stdout",
                "FullEnvAudit: total=10 pub=8 priv=2 zero=0 propext=10 quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_ZERO_LOW",
            ),
            (
                "fullenv_stdout",
                f"FullEnvAudit: total={2 + vha.MAX_ALLOWED_PROPEXT_CONSTANTS} pub=2 "
                f"priv={vha.MAX_ALLOWED_PROPEXT_CONSTANTS} zero=1 propext={vha.MAX_ALLOWED_PROPEXT_CONSTANTS + 1} "
                "quot=0 choice_leaks=0 bad_other=0\n",
                "LEAN_FULLENV_PROPEXT_EXCEEDED",
            ),
        ):
            kw = dict(ok_kw)
            kw[key] = bad_val
            with self.assertRaises(vha.GuardError) as ctx:
                vha.validate_live_lean_outputs(**kw)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, code)

    def test_dynamic_kill_gates_no_hardcoding(self) -> None:
        c1 = vha.verify_core1_nine_chapters_q2()
        c2 = vha.verify_core2_polygon_acceleration()
        c3 = vha.verify_core3_bamana_walsh()
        c4 = vha.verify_core4_hipparchus_law2b()
        r5 = vha.run_r5_controls()
        live_lean_ok = {
            "live_lean_executed": True,
            "static_scan_clean": True,
            "lake_build_rc": 0,
            "leanchecker_fresh_hist0ria_rc": 0,
            "leanchecker_fresh_verify_rc": 0,
            "verify_axioms_warning_as_error_rc": 0,
            "public_theorem_count": vha.EXPECTED_PUBLIC_THEOREMS,
            "literal_zero_axiom_count": vha.EXPECTED_PUBLIC_THEOREMS,
            "full_env_audit": {
                "rc": 0,
                "total_constants": 675,
                "public_constants": 505,
                "private_constants": 170,
                "literal_zero_constants": 659,
                "propext_only_constants": 16,
                "quot_constants": 0,
                "choice_leaks": 0,
                "bad_other_axioms": 0,
            },
        }
        kgs = vha.compute_kill_gates(c1, c2, c3, c4, live_lean_ok, r5)
        self.assertTrue(all(kgs.values()))

        # Each core tamper must flip its own kill gate to False (proving zero hardcoded True)
        bad_c1 = copy.deepcopy(c1)
        bad_c1["triple_mismatches"] = 1
        self.assertFalse(vha.compute_kill_gates(bad_c1, c2, c3, c4, live_lean_ok, r5)["KG1_NINE_CHAPTERS_Q2_TANGENT"])

        bad_c2 = copy.deepcopy(c2)
        bad_c2["crossover_k"] = 12
        self.assertFalse(vha.compute_kill_gates(c1, bad_c2, c3, c4, live_lean_ok, r5)["KG2_POLYGON_ACCEL_KASHI_TUSI"])

        bad_c3 = copy.deepcopy(c3)
        bad_c3["rm14_cardinality"] = 31
        self.assertFalse(vha.compute_kill_gates(c1, c2, bad_c3, c4, live_lean_ok, r5)["KG3_BAMANA_WALSH_SPECTRAL_DUALITY"])

        bad_c4 = copy.deepcopy(c4)
        bad_c4["hipparchus_s9"] = 103050
        self.assertFalse(vha.compute_kill_gates(c1, c2, c3, bad_c4, live_lean_ok, r5)["KG4_HIPPARCHUS_LAW2B_PAIRED"])

        bad_lean = copy.deepcopy(live_lean_ok)
        bad_lean["full_env_audit"]["quot_constants"] = 1
        self.assertFalse(vha.compute_kill_gates(c1, c2, c3, c4, bad_lean, r5)["KG5_LEAN_PURE_INIT_ZERO_CHOICE"])

        bad_r5 = copy.deepcopy(r5)
        bad_r5["controls_caught"] = vha.EXPECTED_R5_CONTROLS - 1
        self.assertFalse(vha.compute_kill_gates(c1, c2, c3, c4, live_lean_ok, bad_r5)["KG6_R5_NEGATIVE_CONTROLS"])

        with self.assertRaises(vha.GuardError) as c_kg_sch:
            vha.compute_kill_gates({}, c2, c3, c4, live_lean_ok, r5)
        self.assertEqual(c_kg_sch.exception.code, "KILL_GATE_SCHEMA_ERROR")

    def test_r5_verdict_file_and_cli_static(self) -> None:
        r5 = vha.run_r5_controls()
        self.assertEqual(r5["controls_run"], vha.EXPECTED_R5_CONTROLS)
        self.assertEqual(r5["controls_caught"], vha.EXPECTED_R5_CONTROLS)
        with self.assertRaises(vha.GuardError) as c_r5s:
            vha._expect_guard("X", "EXPECTED", lambda: None)
        self.assertEqual(c_r5s.exception.code, "R5_CONTROL_SURVIVED")

        verdict = vha.build_verdict(STUDY_DIR, live_lean=False)
        self.assertFalse(verdict["overall_pass"])
        self.assertEqual(verdict["status"], "STATIC_ONLY_LIVE_LEAN_REQUIRED")

        with tempfile.TemporaryDirectory() as td:
            vp = Path(td).joinpath("STAGE1_VERDICT.json")
            vp.write_bytes(vha.canonical_json_bytes(verdict))
            vha.verify_verdict_file(vp, verdict)

            # Non-dict JSON
            vp.write_text("[]\n", encoding="utf-8")
            with self.assertRaises(vha.GuardError) as c_nd:
                vha.verify_verdict_file(vp, verdict)
            self.assertEqual(c_nd.exception.code, "VERDICT_NOT_DICT")

            # Missing payload_sha256
            bad0 = copy.deepcopy(verdict)
            bad0.pop("payload_sha256")
            vp.write_bytes(vha.canonical_json_bytes(bad0))
            with self.assertRaises(vha.GuardError) as c_ms:
                vha.verify_verdict_file(vp, verdict)
            self.assertEqual(c_ms.exception.code, "VERDICT_SHA_INVALID")

            # Bad sha length
            bad1 = copy.deepcopy(verdict)
            bad1["payload_sha256"] = "short"
            vp.write_bytes(vha.canonical_json_bytes(bad1))
            with self.assertRaises(vha.GuardError) as c_si:
                vha.verify_verdict_file(vp, verdict)
            self.assertEqual(c_si.exception.code, "VERDICT_SHA_INVALID")

            # Tampered field with stale sha
            bad2 = copy.deepcopy(verdict)
            bad2["study_id"] = "tampered"
            vp.write_bytes(vha.canonical_json_bytes(bad2))
            with self.assertRaises(vha.GuardError) as c_st:
                vha.verify_verdict_file(vp, verdict)
            self.assertEqual(c_st.exception.code, "VERDICT_SHA_TAMPER")

            # Re-signed tampered payload fails parity against expected
            bad3 = copy.deepcopy(verdict)
            bad3.pop("payload_sha256")
            bad3["study_id"] = "tampered"
            bad3["payload_sha256"] = vha.sha256_hex(vha.canonical_json_bytes(bad3))
            vp.write_bytes(vha.canonical_json_bytes(bad3))
            with self.assertRaises(vha.GuardError) as c_pm:
                vha.verify_verdict_file(vp, verdict)
            self.assertEqual(c_pm.exception.code, "VERDICT_PARITY_MISMATCH")

            # CLI --test and --static-lean --out --check
            buf = io.StringIO()
            with mock.patch.object(sys, "stdout", buf):
                self.assertEqual(vha.main(["--test"]), 0)
            self.assertIn("controls_caught", buf.getvalue())

            # Copy lean dir into tempdir so --check checks temp STAGE1_VERDICT.json
            tmp_study = Path(td).joinpath("study")
            tmp_study.mkdir()
            shutil.copytree(STUDY_DIR.joinpath("lean"), tmp_study.joinpath("lean"))
            out_path = tmp_study.joinpath("STAGE1_VERDICT.json")
            buf2 = io.StringIO()
            with mock.patch.object(sys, "stdout", buf2):
                self.assertEqual(
                    vha.main(["--study-dir", str(tmp_study), "--static-lean", "--out", str(out_path), "--check"]),
                    0,
                )
            self.assertTrue(out_path.exists())


if __name__ == "__main__":
    unittest.main(verbosity=0)
