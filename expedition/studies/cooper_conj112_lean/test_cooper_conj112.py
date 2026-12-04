#!/usr/bin/env python3
"""Comprehensive unit & mutation test suite for verify_cooper_conj112.py.

Exercises every fail-closed require() guard site on both pass and fail paths
without reading on-disk STAGE1_VERDICT.json (zero NULL_MUTANT_KILLED risk).
"""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_cooper_conj112 as mod

LEAN_DIR = STUDY_DIR / "lean"


class TestCooperConj112Oracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.seq80 = mod.compute_T11(80)

    def assertGuard(self, expected_code: str, fn) -> None:
        with self.assertRaises(mod.GuardError) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, expected_code)

    # -- Primitives, JSON, IO --

    def test_primitives_and_json_guards(self) -> None:
        self.assertEqual(mod.require_exact_int(7, "INT_REQUIRED", "x"), 7)
        self.assertGuard("INT_REQUIRED", lambda: mod.require_exact_int(True, "INT_REQUIRED", "x"))
        self.assertGuard("INT_REQUIRED", lambda: mod.require_exact_int("7", "INT_REQUIRED", "x"))

        self.assertEqual(mod.exact_div(12, 3, "DIV_ERR", "d"), 4)
        self.assertGuard("DIV_ERR", lambda: mod.exact_div(12, 0, "DIV_ERR", "d"))
        self.assertGuard("DIV_ERR", lambda: mod.exact_div(13, 3, "DIV_ERR", "d"))

        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            crlf = p / "crlf.txt"
            crlf.write_bytes(b"hello\r\n")
            self.assertGuard("CRLF_FORBIDDEN", lambda: mod.read_lf_utf8(crlf))
            bad_utf8 = p / "bad.txt"
            bad_utf8.write_bytes(b"\xff\xfe")
            self.assertGuard("INVALID_UTF8", lambda: mod.read_lf_utf8(bad_utf8))
            ok = p / "ok.txt"
            ok.write_bytes(b"hello\n")
            self.assertEqual(mod.read_lf_utf8(ok), "hello\n")

        self.assertEqual(mod.parse_strict_json('{"a": 1, "b": [true, "x"]}'), {"a": 1, "b": [True, "x"]})
        self.assertGuard("JSON_DUPLICATE_KEY", lambda: mod.parse_strict_json('{"a": 1, "a": 2}'))
        self.assertGuard("JSON_FLOAT_FORBIDDEN", lambda: mod.parse_strict_json('{"a": 1.5}'))
        self.assertGuard("JSON_NONFINITE", lambda: mod.parse_strict_json('{"a": NaN}'))
        self.assertGuard("JSON_SYNTAX_ERROR", lambda: mod.parse_strict_json("{bad"))

        self.assertTrue(mod.strict_json_eq({"a": [1, True]}, {"a": [1, True]}))
        self.assertFalse(mod.strict_json_eq(True, 1))
        self.assertFalse(mod.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(mod.strict_json_eq([1, 2], [1]))

    # -- Sturm bounds, Dedekind psi, Projective line, Scaling counterexample --

    def test_sturm_bounds_and_negative_controls(self) -> None:
        info = mod.verify_sturm_bounds()
        self.assertEqual(info["psi"], {"11": 12, "33": 48, "55": 72})
        self.assertEqual(
            info["bounds"],
            {
                "G3base_M2_Gamma0_11": 2,
                "G3_M30_Gamma0_33": 120,
                "G5Luc_M10_Gamma0_55": 60,
                "G5_M66_Gamma0_55": 396,
            },
        )
        self.assertEqual(mod.prime_factors_distinct(1), [])
        self.assertEqual(mod.projective_line_card(1), 1)
        self.assertEqual(mod.sturm_bound(0, 11), 0)
        self.assertGuard("POSITIVE_INT_REQUIRED", lambda: mod.prime_factors_distinct(0))
        self.assertGuard("POSITIVE_INT_REQUIRED", lambda: mod.projective_line_card(0))
        self.assertGuard("NONNEG_WEIGHT_REQUIRED", lambda: mod.sturm_bound(-1, 11))
        self.assertGuard("PROJECTIVE_LINE_MISMATCH", lambda: mod.verify_projective_line_eq_psi(11, 13))
        self.assertGuard("SCALING_CEX_FAIL", lambda: mod.verify_scaling_counterexample(4621, 70, -12))

        self.assertGuard("STURM_LEVEL_MISMATCH", lambda: mod.verify_sturm_bounds(levels=(7, 33, 55)))
        self.assertGuard("STURM_LEVEL_MISMATCH", lambda: mod.verify_sturm_bounds(levels=(11, 15, 55)))
        self.assertGuard("STURM_LEVEL_MISMATCH", lambda: mod.verify_sturm_bounds(levels=(11, 33, 35)))

        self.assertGuard("STURM_BOUND_MISMATCH", lambda: mod.verify_sturm_bounds(weights=(4, 30, 10, 66)))
        self.assertGuard("STURM_BOUND_MISMATCH", lambda: mod.verify_sturm_bounds(weights=(2, 28, 10, 66)))
        self.assertGuard("STURM_BOUND_MISMATCH", lambda: mod.verify_sturm_bounds(weights=(2, 30, 12, 66)))
        self.assertGuard("STURM_BOUND_MISMATCH", lambda: mod.verify_sturm_bounds(weights=(2, 30, 10, 64)))

    # -- Exact q-series vanishing & ellipsoid bounds --

    def test_qseries_and_ellipsoid_guards(self) -> None:
        self.assertEqual(mod.theta_f_series(0), [1])
        self.assertGuard("NOT_UNIT_SERIES", lambda: mod.poly_inv_unit([2, 1], 1))
        self.assertGuard("NONNEG_N_REQUIRED", lambda: mod.theta_f_series(-1))
        # Exact upstream scaling bug at N=4621 caught by ellipsoid completeness guard
        self.assertGuard("ELLIPSOID_BOX_INCOMPLETE", lambda: mod.theta_f_series(4621, j_max=70, k_max=70))

        u1_10, v1_10 = mod.compute_u1_v1(10, m=None)
        mod.check_u1_sub_v1_mod3(u1_10, v1_10, 10)
        u1_bad = list(u1_10)
        u1_bad[2] += 1
        self.assertGuard("U1_SUB_V1_MOD3_FAIL", lambda: mod.check_u1_sub_v1_mod3(u1_bad, v1_10, 10))

        self.assertGuard("HORIZON_BELOW_STURM", lambda: mod.verify_g3base_vanishing(n_max=2, sturm_b=2))
        self.assertGuard("G3BASE_NONZERO_AT_INDEX", lambda: mod.verify_g3base_vanishing(n_max=10, sturm_b=2, tamper=(2, 1)))
        self.assertTrue(mod.verify_g3base_vanishing(n_max=10, sturm_b=2)["exact_zero_over_Z"])

        mod.verify_rhs3_identity_mod3(mod.N3_COEFFS, 20)
        self.assertGuard("RHS3_ID_MOD3_FAIL", lambda: mod.verify_rhs3_identity_mod3((1, 1, 2, 1, 1, 0, 1), 20))

        self.assertGuard("HORIZON_BELOW_STURM", lambda: mod.verify_g3_mod9(n_max=120, sturm_b=120))
        self.assertGuard("G3_MOD9_NONZERO", lambda: mod.verify_g3_mod9(n_max=121, sturm_b=120, tamper=(120, 1)))
        self.assertTrue(mod.verify_g3_mod9(n_max=121, sturm_b=120)["mod9_zero"])

        self.assertGuard("HORIZON_BELOW_STURM", lambda: mod.verify_g5luc_mod5(n_max=60, sturm_b=60))
        self.assertGuard("G5LUC_MOD5_NONZERO", lambda: mod.verify_g5luc_mod5(n_max=61, sturm_b=60, tamper=(60, 1)))
        self.assertTrue(mod.verify_g5luc_mod5(n_max=61, sturm_b=60)["mod5_zero"])

        self.assertGuard("R25_LEN_INVALID", lambda: mod.verify_r25_table((0, 1)))
        bad_r25 = list(mod.R25_COEFFS)
        bad_r25[15] = 0
        self.assertGuard("R25_NONZERO_MULTIPLES_FAIL", lambda: mod.verify_r25_table(tuple(bad_r25)))

        self.assertGuard("HORIZON_BELOW_STURM", lambda: mod.verify_g5_mod25(n_max=396, sturm_b=396))
        self.assertGuard("G5_MOD25_NONZERO", lambda: mod.verify_g5_mod25(n_max=397, sturm_b=396, tamper=(396, 1)))
        self.assertTrue(mod.verify_g5_mod25(n_max=397, sturm_b=396)["mod25_zero"])

    # -- T_11 recurrence, direct congruences, modular parametrization --

    def test_t11_and_modular_parametrization_guards(self) -> None:
        self.assertGuard("MAX_N_TOO_SMALL", lambda: mod.compute_T11(23))
        self.assertEqual(len(mod.compute_T11(24)), 25)
        res = mod.verify_T11_congruences(self.seq80, max_n_3=25, max_n_5=15)
        self.assertTrue(res["first25_exact_match"])

        self.assertGuard("T11_SEQUENCE_TOO_SHORT", lambda: mod.verify_T11_congruences(self.seq80[:75], max_n_3=25, max_n_5=15))

        bad_f25 = list(self.seq80)
        bad_f25[7] += 1
        self.assertGuard("T11_FIRST25_MISMATCH", lambda: mod.verify_T11_congruences(bad_f25, max_n_3=25, max_n_5=15))

        bad_mod3 = list(self.seq80)
        bad_mod3[30] += 1
        self.assertGuard("T11_MOD3_FAIL", lambda: mod.verify_T11_congruences(bad_mod3, max_n_3=25, max_n_5=15))

        bad_mod5 = list(self.seq80)
        delta5 = next(d for d in (3, 6, 9, 12) if (bad_mod5[31] + d) % 5 == 0)
        bad_mod5[31] += delta5
        self.assertGuard("T11_MOD5_ZERO", lambda: mod.verify_T11_congruences(bad_mod5, max_n_3=25, max_n_5=15))

        bad_mod9 = list(self.seq80)
        bad_mod9[30] += 15  # preserves mod 3 and mod 5, breaks T(3*10) mod 9
        self.assertGuard("T11_MOD9_FAIL", lambda: mod.verify_T11_congruences(bad_mod9, max_n_3=25, max_n_5=15))

        bad_mod25 = list(self.seq80)
        bad_mod25[50] += 45  # preserves mod 3, mod 5, and mod 9, breaks T(5*10) mod 25
        self.assertGuard("T11_MOD25_IFF_FAIL", lambda: mod.verify_T11_congruences(bad_mod25, max_n_3=25, max_n_5=15))

        self.assertTrue(mod.verify_modular_parametrization(self.seq80, n_max=15)["exact_over_Z"])
        self.assertGuard("T11_SEQUENCE_TOO_SHORT", lambda: mod.verify_modular_parametrization(self.seq80[:10], n_max=10))
        u1_10, v1_10 = mod.compute_u1_v1(10, m=None)
        v1_bad = list(v1_10)
        v1_bad[1] = 2
        self.assertGuard(
            "X1_VALUATION_FAIL",
            lambda: mod.verify_modular_parametrization(self.seq80, n_max=10, u1_v1=(u1_10, v1_bad)),
        )
        seq_bad_mp = list(self.seq80)
        seq_bad_mp[5] += 1
        self.assertGuard("MOD_PARAM_MISMATCH", lambda: mod.verify_modular_parametrization(seq_bad_mp, n_max=10))

    # -- Lean lexer, lakefile, manifest, static directory checks --

    def test_lean_lexer_and_config_guards(self) -> None:
        sample = 'def x := 1 -- sorry\n/- outer /- sorry -/ -/\ndef s := "sorry \\"ok\\""\ndef r := r#"sorry"#\ndef i := s!"sorry"\ndef c := \'a\'\ndef e := \'\\n\'\ndef x\' := 2\n'
        stripped = mod.strip_lean_comments_and_strings(sample)
        self.assertNotIn("sorry", stripped)
        self.assertIn("x'", stripped)

        self.assertGuard("LEAN_UNCLOSED_COMMENT", lambda: mod.strip_lean_comments_and_strings("/- unclosed"))
        self.assertGuard("LEAN_UNCLOSED_RAW_STRING", lambda: mod.strip_lean_comments_and_strings('r#"unclosed'))
        self.assertGuard("LEAN_UNCLOSED_INTERP_STRING", lambda: mod.strip_lean_comments_and_strings('s!"unclosed'))
        self.assertGuard("LEAN_UNCLOSED_STRING", lambda: mod.strip_lean_comments_and_strings('"unclosed'))

        good_lakefile = (
            'name = "CooperConj112"\nversion = "0.1.0"\n'
            'defaultTargets = ["CooperConj112", "VerifyAxioms"]\n'
            '[[lean_lib]]\nname = "CooperConj112"\n[[lean_lib]]\nname = "VerifyAxioms"\n'
        )
        self.assertEqual(mod.verify_lakefile_toml(good_lakefile)["name"], "CooperConj112")
        self.assertGuard("LAKEFILE_DISALLOWED_TABLE", lambda: mod.verify_lakefile_toml('[[lean_exe]]\nname = "x"\n'))
        self.assertGuard("LAKEFILE_SYNTAX_ERROR", lambda: mod.verify_lakefile_toml("badline\n"))
        self.assertGuard("LAKEFILE_DISALLOWED_KEY", lambda: mod.verify_lakefile_toml('moreLeanArgs = []\n'))
        self.assertGuard("LAKEFILE_DISALLOWED_KEY", lambda: mod.verify_lakefile_toml('[[lean_lib]]\nglobs = []\n'))
        self.assertGuard("LAKEFILE_SYNTAX_ERROR", lambda: mod.verify_lakefile_toml('[[lean_lib]]\nname = 123\n'))
        self.assertGuard("LAKEFILE_BAD_NAME", lambda: mod.verify_lakefile_toml(good_lakefile.replace('"CooperConj112"', '"Wrong"', 1)))
        self.assertGuard("LAKEFILE_BAD_TARGETS", lambda: mod.verify_lakefile_toml(good_lakefile.replace('"VerifyAxioms"', '"Other"', 1)))
        self.assertGuard("LAKEFILE_BAD_LIBS", lambda: mod.verify_lakefile_toml(good_lakefile.replace('name = "VerifyAxioms"', 'name = "Other"')))

        self.assertEqual(mod.verify_lake_manifest('{"packages": []}')["packages_count"], 0)
        self.assertGuard("MANIFEST_NOT_OBJECT", lambda: mod.verify_lake_manifest("[]"))
        self.assertGuard("MANIFEST_NONEMPTY_PACKAGES", lambda: mod.verify_lake_manifest('{"packages": ["mathlib"]}'))

        self.assertGuard("LEAN_FORBIDDEN_TOKEN", lambda: mod.check_lean_source_hygiene("A.lean", "#eval 1\n"))
        self.assertGuard("LEAN_FORBIDDEN_TOKEN", lambda: mod.check_lean_source_hygiene("A.lean", "opaque f : Nat\n"))
        self.assertGuard("LEAN_FORBIDDEN_TOKEN", lambda: mod.check_lean_source_hygiene("A.lean", "#print axioms CooperConj112.f\n", allow_print_axioms=False))
        mod.check_lean_source_hygiene("VerifyAxioms.lean", "import CooperConj112\n#print axioms CooperConj112.f\n", allow_print_axioms=True)

    def test_static_lean_dir_and_tampering(self) -> None:
        info = mod.verify_static_lean_dir(LEAN_DIR)
        self.assertEqual(info["public_theorem_count"], mod.EXPECTED_PUBLIC_THEOREMS)

        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "nope"
            self.assertGuard("LEAN_DIR_MISSING", lambda: mod.verify_static_lean_dir(missing))

            def _make_copy(tag: str) -> Path:
                dst = Path(tmp) / tag
                shutil.copytree(LEAN_DIR, dst, ignore=shutil.ignore_patterns(".lake"))
                return dst

            d1 = _make_copy("tc")
            (d1 / "lean-toolchain").write_text("leanprover/lean4:v4.20.0\n", encoding="utf-8")
            self.assertGuard("LEAN_TOOLCHAIN_MISMATCH", lambda: mod.verify_static_lean_dir(d1))

            d2 = _make_copy("stray")
            (d2 / "Stray.lean").write_text("def z := 0\n", encoding="utf-8")
            self.assertGuard("LEAN_FILE_SET_MISMATCH", lambda: mod.verify_static_lean_dir(d2))

            d3 = _make_copy("rootimp")
            (d3 / "CooperConj112.lean").write_text("import CooperConj112.SturmBounds\n", encoding="utf-8")
            self.assertGuard("LEAN_ROOT_IMPORTS_MISMATCH", lambda: mod.verify_static_lean_dir(d3))

            d4 = _make_copy("dupthm")
            sb = d4 / "CooperConj112" / "SturmBounds.lean"
            sb.write_text(sb.read_text(encoding="utf-8") + "\ntheorem isPrime_3 : True := trivial\n", encoding="utf-8")
            self.assertGuard("LEAN_DUPLICATE_THEOREM", lambda: mod.verify_static_lean_dir(d4))

            d5 = _make_copy("cnt")
            sb5 = d5 / "CooperConj112" / "SturmBounds.lean"
            sb5.write_text(sb5.read_text(encoding="utf-8") + "\ntheorem extra_dummy : True := trivial\n", encoding="utf-8")
            self.assertGuard("LEAN_THEOREM_COUNT_MISMATCH", lambda: mod.verify_static_lean_dir(d5))

            d6 = _make_copy("vabad")
            va6 = d6 / "VerifyAxioms.lean"
            va6.write_text(va6.read_text(encoding="utf-8") + "\ndef sneak := 1\n", encoding="utf-8")
            self.assertGuard("VERIFY_AXIOMS_BAD_LINE", lambda: mod.verify_static_lean_dir(d6))

            d7 = _make_copy("vadup")
            va7 = d7 / "VerifyAxioms.lean"
            va7.write_text(va7.read_text(encoding="utf-8") + "\n#print axioms CooperConj112.isPrime_3\n", encoding="utf-8")
            self.assertGuard("VERIFY_AXIOMS_DUPLICATE", lambda: mod.verify_static_lean_dir(d7))

            d8 = _make_copy("vaimp")
            va8 = d8 / "VerifyAxioms.lean"
            va8.write_text(va8.read_text(encoding="utf-8").replace("import CooperConj112", "import CooperConj112.SturmBounds"), encoding="utf-8")
            self.assertGuard("VERIFY_AXIOMS_BAD_IMPORT", lambda: mod.verify_static_lean_dir(d8))

            d9 = _make_copy("vacov")
            va9 = d9 / "VerifyAxioms.lean"
            va9.write_text(va9.read_text(encoding="utf-8").replace("#print axioms CooperConj112.isPrime_3\n", ""), encoding="utf-8")
            self.assertGuard("VERIFY_AXIOMS_COVERAGE_MISMATCH", lambda: mod.verify_static_lean_dir(d9))

    # -- Live Lean output parsers, FullEnvAudit, R5 harness, receipt parity --

    def test_live_output_validators_and_receipt_parity(self) -> None:
        mod.validate_subprocess_result("OK", 0, "", require_empty_stderr=True)
        self.assertGuard("T_NONZERO_RC", lambda: mod.validate_subprocess_result("T", 1, "boom"))
        self.assertGuard("T_NONEMPTY_STDERR", lambda: mod.validate_subprocess_result("T", 0, "warn"))

        good_va = (
            "'CooperConj112.a' does not depend on any axioms\n"
            "'CooperConj112.b' depends on axioms: [propext]\n"
            "'CooperConj112.c' depends on axioms: [propext, Quot.sound]\n"
        )
        va_res = mod.validate_verify_axioms_output(good_va, "", 0, {"a", "b", "c"})
        self.assertEqual(va_res["zero_axiom_theorems"], 1)
        self.assertEqual(va_res["propext_only_theorems"], 1)
        self.assertEqual(va_res["propext_quot_theorems"], 1)

        self.assertGuard(
            "AXIOM_DUPLICATE_THEOREM",
            lambda: mod.validate_verify_axioms_output(
                "'CooperConj112.a' does not depend on any axioms\n"
                "'CooperConj112.a' does not depend on any axioms\n",
                "",
                0,
                {"a"},
            ),
        )
        self.assertGuard(
            "AXIOM_DUPLICATE_THEOREM",
            lambda: mod.validate_verify_axioms_output(
                "'CooperConj112.a' depends on axioms: [propext]\n"
                "'CooperConj112.a' depends on axioms: [propext]\n",
                "",
                0,
                {"a"},
            ),
        )
        self.assertGuard("AXIOM_UNPARSED_LINE", lambda: mod.validate_verify_axioms_output("garbage\n", "", 0, {"a"}))
        self.assertGuard(
            "AXIOM_FORBIDDEN",
            lambda: mod.validate_verify_axioms_output(
                "'CooperConj112.a' depends on axioms: [propext, Classical.choice]\n", "", 0, {"a"}
            ),
        )
        self.assertGuard("AXIOM_THEOREM_SET_MISMATCH", lambda: mod.validate_verify_axioms_output(good_va, "", 0, {"a", "b"}))

        good_fe = "FullEnvAudit: total=100 pub=70 priv=30 zero=40 propext=10 quot=50 choice_leaks=0 bad_other=0\n"
        fe_res = mod.validate_full_env_audit_output(good_fe, "", 0)
        self.assertEqual(fe_res["total_constants"], 100)
        self.assertGuard("FULLENV_UNEXPECTED_OUTPUT", lambda: mod.validate_full_env_audit_output(good_fe + good_fe, "", 0))
        self.assertGuard("FULLENV_UNPARSED_LINE", lambda: mod.validate_full_env_audit_output("bad line\n", "", 0))
        self.assertGuard(
            "FULLENV_BAD_COUNTS",
            lambda: mod.validate_full_env_audit_output(
                "FullEnvAudit: total=100 pub=70 priv=20 zero=40 propext=10 quot=50 choice_leaks=0 bad_other=0\n", "", 0
            ),
        )
        self.assertGuard(
            "FULLENV_CHOICE_LEAK",
            lambda: mod.validate_full_env_audit_output(
                "FullEnvAudit: total=100 pub=70 priv=30 zero=40 propext=10 quot=50 choice_leaks=1 bad_other=0\n", "", 0
            ),
        )
        self.assertGuard(
            "FULLENV_BAD_AXIOM",
            lambda: mod.validate_full_env_audit_output(
                "FullEnvAudit: total=100 pub=70 priv=30 zero=40 propext=10 quot=50 choice_leaks=0 bad_other=1\n", "", 0
            ),
        )
        self.assertGuard(
            "FULLENV_PARTITION_MISMATCH",
            lambda: mod.validate_full_env_audit_output(
                "FullEnvAudit: total=100 pub=70 priv=30 zero=40 propext=10 quot=49 choice_leaks=0 bad_other=0\n", "", 0
            ),
        )

        self.assertGuard(
            "R5_WRONG_ERROR_CODE",
            lambda: mod._expect_guard_error("demo", "EXP_A", lambda: mod.require(False, "GOT_B", "x")),
        )
        self.assertGuard(
            "R5_CONTROL_NOT_CAUGHT",
            lambda: mod._expect_guard_error("demo", "EXP_A", lambda: None),
        )
        r5 = mod.run_r5_negative_controls()
        self.assertEqual(len(r5), 12)

        # Receipt parity tested in isolated TemporaryDirectory (never touches on-disk STAGE1_VERDICT.json)
        verdict = mod.build_verdict(
            lean_dir=LEAN_DIR,
            live_lean=False,
            n_g3base=10,
            n_g3=121,
            n_g5luc=61,
            n_g5=397,
            max_n_t11=80,
        )
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            self.assertGuard("MISSING_VERDICT_JSON", lambda: mod.check_receipt_parity(tdir, verdict))
            vjson = json.dumps(verdict, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
            (tdir / "STAGE1_VERDICT.json").write_text(vjson, encoding="utf-8", newline="\n")
            self.assertGuard("MISSING_REPORT_MD", lambda: mod.check_receipt_parity(tdir, verdict))
            report = mod.render_stage1_report(verdict)
            (tdir / "STAGE1_REPORT.md").write_text(report, encoding="utf-8", newline="\n")
            mod.check_receipt_parity(tdir, verdict)

            (tdir / "STAGE1_REPORT.md").write_text(report + "tamper\n", encoding="utf-8", newline="\n")
            self.assertGuard("REPORT_PARITY_MISMATCH", lambda: mod.check_receipt_parity(tdir, verdict))
            (tdir / "STAGE1_REPORT.md").write_text(report, encoding="utf-8", newline="\n")
            bad_v = dict(verdict)
            bad_v["payload_sha256"] = "0" * 64
            (tdir / "STAGE1_VERDICT.json").write_text(json.dumps(bad_v) + "\n", encoding="utf-8", newline="\n")
            self.assertGuard("VERDICT_PARITY_MISMATCH", lambda: mod.check_receipt_parity(tdir, verdict))


if __name__ == "__main__":
    unittest.main(verbosity=2)
