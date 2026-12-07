#!/usr/bin/env python3
"""
R5 Refusal-Site Mutation Test Suite for qwen_mistral_nous_tomography.py.
Covers every refusal guard, exact refusal reason/regex, boundary condition,
label-swap symmetry, and coordinate-free structural invariance check
(zero bare asserts; pure unittest stdlib).
"""
from __future__ import annotations

from decimal import Decimal
from fractions import Fraction
import unittest

import qwen_mistral_nous_tomography as mod


class TestHardenedMathGrader(unittest.TestCase):
    def test_extract_last_boxed_nested_and_last_wins(self) -> None:
        self.assertEqual(mod.extract_last_boxed(r"Draft \boxed{7} Final \boxed{\frac{1}{2}}"), r"\frac{1}{2}")
        self.assertIsNone(mod.extract_last_boxed("No boxed answer here"))
        with self.assertRaisesRegex(TypeError, "expects a str"):
            mod.extract_last_boxed(123)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ValueError, "unbalanced braces"):
            mod.extract_last_boxed(r"\boxed{\frac{1}{2}")

    def test_coerce_and_type_guards(self) -> None:
        self.assertTrue(mod.grade_math(42, "42")["equal"])
        self.assertTrue(mod.grade_math(42.5, "85/2")["equal"])
        self.assertTrue(mod.grade_math(Decimal("0.25"), "1/4")["equal"])
        for bad in (True, False, None, [1]):
            with self.assertRaises(TypeError):
                mod.grade_math(bad, "1")
        for bad_val in (float("nan"), float("inf"), Decimal("NaN"), Decimal("Infinity"), "", "   "):
            with self.assertRaises(ValueError):
                mod.grade_math(bad_val, "1")

    def test_exact_rational_and_latex_fracs(self) -> None:
        self.assertTrue(mod.grade_math(r"$\frac{2}{4}$", "0.5")["equal"])
        self.assertTrue(mod.grade_math(r"\boxed{\frac{1}{2}}", "50%")["equal"])
        self.assertTrue(mod.grade_math("2**3 + 1", "9")["equal"])
        self.assertTrue(mod.grade_math("2^-2", "1/4")["equal"])
        self.assertTrue(mod.grade_math("+3 - 1", "2")["equal"])
        self.assertTrue(mod.grade_math("2^64", str(2**64))["equal"])
        self.assertFalse(mod.grade_math("4200", "42")["equal"])
        self.assertFalse(mod.grade_math("0.42", "42")["equal"])
        self.assertFalse(mod.grade_math("50", "50%")["equal"])
        self.assertFalse(mod.grade_math(r"\frac{1}{23}", r"\frac{12}{3}")["equal"])
        self.assertFalse(mod.grade_math("(-1)^2", "-1^2")["equal"])
        self.assertFalse(mod.grade_math("(x+1)*2", "x+1*2")["equal"])
        self.assertTrue(mod.grade_math("(x + 1) * 2", "(x+1)*2")["equal"])

    def test_rational_parser_refusals(self) -> None:
        cases = [
            ("", "empty rational expression"),
            ("   ", "empty rational expression"),
            (r"\frac12", r"malformed \\frac"),
            (r"\frac{1}{2", r"unbalanced braces in \\frac"),
            ("1..2", "invalid numeric literal"),
            (".", "invalid numeric literal"),
            ("1 / 0", "division by zero"),
            ("1 + (2", r"unmatched '\('"),
            ("(1 + 2))", "unexpected trailing token"),
            ("2^(1/2)", "non-integer exponent"),
            ("2^65", "exponent magnitude exceeds safe bound"),
            ("0^-1", "zero raised to negative power"),
            ("1 @ 2", "unsupported character"),
            ("1 +", "unexpected end of expression"),
            (")", "unexpected token"),
        ]
        for bad, pat in cases:
            with self.assertRaisesRegex(ValueError, pat):
                mod.parse_exact_rational(bad)

    def test_intervals_and_linear_equations(self) -> None:
        self.assertEqual(mod.parse_typed_interval("[1, 1]"), ("[", Fraction(1), Fraction(1), "]"))
        res_eq_iv = mod.grade_math("[1, 1]", "[1, 1]")
        self.assertTrue(res_eq_iv["equal"])
        self.assertEqual(res_eq_iv["kind"], "interval")
        self.assertTrue(mod.grade_math("(0, 1)", "(0, 1)")["equal"])
        self.assertFalse(mod.grade_math("(0, 1)", "[0, 1]")["equal"])
        self.assertFalse(mod.grade_math("(0, 1)", "0, 1")["equal"])
        with self.assertRaisesRegex(ValueError, "inverted interval"):
            mod.parse_typed_interval("(5, 2)")

        self.assertIsNone(mod.parse_linear_equation("42"))
        self.assertTrue(mod.grade_math("2*x = 4", "x = 2")["equal"])
        self.assertTrue(mod.grade_math("x + 3 = 5", "2")["equal"])
        self.assertTrue(mod.grade_math("-5", "-x = 5")["equal"])
        self.assertFalse(mod.grade_math("-x = 5", "5")["equal"])
        self.assertTrue(mod.grade_math("+x = 5", "x = 5")["equal"])
        self.assertTrue(mod.grade_math("3x - x = 6", "x = 3")["equal"])
        eq_cases = [
            ("x = 1 = 2", "chained equality"),
            ("x + y = 3", "multivariate equation"),
            ("x = 2*y + 1", "multiple distinct variables"),
            ("2 = 2", "contains no variable"),
            ("x = x + 1", "degenerate linear equation"),
            (" = 1", "empty equation side"),
        ]
        for bad_eq, pat in eq_cases:
            with self.assertRaisesRegex(ValueError, pat):
                mod.parse_linear_equation(bad_eq)

    def test_r1_format_allows_inequalities_and_rejects_malformed(self) -> None:
        self.assertTrue(mod.grade_r1_format("<think>x < 5 implies x <= 4</think>\\boxed{4}"))
        self.assertFalse(mod.grade_r1_format("no tags"))
        self.assertFalse(mod.grade_r1_format("<think>a</think><think>b</think>c"))
        self.assertFalse(mod.grade_r1_format("prefix <think>a</think>c"))
        self.assertFalse(mod.grade_r1_format("</think>a<think>b"))
        self.assertFalse(mod.grade_r1_format("<think>   </think>4"))
        self.assertFalse(mod.grade_r1_format("<think>a</think>   "))
        with self.assertRaisesRegex(TypeError, "expects str"):
            mod.grade_r1_format(123)  # type: ignore[arg-type]


class TestDualLayerLeanGate(unittest.TestCase):
    def test_lean4_v12_auditor(self) -> None:
        self.assertTrue(mod.audit_lean4_v12("-- sorry in comment\n/- axiom x : Prop -/\ndef s := \"sorry\"\n")["clean"])
        self.assertTrue(mod.audit_lean4_v12("import Init.Core\nimport Std.Data\ntheorem t : True := trivial\n")["clean"])
        self.assertTrue(mod.audit_lean4_v12("import Mathlib\ntheorem t : True := trivial\n", allow_non_init_imports=True)["clean"])
        self.assertFalse(mod.audit_lean4_v12("import Mathlib\ntheorem t : True := trivial\n")["clean"])
        nested = "/- outer /- inner sorry -/ still comment -/\ndef s := \"escaped \\\" sorry\"\ndef c1 : Char := '\\\"'\ndef c2 : Char := '\\n'\ndef x' : Nat := 1\n"
        self.assertTrue(mod.audit_lean4_v12(nested)["clean"])
        for bad_src, expected_code in (
            ("set_option debug.skipKernelTC true in\ntheorem f : False := by simp", "LEAN4_SKIP_KERNEL_TC"),
            ("set_option\n  debug.skipKernelTC\n  true in\ntheorem t : True := trivial", "LEAN4_SKIP_KERNEL_TC"),
            ("def q : Char := '\"'\nset_option debug.skipKernelTC true in\naxiom bogus : False", "LEAN4_SKIP_KERNEL_TC"),
            ("def q : Char := '\"'\naxiom bogus : False", "LEAN4_AXIOM"),
            ("theorem f : False := sorryAx _ false", "LEAN4_KERNEL_ESCAPE_AXIOM"),
            ("theorem f : True := Lean.ofReduceBool", "LEAN4_KERNEL_ESCAPE_AXIOM"),
            ("@[implemented_by Nat.zero]\ndef d : Nat := 2", "LEAN4_ATTR_TRUST_ESCAPE"),
            ("theorem f : True := by sorry", "LEAN4_SORRY"),
            ("axiom a : False", "LEAN4_AXIOM"),
        ):
            res = mod.audit_lean4_v12(bad_src)
            self.assertFalse(res["clean"])
            self.assertIn(expected_code, [f["code"] for f in res["findings"]])
        with self.assertRaisesRegex(TypeError, "Lean source must be a str"):
            mod.audit_lean4_v12(None)  # type: ignore[arg-type]

    def test_manifest_pin_verification(self) -> None:
        sha = "a" * 40
        manifest = {"versions": {"4.24.0": {"tag": "v1.0.7-lean-4.24.0", "commit": sha}}}
        ok = mod.verify_safeverify_manifest_pin(manifest, "v4.24.0", sha)
        self.assertTrue(ok["pinned_ok"])
        with self.assertRaisesRegex(ValueError, "missing 'versions'"):
            mod.verify_safeverify_manifest_pin({"versions": "bad"}, "4.24.0", sha)
        with self.assertRaises(KeyError):
            mod.verify_safeverify_manifest_pin(manifest, "4.99.0", sha)
        with self.assertRaisesRegex(ValueError, "40-hex SHA"):
            mod.verify_safeverify_manifest_pin({"versions": {"4.24.0": {"commit": "short"}}}, "4.24.0", "short")
        with self.assertRaisesRegex(ValueError, "retag tampering"):
            mod.verify_safeverify_manifest_pin(manifest, "4.24.0", "b" * 40)

    def test_flteval_safeverify_log_parser(self) -> None:
        axioms = frozenset({"propext", "Quot.sound"})
        log = (
            ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n"
            ">>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
            ">>>>>START OF TARGET COMPARISON\n"
            "------------------\n"
            "Replaying ../target/.lake/build/lib/lean/Foo/Bar2.olean\n"
            "---\ntheorem\ngood_one\n1 = 1\n#[propext]\n"
            "---\ntheorem\nbad_ax\n1 = 1\n#[propext]\n"
            "---\ntheorem\nbad_typ\n1 = 1\n#[propext]\n"
            "------------------\n"
            "Replaying ../agent/.lake/build/lib/lean/Foo/Bar2.olean\n"
            "---\ntheorem\ngood_one\n1 = 1\n#[propext]\n"
            "---\ntheorem\nbad_ax\n1 = 1\n#[Classical.choice]\n"
            "---\ntheorem\nbad_typ\n2 = 2\n#[propext]\n"
            "---\ntheorem\nextra_unlisted\n1 = 1\n#[propext]\n"
            "found a problem\n"
            "------------------\n"
            "Replaying ../target/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
            "---\ntheorem\nsub_thm\n1 = 0\n#[propext]\n"
            "------------------\n"
            "Replaying ../agent/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
            "---\ntheorem\nsub_thm\n1 = 0\n#[sorryAx]\n"
            "found a problem\n"
            "------------------\n"
            "Replaying ../target/.lake/build/lib/lean/Foo/Bar.olean\n"
            "------------------\n"
            "Replaying ../agent/.lake/build/lib/lean/Foo/Bar.olean\n"
            "Finished with no errors.\n"
            "------------------\n"
            "Replaying ../target/.lake/build/lib/lean/Unrelated.olean\n"
            "------------------\n"
            "Replaying ../agent/.lake/build/lib/lean/Unrelated.olean\n"
            "Finished with no errors.\n"
            ">>>>>END OF TARGET COMPARISON\n"
        )
        res = mod.parse_flteval_safeverify_log(
            log,
            ["Foo/Bar2/good_one", "Foo/Bar2/bad_ax", "Foo/Bar2/bad_typ", "Foo/Bar/Sub/sub_thm", "Foo/Bar/easy"],
            axioms,
        )
        self.assertEqual(res["Foo/Bar2/good_one"], "PASSED")
        self.assertEqual(res["Foo/Bar2/bad_ax"], "FAILED")
        self.assertEqual(res["Foo/Bar2/bad_typ"], "FAILED")
        self.assertEqual(res["Foo/Bar/Sub/sub_thm"], "FAILED")
        self.assertEqual(res["Foo/Bar/easy"], "PASSED")

        self.assertEqual(mod.parse_flteval_safeverify_log("empty", ["A/t"], axioms), {"A/t": "FAILED"})
        agent_fail_log = (
            ">>>>>AGENT LAKE BUILD EXIT CODE: 1\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
            ">>>>>START OF TARGET COMPARISON\n>>>>>END OF TARGET COMPARISON\n"
        )
        self.assertEqual(mod.parse_flteval_safeverify_log(agent_fail_log, ["A/t"], axioms), {"A/t": "FAILED"})

        self.assertEqual(mod._parse_safeverify_axioms("foo does not depend on any axioms"), [])
        self.assertEqual(mod._parse_safeverify_axioms("#[]"), [])
        with self.assertRaisesRegex(ValueError, "malformed SafeVerify axiom"):
            mod._parse_safeverify_axioms("no brackets here")

        with self.assertRaisesRegex(ValueError, "non-empty"):
            mod.parse_flteval_safeverify_log(log, [], axioms)

        bad_logs = [
            (">>>>>START OF TARGET COMPARISON\n>>>>>END OF TARGET COMPARISON\n", "missing AGENT or TARGET"),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 1\n"
                ">>>>>START OF TARGET COMPARISON\n>>>>>END OF TARGET COMPARISON\n",
                "target lake build failed",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying ../target/.lake/build/lib/lean/A.olean\n>>>>>END OF TARGET COMPARISON\n",
                "unpaired target/agent",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "NotReplaying ../target/.lake/build/lib/lean/A.olean\n------------------\n"
                "Replaying ../agent/.lake/build/lib/lean/A.olean\nFinished with no errors.\n>>>>>END OF TARGET COMPARISON\n",
                "does not start with 'Replaying '",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying /bad/path/A.olean\n------------------\n"
                "Replaying /bad/path/A.olean\nFinished with no errors.\n>>>>>END OF TARGET COMPARISON\n",
                "missing /build/lib/",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying ../target/.lake/build/lib/lean/A.txt\n------------------\n"
                "Replaying ../agent/.lake/build/lib/lean/A.txt\nFinished with no errors.\n>>>>>END OF TARGET COMPARISON\n",
                "does not end with .olean",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying ../target/.lake/build/lib/lean/A.olean\n------------------\n"
                "Replaying ../agent/.lake/build/lib/lean/B.olean\nFinished with no errors.\n>>>>>END OF TARGET COMPARISON\n",
                "module mismatch",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying ../target/.lake/build/lib/lean/A.olean\n------------------\n"
                "Replaying ../agent/.lake/build/lib/lean/A.olean\nambiguous output\n>>>>>END OF TARGET COMPARISON\n",
                "neither cleanly finished nor reported an error",
            ),
            (
                ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
                ">>>>>START OF TARGET COMPARISON\n------------------\n"
                "Replaying ../target/.lake/build/lib/lean/A.olean\n---\nbad_chunk\n------------------\n"
                "Replaying ../agent/.lake/build/lib/lean/A.olean\nfound a problem\n>>>>>END OF TARGET COMPARISON\n",
                "malformed SafeVerify statement chunk",
            ),
        ]
        for bad_log, pat in bad_logs:
            with self.assertRaisesRegex(ValueError, pat):
                mod.parse_flteval_safeverify_log(bad_log, ["A/t"], axioms)


class TestSymbioticRlRefinementBridge(unittest.TestCase):
    def test_welford_grpo_advantages(self) -> None:
        adv = mod.welford_grpo_advantages([[1.0, 2.0], [3.0, 4.0]])
        self.assertEqual(len(adv), 2)
        adv_exact = mod.welford_grpo_advantages([[0.0, 2.0]], std_tol=1.0)
        self.assertEqual(len(adv_exact), 1)
        with self.assertRaisesRegex(ValueError, "below tolerance"):
            mod.welford_grpo_advantages([[100000000.1] * 7])
        with self.assertRaisesRegex(ValueError, "trajectories must be non-empty"):
            mod.welford_grpo_advantages([])
        with self.assertRaisesRegex(ValueError, "trajectory must be non-empty"):
            mod.welford_grpo_advantages([[]])
        with self.assertRaisesRegex(TypeError, "non-bool"):
            mod.welford_grpo_advantages([[True, 1.0]])
        with self.assertRaisesRegex(ValueError, "non-finite reward"):
            mod.welford_grpo_advantages([[float("nan"), 1.0]])

    def test_borda_strict_parsing_and_symmetry(self) -> None:
        omap = {"1": "A", "2": "B", "3": "AB"}
        self.assertEqual(mod.parse_strict_borda_ranking("Reasoning\n**RANKING: 2, 3, 1**", omap), ("B", "AB", "A"))
        self.assertIsNone(mod.parse_strict_borda_ranking("RANKING: 1st: Proposal 2, 2nd: 3, 3rd: 1", omap))
        self.assertIsNone(mod.parse_strict_borda_ranking("RANKING: 2, 2, 2", omap))
        self.assertIsNone(mod.parse_strict_borda_ranking("No ranking line", omap))
        with self.assertRaisesRegex(ValueError, "bijection"):
            mod.parse_strict_borda_ranking("RANKING: 1, 2, 3", {"1": "A", "2": "B"})

        win_b = mod.aggregate_borda_incumbent_safe([("B", "A", "AB"), ("B", "AB", "A")])
        self.assertEqual(win_b["winner"], "B")
        self.assertFalse(win_b["tie_kept_incumbent"])
        tie_1 = mod.aggregate_borda_incumbent_safe([("B", "AB", "A"), ("AB", "B", "A")])
        tie_2 = mod.aggregate_borda_incumbent_safe([("AB", "B", "A"), ("B", "AB", "A")])
        self.assertEqual(tie_1["winner"], "A")
        self.assertEqual(tie_2["winner"], "A")
        self.assertTrue(tie_1["tie_kept_incumbent"])

        with self.assertRaisesRegex(ValueError, "non-empty"):
            mod.aggregate_borda_incumbent_safe([])
        with self.assertRaisesRegex(ValueError, "invalid ranking permutation"):
            mod.aggregate_borda_incumbent_safe([("A", "A", "B")])

    def test_exact_mcnemar_two_sided(self) -> None:
        self.assertEqual(mod.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(mod.exact_mcnemar_two_sided(1, 1), Fraction(1, 1))
        self.assertEqual(mod.exact_mcnemar_two_sided(5, 5), Fraction(1, 1))
        self.assertEqual(mod.exact_mcnemar_two_sided(10, 0), Fraction(1, 512))
        self.assertEqual(mod.exact_mcnemar_two_sided(0, 10), Fraction(1, 512))
        with self.assertRaisesRegex(TypeError, "non-bool"):
            mod.exact_mcnemar_two_sided(True, 1)
        with self.assertRaisesRegex(ValueError, "non-negative"):
            mod.exact_mcnemar_two_sided(-1, 2)
        with self.assertRaisesRegex(ValueError, "non-negative"):
            mod.exact_mcnemar_two_sided(2, -1)

    def test_skill_frontmatter_bounds_and_unit_score(self) -> None:
        good = "---\n# comment\nname: demo\ndescription: valid skill\n---\nBody content here."
        self.assertTrue(mod.validate_skill_frontmatter_and_bounds(good, len(good))["passed"])
        self.assertTrue(mod.validate_skill_frontmatter_and_bounds(good, len(good), max_size=len(good))["passed"])
        self.assertEqual(
            mod.validate_skill_frontmatter_and_bounds(good, len(good), max_size=len(good) - 1)["reason"],
            "SIZE_EXCEEDED",
        )
        self.assertTrue(mod.validate_skill_frontmatter_and_bounds(good, 100, max_growth=(len(good) - 100) / 100)["passed"])
        self.assertEqual(
            mod.validate_skill_frontmatter_and_bounds(good, 50, max_growth=0.10)["reason"],
            "GROWTH_EXCEEDED",
        )
        self.assertTrue(mod.validate_skill_frontmatter_and_bounds(good, 100, max_shrink=(100 - len(good)) / 100)["passed"])
        self.assertEqual(
            mod.validate_skill_frontmatter_and_bounds(good, 500, max_shrink=0.30)["reason"],
            "SHRINKAGE_COLLAPSE",
        )
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds("   ", 3)["reason"], "EMPTY_ARTIFACT")
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(None, 3)["reason"], "EMPTY_ARTIFACT")  # type: ignore[arg-type]
        no_open = "no opener\n---\nname: x\ndescription: y\n---\nbody"
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(no_open, len(no_open))["reason"], "MISSING_OPENING_FRONTMATTER")
        no_close = "---\nname: x\ndescription: y"
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(no_close, len(no_close))["reason"], "MISSING_CLOSING_FRONTMATTER")
        bad_line = "---\nbad line\n---\nbody"
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(bad_line, len(bad_line))["reason"], "INVALID_YAML_LINE")
        bad_brk = "---\nname: [broken\ndescription: y\n---\nbody"
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(bad_brk, len(bad_brk))["reason"], "MALFORMED_YAML_BRACKETS")
        no_desc = "---\nname: x\n---\nbody"
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(no_desc, len(no_desc))["reason"], "MISSING_REQUIRED_METADATA")
        no_body = "---\nname: x\ndescription: y\n---\n   "
        self.assertEqual(mod.validate_skill_frontmatter_and_bounds(no_body, len(no_body))["reason"], "EMPTY_SKILL_BODY")
        with self.assertRaisesRegex(ValueError, "positive"):
            mod.validate_skill_frontmatter_and_bounds(good, 0)

        self.assertEqual(mod.parse_strict_unit_score(0.0), 0.0)
        self.assertEqual(mod.parse_strict_unit_score(1.0), 1.0)
        self.assertEqual(mod.parse_strict_unit_score(" 0.75 "), 0.75)
        for bad_t in (True, None, []):
            with self.assertRaises(TypeError):
                mod.parse_strict_unit_score(bad_t)
        for bad_v in ("garbage", float("nan"), float("inf"), -0.01, 1.01):
            with self.assertRaises(ValueError):
                mod.parse_strict_unit_score(bad_v)

    def test_structural_invariance_oracle_and_main(self) -> None:
        inv = mod.run_structural_invariance_oracle()
        self.assertTrue(inv["all_invariants_hold"])
        self.assertEqual(mod.main(["--json"]), 0)
        self.assertEqual(mod.main([]), 0)


if __name__ == "__main__":
    unittest.main()
