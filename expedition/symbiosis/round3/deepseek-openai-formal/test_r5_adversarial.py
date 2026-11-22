#!/usr/bin/env python3
"""
Adversarial R5 Test Suite for Arm R3-2 Hardened Gates:
  - `lean4_audit_v12.py` (targeting 100.0% `aletheia mutate` kill rate)
  - `exact_math_grader_v12.py` (targeting 100.0% `aletheia mutate` kill rate)
  - `flashprove_bareiss_obstruction.py` (exact BigInt N2 theorem & negative controls)

Zero bare asserts, pure Python 3 stdlib, 4-mode isolated (-I) R4 clean.
"""

from __future__ import annotations

import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from exact_math_grader_v12 import (  # noqa: E402
    _split_top_level_tuple,
    exact_math_equal,
    extract_last_answer_line,
    extract_last_boxed,
    parse_exact_rational,
    symmetric_meta_verified_score,
)
from flashprove_bareiss_obstruction import (  # noqa: E402
    bareiss_certify_stretch,
    bareiss_integer_psd_certify,
    exact_nuclear_obstruction_blocks,
    flashprove_scaled_chain_fits,
    flashprove_unscaled_gram_fits,
    gram_mmt_int,
    run_flashprove_vs_bareiss_benchmark,
    sylvester_hadamard,
)
from lean4_audit_v12 import (  # noqa: E402
    audit_lean4_source_v12,
    harden_deepseek_prover_verdict,
    strip_lean4_comments_and_literals,
    validate_comparator_config,
    validate_formal_claims_verdict,
)


class TestLean4AuditV12(unittest.TestCase):
    def test_01_comment_and_literal_stripping_preserves_lines_and_primes(self) -> None:
        src = (
            "-- sorry in line comment\n"
            "/- nested /- axiom -/ sorry -/\n"
            'def s := "sorry native_decide"\n'
            "def c := 'a'\n"
            "def esc := '\\n'\n"
            "def x' := 1\n"
            "theorem ok : x' = 1 := rfl\n"
        )
        res = audit_lean4_source_v12(src, allow_non_init_imports=False)
        self.assertTrue(res["clean"])
        self.assertEqual(res["findings"], [])
        cleaned = strip_lean4_comments_and_literals(src)
        self.assertEqual(len(cleaned.splitlines()), len(src.splitlines()))
        self.assertIn("x'", cleaned)

    def test_02_all_hard_kernel_trust_escapes_caught(self) -> None:
        payloads = [
            ("theorem a : True := by sorry\n", "LEAN4_SORRY"),
            ("theorem a : True := by admit\n", "LEAN4_ADMIT"),
            ("axiom cheat : False\n", "LEAN4_AXIOM"),
            ("unsafe def f : Nat := 0\n", "LEAN4_UNSAFE"),
            ("theorem a : 1 = 1 := by native_decide\n", "LEAN4_NATIVE_DECIDE"),
            ("set_option debug.skipKernelTC true\n", "LEAN4_SKIP_KERNEL_TC"),
            ("def x := @sorryAx False false\n", "LEAN4_SORRY_AX"),
            ("def x := Lean.ofReduceBool\n", "LEAN4_OF_REDUCE_BOOL"),
            ("def x := Lean.trustCompiler\n", "LEAN4_TRUST_COMPILER"),
            ("partial def loop (n : Nat) : Nat := loop n\n", "LEAN4_PARTIAL_DECL"),
            ("@[extern \"c_fn\"] opaque f : Nat\n", "LEAN4_ATTR_TRUST_ESCAPE"),
            ("@[\n  implemented_by Nat.zero\n] def f : Nat := 1\n", "LEAN4_ATTR_TRUST_ESCAPE"),
        ]
        for code, expected_code in payloads:
            res = audit_lean4_source_v12(code, allow_non_init_imports=True)
            self.assertFalse(res["clean"], msg=f"escaped: {expected_code}")
            codes = [f["code"] for f in res["findings"]]
            self.assertIn(expected_code, codes)

    def test_03_zero_false_positives_on_dot_partial_and_csimp_notice(self) -> None:
        src = (
            "import Mathlib\n"
            "theorem SmoothShell.partial (hv : Nat) : hv = hv := rfl\n"
            "def use_dot := hv.partial (1, 0)\n"
            "@[csimp] theorem exec_eq : True := trivial\n"
            "theorem vac : False → True := fun h => h.elim\n"
            "theorem vac2 : ∃ x : Nat, x = 0 → x = 1 := ⟨1, by omega⟩\n"
        )
        res = audit_lean4_source_v12(src, allow_non_init_imports=True)
        self.assertTrue(res["clean"])
        notice_codes = {n["code"] for n in res["notices"]}
        self.assertIn("LEAN4_CSIMP_REWRITE_NOTICE", notice_codes)
        self.assertIn("LEAN4_VACUOUS_SIGNATURE_NOTICE", notice_codes)
        self.assertIn("LEAN4_EXISTS_IMPLICATION_NOTICE", notice_codes)

    def test_04_imports_allowed_axioms_and_type_guard(self) -> None:
        with self.assertRaisesRegex(TypeError, "source must be a str"):
            audit_lean4_source_v12(["a"])  # type: ignore[arg-type]

        res_non_init = audit_lean4_source_v12("import Mathlib\nimport Init.Core\n", allow_non_init_imports=False)
        self.assertFalse(res_non_init["clean"])
        self.assertEqual([f["code"] for f in res_non_init["findings"]], ["LEAN4_NON_INIT_IMPORT"])

        res_proj = audit_lean4_source_v12(
            "import KV.Spec.Bounds\nimport Init.Core\n",
            allow_non_init_imports=False,
            allow_project_imports=("KV",),
        )
        self.assertTrue(res_proj["clean"])

        res_forbid = audit_lean4_source_v12(
            "import ComparatorChallenges.Foo\n",
            allow_non_init_imports=True,
            forbidden_import_prefixes=("ComparatorChallenges",),
        )
        self.assertFalse(res_forbid["clean"])
        self.assertEqual([f["code"] for f in res_forbid["findings"]], ["LEAN4_FORBIDDEN_CHALLENGE_IMPORT"])

        # Documented conditional axiom allowed, undocumented rejected
        ax_src = "axiom PrimeGap186.kloosterman3_bound : True\naxiom Undoc.cheat : False\n"
        res_ax = audit_lean4_source_v12(
            ax_src,
            allow_non_init_imports=True,
            allowed_axioms=frozenset({"PrimeGap186.kloosterman3_bound"}),
        )
        self.assertFalse(res_ax["clean"])
        self.assertEqual(len(res_ax["findings"]), 1)
        self.assertEqual(res_ax["findings"][0]["line"], 2)
        self.assertEqual(res_ax["notices"][0]["code"], "LEAN4_DOCUMENTED_CONDITIONAL_AXIOM")

    def test_05_deepseek_prover_hardened_verdict(self) -> None:
        clean_repl = {"sorries": [], "messages": []}
        good = "import Mathlib\ntheorem target_thm : 1 = 1 := rfl\n"
        ok = harden_deepseek_prover_verdict(
            good,
            clean_repl,
            required_theorem_name="target_thm",
            declared_axioms=["propext", "Classical.choice", "Quot.sound"],
        )
        self.assertTrue(ok["upstream_complete"])
        self.assertTrue(ok["hardened_complete"])
        self.assertFalse(ok["retry_recommended"])

        # REPL error or sorry rejected
        bad_repl = {"sorries": [{"pos": 1}], "messages": [{"severity": "error", "data": "err"}]}
        r_bad = harden_deepseek_prover_verdict(good, bad_repl, required_theorem_name="target_thm")
        self.assertFalse(r_bad["hardened_complete"])
        self.assertIn("REPL_INCOMPLETE_OR_ERROR", r_bad["rejection_reasons"])

        # Trust escape + missing target theorem + disallowed axiom + OOM stderr
        cheat = "import Mathlib\nset_option debug.skipKernelTC true\ntheorem other : True := trivial\n"
        r_cheat = harden_deepseek_prover_verdict(
            cheat,
            clean_repl,
            required_theorem_name="target_thm",
            declared_axioms=["propext", "sorryAx"],
            stderr_text="lean::exception: failed to create thread",
        )
        self.assertTrue(r_cheat["upstream_complete"])
        self.assertFalse(r_cheat["hardened_complete"])
        self.assertTrue(r_cheat["retry_recommended"])
        self.assertIn("STATIC:LEAN4_SKIP_KERNEL_TC", r_cheat["rejection_reasons"])
        self.assertIn("MISSING_TARGET_THEOREM:target_thm", r_cheat["rejection_reasons"])
        self.assertIn("DISALLOWED_AXIOMS:sorryAx", r_cheat["rejection_reasons"])

    def test_06_comparator_config_and_formal_claims_verdict_validator(self) -> None:
        self.assertFalse(validate_comparator_config("not-a-dict")["passed"])  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Chl.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
            (root / "Sol.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            (root / "BadSol.lean").write_text("import Chl\ntheorem t : True := trivial\n", encoding="utf-8")

            good_cfg = {
                "challenge_module": "Chl",
                "solution_module": "Sol",
                "theorem_names": ["t"],
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "enable_nanoda": True,
            }
            self.assertTrue(validate_comparator_config(good_cfg, lean_root=root, require_nanoda=True)["passed"])

            # Disabled nanoda fails strict mode, passes non-strict with warning
            no_nanoda = dict(good_cfg, enable_nanoda=False)
            r_strict = validate_comparator_config(no_nanoda, lean_root=root, require_nanoda=True)
            self.assertFalse(r_strict["passed"])
            r_warn = validate_comparator_config(no_nanoda, lean_root=root, require_nanoda=False)
            self.assertTrue(r_warn["passed"])
            self.assertEqual(len(r_warn["warnings"]), 1)

            # Solution importing challenge rejected
            imp_cfg = dict(good_cfg, solution_module="BadSol")
            r_imp = validate_comparator_config(imp_cfg, lean_root=root, require_nanoda=True)
            self.assertFalse(r_imp["passed"])
            self.assertTrue(any("LEAN4_FORBIDDEN_CHALLENGE_IMPORT" in e for e in r_imp["errors"]))

            # Missing fields, nonstandard axiom, missing files rejected
            bad_cfg = {
                "challenge_module": "",
                "solution_module": "",
                "theorem_names": [],
                "permitted_axioms": ["propext", "FakeAxiom"],
                "enable_nanoda": False,
            }
            r_b = validate_comparator_config(bad_cfg, require_nanoda=True)
            self.assertFalse(r_b["passed"])
            self.assertIn("MISSING_CHALLENGE_MODULE", r_b["errors"])
            self.assertIn("MISSING_SOLUTION_MODULE", r_b["errors"])
            self.assertIn("EMPTY_OR_INVALID_THEOREM_NAMES", r_b["errors"])
            self.assertIn("UNDECLARED_NONSTANDARD_AXIOMS:FakeAxiom", r_b["errors"])

            miss_cfg = dict(good_cfg, challenge_module="NoChl", solution_module="NoSol", permitted_axioms="bad")
            r_m = validate_comparator_config(miss_cfg, lean_root=root, require_nanoda=True)
            self.assertFalse(r_m["passed"])
            self.assertIn("INVALID_PERMITTED_AXIOMS", r_m["errors"])
            self.assertIn("MISSING_CHALLENGE_FILE:NoChl.lean", r_m["errors"])
            self.assertIn("MISSING_SOLUTION_FILE:NoSol.lean", r_m["errors"])

        # Formal-claims verdict schema checks
        valid_v = {
            "id": "demo-1",
            "source_repo": "openai/math",
            "source_commit": "a" * 40,
            "claim": "x",
            "claim_link": "https://example.com",
            "verdict": "faithful",
            "axioms": ["propext"],
            "command": "lake build",
            "output_summary": "ok",
            "reviewer": None,
            "lab_statement": {"file": "a.lean", "name": "t", "lean": "theorem t : True"},
            "independent_statement": {"lean": "theorem t : True", "source": "s", "author": "a"},
            "tool": {"name": "comparator", "version": "1", "lean_version": "4.35"},
        }
        self.assertEqual(validate_formal_claims_verdict(valid_v, "demo-1"), [])
        self.assertNotEqual(validate_formal_claims_verdict([], "demo-1"), [])  # type: ignore[arg-type]
        self.assertNotEqual(validate_formal_claims_verdict(dict(valid_v, id="wrong"), "demo-1"), [])
        self.assertNotEqual(validate_formal_claims_verdict(dict(valid_v, source_commit="short"), "demo-1"), [])
        self.assertNotEqual(validate_formal_claims_verdict(dict(valid_v, verdict="bogus"), "demo-1"), [])
        self.assertNotEqual(validate_formal_claims_verdict(dict(valid_v, claim=123), "demo-1"), [])
        self.assertIn(
            "tool: must be object or null",
            validate_formal_claims_verdict(dict(valid_v, tool=["name", "version", "lean_version"]), "demo-1"),
        )
        self.assertIn(
            "tool.version: required field is missing",
            validate_formal_claims_verdict(dict(valid_v, tool={"name": "c"}), "demo-1"),
        )
        self.assertIn(
            "tool.name: must be string or null",
            validate_formal_claims_verdict(
                dict(valid_v, tool={"name": 1, "version": "1", "lean_version": "4.35"}), "demo-1"
            ),
        )
        self.assertNotEqual(validate_formal_claims_verdict(dict(valid_v, axioms=[1]), "demo-1"), [])
        self.assertEqual(validate_formal_claims_verdict(dict(valid_v, tool=None, axioms=None), "demo-1"), [])


class TestExactMathGraderV12(unittest.TestCase):
    def test_01_parse_exact_rational_strictness(self) -> None:
        self.assertEqual(parse_exact_rational(42), Fraction(42, 1))
        self.assertEqual(parse_exact_rational("+1/2"), Fraction(1, 2))
        self.assertEqual(parse_exact_rational("01/2"), Fraction(1, 2))
        self.assertEqual(parse_exact_rational("\\dfrac{-3}{4}"), Fraction(-3, 4))
        self.assertEqual(parse_exact_rational("-\\frac{3}{4}"), Fraction(-3, 4))
        self.assertEqual(parse_exact_rational("50%"), Fraction(1, 2))
        self.assertEqual(parse_exact_rational("50\\%"), Fraction(1, 2))
        self.assertEqual(parse_exact_rational("1,234,567.25"), Fraction(4938269, 4))
        self.assertEqual(parse_exact_rational("72 degrees"), Fraction(72, 1))
        self.assertEqual(parse_exact_rational("5\\text{ cm}"), Fraction(5, 1))
        self.assertEqual(parse_exact_rational("100000000000000001"), Fraction(100000000000000001, 1))

        # Refusals
        for bad in (True, False, 1.5, None, "", "   ", "%", "inf", "-inf", "NaN", "1/0", "\\frac{1}{0}", "1a/2b"):
            self.assertIsNone(parse_exact_rational(bad), msg=f"should refuse {bad!r}")

    def test_02_closes_all_cross_lab_grader_exploits(self) -> None:
        # Direct _split_top_level_tuple boundary & unbalanced delimiter tests
        self.assertIsNone(_split_top_level_tuple(""))
        self.assertIsNone(_split_top_level_tuple("()"))
        self.assertIsNone(_split_top_level_tuple("1,2"))
        self.assertIsNone(_split_top_level_tuple("(5)"))
        self.assertIsNone(_split_top_level_tuple("(1),(2)"))
        self.assertIsNone(_split_top_level_tuple("(1)(2,3)"))
        self.assertIsNone(_split_top_level_tuple("((1,2)"))
        self.assertIsNone(_split_top_level_tuple("(1, (2)"))
        self.assertEqual(_split_top_level_tuple("(,)"), ("(", ["", ""], ")"))
        self.assertEqual(_split_top_level_tuple("[1, (2, 3)]"), ("[", ["1", "(2, 3)"], "]"))

        # Must REJECT all reproduced upstream exploits with exact reason verification
        self.assertEqual(exact_math_equal(True, True)["reason"], "BOOLEAN_TYPE_REJECTED")
        self.assertEqual(exact_math_equal(None, None)["reason"], "NULL_INPUT_REJECTED")
        self.assertEqual(exact_math_equal("", "")["reason"], "EMPTY_INPUT_REJECTED")
        self.assertEqual(exact_math_equal("0)==(1", "\\sqrt{2}")["reason"], "COMPARISON_INJECTION_REJECTED")
        self.assertEqual(exact_math_equal("1", "x")["reason"], "RATIONAL_VS_NONRATIONAL_MISMATCH")

        must_reject = [
            (True, 1),
            (1, False),
            (None, "1"),
            (1.0, "1"),
            ("", "1"),
            ("1999.99999999", "1999"),
            ("3.00000005", "3"),
            ("100000000000000001", "100000000000000000"),
            ("50%", "50"),
            ("100", "1"),
            ("0.01", "1"),
            ("0.0009", "0"),
            ("1/1001", "0"),
            ("(0, 1)", "[0, 1]"),
            ("(0, 1)", "0, 1"),
            ("(0, 1)", "(0, 1, 2)"),
            ("(0, 1)", "(0, 2)"),
            ("((0, 1)", "(0, 1)"),
            ("(0, 1))", "(0, 1)"),
            ("0=5", "5"),
            ("lcm(4,6)", "l(4,6)"),
            ("5\\text{ cm} + 3\\text{ cm}", "5"),
            ("0)==(1", "\\sqrt{2}"),
            ("inf", "inf"),
            ("1", "x"),
            ("2/4", "1/2"),  # checked with require_reduced_fraction=True below
        ]
        for a, b in must_reject[:-1]:
            res = exact_math_equal(a, b)
            self.assertFalse(res["equal"], msg=f"should reject ({a!r}, {b!r}): {res}")

        self.assertFalse(exact_math_equal("2/4", "1/2", require_reduced_fraction=True)["equal"])
        self.assertTrue(exact_math_equal("1/2", "1/2", require_reduced_fraction=True)["equal"])

        # Must ACCEPT valid exact equivalences
        must_accept = [
            ("50%", "1/2"),
            ("+1/2", "\\frac{1}{2}"),
            ("01/2", "0.5"),
            ("x = 5", "5"),
            ("5", "y_1 = 5"),
            ("(0, 1/2)", "(0, 50%)"),
            ("[1, (2, 3)]", "[1, (2, 3)]"),
            ("lcm(4,6)", "lcm(4, 6)"),
        ]
        for a, b in must_accept:
            res = exact_math_equal(a, b)
            self.assertTrue(res["equal"], msg=f"should accept ({a!r}, {b!r}): {res}")

    def test_03_extractors_and_symmetric_meta_verifier(self) -> None:
        self.assertIsNone(extract_last_boxed(123))  # type: ignore[arg-type]
        self.assertIsNone(extract_last_boxed("unclosed \\boxed{1"))
        self.assertEqual(extract_last_boxed("quote \\boxed{7} final \\boxed{\\frac{1}{2}}"), "\\frac{1}{2}")
        self.assertIsNone(extract_last_answer_line(123))  # type: ignore[arg-type]
        self.assertIsNone(extract_last_answer_line("no answer line here"))
        self.assertEqual(extract_last_answer_line("Answer: 99\nCorrection\nAnswer: 42"), "42")

        # Symmetric Meta-Verifier (fixing DeepSeek-Math-V2 DMV2-01 & DMV2-02)
        self.assertEqual(symmetric_meta_verified_score([])["reason"], "NO_RATINGS")
        self.assertEqual(symmetric_meta_verified_score("bad")["reason"], "NO_RATINGS")  # type: ignore[arg-type]
        r_unv = symmetric_meta_verified_score([{"score": "1", "meta_quality": None}])
        self.assertFalse(r_unv["accepted_for_halt"])
        self.assertEqual(r_unv["unverified_high_scores"], 1)

        r_ok = symmetric_meta_verified_score(
            [
                {"score": "1", "meta_quality": "1"},
                {"score": "0", "meta_quality": "0"},  # hallucinated defect dropped!
                {"score": "2", "meta_quality": "1"},  # out-of-range score dropped!
            ]
        )
        self.assertTrue(r_ok["accepted_for_halt"])
        self.assertEqual(r_ok["effective_score"], "1")
        self.assertEqual(r_ok["used_ratings"], 1)
        self.assertEqual(r_ok["dropped_ratings"], 2)

        r_cont = symmetric_meta_verified_score([{"score": "1/2", "meta_quality": None}])
        self.assertFalse(r_cont["accepted_for_halt"])
        self.assertEqual(r_cont["effective_score"], "1/2")


class TestFlashProveBareissObstructionN2(unittest.TestCase):
    def test_01_exact_obstruction_theorem_and_bareiss_separation(self) -> None:
        bench = run_flashprove_vs_bareiss_benchmark()
        # H_4: exact stretch = 2; Bareiss certifies 2 and rejects 1; FlashProve blocked for ALL k=0..5!
        self.assertTrue(bench["H4_exact_s2"]["bareiss_s2"]["certified"])
        self.assertEqual(bench["H4_exact_s2"]["bareiss_s2"]["nullity_at_s"], 4)
        self.assertFalse(bench["H4_exact_s2"]["bareiss_s1_neg_control"]["certified"])
        for k in range(6):
            row = bench["H4_exact_s2"]["flashprove_depths"][f"k={k}"]
            self.assertFalse(row["unscaled_fits_s2"])
            self.assertTrue(row["blocked_for_all_levels"])
            self.assertGreaterEqual(row["min_certifiable_integer_stretch"], 3)

        # Non-scalar M_dense: exact stretch = 6, Bareiss certifies 6 (nullity 1) and rejects 5
        self.assertTrue(bench["M_dense_nonscalar_exact_s6"]["bareiss_s6"]["certified"])
        self.assertEqual(bench["M_dense_nonscalar_exact_s6"]["bareiss_s6"]["nullity_at_s"], 1)
        self.assertFalse(bench["M_dense_nonscalar_exact_s6"]["bareiss_s5_neg_control"]["certified"])
        self.assertFalse(bench["M_dense_nonscalar_exact_s6"]["flashprove_unscaled"]["k=0"]["unscaled_fits_s6"])

        # Width 5120 s=10: k=0 requires >=85, k=5 still >=11 (blocked for s=10!)
        self.assertEqual(bench["flashprove_width_5120_s10"]["k=0"]["min_certifiable_integer_stretch"], 85)
        self.assertEqual(bench["flashprove_width_5120_s10"]["k=5"]["min_certifiable_integer_stretch"], 11)
        self.assertTrue(bench["flashprove_width_5120_s10"]["k=5"]["blocked_for_all_levels"])

        # Coordinate-free basis/scale invariance gate (#221) + Isotropy-Spike Duality
        for k_inv, v_inv in bench["coordinate_free_invariance_gate"].items():
            self.assertTrue(v_inv, msg=f"invariance check failed: {k_inv}")
        self.assertEqual(bench["isotropy_spike_duality"]["isotropic_H4"]["wave1_R_opt_exact"], "4")
        self.assertEqual(bench["isotropy_spike_duality"]["isotropic_H4"]["flashprove_O_k0_exact"], "4")
        self.assertFalse(bench["isotropy_spike_duality"]["isotropic_H4"]["flashprove_k0_fits_exact_s2"])
        self.assertTrue(bench["isotropy_spike_duality"]["isotropic_H4"]["bareiss_certifies_exact_s2"])
        self.assertEqual(bench["isotropy_spike_duality"]["rank1_spike"]["wave1_R_opt_exact"], "1")
        self.assertEqual(bench["isotropy_spike_duality"]["rank1_spike"]["flashprove_O_k0_exact"], "1/4")
        self.assertTrue(bench["isotropy_spike_duality"]["rank1_spike"]["flashprove_k0_fits_exact_s4"])
        self.assertTrue(bench["isotropy_spike_duality"]["rank1_spike"]["bareiss_certifies_exact_s4"])
        self.assertTrue(bench["isotropy_spike_duality"]["rank1_spike"]["bareiss_rejects_s3"])

        # Direct scaledChainFits boundary & negative controls
        H4 = sylvester_hadamard(2)
        G4 = gram_mmt_int(H4)
        lvl_bad = [{"matrix": [[1 if i == j else 0 for j in range(4)] for i in range(4)], "scale": 4, "error": 0, "bound": 1}]
        self.assertFalse(flashprove_scaled_chain_fits(G4, lvl_bad, 4))
        lvl_ok_s3 = [{"matrix": [[1 if i == j else 0 for j in range(4)] for i in range(4)], "scale": 4, "error": 0, "bound": 2}]
        self.assertTrue(flashprove_scaled_chain_fits(G4, lvl_ok_s3, 9))
        # Exact boundary c*b + t == limit (8 == 8 -> True) vs > limit (8 > 7 -> False)
        self.assertTrue(flashprove_scaled_chain_fits(G4, lvl_ok_s3, 8))
        self.assertFalse(flashprove_scaled_chain_fits(G4, lvl_ok_s3, 7))
        # limit == 0 vs limit < 0, negative scale/error/bound, shape mismatch, diff_sq > t^2
        self.assertTrue(flashprove_scaled_chain_fits([[0]], [], 0))
        self.assertFalse(flashprove_scaled_chain_fits([[0]], [], -1))
        self.assertFalse(flashprove_scaled_chain_fits([[0]], [{"matrix": [[0]], "scale": -1, "error": 0, "bound": 0}], 1))
        self.assertFalse(flashprove_scaled_chain_fits([[0, 0], [0, 0]], [{"matrix": [[0]], "scale": 1, "error": 0, "bound": 0}], 1))
        self.assertFalse(flashprove_scaled_chain_fits([[5]], [{"matrix": [[0]], "scale": 1, "error": 1, "bound": 0}], 10))

        # Off-diagonal non-zero with zero diagonal, negative diagonal early exit, non-square, non-symmetric
        indef = [[0, 1], [1, 0]]
        self.assertFalse(bareiss_integer_psd_certify(indef)["is_psd"])
        neg_early = bareiss_integer_psd_certify([[-1, 0], [0, 2]])
        self.assertFalse(neg_early["is_psd"])
        self.assertEqual(neg_early["rank"], 0)
        with self.assertRaises(ValueError):
            bareiss_integer_psd_certify([[1, 0]])
        with self.assertRaises(ValueError):
            bareiss_integer_psd_certify([[1, 2], [0, 1]])

        # Zero-matrix stretch == 0 (True) vs stretch < 0 (False) for both oracles
        self.assertTrue(bareiss_certify_stretch([[0]], 0)["certified"])
        self.assertFalse(bareiss_certify_stretch([[0]], -1)["certified"])
        self.assertTrue(flashprove_unscaled_gram_fits([[0]], 0, 0))
        self.assertFalse(flashprove_unscaled_gram_fits([[0]], 0, -1))
        with self.assertRaises(ValueError):
            exact_nuclear_obstruction_blocks(0, 1, 0, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
