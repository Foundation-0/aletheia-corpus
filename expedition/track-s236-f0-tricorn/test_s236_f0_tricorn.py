"""Unit tests & >=24 domain-valid R5 must-fail controls for S236 Foundation-0 Tri-Cornerstone."""
from __future__ import annotations

from fractions import Fraction
import json
import os
import sys
import tempfile
import unittest

TRACK_DIR = os.path.dirname(os.path.abspath(__file__))
if TRACK_DIR not in sys.path:
    sys.path.insert(0, TRACK_DIR)

import aletheia_constructive_gate as gate  # noqa: E402
import oracle_s236_independent as oracle  # noqa: E402
import s236_exact_core as core  # noqa: E402
import verify_s236_f0_tricorn as verifier  # noqa: E402


class TestPositiveInvariants(unittest.TestCase):
    def test_exact_core_vs_independent_oracle(self) -> None:
        self.assertTrue(verifier._strict_json_eq(core.summary(), oracle.oracle_summary()))

    def test_theorems_ab_gauge_invariance_and_obstruction(self) -> None:
        u = [Fraction(1), Fraction(0), Fraction(0)]
        v = [Fraction(0), Fraction(1), Fraction(0)]
        w = [Fraction(0), Fraction(0), Fraction(1)]
        rep = core.gauge_report(5, 12, 13, u, v, Fraction(5), Fraction(1, 2), w, [1, 2, 3])
        self.assertTrue(rep["shadow_equal"])
        self.assertTrue(rep["axis_moved"])
        self.assertTrue(rep["captured_invariant"])
        self.assertEqual(rep["trace"], "2")
        self.assertEqual(rep["bulk_energy"], "1/2")

    def test_theorem_c_schur_equality_and_attenuation(self) -> None:
        r0 = core.schur_omitted2(4, 2, 3, 1, 0)
        self.assertEqual(r0["excess"], "0")
        r1 = core.schur_omitted2(2, 1, 2, 1, 1)
        self.assertEqual(r1["excess"], r1["gamma2_schur"])
        self.assertEqual(r1["excess"], "3/2")

    def test_theorem_d_turan_and_ramanujan(self) -> None:
        t = core.turan_power_sums([(3, 4), (0, 5)], 5, 4)
        self.assertTrue(t["ceiling_ok"])
        self.assertEqual(core.hasse_ap(13), -4)
        core.require_ramanujan(1, 2)  # exact boundary ap^2 == 4p must pass

    def test_theorem_e_bb144_and_halftie(self) -> None:
        bb = core.bb144_report()
        self.assertEqual(bb["entries"], 5184)
        self.assertEqual(bb["nonzero"], 0)
        self.assertEqual(bb["rank_x"], 66)
        self.assertEqual(bb["k"], 12)
        ht = core.half_tie_scan(3329)
        self.assertEqual(ht["witnesses"], [832])
        self.assertTrue(ht["naive_eq_rhu_all"])
        self.assertFalse(ht["plus_eq_rhu_all"])
        self.assertEqual(core.require_half_tie_witness(3329, 832), (0, 1))

    def test_gate_m1_m2_m3_pass_on_track(self) -> None:
        lean_dir = os.path.join(TRACK_DIR, "lean")
        self.assertEqual(verifier.audit_lakefile_and_toolchain(lean_dir)["status"], "PASS")
        elan_bin = os.path.join(os.environ["HOME"], ".elan", "bin")
        lean_bin = os.path.join(elan_bin, "lean")
        lake_bin = os.path.join(elan_bin, "lake")
        self.assertTrue(os.path.exists(lean_bin), "lean binary missing")
        self.assertTrue(os.path.exists(lake_bin), "lake binary missing")
        declared: set[str] = set()
        for fn in verifier.LEAN_FILES:
            fp = os.path.join(lean_dir, "S236", fn)
            declared.update(t["name"] for t in gate.extract_theorems(gate.read_text_strict(fp)))
        comp = gate.read_text_strict(os.path.join(lean_dir, "comparator.json"))
        m3 = gate.check_comparator_manifest(
            comp, require_nanoda=True, profile="pure_constructive", declared_theorems=declared, lean_dir=lean_dir
        )
        self.assertEqual(m3["status"], "PASS")
        self.assertTrue(m3["enable_nanoda"])
        self.assertEqual(m3["theorem_names"], 83)
        p = os.path.join(lean_dir, "S236", "HalfTie.lean")
        m1 = gate.gate_m1_live(p, "pure_constructive", lean_bin)
        self.assertEqual(m1["status"], "PASS")
        self.assertNotIn("Classical.choice", m1["axiom_union"])
        m2 = gate.check_self_assumption(gate.read_text_strict(os.path.join(lean_dir, "S236", "CircCSS.lean")))
        self.assertEqual(m2["status"], "PASS")
        self.assertEqual(gate.audit_lean_spec_module(os.path.join(lean_dir, "S236.lean"), "pure_constructive", lean_bin)["status"], "PASS")
        self.assertEqual(gate.audit_lean_spec_module(os.path.join(lean_dir, "S236", "Challenge.lean"), "pure_constructive", lean_bin)["status"], "PASS")
        self.assertEqual(verifier.run_lake_build(lean_dir, lake_bin)["status"], "PASS")

    def test_ast_and_hygiene_pass(self) -> None:
        self.assertEqual(verifier.audit_pure_q_ast("s236_exact_core.py")["status"], "PASS")
        self.assertEqual(verifier.audit_pure_q_ast("oracle_s236_independent.py")["status"], "PASS")
        self.assertEqual(verifier.audit_hygiene(TRACK_DIR)["pyc_count"], 0)


class TestR5MustFailControls(unittest.TestCase):
    def _expect_gate_fail(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(gate.GateError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def _expect_exact_fail(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(core.ExactFail) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def _expect_verify_fail(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(verifier.VerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    # --- Gate M1 controls (1..6) ---
    def test_r5_01_m1_rejects_classical_choice(self) -> None:
        src = "theorem bad : 1 = 1 := rfl\n"
        thms = gate.extract_theorems(src)
        rep = {"bad": ("propext", "Classical.choice", "Quot.sound")}
        self._expect_gate_fail("FAIL_CLASSICAL_CHOICE", gate.check_axiom_profile, rep, thms, "pure_constructive")

    def test_r5_02_m1_live_lean_rejects_classical_choice(self) -> None:
        lean_bin = os.path.join(os.environ["HOME"], ".elan", "bin", "lean")
        self.assertTrue(os.path.exists(lean_bin), "lean binary missing")
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "BadClassical.lean")
            with open(p, "w", encoding="utf-8") as f:
                f.write("theorem bad (P : Prop) : P ∨ ¬ P := Classical.em P\n#print axioms bad\n")
            self._expect_gate_fail("FAIL_CLASSICAL_CHOICE", gate.gate_m1_live, p, "pure_constructive", lean_bin)

    def test_r5_03_m1_rejects_sorry_and_native_decide(self) -> None:
        thms = gate.extract_theorems("theorem bad : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_FORBIDDEN_AXIOM", gate.check_axiom_profile, {"bad": ("sorryAx",)}, thms, "pure_constructive")
        self._expect_gate_fail("FAIL_FORBIDDEN_AXIOM", gate.check_axiom_profile, {"bad": ("Lean.ofReduceBool",)}, thms, "pure_constructive")

    def test_r5_04_m1_rejects_missing_nonvacuity(self) -> None:
        thms = gate.extract_theorems("theorem foo (x : Nat) (h : x = 0) : x + 0 = 0 := by omega\n")
        self._expect_gate_fail("FAIL_NONVACUITY_MISSING", gate.check_axiom_profile, {"foo": ("propext",)}, thms, "pure_constructive")

    def test_r5_05_m1_rejects_missing_and_extra_axiom_reports(self) -> None:
        thms = gate.extract_theorems("theorem foo : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_MISSING_AXIOM_REPORT", gate.check_axiom_profile, {}, thms, "pure_constructive")
        self._expect_gate_fail("FAIL_UNDECLARED_AXIOM_REPORT", gate.check_axiom_profile, {"foo": (), "ghost": ()}, thms, "pure_constructive")

    def test_r5_06_m1_rejects_unknown_profile(self) -> None:
        thms = gate.extract_theorems("theorem foo : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_UNKNOWN_PROFILE", gate.check_axiom_profile, {"foo": ()}, thms, "classical_free_typo")

    # --- Gate M2 controls (7..10) ---
    def test_r5_07_m2_rejects_t4c1_self_assumption(self) -> None:
        self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, "theorem bad (h : P) : P := h\n")

    def test_r5_08_m2_rejects_ex_falso(self) -> None:
        self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, "theorem bad (h : False) : 1 = 2 := False.elim h\n")

    def test_r5_09_m2_rejects_tautological_hypothesis(self) -> None:
        self._expect_gate_fail("FAIL_TAUTOLOGICAL_HYPOTHESIS", gate.check_self_assumption, "theorem bad (h : P → P) : 1 = 1 := rfl\n")

    def test_r5_10_m2_rejects_no_theorems(self) -> None:
        self._expect_gate_fail("FAIL_NO_THEOREMS", gate.check_self_assumption, "def x : Nat := 1\n")

    # --- Gate M3 controls (11..17) ---
    def _base_manifest(self) -> dict:
        return {
            "theorem_names": ["T1"],
            "permitted_axioms": ["propext", "Quot.sound"],
            "enable_nanoda": True,
            "unpermitted_axiom_hard_error": True,
        }

    def test_r5_11_m3_rejects_nanoda_false(self) -> None:
        d = self._base_manifest()
        d["enable_nanoda"] = False
        self._expect_gate_fail("FAIL_NANODA_DISABLED", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_12_m3_rejects_nanoda_missing(self) -> None:
        d = self._base_manifest()
        del d["enable_nanoda"]
        self._expect_gate_fail("FAIL_NANODA_MISSING", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_13_m3_rejects_nanoda_int_bool_confusion(self) -> None:
        d = self._base_manifest()
        d["enable_nanoda"] = 1
        self._expect_gate_fail("FAIL_NANODA_TYPE", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_14_m3_rejects_hard_error_false(self) -> None:
        d = self._base_manifest()
        d["unpermitted_axiom_hard_error"] = False
        self._expect_gate_fail("FAIL_HARD_ERROR_POLICY", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_15_m3_rejects_sorry_in_permitted(self) -> None:
        d = self._base_manifest()
        d["permitted_axioms"] = ["propext", "sorryAx"]
        self._expect_gate_fail("FAIL_FORBIDDEN_PERMITTED_AXIOM", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_16_m3_rejects_classical_outside_profile(self) -> None:
        d = self._base_manifest()
        d["permitted_axioms"] = ["propext", "Classical.choice"]
        self._expect_gate_fail("FAIL_PERMITTED_OUTSIDE_PROFILE", gate.check_comparator_manifest, json.dumps(d), True, "pure_constructive")

    def test_r5_17_m3_rejects_duplicate_json_keys(self) -> None:
        raw = '{"enable_nanoda": true, "enable_nanoda": false, "unpermitted_axiom_hard_error": true, "permitted_axioms": ["propext"], "theorem_names": ["T1"]}'
        self._expect_gate_fail("FAIL_JSON_STRICT", gate.check_comparator_manifest, raw, True, "pure_constructive")

    # --- Exact-Q & Discrete Operator controls (18..24) ---
    def test_r5_18_non_orthogonal_gauge_rejected(self) -> None:
        self._expect_exact_fail("NON_ORTHOGONAL_GAUGE", core.gauge_rotate, 3, 4, 6, [1, 0, 0], [0, 1, 0])

    def test_r5_19_non_orthonormal_spike_rejected(self) -> None:
        self._expect_exact_fail(
            "NOT_ORTHONORMAL_SPIKE",
            core.gauge_report,
            3, 4, 5, [1, 1, 0], [0, 1, 0], Fraction(5), Fraction(1, 2), [0, 0, 1], [1, 2, 3],
        )

    def test_r5_20_non_pd_schur_rejected(self) -> None:
        self._expect_exact_fail("NOT_POSITIVE_DEFINITE", core.schur_omitted2, 2, 3, 2, 1, 1)
        self._expect_exact_fail("NOT_POSITIVE_DEFINITE", core.schur_omitted3, [[2, 1, 2], [1, 2, 2], [2, 2, 2]], [1, 1], 1)

    def test_r5_21_off_radius_turan_rejected(self) -> None:
        self._expect_exact_fail("NOT_ON_RADIUS", core.turan_power_sums, [(3, 5)], 5, 2)
        self._expect_exact_fail("BAD_RADIUS", core.turan_power_sums, [(0, 0)], 0, 1)

    def test_r5_22_violated_ramanujan_bound_rejected(self) -> None:
        self._expect_exact_fail("RAMANUJAN_BOUND_VIOLATED", core.require_ramanujan, 5, 5)
        self._expect_exact_fail("NOT_PALEY_MODULUS", core.paley_report, 7)

    def test_r5_23_corrupted_bb144_bit_rejected(self) -> None:
        A, B = core.bb_matrices(12, 6, [("x", 3), ("y", 1), ("y", 2)], [("y", 3), ("x", 1), ("x", 2)])
        HX, HZ = core.css_pair(A, B)
        HX[0][0] ^= 1
        self._expect_exact_fail("CSS_COMMUTATION_FAIL", core.require_css, HX, HZ)

    def test_r5_24_shifted_halftie_witness_rejected(self) -> None:
        self._expect_exact_fail("NOT_HALF_TIE_WITNESS", core.require_half_tie_witness, 3329, 831)
        self._expect_exact_fail("NOT_HALF_TIE_WITNESS", core.require_half_tie_witness, 3329, 833)
        self._expect_exact_fail("EVEN_MODULUS", core.half_tie_scan, 3328)

    # --- Verifier strict type equality control (25) ---
    def test_r5_25_strict_json_eq_rejects_bool_int_confusion(self) -> None:
        self.assertFalse(verifier._strict_json_eq({"a": True}, {"a": 1}))
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "lean-toolchain"), "w", encoding="utf-8") as f:
                f.write("leanprover/lean4:v4.35.0\n")
            self._expect_verify_fail("FAIL_TOOLCHAIN", verifier.audit_lakefile_and_toolchain, td)

    def test_r5_26_gate_lexer_and_signature_errors(self) -> None:
        self._expect_gate_fail("FAIL_LEXER", gate.tokenize_lean, 'theorem a : String := "unclosed')
        self.assertTrue(gate._balanced(("(", ")")))
        self.assertFalse(gate._balanced((")", "(")))
        with self.assertRaises(gate.GateError) as c1:
            gate.extract_theorems("theorem ")
        self.assertEqual(c1.exception.code, "FAIL_SIGNATURE_PARSE")
        self.assertIn("without a name", c1.exception.detail)
        with self.assertRaises(gate.GateError) as c2:
            gate.extract_theorems("theorem foo (x : Nat")
        self.assertEqual(c2.exception.code, "FAIL_SIGNATURE_PARSE")
        self.assertIn("unclosed binder", c2.exception.detail)
        with self.assertRaises(gate.GateError) as c3:
            gate.extract_theorems("theorem foo x")
        self.assertEqual(c3.exception.code, "FAIL_SIGNATURE_PARSE")
        self.assertIn("missing type colon", c3.exception.detail)
        self._expect_gate_fail("FAIL_SIGNATURE_PARSE", gate.extract_theorems, "theorem foo : True")
        self._expect_gate_fail(
            "FAIL_TAUTOLOGICAL_HYPOTHESIS",
            gate.check_self_assumption,
            "theorem foo (h : (A B) → (A B)) : 1 = 1 := rfl\n",
        )

    def test_r5_27_gate_m1_report_and_runner_errors(self) -> None:
        self._expect_gate_fail("FAIL_LEAN_ERROR", gate.parse_axiom_report, "foo.lean:1:0: error: bad")
        self._expect_gate_fail("FAIL_AXIOM_REPORT_PARSE", gate.parse_axiom_report, "'foo' bad format")
        self._expect_gate_fail(
            "FAIL_AXIOM_REPORT_PARSE",
            gate.parse_axiom_report,
            "'foo' does not depend on any axioms\n'foo' does not depend on any axioms",
        )
        self._expect_gate_fail("FAIL_NO_THEOREMS", gate.check_axiom_profile, {}, [], "pure_constructive")
        thms = gate.extract_theorems("theorem foo : 1 = 1 := rfl\n")
        self._expect_gate_fail(
            "FAIL_AXIOM_PROFILE",
            gate.check_axiom_profile,
            {"foo": ("CustomAxiom",)},
            thms,
            "pure_constructive",
        )
        self._expect_gate_fail("FAIL_LEAN_RUN", gate.run_lean, "x.lean", "/nonexistent/lean_bin_xyz", 5)
        self._expect_gate_fail("FAIL_LEAN_ERROR", gate.run_lean, os.path.join(TRACK_DIR, "lean", "S236", "HalfTie.lean"), "/bin/false", 5)
        lean_bin = os.path.join(os.environ["HOME"], ".elan", "bin", "lean")
        self.assertTrue(os.path.exists(lean_bin), "lean binary missing")
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "BadSyntax.lean")
            with open(p, "w", encoding="utf-8") as f:
                f.write("theorem bad : 1 = 2 := rfl\n")
            self._expect_gate_fail("FAIL_LEAN_ERROR", gate.gate_m1_live, p, "pure_constructive", lean_bin)

    def test_r5_28_gate_strict_io_and_m3_shape_errors(self) -> None:
        self._expect_gate_fail("FAIL_IO", gate.read_text_strict, "/nonexistent/path_s236_xyz.txt")
        self._expect_gate_fail("FAIL_IO", gate.read_text_strict, TRACK_DIR)
        with tempfile.TemporaryDirectory() as td:
            p_crlf = os.path.join(td, "crlf.txt")
            with open(p_crlf, "wb") as f:
                f.write(b"hello\r\n")
            self._expect_gate_fail("FAIL_CRLF", gate.read_text_strict, p_crlf)
            p_utf8 = os.path.join(td, "bad.txt")
            with open(p_utf8, "wb") as f:
                f.write(b"\xff\xfe")
            self._expect_gate_fail("FAIL_UTF8", gate.read_text_strict, p_utf8)
            p_eq = os.path.join(td, "exact.txt")
            with open(p_eq, "wb") as f:
                f.truncate(gate.MAX_MANIFEST_BYTES * 8)
            self.assertEqual(len(gate.read_text_strict(p_eq)), gate.MAX_MANIFEST_BYTES * 8)
            p_big = os.path.join(td, "big.txt")
            with open(p_big, "wb") as f:
                f.truncate(gate.MAX_MANIFEST_BYTES * 8 + 1)
            self._expect_gate_fail("FAIL_IO", gate.read_text_strict, p_big)
        self._expect_gate_fail("FAIL_JSON_STRICT", gate.loads_strict, "{bad json")
        d = self._base_manifest()
        self._expect_gate_fail("FAIL_UNKNOWN_PROFILE", gate.check_comparator_manifest, json.dumps(d), True, "bad_prof")
        self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, "[]", True, "pure_constructive")
        d_empty = self._base_manifest()
        d_empty["permitted_axioms"] = []
        self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_empty), True, "pure_constructive")
        d_dup = self._base_manifest()
        d_dup["permitted_axioms"] = ["propext", "propext"]
        self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_dup), True, "pure_constructive")
        d_names = self._base_manifest()
        d_names["theorem_names"] = []
        self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_names), True, "pure_constructive")

    # --- R1 Audit Closure Controls (29..37: H1..H3, M1..M6, L1..L7) ---
    def test_r5_29_h1_m1_wrapper_and_multi_forall_bypasses_rejected(self) -> None:
        local_bypasses = [
            "theorem bad (P : Prop) (h : P) : let z := 0; P := h\n",
            "theorem bad (P : Prop) (h : P) :\n  let z := 0\n  P := h\n",
            "theorem bad (P : Prop) (h : P) : let z :=\n  0; P := h\n",
            "theorem bad (P : Prop) (h : P) : let z :=\n  0\n  P := h\n",
            "theorem bad (P : Prop) (h : P) : let z := 1 +\n  2\n  P := h\n",
            "theorem bad (P : Prop) (h : P) : (let z := 0\n  P) := h\n",
            "theorem bad (P : Prop) (h : P) : id (let z := 0\n  P) := h\n",
            "theorem bad (P : Prop) (h : P) : let x := let y := 0\n  y\n  P := h\n",
            "theorem bad (P : Prop) (x : let z := 0; Nat) (h : P) : P := h\n",
            "theorem bad (P : Prop) (h : P) : have x : Nat := 1; P := h\n",
            "theorem bad (P : Prop) (h : P) : have x : Nat :=\n  1; P := h\n",
            "theorem bad (P : Prop) (h : P) : suffices x : Nat from 0; P := h\n",
            "theorem bad (P : Prop) (h : P) : open Nat in P := h\n",
        ]
        for src in local_bypasses:
            self._expect_gate_fail("FAIL_TYPE_SIG_LOCAL_BINDING", gate.check_self_assumption, src)
        bypasses = [
            "theorem bad (P : Prop) (h : P) : show Prop from P := h\n",
            "theorem bad (P : Prop) (h : P) : (P : Prop) := h\n",
            "theorem bad (P : Prop) (h : P) : (P : (Prop : Type 0)) := h\n",
            "theorem bad (P : Prop) (h : P) : _root_.P := h\n",
            "theorem bad (P : Prop) (h : P) : id P := h\n",
            "theorem bad (P : Prop) (h : P) : @id Prop P := h\n",
            "theorem bad (P : Prop) (h : P) : ∀ x : Nat, ∀ y : Nat, P := fun _ _ => h\n",
            "theorem bad (P : Prop) : ∀ (h : P), P := fun h => h\n",
            "theorem bad (P : Prop) : (h : P) -> P := fun h => h\n",
            "theorem bad (P : Prop) (h : P) : P ∧ (1 = 1) := ⟨h, rfl⟩\n",
        ]
        for src in bypasses:
            self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, src)
        self._expect_gate_fail(
            "FAIL_TAUTOLOGICAL_HYPOTHESIS",
            gate.check_self_assumption,
            "theorem bad (P Q : Prop) (h : P -> Q -> P) : 1 = 1 := rfl\n",
        )

    def test_r5_30_h2_nonvacuity_catches_non_marker_prop_hypotheses(self) -> None:
        for src in (
            "theorem bad (P : Prop) (h : P) : P ∧ P := ⟨h, h⟩\n",
            "theorem bad (n : Nat) (h : Even n) : 0 ≤ n := Nat.zero_le n\n",
            "theorem bad (P : Prop) : P → P ∧ P := fun h => ⟨h, h⟩\n",
        ):
            thms = gate.extract_theorems(src)
            self._expect_gate_fail("FAIL_NONVACUITY_MISSING", gate.check_axiom_profile, {"bad": ()}, thms, "pure_constructive")
        # Non-Prop Type/data parameters must NOT falsely require nonvacuity
        ok_src = "structure MyBox where x : Nat\ntheorem ok (α : Type) (a : α) (b : MyBox) : b = b := rfl\n"
        thms_ok = gate.extract_theorems(ok_src)
        res = gate.check_axiom_profile({"ok": ()}, thms_ok, "pure_constructive", data_types=gate._extract_declarations(ok_src)["data_types"])
        self.assertEqual(res["hypothesis_bundles_with_nonvacuity"], 0)
        # Type-valued arrow hypothesis must NOT falsely trigger FAIL_TAUTOLOGICAL_HYPOTHESIS
        type_arrow = "theorem ok (A B : Type) (h : (A → B) → (A → B)) : 1 = 1 := rfl\n"
        self.assertEqual(gate.check_self_assumption(type_arrow)["status"], "PASS")
        # R3-M2: dummy True / reflexivity / unmatched NonVacuity witnesses must fail
        for bad_nv in (
            "theorem foo (n : Nat) (h : n > 0) : 0 ≤ n := Nat.zero_le n\ntheorem nonvacuity_foo : True := trivial\n",
            "theorem foo (n : Nat) (h : n > 0) : 0 ≤ n := Nat.zero_le n\ntheorem nonvacuity_foo : 0 = 0 := rfl\n",
            "theorem foo (n : Nat) (h : n > 0) : 0 ≤ n := Nat.zero_le n\ntheorem nonvacuity_foo : 1 = 1 := rfl\n",
            "theorem foo (n : Nat) (h : n > 0) : 0 ≤ n := Nat.zero_le n\ntheorem nonvacuity_foo : 2 ≠ 3 := by decide\n",
        ):
            thms_bad = gate.extract_theorems(bad_nv)
            self._expect_gate_fail(
                "FAIL_NONVACUITY_WITNESS",
                gate.check_axiom_profile,
                {"foo": (), "nonvacuity_foo": ()},
                thms_bad,
                "pure_constructive",
            )

    def test_r5_31_h3_self_contained_lean4_lexer_coverage(self) -> None:
        self.assertFalse(any("aletheia-s168" in p for p in sys.path))
        src = (
            "/-- doc /- nested comment -/ -/\n"
            'def s1 : String := "ok \\"quoted\\""\n'
            'def s2 : String := r#"raw "with" {braces}"#\n'
            'def s3 (x : Nat) : String := s!"val={x + 1}"\n'
            "def c1 : Char := '\\''\n"
            "def c2 : Char := '\\x41'\n"
            "def c3 : Char := '\\u{0041}'\n"
            "theorem «h'» (x' : Nat) : x' = x' := rfl\n"
        )
        thms = gate.extract_theorems(src)
        self.assertEqual(len(thms), 1)
        self.assertEqual(thms[0]["name"], "h'")
        for bad_lex in (
            "/- unclosed /- nested -/",
            'def s : String := r#"unclosed"',
            'def s : String := s!"unclosed {1 + 2',
            "def «unclosed : Nat := 1",
            'def s : String := "bad\\',
        ):
            self._expect_gate_fail("FAIL_LEXER", gate.tokenize_lean, bad_lex)

    def test_r5_32_m3_example_def_variable_instance_and_forbidden_tokens(self) -> None:
        self._expect_gate_fail("FAIL_FORBIDDEN_TOKEN", gate.check_self_assumption, "example : False := by sorry\n")
        self._expect_gate_fail("FAIL_FORBIDDEN_TOKEN", gate.check_self_assumption, "set_option linter.unusedSimpArgs false\ntheorem t : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_FORBIDDEN_TOKEN", gate.check_self_assumption, "theorem t : 1 = 1 := by decide +native\n")
        self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, "example (P : Prop) (h : P) : P := h\n")
        self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, "def bad (P : Prop) (h : P) : P := h\n")
        self._expect_gate_fail(
            "FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN",
            gate.check_self_assumption,
            "section S\nvariable (P : Prop) (h : P)\ntheorem bad : P := h\nend S\n",
        )
        var_assump = "variable (P : Prop) (h : P)\ntheorem bad2 : P := by assumption\n"
        self._expect_gate_fail("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", gate.check_self_assumption, var_assump)
        self._expect_gate_fail(
            "FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN",
            gate.extract_theorems,
            var_assump,
        )
        self._expect_gate_fail(
            "FAIL_SELF_ASSUMPTION",
            gate.check_self_assumption,
            "def x : Nat := 1; protected theorem bad (P : Prop) (h : P) : P := h\n",
        )
        omit_ok = "section S\nvariable (P : Prop) (h : P)\ninclude P\nomit h\ntheorem ok : 1 = 1 := rfl\nend S\n"
        self._expect_gate_fail("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", gate.check_self_assumption, omit_ok)
        lean_bin = os.path.join(os.environ["HOME"], ".elan", "bin", "lean")
        self.assertTrue(os.path.exists(lean_bin))
        with tempfile.TemporaryDirectory() as td:
            p_ex = os.path.join(td, "Ex.lean")
            with open(p_ex, "w", encoding="utf-8") as f:
                f.write("theorem ok : 1 = 1 := rfl\nexample : 1 = 1 := rfl\n#print axioms ok\n")
            self._expect_gate_fail("FAIL_UNAUDITABLE_DECL", gate.gate_m1_live, p_ex, "pure_constructive", lean_bin)
            p_def = os.path.join(td, "SneakyDef.lean")
            with open(p_def, "w", encoding="utf-8") as f:
                f.write("def sneaky (P : Prop) : P ∨ ¬ P := Classical.em P\ntheorem ok : 1 = 1 := rfl\n#print axioms ok\n")
            self._expect_gate_fail("FAIL_CLASSICAL_CHOICE", gate.gate_m1_live, p_def, "pure_constructive", lean_bin)

    def test_r5_33_m4_comparator_semantic_validation(self) -> None:
        d_dup = self._base_manifest()
        d_dup["theorem_names"] = ["T1", "T1"]
        self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_dup), True, "pure_constructive")
        d = self._base_manifest()
        self._expect_gate_fail(
            "FAIL_UNDECLARED_THEOREM",
            gate.check_comparator_manifest,
            json.dumps(d),
            True,
            "pure_constructive",
            declared_theorems={"Other"},
        )
        d["theorem_names"] = ["T1"]
        self._expect_gate_fail(
            "FAIL_MANIFEST_COVERAGE",
            gate.check_comparator_manifest,
            json.dumps(d),
            True,
            "pure_constructive",
            declared_theorems={"T1", "T2"},
        )
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "S236.lean"), "w", encoding="utf-8") as f:
                f.write("import S236.Challenge\n")
            os.makedirs(os.path.join(td, "S236"), exist_ok=True)
            with open(os.path.join(td, "S236", "Challenge.lean"), "w", encoding="utf-8") as f:
                f.write("def x : Nat := 1\n")
            d_mod = self._base_manifest()
            d_mod["challenge_module"] = "S236.Challenge"
            d_mod["solution_module"] = "S236"
            self._expect_gate_fail(
                "FAIL_CHALLENGE_IMPORTED",
                gate.check_comparator_manifest,
                json.dumps(d_mod),
                True,
                "pure_constructive",
                declared_theorems={"T1"},
                lean_dir=td,
            )
            # Transitive import: S236 -> S236.Mid -> S236.Challenge
            with open(os.path.join(td, "S236.lean"), "w", encoding="utf-8") as f:
                f.write("import S236.Mid\n")
            with open(os.path.join(td, "S236", "Mid.lean"), "w", encoding="utf-8") as f:
                f.write("import S236.Challenge\n")
            self._expect_gate_fail(
                "FAIL_CHALLENGE_IMPORTED",
                gate.check_comparator_manifest,
                json.dumps(d_mod),
                True,
                "pure_constructive",
                declared_theorems={"T1"},
                lean_dir=td,
            )
            os.unlink(os.path.join(td, "S236", "Challenge.lean"))
            self._expect_gate_fail(
                "FAIL_MISSING_MODULE",
                gate.check_comparator_manifest,
                json.dumps(d_mod),
                True,
                "pure_constructive",
                declared_theorems={"T1"},
                lean_dir=td,
            )
            d_bad_mod = self._base_manifest()
            d_bad_mod["challenge_module"] = "../bad"
            d_bad_mod["solution_module"] = "S236"
            self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_bad_mod), True, "pure_constructive", lean_dir=td)
            d_empty_mod = self._base_manifest()
            d_empty_mod["challenge_module"] = 123
            d_empty_mod["solution_module"] = "S236"
            self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_empty_mod), True, "pure_constructive", lean_dir=td)
            d_eq_mod = self._base_manifest()
            d_eq_mod["challenge_module"] = "S236"
            d_eq_mod["solution_module"] = "S236"
            self._expect_gate_fail("FAIL_MANIFEST_SHAPE", gate.check_comparator_manifest, json.dumps(d_eq_mod), True, "pure_constructive", lean_dir=td)

    def test_r5_38_gate_internal_edge_and_spec_guards(self) -> None:
        self._expect_gate_fail("FAIL_SIGNATURE_PARSE", gate.check_self_assumption, "theorem foo : ∀ (x : Nat, x = x := rfl\n")
        self._expect_gate_fail("FAIL_SIGNATURE_PARSE", gate._parse_binder_group, ("(", "x"))
        self.assertFalse(gate._is_propositional((), set(), set(), set()))
        thms_nv = gate.extract_theorems("theorem nonvacuity_foo (h : 1 = 1) : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_NONVACUITY_MISSING", gate.check_axiom_profile, {"nonvacuity_foo": ()}, thms_nv, "pure_constructive")
        self._expect_gate_fail("FAIL_LEAN_RUN", gate._run_lean_stdin, "def x := 1", ".", "/nonexistent/lean_xyz", 5)
        self._expect_gate_fail("FAIL_LEAN_ERROR", gate._run_lean_stdin, "def x := 1", ".", "/bin/false", 5)
        self._expect_gate_fail("FAIL_MISSING_AXIOM_REPORT", gate._audit_defs_live, "def x : Nat := 1\n", __file__, ["missing_def"], frozenset(), "/bin/true", 5)
        self._expect_gate_fail("FAIL_UNKNOWN_PROFILE", gate.audit_lean_spec_module, os.path.join(TRACK_DIR, "lean", "S236.lean"), "bad_profile")
        with tempfile.TemporaryDirectory() as td:
            p_ex = os.path.join(td, "SpecEx.lean")
            with open(p_ex, "w", encoding="utf-8") as f:
                f.write("example : 1 = 1 := rfl\n")
            self._expect_gate_fail("FAIL_UNAUDITABLE_DECL", gate.audit_lean_spec_module, p_ex, "pure_constructive")
            p_thm = os.path.join(td, "SpecBadThm.lean")
            with open(p_thm, "w", encoding="utf-8") as f:
                f.write("theorem bad (P : Prop) (h : P) : P := h\n")
            self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.audit_lean_spec_module, p_thm, "pure_constructive")

    def test_r5_34_m5_lake_build_fails_on_missing_root_or_warnings(self) -> None:
        lake_bin = os.path.join(os.environ["HOME"], ".elan", "bin", "lake")
        self.assertTrue(os.path.exists(lake_bin))
        self._expect_verify_fail("FAIL_LAKE_BUILD", verifier.run_lake_build, TRACK_DIR, "/nonexistent/lake_xyz")
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "lean-toolchain"), "w", encoding="utf-8") as f:
                f.write("leanprover/lean4:v4.36.0\n")
            with open(os.path.join(td, "lakefile.toml"), "w", encoding="utf-8") as f:
                f.write('name = "S236"\nversion = "0.1.0"\ndefaultTargets = ["S236"]\n[[lean_lib]]\nname = "S236"\n')
            self._expect_verify_fail("FAIL_LAKE_BUILD", verifier.run_lake_build, td, lake_bin)

    def test_r5_35_m6_l7_hygiene_multi_needle_and_self_scan(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_win = os.path.join(td, "leak.txt")
            with open(p_win, "w", encoding="utf-8") as f:
                f.write("C:" + "\\Us" + "ers\\alice\\x\n")
            self._expect_verify_fail("FAIL_HOST_PATH_LEAK", verifier.audit_hygiene, td)
        with tempfile.TemporaryDirectory() as td:
            p_self = os.path.join(td, "verify_s236_f0_tricorn.py")
            with open(p_self, "w", encoding="utf-8") as f:
                f.write("assert True\n")
            self._expect_verify_fail("FAIL_BARE_ASSERT", verifier.audit_hygiene, td)
        with tempfile.TemporaryDirectory() as td:
            os.makedirs(os.path.join(td, "scratch"), exist_ok=True)
            with open(os.path.join(td, "scratch", "bad.pyc"), "wb") as f:
                f.write(b"\x00")
            self._expect_verify_fail("FAIL_BINARY_ARTIFACT", verifier.audit_hygiene, td)
        with tempfile.TemporaryDirectory() as td:
            os.makedirs(os.path.join(td, ".lake"), exist_ok=True)
            with open(os.path.join(td, ".lake", "bad.pyc"), "wb") as f:
                f.write(b"\x00")
            self._expect_verify_fail("FAIL_BINARY_ARTIFACT", verifier.audit_hygiene, td)
        # R3-M1: zero .tmp. exemption in audit_hygiene
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "STAGE1_VERDICT.json.tmp.x.pyc"), "wb") as f:
                f.write(b"\x00\x00")
            self._expect_verify_fail("FAIL_BINARY_ARTIFACT", verifier.audit_hygiene, td)
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "STAGE1_REPORT.md.tmp.x.txt"), "w", encoding="utf-8") as f:
                f.write("C:" + "\\Us" + "ers\\alice\\x\n")
            self._expect_verify_fail("FAIL_HOST_PATH_LEAK", verifier.audit_hygiene, td)

    def test_r5_36_l3_l4_l5_paley_composite_bulk_and_oracle_guards(self) -> None:
        self._expect_exact_fail("NOT_PALEY_MODULUS", core.paley_report, 1)
        self._expect_exact_fail("NOT_PALEY_MODULUS", core.paley_report, 9)
        self.assertTrue(core.paley_report(5)["ramanujan"])
        # L4: non-unit bulk vector W must match between core and oracle
        w2 = [0, 0, 2]
        c_rep = core.gauge_report(3, 4, 5, [1, 0, 0], [0, 1, 0], Fraction(5), Fraction(1, 2), w2, [1, 2, 3])
        o_rep = oracle._gauge(3, 4, 5, [1, 0, 0], [0, 1, 0], 1, w2, [1, 2, 3])
        self.assertEqual(c_rep["bulk_energy"], o_rep["bulk_energy"])
        self.assertEqual(c_rep["bulk_energy"], "2")
        # L5: independent oracle explicit domain guards
        with self.assertRaises(ValueError):
            oracle._gauge(3, 4, 5, [1, 1, 0], [0, 1, 0], 1, [0, 0, 1], [1, 2, 3])
        with self.assertRaises(ValueError):
            oracle._schur2(2, 3, 2, 1, 1)
        with self.assertRaises(ValueError):
            oracle._schur3([[2, 1, 2], [1, 2, 2], [2, 2, 2]], 1)
        with self.assertRaises(ValueError):
            oracle._turan([(3, 5)], 5, 1)
        with self.assertRaises(ValueError):
            oracle._paley(9)
        with self.assertRaises(ValueError):
            oracle._half_tie(3328)

    def test_r5_37_core_edge_guards(self) -> None:
        self._expect_exact_fail("NON_ORTHOGONAL_GAUGE", core.gauge_rotate, 0, 0, 0, [1, 0, 0], [0, 1, 0])
        self._expect_exact_fail("NOT_ORTHONORMAL_SPIKE", core.require_orthonormal, [1, 0, 0], [1, 0, 0])
        self._expect_exact_fail("NOT_POSITIVE_DEFINITE", core.schur_omitted2, 0, 0, 1, 0, 0)
        self._expect_exact_fail("NOT_POSITIVE_DEFINITE", core.schur_omitted3, [[0, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0], 1)
        self._expect_exact_fail("NOT_POSITIVE_DEFINITE", core.schur_omitted3, [[1, 2, 0], [2, 1, 0], [0, 0, 1]], [0, 0], 1)
        self._expect_exact_fail("EVEN_MODULUS", core.half_tie_scan, 1)

    def test_r5_39_r4_nonvacuity_disjunct_impl_neg_and_loose_overlap(self) -> None:
        # R4-H1: disjunctive, implication, biconditional, refutation, and loose-overlap witnesses must fail
        for bad_src in (
            "theorem foo (n : Nat) (h : n > 0) : 0 <= n := Nat.zero_le n\ntheorem nonvacuity_foo : 0 <= 1 := by decide\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : MyPred 1 ∨ True := Or.inr trivial\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : MyPred 1 → MyPred 1 := fun x => x\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : ¬ MyPred 1 := by decide\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : MyPred 1 ↔ MyPred 1 := Iff.rfl\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : ∃ x := rfl\n",
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\ntheorem nonvacuity_foo : ∀ x : Nat, ¬ MyPred x := by decide\n",
        ):
            self._expect_gate_fail(
                "FAIL_NONVACUITY_WITNESS",
                gate.check_axiom_profile,
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(bad_src),
                "pure_constructive",
            )
        # Standalone trivial nonvacuity_ without parent must also fail _validate_nonvacuity_conjunct
        self._expect_gate_fail(
            "FAIL_NONVACUITY_WITNESS",
            gate.check_axiom_profile,
            {"nonvacuity_only": ()},
            gate.extract_theorems("theorem nonvacuity_only : True := trivial\n"),
            "pure_constructive",
        )
        good_src = "theorem foo (n : Nat) (h : n > 0) : 0 <= n := Nat.zero_le n\ntheorem nonvacuity_foo : 1 > 0 := by decide\n"
        self.assertEqual(
            gate.check_axiom_profile(
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(good_src),
                "pure_constructive",
            )["status"],
            "PASS",
        )

    def test_r5_40_r4_variable_include_prop_alias_and_low_guards(self) -> None:
        # R4-M1: variable banned (and LOCAL_SIG_BINDERS checked if variable has local binder)
        self._expect_gate_fail("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", gate.check_self_assumption, "variable (n : Nat)\ntheorem t : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_TYPE_SIG_LOCAL_BINDING", gate.check_self_assumption, "variable (P : Prop) (h : let z := 0; P)\ntheorem t : 1 = 1 := rfl\n")
        # R4-M2: include banned
        self._expect_gate_fail("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", gate.check_self_assumption, "include h\ntheorem t : 1 = 1 := rfl\n")
        # R4-M3: Prop-aliasing def must not pollute data_types
        prop_alias_src = "def P1 : Type := Prop\ntheorem t (h : P1) : h -> h := fun x => x\n"
        self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, prop_alias_src)
        self._expect_gate_fail(
            "FAIL_NONVACUITY_MISSING",
            gate.check_axiom_profile,
            {"t": ()},
            gate.extract_theorems(prop_alias_src),
            "pure_constructive",
        )
        # R4-L3: invalid UTF-8 and uppercase .PY bare assert in audit_hygiene
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "bad.txt"), "wb") as f:
                f.write(b"\xff\xfe")
            self._expect_verify_fail("FAIL_UTF8", verifier.audit_hygiene, td)
        with tempfile.TemporaryDirectory() as td:
            with open(os.path.join(td, "BAD.PY"), "w", encoding="utf-8") as f:
                f.write("assert True\n")
            self._expect_verify_fail("FAIL_BARE_ASSERT", verifier.audit_hygiene, td)
        # R4-L4: omit stops before end <Name>, and structure fields check LOCAL_SIG_BINDERS
        omit_end_src = "section S\nomit h end S\ntheorem t : 1 = 1 := rfl\n"
        self.assertEqual(gate.check_self_assumption(omit_end_src)["status"], "PASS")
        self._expect_gate_fail("FAIL_TYPE_SIG_LOCAL_BINDING", gate.check_self_assumption, "structure Bad where\n  x : let z := 0; Nat\ntheorem t : 1 = 1 := rfl\n")
        self._expect_gate_fail("FAIL_TYPE_SIG_LOCAL_BINDING", gate.check_self_assumption, "structure Bad (x : let z := 0; Nat) where\n  y : Nat\ntheorem t : 1 = 1 := rfl\n")

    def test_r5_41_r5_prop_struct_ind_allowlist_and_prefix_nonvacuity(self) -> None:
        # R5-H1: Prop / Sort 0 / Sort u structure & inductive must NOT enter data_types
        for decl in (
            "structure BadProp : Prop where\n  h : False\n",
            "inductive BadInd : Prop where\n  | mk : False -> BadInd\n",
            "structure BadSort0 : Sort 0 where\n  h : False\n",
            "structure BadSortU : Sort u where\n  h : False\n",
            "structure BadEmpty : where\n  h : False\n",
        ):
            name = decl.split()[1]
            src_nv = decl + f"theorem vacuous (x : {name}) : 1 = 2 := False.elim x.h\n"
            decl_nv = gate._extract_declarations(src_nv)
            self._expect_gate_fail(
                "FAIL_NONVACUITY_MISSING",
                gate.check_axiom_profile,
                {"vacuous": ()},
                decl_nv["theorems"],
                "pure_constructive",
                decl_nv["data_types"],
            )
            src_sa = decl + f"theorem sa (x : {name}) : {name} := x\n"
            self._expect_gate_fail("FAIL_SELF_ASSUMPTION", gate.check_self_assumption, src_sa)
        for good_decl in (
            "structure GoodType : Type where\n  x : Nat\n",
            "structure GoodTypeU : Type u where\n  x : Nat\n",
        ):
            name = good_decl.split()[1]
            src_ok = good_decl + f"theorem ok (x : {name}) : x = x := rfl\n"
            self.assertEqual(gate.check_self_assumption(src_ok)["status"], "PASS")
            decl_ok = gate._extract_declarations(src_ok)
            self.assertEqual(
                gate.check_axiom_profile(
                    {"ok": ()},
                    decl_ok["theorems"],
                    "pure_constructive",
                    decl_ok["data_types"],
                )["status"],
                "PASS",
            )

        # R5-M1: prefix Or / Not / Iff / And / Exists in NonVacuity
        for bad_concl in (
            "Or P True",
            "Not P",
            "Iff P P",
            "And P (Or Q True)",
            "Or (MyPred 1) True",
            "Not (MyPred 1)",
            "Iff (MyPred 1) (MyPred 1)",
            "And (MyPred 1) (Or Q True)",
            "And (MyPred 1) (True ∨ False)",
            "Exists (fun _ => Not (MyPred 1))",
            "Exists (fun _ => And (MyPred 1) (Or Q True))",
            "Exists (fun x)",
            "Exists",
            "∀ x : Nat, ¬ MyPred 1",
            "∀ x : Nat, Or (MyPred 1) True",
            "∀ x : Nat, Iff (MyPred 1) (MyPred 1)",
        ):
            src = (
                "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n"
                f"theorem nonvacuity_foo : {bad_concl} := trivial\n"
            )
            self._expect_gate_fail(
                "FAIL_NONVACUITY_WITNESS",
                gate.check_axiom_profile,
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(src),
                "pure_constructive",
            )
        good_forall = (
            "theorem foo (h : ∀ x : Nat, MyPred x) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n"
            "theorem nonvacuity_foo : ∀ x : Nat, MyPred x := trivial\n"
        )
        self.assertEqual(
            gate.check_axiom_profile(
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(good_forall),
                "pure_constructive",
            )["status"],
            "PASS",
        )
        # Kill M040, M041, M051 directly without masking
        self._expect_gate_fail("FAIL_NONVACUITY_WITNESS", gate._peel_exists, ("Exists", "fun", "x"))
        self._expect_gate_fail("FAIL_NONVACUITY_WITNESS", gate._peel_exists, ("Exists",))
        self.assertFalse(gate._conj_instantiates_hyp(("0", "<", "1"), ("True",), set()))
        # Kill M054 (missing req_arith)
        for bad_src in (
            "theorem foo (a b : Nat) (h : a + b > 0) : 0 = 0 := rfl\ntheorem nonvacuity_foo : 1 > 0 := by decide\n",
        ):
            self._expect_gate_fail(
                "FAIL_NONVACUITY_WITNESS",
                gate.check_axiom_profile,
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(bad_src),
                "pure_constructive",
            )
        good_prefix = (
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n"
            "theorem nonvacuity_foo : Exists (fun x => And (MyPred 1) (x > 0)) := ⟨1, trivial, by decide⟩\n"
        )
        self.assertEqual(
            gate.check_axiom_profile(
                {"foo": (), "nonvacuity_foo": ()},
                gate.extract_theorems(good_prefix),
                "pure_constructive",
            )["status"],
            "PASS",
        )

    def test_r5_42_r5_low_guards(self) -> None:
        # R5-L1: ground numeric constant mismatch in _conj_instantiates_hyp
        src_l1 = (
            "theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n"
            "theorem nonvacuity_foo : MyPred 2 := trivial\n"
        )
        self._expect_gate_fail(
            "FAIL_NONVACUITY_WITNESS",
            gate.check_axiom_profile,
            {"foo": (), "nonvacuity_foo": ()},
            gate.extract_theorems(src_l1),
            "pure_constructive",
        )
        # R5-L2: check_comparator_manifest scans globbed submodules even when root module has no imports
        with tempfile.TemporaryDirectory() as td:
            pkg = os.path.join(td, "S236")
            os.makedirs(pkg)
            with open(os.path.join(td, "S236.lean"), "w", encoding="utf-8") as f:
                f.write("def rootId : Nat := 1\n")
            with open(os.path.join(pkg, "Challenge.lean"), "w", encoding="utf-8") as f:
                f.write("def c : Nat := 2\n")
            with open(os.path.join(pkg, "Sub.lean"), "w", encoding="utf-8") as f:
                f.write("import S236.Challenge\ndef s : Nat := 3\n")
            manifest = json.dumps({
                "enable_nanoda": True,
                "unpermitted_axiom_hard_error": True,
                "permitted_axioms": ["propext", "Quot.sound"],
                "theorem_names": ["S236.t"],
                "challenge_module": "S236.Challenge",
                "solution_module": "S236",
            })
            self._expect_gate_fail(
                "FAIL_CHALLENGE_IMPORTED",
                gate.check_comparator_manifest,
                manifest,
                True,
                "pure_constructive",
                lean_dir=td,
            )
        # R5-L3: forall -> implication disallowed in standalone nonvacuity_ without forall-led parent hyp
        src_l3 = (
            "theorem foo (h : 0 < 1) : 0 <= 1 := Nat.zero_le 1\n"
            "theorem nonvacuity_foo : ∀ x : Nat, x > 0 → 0 < 1 := fun _ _ => Nat.zero_lt_one\n"
        )
        self._expect_gate_fail(
            "FAIL_NONVACUITY_WITNESS",
            gate.check_axiom_profile,
            {"foo": (), "nonvacuity_foo": ()},
            gate.extract_theorems(src_l3),
            "pure_constructive",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
