"""
Track S191 Comprehensive R5 & 3x -I Parity Unittest Suite.

Zero bare asserts, zero float literals, zero unseeded RNG, zero personal path leaks.
Passes identically under:
  python3 -I -B test_s191_exact.py
  python3 -I -O -B test_s191_exact.py
  python3 -I -B -W error test_s191_exact.py
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s191_pure_q_oracles import (
    OracleFailure,
    build_p4_blowup_adj,
    eventual_pisano_zero_count,
    faddeev_leverrier_charpoly_int,
    ldl_inertia_exact,
    mat_mul_int,
    pisano_b_minus1_zeros,
    rref_rank_fraction,
    run_all_pure_q_oracles,
    ryser_permanent_mod,
)
from s191_verify_all import (
    check_companion_lean,
    run_referee_adversarial_suite,
    run_verification,
)
from spec_proof_referee import (
    RefereeError,
    _normalize_lean_tokens,
    _normalize_prop_expr,
    _split_top_level_imports_for_kernel,
    _unwrap_named_pi_or_ascription,
    audit_solve_directory,
    check_proposition_not_vacuous,
    parse_strict_json_nofollow,
    read_regular_utf8_nofollow,
    scan_lean4_trust_surface,
)


class TestS191ExactOraclesAndReferee(unittest.TestCase):
    """Comprehensive deterministic exact-math and anti-gaming test suite."""

    def test_all_pure_q_oracles_and_controls(self) -> None:
        res = run_all_pure_q_oracles()
        spec_r = res["spectral_rank_bounds"]
        self.assertEqual(spec_r["rank"], 4)
        self.assertEqual(spec_r["lambda2"], 17)
        self.assertEqual(spec_r["unrestricted_p4_search_max_n"], 102)
        self.assertEqual(spec_r["le_96v_gt16_count"], 0)
        self.assertEqual(spec_r["le_101v_integer_ge17_count"], 0)
        self.assertEqual(spec_r["unique_le_102v_integer_ge17"], [34, 17, 17, 34])
        self.assertEqual(spec_r["minimal_asymmetric_p4_refuter"]["vertices"], 97)
        self.assertEqual(spec_r["minimal_symmetric_p4_refuter"]["vertices"], 98)
        self.assertEqual(res["vandermonde_permanent"]["fourier_minor_35x35_mod_37"], 5)
        self.assertEqual(res["vandermonde_permanent"]["permanent_37_mod_1369"], 1110)
        self.assertEqual(res["sun_prime_three_counterexample"]["p3_n1_quotient"], "43696784/1875")
        self.assertEqual(res["chromatic_cycle_clique_bound"]["c6_gap_at_9_4"], "-3869325/524288")
        self.assertEqual(res["chromatic_cycle_clique_bound"]["even_cycles_count"], 58)
        self.assertEqual(res["chromatic_cycle_clique_bound"]["even_cycles_failing_at_9_4"], "6..120 (58/58)")
        self.assertNotIn(2, res["pisano_pair"]["missing_order_two_0_neg2_m1_400_counts"])
        self.assertEqual(res["apery_spectrum_kb"]["status"], "PASS")
        self.assertTrue(res["apery_spectrum_kb"]["full_spectrum_cross_checked"])
        self.assertEqual(res["trinomial_cube_ratios"]["newton_certificates"], 10)
        self.assertEqual(res["neighboring_products_plus_one"]["status"], "PASS")
        self.assertEqual(res["rank_two_prime_power"]["sharp_prime_powers"], [5, 7, 25])
        self.assertEqual(res["sop16_transfers_and_obstructions"]["status"], "PASS")
        self.assertEqual(res["sop16_transfers_and_obstructions"]["quotient_lp_and_optifab_obstruction_inertia"], [2, 0, 2])
        self.assertEqual(res["sop16_transfers_and_obstructions"]["full_102v_adjacency_inertia"], [2, 98, 2])

    def test_spectral_and_exact_la_negative_controls(self) -> None:
        # 1-edge internal perturbation inside cell 0 breaks rank=4; 96v fails lambda_2 > 16
        A102 = build_p4_blowup_adj((34, 17, 17, 34))
        A102[0][1] = 1
        A102[1][0] = 1
        self.assertGreater(rref_rank_fraction(A102), 4)

        A96 = build_p4_blowup_adj((32, 16, 16, 32))
        M96 = [[A96[i][j] - (16 if i == j else 0) for j in range(96)] for i in range(96)]
        self.assertEqual(ldl_inertia_exact(M96), (1, 1, 94))
        self.assertEqual(rref_rank_fraction(A96), 4)

        # 2x2 zero-diagonal hyperbolic & pure-zero edge cases
        self.assertEqual(ldl_inertia_exact([[0, 1], [1, 0]]), (1, 0, 1))
        self.assertEqual(ldl_inertia_exact([[0, 0], [0, 0]]), (0, 2, 0))

        # Asymmetry, empty, ragged, float, bool, and modulus edge guards
        with self.assertRaises(OracleFailure) as ctx:
            ldl_inertia_exact([[0, 1], [0, 0]])
        self.assertEqual(ctx.exception.code, "NOT_SYMMETRIC")

        for bad_mat, exp_code in (
            ([], "EMPTY_MATRIX"),
            ([[]], "EMPTY_MATRIX"),
            ([[1, 2], [3]], "RAGGED_MATRIX"),
            ([[True]], "EXACT_TYPE_REQUIRED"),
        ):
            with self.assertRaises(OracleFailure) as c_rref:
                rref_rank_fraction(bad_mat)  # type: ignore[arg-type]
            self.assertEqual(c_rref.exception.code, exp_code)

        for bad_ldl, exp_code in (
            ([], "EMPTY_MATRIX"),
            ([[1, 2]], "NON_SQUARE_MATRIX"),
            ([[Fraction(1, 2), 0], [0, True]], "EXACT_TYPE_REQUIRED"),
        ):
            with self.assertRaises(OracleFailure) as c_ldl:
                ldl_inertia_exact(bad_ldl)  # type: ignore[arg-type]
            self.assertEqual(c_ldl.exception.code, exp_code)

        # Reject float passed dynamically at runtime
        one_half_float = Fraction(1, 2).__float__()
        with self.assertRaises(OracleFailure) as c_flt:
            rref_rank_fraction([[one_half_float]])  # type: ignore[list-item]
        self.assertEqual(c_flt.exception.code, "EXACT_TYPE_REQUIRED")

        with self.assertRaises(OracleFailure) as c_fl:
            faddeev_leverrier_charpoly_int([[1, 2]])
        self.assertEqual(c_fl.exception.code, "NON_SQUARE_MATRIX")

        with self.assertRaises(OracleFailure) as c_mm:
            mat_mul_int([[1, 2]], [[1, 2]])
        self.assertEqual(c_mm.exception.code, "MATMUL_DIM_MISMATCH")

        with self.assertRaises(OracleFailure) as c_pis:
            pisano_b_minus1_zeros(1, 1)
        self.assertEqual(c_pis.exception.code, "INVALID_MODULUS")

        # R2-L3: Additional Ryser & Pisano input guards (empty/ragged/bool/negative mod)
        for bad_mat, bad_mod, exp_code in (
            ([], 5, "EMPTY_MATRIX"),
            ([[1, 2]], 5, "NON_SQUARE_MATRIX"),
            ([[True]], 5, "EXACT_TYPE_REQUIRED"),
            ([[1]], 1, "INVALID_MODULUS"),
            ([[1]], True, "INVALID_MODULUS"),
        ):
            with self.assertRaises(OracleFailure) as c_ry:
                ryser_permanent_mod(bad_mat, bad_mod)  # type: ignore[arg-type]
            self.assertEqual(c_ry.exception.code, exp_code)

        with self.assertRaises(OracleFailure) as c_p_bool:
            pisano_b_minus1_zeros(True, 2)  # type: ignore[arg-type]
        self.assertEqual(c_p_bool.exception.code, "EXACT_TYPE_REQUIRED")

        for bad_a, bad_b, bad_m, exp_code in (
            (0, -2, -5, "INVALID_MODULUS"),
            (0, -2, 0, "INVALID_MODULUS"),
            (0, -2, True, "INVALID_MODULUS"),
            (True, -2, 3, "EXACT_TYPE_REQUIRED"),
            (0, False, 3, "EXACT_TYPE_REQUIRED"),
        ):
            with self.assertRaises(OracleFailure) as c_ev:
                eventual_pisano_zero_count(bad_a, bad_b, bad_m)  # type: ignore[arg-type]
            self.assertEqual(c_ev.exception.code, exp_code)

    def test_spec_proof_referee_adversarial_attacks(self) -> None:
        has_lean = shutil.which("lean") is not None
        adv = run_referee_adversarial_suite(run_live_lean=has_lean)
        self.assertEqual(adv["status"], "PASS")
        self.assertEqual(adv["attacks_killed"], len(adv["attack_names"]))
        self.assertGreaterEqual(adv["attacks_killed"], 121 if has_lean else 120)

    def test_let_binding_in_prop_and_escaped_pipes_in_table(self) -> None:
        spec = "\n".join(
            [
                "import Init",
                "def f (n : Nat) : Nat := let d := 2; n + d",
                "def g (n : Nat) : Nat := f n",
                "#check (show Prop from ∀ n : Nat, g n > n)",
                "",
            ]
        )
        proof = "\n".join(
            [
                "import Init",
                "def f (n : Nat) : Nat := let d := 2; n + d",
                "def g (n : Nat) : Nat := f n",
                "#check (show Prop from ∀ n : Nat, g n > n)",
                "theorem result : ∀ n : Nat, g n > n := by",
                "  intro n",
                "  have h : n + 2 > n := by omega",
                "  suffices hs : f n > n from hs",
                "  exact h",
                "#print axioms result",
                "",
            ]
        )
        verify_py = "print('ok')\n"
        meta = json.dumps(
            {
                "slug": "let-pipe-regression",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : ∀ n : Nat, g n > n",
                "driver_model": "model-a",
                "referee_model": "model-b",
            },
            sort_keys=True,
        ) + "\n"
        source = json.dumps(
            {"verbatim": "For all n, |n + 2| > n.", "direction": "prove", "examples": {}},
            sort_keys=True,
        ) + "\n"
        ver = "\n".join(
            [
                "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                "| --- | --- | --- |",
                "| For all n, \\|n + 2\\| > n. | Let g(n) = n + 2; then for all n, \\|g(n)\\| > n holds cleanly. | model-b · PASS · Exact match. |",
                f"Spec.lean SHA256 {hashlib.sha256(spec.encode('utf-8')).hexdigest()}",
                f"Proof.lean SHA256 {hashlib.sha256(proof.encode('utf-8')).hexdigest()}",
                f"verify.py SHA256 {hashlib.sha256(verify_py.encode('utf-8')).hexdigest()}",
                "",
            ]
        )
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            for fn, txt in (
                ("Spec.lean", spec),
                ("Proof.lean", proof),
                ("verify.py", verify_py),
                ("meta.json", meta),
                ("source.json", source),
                ("verification.txt", ver),
            ):
                with (d / fn).open("w", encoding="utf-8", newline="\n") as fh:
                    fh.write(txt)
            res = audit_solve_directory(d)
            self.assertTrue(res["passed"], msg=str(res["findings"]))
            self.assertEqual(res["audit_mode"], "strict_spec_split")
            self.assertFalse(res["trust_scan_only"])

            # Legacy mode must label itself trust_scan_only explicitly
            (d / "Spec.lean").unlink()
            res_leg = audit_solve_directory(d, require_spec_split=False, require_blind_referee=False)
            self.assertTrue(res_leg["passed"], msg=str(res_leg["findings"]))
            self.assertEqual(res_leg["audit_mode"], "legacy_trust_scan_only")
            self.assertTrue(res_leg["trust_scan_only"])

            # R6: `let` inside theorem signature itself (outside def/proof body) is rejected fail-closed
            with self.assertRaises(RefereeError) as ctx_let:
                check_proposition_not_vacuous("let g := fun n : Nat => f n\n  ∀ n : Nat, g n > n", context="sig_let")
            self.assertEqual(ctx_let.exception.code, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN")

    def test_decide_counts_and_interpolation_and_attr_scans(self) -> None:
        safe_src = "import Init\ntheorem ok : 1 + 1 = 2 := by decide +kernel\ntheorem okp : 2 + 2 = 4 := by decide\n"
        safe_scan = scan_lean4_trust_surface(safe_src)
        self.assertEqual(safe_scan["hard_trust_violations"], [])
        self.assertEqual(safe_scan["compiler_trust_escapes"], [])
        self.assertEqual(safe_scan["decide_plus_kernel_count"], 1)
        self.assertEqual(safe_scan["plain_decide_count"], 1)
        self.assertEqual(safe_scan["decide_count"], 2)

        false_cfg_src = "import Init\ntheorem ok2 : 1 + 1 = 2 := by decide (config := { native := false })\n"
        false_scan = scan_lean4_trust_surface(false_cfg_src)
        self.assertEqual(false_scan["compiler_trust_escapes"], [])
        self.assertEqual(false_scan["plain_decide_count"], 1)

        for bad_src, exp_code in (
            ("theorem bad1 : 1 = 1 := by native_decide\n", "LEAN4_NATIVE_DECIDE"),
            ("theorem bad2 : 1 = 1 := by decide +native\n", "LEAN4_DECIDE_NATIVE"),
            ("theorem bad3 : 1 = 1 := by decide (native := true)\n", "LEAN4_DECIDE_NATIVE"),
            ("theorem bad4 : 1 = 1 := by bv_decide\n", "LEAN4_BV_DECIDE_CALL"),
            ("import Std.Tactic.BVDecide\ntheorem bad5 : 1 = 1 := rfl\n", "LEAN4_BV_DECIDE_IMPORT"),
            ("theorem bad6 : 1 = 1 := by «sorry»\n", "LEAN4_SORRY"),
            ("@[implemented_by foo] def bar : Nat := 0\n", "LEAN4_ATTR_TRUST_ESCAPE"),
            ("@ [extern \"evil\"] def bar2 : Nat := 0\n", "LEAN4_ATTR_TRUST_ESCAPE"),
            ("def leak : String := s!\"{(sorry : Nat)}\"\n", "LEAN4_SORRY"),
            ("def leak2 : String := m!\"prefix {s!\"{(sorry : Nat)}\"}\"\n", "LEAN4_SORRY"),
        ):
            sc = scan_lean4_trust_surface(bad_src)
            all_codes = [x["code"] for x in sc["hard_trust_violations"] + sc["compiler_trust_escapes"]]
            self.assertIn(exp_code, all_codes, msg=f"missed {exp_code} on {bad_src!r}")

        # Verify Unicode identifier boundary & literal preservation (R2-H1, R2-L5)
        self.assertNotEqual(_normalize_lean_tokens("αβ"), _normalize_lean_tokens("α β"))
        self.assertNotEqual(
            _normalize_lean_tokens('decode "hard_target" = 4'),
            _normalize_lean_tokens('decode "easy" = 4'),
        )
        self.assertNotEqual(_normalize_lean_tokens("cval 'a'"), _normalize_lean_tokens("cval 'b'"))
        self.assertNotEqual(_normalize_lean_tokens('r#"hard"#'), _normalize_lean_tokens('r#"easy"#'))
        self.assertNotEqual(_normalize_lean_tokens('s!"hard {n}"'), _normalize_lean_tokens('s!"easy {n}"'))

        # Verify R2-M2 (`import Lean`, `throwErrorAt` interpolation), R2-L5 (Greek uppercase confusable),
        # and whitespace-separated `<ident>! "..."`, `run_cmd`, and `attribute [extern]`
        for meta_bad, exp_code in (
            ("import Lean\n", "LEAN4_META_IMPORT"),
            ('def f (stx : Nat) := throwErrorAt stx "{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ('def f (stx : Nat) := logInfoAt stx "{(sorry : Nat)}"\n', "LEAN4_META_ELAB_ESCAPE"),
            ('def f : String := s! "{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ('def f : IO Unit := println! "{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ('run_cmd IO.println ("sorry" ++ "Ax")\n', "LEAN4_META_INITIALIZER"),
            ('attribute [extern "evil"] def badExt : Nat := 0\n', "LEAN4_ATTR_TRUST_ESCAPE"),
            ("def bad\u0391 : Nat := 0\n", "UNICODE_CONFUSABLE_CHAR"),
        ):
            sc_m = scan_lean4_trust_surface(meta_bad)
            all_codes = [x["code"] for x in sc_m["hard_trust_violations"] + sc_m["compiler_trust_escapes"]]
            self.assertIn(exp_code, all_codes, msg=f"missed {exp_code} on {meta_bad!r}")

    def test_cross_file_zero_ast_dup_def_and_zero_bare_assert(self) -> None:
        """Verify R2-L5 zero cross-file top-level AST_DUP_DEF and zero bare asserts across track scripts."""
        seen_top_defs: dict[str, str] = {}
        for fname in (
            "s191_pure_q_oracles.py",
            "spec_proof_referee.py",
            "s191_verify_all.py",
            "test_s191_exact.py",
        ):
            src, _ = read_regular_utf8_nofollow(TRACK_DIR / fname)
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=f"bare assert in {fname}")
            for node in tree.body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    self.assertNotIn(
                        node.name,
                        seen_top_defs,
                        msg=f"cross-file duplicate def {node.name} in {fname} and {seen_top_defs.get(node.name)}",
                    )
                    seen_top_defs[node.name] = fname

    def test_strict_io_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_crlf = Path(td) / "crlf.txt"
            p_crlf.write_bytes(b"hello\r\nworld\r\n")
            with self.assertRaises(RefereeError) as ctx_crlf:
                read_regular_utf8_nofollow(p_crlf)
            self.assertEqual(ctx_crlf.exception.code, "CRLF_FORBIDDEN")

            p_float = Path(td) / "flt.json"
            p_float.write_bytes(b'{"x": 1.25}\n')
            with self.assertRaises(RefereeError) as ctx_flt:
                parse_strict_json_nofollow(p_float, allow_float=False)
            self.assertEqual(ctx_flt.exception.code, "JSON_FLOAT_FORBIDDEN")

            p_nan = Path(td) / "nan.json"
            p_nan.write_bytes(b'{"x": NaN}\n')
            with self.assertRaises(RefereeError) as ctx_nan:
                parse_strict_json_nofollow(p_nan, allow_float=True)
            self.assertEqual(ctx_nan.exception.code, "JSON_CONSTANT_FORBIDDEN")

            p_missing = Path(td) / "missing_dir"
            p_missing.mkdir()
            res_missing = audit_solve_directory(p_missing)
            self.assertFalse(res_missing["passed"])

            # R2-L1 & R3-L1: Relative path inside symlinked CWD/PWD must reject ancestor symlink,
            # while absent or stale/mismatched $PWD cleanly falls back to physical os.getcwd().
            real_root = Path(td) / "real_root"
            solve_sub = real_root / "solve"
            solve_sub.mkdir(parents=True)
            sym_root = Path(td) / "sym_root"
            sym_root.symlink_to(real_root)
            orig_cwd = os.getcwd()
            orig_pwd = os.environ.get("PWD")
            try:
                os.chdir(sym_root)
                os.environ["PWD"] = str(sym_root)
                res_rel_sym = audit_solve_directory(Path("solve"))
                self.assertFalse(res_rel_sym["passed"])
                self.assertEqual(res_rel_sym["findings"][0]["code"], "SYMLINK_FORBIDDEN")

                # R3-L1: Clean relative solve with absent $PWD and stale $PWD falls back cleanly to os.getcwd()
                spec_ok = "import Init\n#check (show Prop from 1 + 1 = 2)\n"
                proof_ok = "import Spec\ntheorem result : 1 + 1 = 2 := rfl\n#print axioms result\n"
                meta_ok = json.dumps(
                    {
                        "slug": "pwd-fallback",
                        "main_theorem_name": "result",
                        "lean_signature": "theorem result : 1 + 1 = 2",
                        "driver_model": "model-a",
                        "referee_model": "model-b",
                        "axioms": [],
                    },
                    sort_keys=True,
                ) + "\n"
                ver_ok = "\n".join(
                    [
                        "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                        "| --- | --- | --- |",
                        "| One plus one equals two in natural numbers. | In natural number arithmetic, one plus one equals two by reflexivity. | model-b · PASS · Exact match. |",
                        f"Spec.lean SHA256 {hashlib.sha256(spec_ok.encode('utf-8')).hexdigest()}",
                        f"Proof.lean SHA256 {hashlib.sha256(proof_ok.encode('utf-8')).hexdigest()}",
                        "",
                    ]
                )
                for fn, txt in (
                    ("Spec.lean", spec_ok),
                    ("Proof.lean", proof_ok),
                    ("meta.json", meta_ok),
                    ("verification.txt", ver_ok),
                ):
                    with (solve_sub / fn).open("w", encoding="utf-8", newline="\n") as fh:
                        fh.write(txt)

                os.chdir(real_root)
                os.environ.pop("PWD", None)
                res_pwd_absent = audit_solve_directory(Path("solve"))
                self.assertTrue(res_pwd_absent["passed"], msg=str(res_pwd_absent["findings"]))

                os.environ["PWD"] = str(Path(td) / "nonexistent_stale_pwd")
                res_pwd_missing = audit_solve_directory(Path("solve"))
                self.assertTrue(res_pwd_missing["passed"], msg=str(res_pwd_missing["findings"]))

                os.environ["PWD"] = str(td)  # valid dir, but mismatched inode from real_root
                res_pwd_mismatch = audit_solve_directory(Path("solve"))
                self.assertTrue(res_pwd_mismatch["passed"], msg=str(res_pwd_mismatch["findings"]))

                # Symlinked leaf solve under absent $PWD still fails closed
                sym_solve = real_root / "sym_solve"
                sym_solve.symlink_to(solve_sub)
                os.environ.pop("PWD", None)
                res_rel_leaf_sym = audit_solve_directory(Path("sym_solve"))
                self.assertFalse(res_rel_leaf_sym["passed"])
                self.assertEqual(res_rel_leaf_sym["findings"][0]["code"], "SYMLINK_FORBIDDEN")
            finally:
                os.chdir(orig_cwd)
                if orig_pwd is None:
                    os.environ.pop("PWD", None)
                else:
                    os.environ["PWD"] = orig_pwd

            # R3-L2: Direct unit test rejecting mid-file `import` hoisting in `_split_top_level_imports_for_kernel`
            with self.assertRaises(RefereeError) as ctx_mid:
                _split_top_level_imports_for_kernel("import Init\ndef helper : Nat := 1\nimport Std\n")
            self.assertEqual(ctx_mid.exception.code, "MID_FILE_IMPORT_FORBIDDEN")

    def test_companion_lean_and_end_to_end_determinism(self) -> None:
        has_lean = shutil.which("lean") is not None
        comp = check_companion_lean(run_live_compiler=has_lean)
        self.assertTrue(comp["static_pure_init_clean"])
        self.assertEqual(comp["print_axioms_count"], comp["theorems_defined"])
        if has_lean:
            self.assertTrue(comp["live_lean_compiled"])
            self.assertEqual(comp["axiom_audited_theorems_verified"], comp["theorems_defined"])
            self.assertEqual(comp["zero_axiom_theorems_verified"], comp["theorems_defined"] - 1)

        # R2-L4: Unconditional static determinism checks independent of lean binary presence
        run_det_static = run_verification(run_live_lean=False)
        self.assertEqual(len(run_det_static["core_deterministic_payload_sha256"]), 64)
        self.assertEqual(len(run_det_static["deterministic_payload_sha256"]), 64)
        self.assertIn("core_deterministic_payload_sha256", run_det_static["deterministic_hash_scope"])

        verdict_path = TRACK_DIR / "STAGE1_VERDICT.json"
        if verdict_path.is_file():
            data = parse_strict_json_nofollow(verdict_path, allow_float=False)
            self.assertEqual(data["kill_gates"]["KG-S191-1"]["verdict"], "PASS")
            self.assertEqual(data["kill_gates"]["KG-S191-2"]["verdict"], "PASS")
            self.assertEqual(data["kill_gates"]["KG-S191-3"]["verdict"], "PASS")
            self.assertEqual(run_det_static["kill_gates"]["KG-S191-1"], data["kill_gates"]["KG-S191-1"])
            self.assertEqual(run_det_static["kill_gates"]["KG-S191-3"], data["kill_gates"]["KG-S191-3"])
            self.assertEqual(run_det_static["prereg_errata"], data["prereg_errata"])
            self.assertEqual(run_det_static["deterministic_hash_scope"], data["deterministic_hash_scope"])
            for fname, expected_sha in data.get("artifact_sha256s", {}).items():
                if fname == "STAGE1_VERDICT.json":
                    continue
                _, actual_sha = read_regular_utf8_nofollow(TRACK_DIR / fname)
                self.assertEqual(actual_sha, expected_sha, msg=f"sha mismatch for {fname}")

            if has_lean:
                run_det_live = run_verification(run_live_lean=True)
                self.assertEqual(
                    run_det_live["core_deterministic_payload_sha256"],
                    data["core_deterministic_payload_sha256"],
                )


    def test_r4_strict_implicit_binders_and_mid_file_import(self) -> None:
        """Verify R3-M1 (4 strict-implicit vacuity forms) and R3-L2 (mid-file import) static & live."""
        has_lean = shutil.which("lean") is not None
        verify_py = "print('ok')\n"
        verify_sha = hashlib.sha256(verify_py.encode("utf-8")).hexdigest()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for idx, (mode_tag, bnd) in enumerate(
                (
                    ("legacy_unicode", "\u2983_ : False\u2984"),
                    ("legacy_ascii", "{{_ : False}}"),
                    ("strict_unicode", "\u2983_ : False\u2984"),
                    ("strict_ascii", "{{_ : False}}"),
                )
            ):
                d = root / f"case_{mode_tag}_{idx}"
                d.mkdir(parents=True)
                is_strict = mode_tag.startswith("strict_")
                if is_strict:
                    spec_txt = f"import Init\n#check (show Prop from ∀ {bnd}, 1 = 2)\n"
                    proof_txt = f"import Spec\ntheorem result : ∀ {bnd}, 1 = 2 := by contradiction\n#print axioms result\n"
                    sig_line = f"theorem result : ∀ {bnd}, 1 = 2"
                    spec_sha_line = f"Spec.lean SHA256 {hashlib.sha256(spec_txt.encode('utf-8')).hexdigest()}"
                else:
                    spec_txt = ""
                    proof_txt = f"import Init\ntheorem result {bnd} : 1 = 2 := by contradiction\n#print axioms result\n"
                    sig_line = f"theorem result {bnd} : 1 = 2"
                    spec_sha_line = ""

                meta_txt = json.dumps(
                    {
                        "slug": mode_tag,
                        "main_theorem_name": "result",
                        "lean_signature": sig_line,
                        "driver_model": "model-a",
                        "referee_model": "model-b",
                        "axioms": [],
                    },
                    sort_keys=True,
                ) + "\n"
                ver_lines = [
                    "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                    "| --- | --- | --- |",
                    "| One equals two under absurd strict-implicit assumption. | Under strict-implicit False assumption, one equals two holds vacuously. | model-b · PASS · Exact match. |",
                ]
                if spec_sha_line:
                    ver_lines.append(spec_sha_line)
                ver_lines.append(f"Proof.lean SHA256 {hashlib.sha256(proof_txt.encode('utf-8')).hexdigest()}")
                ver_lines.append(f"verify.py SHA256 {verify_sha}")
                ver_lines.append("")

                files = {
                    "Proof.lean": proof_txt,
                    "verify.py": verify_py,
                    "meta.json": meta_txt,
                    "verification.txt": "\n".join(ver_lines),
                }
                if is_strict:
                    files["Spec.lean"] = spec_txt
                for fn, content in files.items():
                    with (d / fn).open("w", encoding="utf-8", newline="\n") as fh:
                        fh.write(content)

                res_stat = audit_solve_directory(
                    d,
                    require_spec_split=is_strict,
                    require_blind_referee=is_strict,
                    run_live_lean=False,
                )
                self.assertFalse(res_stat["passed"], msg=f"static missed {mode_tag}: {res_stat}")
                self.assertIn("VACUOUS_HYPOTHESIS", [f["code"] for f in res_stat["findings"]])
                if has_lean:
                    res_live = audit_solve_directory(
                        d,
                        require_spec_split=is_strict,
                        require_blind_referee=is_strict,
                        run_live_lean=True,
                    )
                    self.assertFalse(res_live["passed"], msg=f"live missed {mode_tag}: {res_live}")
                    self.assertIn("VACUOUS_HYPOTHESIS", [f["code"] for f in res_live["findings"]])

            # R3-L2: Mid-file import in Proof.lean must fail both statically and under live Lean
            d_mid = root / "mid_imp"
            d_mid.mkdir(parents=True)
            spec_m = "import Init\n#check (show Prop from 1 + 1 = 2)\n"
            proof_m = "import Spec\ndef helper : Nat := 1\nimport Init\ntheorem result : 1 + 1 = 2 := rfl\n#print axioms result\n"
            meta_m = json.dumps(
                {
                    "slug": "mid-imp",
                    "main_theorem_name": "result",
                    "lean_signature": "theorem result : 1 + 1 = 2",
                    "driver_model": "model-a",
                    "referee_model": "model-b",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            ver_m = "\n".join(
                [
                    "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                    "| --- | --- | --- |",
                    "| One plus one equals two in natural numbers. | In natural number arithmetic, one plus one equals two by reflexivity. | model-b · PASS · Exact match. |",
                    f"Spec.lean SHA256 {hashlib.sha256(spec_m.encode('utf-8')).hexdigest()}",
                    f"Proof.lean SHA256 {hashlib.sha256(proof_m.encode('utf-8')).hexdigest()}",
                    f"verify.py SHA256 {verify_sha}",
                    "",
                ]
            )
            for fn, content in (
                ("Spec.lean", spec_m),
                ("Proof.lean", proof_m),
                ("verify.py", verify_py),
                ("meta.json", meta_m),
                ("verification.txt", ver_m),
            ):
                with (d_mid / fn).open("w", encoding="utf-8", newline="\n") as fh:
                    fh.write(content)
            r_mid_stat = audit_solve_directory(d_mid, run_live_lean=False)
            self.assertFalse(r_mid_stat["passed"])
            self.assertIn("MID_FILE_IMPORT_FORBIDDEN", [f["code"] for f in r_mid_stat["findings"]])
            if has_lean:
                r_mid_live = audit_solve_directory(d_mid, run_live_lean=True)
                self.assertFalse(r_mid_live["passed"])
                self.assertIn("MID_FILE_IMPORT_FORBIDDEN", [f["code"] for f in r_mid_live["findings"]])

    def test_r5_unbracketed_named_pi_and_local_binding_vacuity(self) -> None:
        """Verify R4-M1 (unbracketed ∀/named-Pi) & R4-M2 (let/have/suffices) static & live Lean."""
        has_lean = shutil.which("lean") is not None
        verify_py = "print('ok')\n"
        verify_sha = hashlib.sha256(verify_py.encode("utf-8")).hexdigest()

        def run_case(root: Path, name: str, prop_txt: str, prf_rhs: str, *, is_strict: bool, live: bool) -> dict[str, object]:
            d = root / name
            d.mkdir(parents=True)
            if is_strict:
                spec_txt = f"import Init\n#check (show Prop from {prop_txt})\n"
                proof_txt = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
                spec_sha_line = f"Spec.lean SHA256 {hashlib.sha256(spec_txt.encode('utf-8')).hexdigest()}"
            else:
                spec_txt = ""
                proof_txt = f"import Init\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
                spec_sha_line = ""
            meta_txt = json.dumps(
                {
                    "slug": name,
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-a",
                    "referee_model": "model-b",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            ver_lines = [
                "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                "| --- | --- | --- |",
                "| Statement under local binder or proposition formulation in natural arithmetic. | Formalized proposition using explicit Lean 4 binder and local binding forms. | model-b · PASS · Exact match. |",
            ]
            if spec_sha_line:
                ver_lines.append(spec_sha_line)
            ver_lines.append(f"Proof.lean SHA256 {hashlib.sha256(proof_txt.encode('utf-8')).hexdigest()}")
            ver_lines.append(f"verify.py SHA256 {verify_sha}")
            ver_lines.append("")
            files = {
                "Proof.lean": proof_txt,
                "verify.py": verify_py,
                "meta.json": meta_txt,
                "verification.txt": "\n".join(ver_lines),
            }
            if is_strict:
                files["Spec.lean"] = spec_txt
            for fn, content in files.items():
                with (d / fn).open("w", encoding="utf-8", newline="\n") as fh:
                    fh.write(content)
            return audit_solve_directory(
                d,
                require_spec_split=is_strict,
                require_blind_referee=is_strict,
                run_live_lean=live,
            )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            must_fail = (
                ("m1_bare_forall", "∀ _ : False, 1 = 2", "fun h => False.elim h", True, True),
                ("m1_bare_forall_ascii", "forall _ : False, 1 = 2", "fun h => False.elim h", True, True),
                ("m1_bare_forall_h", "∀ h : False, h = h → 1 = 2", "fun h _ => False.elim h", True, True),
                ("m1_bare_forall_ab", "∀ a b : False, 1 = 2", "fun a _ => False.elim a", True, True),
                ("m1_bare_forall_eq", "∀ h : 0 = 1, 1 = 2", "fun h => False.elim (Nat.zero_ne_one h)", True, True),
                ("m1_named_pi_h", "(h : False) → 1 = 2", "fun h => False.elim h", True, True),
                ("m1_named_pi_ab", "(a b : False) → 1 = 2", "fun a _ => False.elim a", True, True),
                ("m1_named_pi_si_uni", "\u2983_ : False\u2984 → 1 = 2", "fun h => False.elim h", True, True),
                ("m1_named_pi_si_asc", "{{_ : False}} → 1 = 2", "fun h => False.elim h", True, True),
                ("m1_named_pi_imp", "{_ : False} → 1 = 2", "by intro h; exact False.elim h", True, True),
                ("m1_named_pi_tc", "[h : False] → 1 = 2", "by intro h; exact False.elim h", True, False),
                ("m1_named_pi_eq", "(h : 0 = 1) → 1 = 2", "fun h => False.elim (Nat.zero_ne_one h)", True, True),
                ("m1_leg_bare", "∀ _ : False, 1 = 2", "fun h => False.elim h", False, True),
                ("m1_leg_pi", "(h : False) → 1 = 2", "fun h => False.elim h", False, True),
                ("m2_let_si", "let _ := 1; ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True, True),
                ("m2_let_paren", "let _ := 1; ∀ (_ : False), 1 = 2", "fun h => False.elim h", True, True),
                ("m2_let_arrow", "let _ := 1; False → 1 = 2", "fun h => False.elim h", True, True),
                ("m2_have_si", "have _ : True := trivial; ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True, True),
                ("m2_let_nl", "let _ := 1\n  ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True, True),
                ("m2_have_nl", "have _ : True := trivial\n  False → 1 = 2", "fun h => False.elim h", True, True),
                ("m2_suffices_si", "suffices _ : True from (∀ \u2983_ : False\u2984, 1 = 2); trivial", "fun h => False.elim h", True, True),
                ("m2_have_false_live", "∀ h : False, have _ : False := h; 1 = 2", "fun h => False.elim h", True, True),
                ("m2_have_false_stat", "have _ : False := dummy; 1 = 2", "by contradiction", True, False),
                ("m2_leg_let", "let _ := 1; False → 1 = 2", "fun h => False.elim h", False, True),
            )
            for tag, prop_txt, prf_rhs, is_strict, can_live in must_fail:
                r_stat = run_case(root, f"fail_stat_{tag}", prop_txt, prf_rhs, is_strict=is_strict, live=False)
                self.assertFalse(r_stat["passed"], msg=f"static missed {tag}: {r_stat}")
                self.assertIn("VACUOUS_HYPOTHESIS", [f["code"] for f in r_stat["findings"]], msg=tag)
                if has_lean and can_live:
                    r_live = run_case(root, f"fail_live_{tag}", prop_txt, prf_rhs, is_strict=is_strict, live=True)
                    self.assertFalse(r_live["passed"], msg=f"live missed {tag}: {r_live}")
                    self.assertIn("VACUOUS_HYPOTHESIS", [f["code"] for f in r_live["findings"]], msg=tag)

            for bad_prop in (
                "have _ : False := dummy; 1 = 2",
                "let _ : False := dummy; 1 = 2",
                "suffices _ : False from 1 = 2; dummy",
                "(h1 : x = 1) → (h2 : x = 2) → 1 = 2",
            ):
                with self.assertRaises(RefereeError) as ctx_vac:
                    check_proposition_not_vacuous(bad_prop, context="unit_probe")
                self.assertEqual(ctx_vac.exception.code, "VACUOUS_HYPOTHESIS", msg=bad_prop)

            must_pass = (
                ("pos_bare_forall_nat", "∀ n : Nat, n = n", "fun _ => rfl", True),
                ("pos_named_pi_nat", "(n : Nat) → n = n", "fun _ => rfl", True),
                ("pos_implicit_pi_nat", "{n : Nat} → n = n", "fun {_} => rfl", True),
                ("pos_strict_pi_nat", "\u2983n : Nat\u2984 → n = n", "fun \u2983_\u2984 => rfl", True),
                ("pos_pi_prop_var", "(P : Prop) → P → P", "fun _ h => h", True),
                ("pos_forall_shadow_false_var", "∀ (False : Prop), False = False", "fun _ => rfl", True),
                ("pos_neg_eq_hyp", "(h : 0 = 1 → False) → 1 = 1", "fun _ => rfl", True),
                ("pos_neg_eq_hyp_ascribed", "((0 = 1 → False : Prop)) → 1 = 1", "fun _ => rfl", True),
                ("pos_leg_pi_nat", "(n : Nat) → n = n", "fun _ => rfl", False),
            )
            for tag, prop_txt, prf_rhs, is_strict in must_pass:
                r_stat = run_case(root, f"ok_stat_{tag}", prop_txt, prf_rhs, is_strict=is_strict, live=False)
                self.assertTrue(r_stat["passed"], msg=f"static false positive {tag}: {r_stat}")
                if has_lean:
                    r_live = run_case(root, f"ok_live_{tag}", prop_txt, prf_rhs, is_strict=is_strict, live=True)
                    self.assertTrue(r_live["passed"], msg=f"live false positive {tag}: {r_live}")

    def test_r6_ascription_show_binder_local_and_signature_wrapper_ban(self) -> None:
        """Verify R5-M1, R5-M2, and R6 signature wrapper ban static & live Lean 4.36.0."""
        has_lean = shutil.which("lean") is not None
        verify_py = "print('ok')\n"
        verify_sha = hashlib.sha256(verify_py.encode("utf-8")).hexdigest()

        self.assertEqual(_unwrap_named_pi_or_ascription("((False : Prop))"), "False")
        self.assertEqual(_unwrap_named_pi_or_ascription("(False : Prop)"), "False")
        self.assertEqual(_unwrap_named_pi_or_ascription("(P : Prop)"), "Prop")
        self.assertEqual(_normalize_prop_expr("(let _ := 1; (False : Prop))")[0], "False")

        def run_r6_case(
            root: Path,
            name: str,
            prop_txt: str,
            prf_rhs: str,
            *,
            pre_binders: str = "",
            is_strict: bool = True,
            live: bool = False,
        ) -> dict[str, object]:
            d = root / name
            d.mkdir(parents=True)
            b_part = f" {pre_binders}" if pre_binders else ""
            if is_strict:
                spec_txt = f"import Init\n#check (show Prop from {prop_txt})\n"
                proof_txt = f"import Spec\ntheorem result{b_part} : {prop_txt} := {prf_rhs}\n#print axioms result\n"
                spec_sha_line = f"Spec.lean SHA256 {hashlib.sha256(spec_txt.encode('utf-8')).hexdigest()}"
            else:
                spec_txt = ""
                proof_txt = f"import Init\ntheorem result{b_part} : {prop_txt} := {prf_rhs}\n#print axioms result\n"
                spec_sha_line = ""
            meta_txt = json.dumps(
                {
                    "slug": name,
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result{b_part} : {prop_txt}",
                    "driver_model": "model-a",
                    "referee_model": "model-b",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            ver_lines = [
                "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                "| --- | --- | --- |",
                "| Proposition with type ascription, show wrapper, or local wrapper in signature. | Formalized Lean proposition testing R5-M1, R5-M2, and R6 signature wrapper checks. | model-b · PASS · Exact match. |",
            ]
            if spec_sha_line:
                ver_lines.append(spec_sha_line)
            ver_lines.append(f"Proof.lean SHA256 {hashlib.sha256(proof_txt.encode('utf-8')).hexdigest()}")
            ver_lines.append(f"verify.py SHA256 {verify_sha}")
            ver_lines.append("")
            files = {
                "Proof.lean": proof_txt,
                "verify.py": verify_py,
                "meta.json": meta_txt,
                "verification.txt": "\n".join(ver_lines),
            }
            if is_strict:
                files["Spec.lean"] = spec_txt
            for fn, content in files.items():
                with (d / fn).open("w", encoding="utf-8", newline="\n") as fh:
                    fh.write(content)
            return audit_solve_directory(
                d,
                require_spec_split=is_strict,
                require_blind_referee=is_strict,
                run_live_lean=live,
            )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            must_fail = (
                ("r5m1_forall_bare_asc", "∀ _ : (False : Prop), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_forall_paren_asc", "∀ (_ : (False : Prop)), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_forall_sort0", "∀ _ : (False : Sort 0), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_named_pi_asc", "(h : (False : Prop)) → 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_dbl_paren_false", "((False : Prop)) → 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_dbl_paren_sort0", "((False : Sort 0)) → 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_dbl_paren_empty", "((Empty : Type)) → 1 = 2", "fun h => Empty.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_show_arrow", "(show Prop from False → 1 = 2)", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_show_forall", "(show Prop from ∀ _ : False, 1 = 2)", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m1_show_true", "(show Prop from True)", "trivial", "", True, "TRIVIAL_PROP_TRUE"),
                ("r5m1_leg_asc_false", "1 = 2", "False.elim h", "(h : (False : Prop))", False, "VACUOUS_HYPOTHESIS"),
                ("r5m1_leg_asc_0_eq_1", "1 = 2", "False.elim (Nat.zero_ne_one h)", "(h : (0 = 1 : Prop))", False, "VACUOUS_HYPOTHESIS"),
                ("r5m1_leg_show_false", "1 = 2", "False.elim h", "(h : (show Prop from False))", False, "VACUOUS_HYPOTHESIS"),
                ("r5m2_forall_paren_let", "∀ (_ : (let _ := 1; False)), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m2_forall_bare_let", "∀ _ : let _ := 1; False, 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m2_forall_have", "∀ (_ : (have _ : True := trivial; False)), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m2_forall_suffices", "∀ (_ : (suffices _ : True from False; trivial)), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m2_composed_let_asc", "∀ _ : (let _ := 1; (False : Prop)), 1 = 2", "fun h => False.elim h", "", True, "VACUOUS_HYPOTHESIS"),
                ("r5m2_let_true", "let _ := 1; True", "trivial", "", True, "TRIVIAL_PROP_TRUE"),
                ("r5m2_have_true", "have _ : True := trivial; True", "trivial", "", True, "TRIVIAL_PROP_TRUE"),
                ("r5m2_suffices_true", "suffices _ : True from True; trivial", "trivial", "", True, "TRIVIAL_PROP_TRUE"),
                ("r5m2_leg_binder_let", "1 = 2", "False.elim h", "(h : (let _ := 1; False))", False, "VACUOUS_HYPOTHESIS"),
                ("r6_let_alias_false", "let P := False; P → 1 = 2", "fun h => False.elim h", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_by_exact_false_arr", "(by exact False) → 1 = 2", "fun h => False.elim h", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_forall_by_exact_false", "∀ _ : (by exact False), 1 = 2", "fun h => False.elim h", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_by_exact_true", "(by exact True)", "trivial", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_show_nonvac", "(show Prop from 1 = 1)", "rfl", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_have_nonvac", "have _ : True := trivial; ∀ n : Nat, n = n", "fun _ => rfl", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_suffices_nonvac", "suffices _ : True from (∀ n : Nat, n = n); trivial", "fun _ => rfl", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_let_nonvac", "let _ := 1; ∀ n : Nat, n = n", "fun _ => rfl", "", True, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_leg_pre_let", "1 = 1", "rfl", "(h : (let _ := 1; Nat))", False, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
                ("r6_leg_pre_by", "1 = 1", "rfl", "(h : (by exact Nat))", False, "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN"),
            )
            for tag, prop_txt, prf_rhs, pre_b, is_strict, exp_code in must_fail:
                r_stat = run_r6_case(root, f"stat_{tag}", prop_txt, prf_rhs, pre_binders=pre_b, is_strict=is_strict, live=False)
                self.assertFalse(r_stat["passed"], msg=f"static missed {tag}: {r_stat}")
                self.assertIn(exp_code, [f["code"] for f in r_stat["findings"]], msg=f"{tag}: {r_stat['findings']}")
                if has_lean:
                    r_live = run_r6_case(root, f"live_{tag}", prop_txt, prf_rhs, pre_binders=pre_b, is_strict=is_strict, live=True)
                    self.assertFalse(r_live["passed"], msg=f"live missed {tag}: {r_live}")
                    self.assertIn(exp_code, [f["code"] for f in r_live["findings"]], msg=f"{tag}: {r_live['findings']}")

            # Positive dependent-proof-argument `(by decide)` control (matches spectral-rank-bounds style)
            spec_dep = "\n".join(
                [
                    "import Init",
                    "def pickTwo (n : Nat) (_h : 2 ≤ n) : Nat := n",
                    "#check (show Prop from pickTwo 5 (by decide) = 5)",
                    "",
                ]
            )
            proof_dep = "\n".join(
                [
                    "import Spec",
                    "theorem result : pickTwo 5 (by decide) = 5 := rfl",
                    "#print axioms result",
                    "",
                ]
            )
            d_dep = root / "pos_dep_by_decide"
            d_dep.mkdir(parents=True)
            ver_dep = "\n".join(
                [
                    "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
                    "| --- | --- | --- |",
                    "| Dependent helper pickTwo evaluated at five equals five. | For natural number five with decidable bound witness, pickTwo returns five. | model-b · PASS · Exact match. |",
                    f"Spec.lean SHA256 {hashlib.sha256(spec_dep.encode('utf-8')).hexdigest()}",
                    f"Proof.lean SHA256 {hashlib.sha256(proof_dep.encode('utf-8')).hexdigest()}",
                    f"verify.py SHA256 {verify_sha}",
                    "",
                ]
            )
            meta_dep = json.dumps(
                {
                    "slug": "pos-dep-by-decide",
                    "main_theorem_name": "result",
                    "lean_signature": "theorem result : pickTwo 5 (by decide) = 5",
                    "driver_model": "model-a",
                    "referee_model": "model-b",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            for fn, content in (
                ("Spec.lean", spec_dep),
                ("Proof.lean", proof_dep),
                ("verify.py", verify_py),
                ("meta.json", meta_dep),
                ("verification.txt", ver_dep),
            ):
                with (d_dep / fn).open("w", encoding="utf-8", newline="\n") as fh:
                    fh.write(content)
            r_dep_stat = audit_solve_directory(d_dep, run_live_lean=False)
            self.assertTrue(r_dep_stat["passed"], msg=str(r_dep_stat["findings"]))
            if has_lean:
                r_dep_live = audit_solve_directory(d_dep, run_live_lean=True)
                self.assertTrue(r_dep_live["passed"], msg=str(r_dep_live["findings"]))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS191ExactOraclesAndReferee)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    sys.exit(0 if result.wasSuccessful() else 1)
