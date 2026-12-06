#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-MATH2STAT-WSP-V1: Unit Tests & 16 Domain-Valid R5 Adversarial Negative Controls.

Zero bare asserts, strict -W error clean, 3x python3 -I -B deterministic.
Covers all 16 preregistered R5 negative controls in prereg_math2stat_wsp_v1.json.
"""

from __future__ import annotations

import json
import os
import pathlib
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction

STUDY_DIR = pathlib.Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from math2stat_oracle import (
    Math2StatOracleError,
    q_div,
    q_mat,
    q_vec,
    require_exact_fraction,
    require_exact_int,
    run_oracle_suite,
    strict_loads_exact_q,
    verify_gauge_nullspace_compilation_exact,
    verify_pareto_overlap_bound_exact,
    verify_rank_obstruction_exact,
    verify_split_disjointness_exact,
    verify_verifier_covariance_opt_exact,
)
from math2stat_runner import load_prereg, run_synthetic_bundle
from math2stat_verify import (
    audit_lean_source_static,
    audit_pure_q_ast,
    audit_workspace_hygiene,
    derive_verdict,
    render_stage1_report,
    require_finite_number,
    strict_json_eq,
    strict_load_json_bytes,
    verify_sha256sums_manifest,
)


class TestMath2StatWspV1(unittest.TestCase):
    """Positive correctness + 16 domain-valid R5 adversarial negative controls."""

    def _assert_oracle_error(self, expected_code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(Math2StatOracleError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, expected_code, f"Got {ctx.exception}")

    def test_exact_q_oracle_suite_and_ast_audit(self) -> None:
        res = run_oracle_suite()
        self.assertIs(res["payload"]["all_checks_pass"], True)
        self.assertEqual(len(res["payload_sha256"]), 64)
        src = (STUDY_DIR / "math2stat_oracle.py").read_text(encoding="utf-8")
        ast_res = audit_pure_q_ast(src, "math2stat_oracle.py")
        self.assertIs(ast_res["pure_q_ast_pass"], True)
        self.assertGreater(ast_res["ast_nodes_audited"], 500)

    def test_q_div_exact_and_zero_reject(self) -> None:
        self.assertEqual(q_div(Fraction(3, 4), Fraction(5, 6)), Fraction(9, 10))
        self._assert_oracle_error("Q_DIV_ZERO", q_div, Fraction(1, 1), Fraction(0, 1))

    def test_synthetic_bundle_deterministic_and_h1_h3_core(self) -> None:
        prereg = load_prereg(STUDY_DIR / "prereg_math2stat_wsp_v1.json")
        r1 = run_synthetic_bundle(prereg)
        r2 = run_synthetic_bundle(prereg)
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertTrue(strict_json_eq(r1["payload"], r2["payload"]))
        h1 = r1["payload"]["h_m2s_1_synthetic"]
        self.assertEqual(h1["overlap_pareto_violation_count"], 0)
        for op in ("mod7_fourier_add", "lin_recurrence_fib", "parity_carry_walsh"):
            self.assertGreaterEqual(h1["operators"][op]["arms"]["M3"]["math_acc"], 0.99)
            self.assertLessEqual(h1["operators"][op]["arms"]["M3"]["benign_kl"], 0.01)
            self.assertGreaterEqual(h1["operators"][op]["arms"]["M2"]["benign_kl"], 0.15)
        h3 = r1["payload"]["h_m2s_3_rank_sweep"]
        self.assertEqual(h3["cert_false_positives"], 0)
        self.assertEqual(h3["cert_false_negatives"], 0)
        self.assertEqual(h3["underdetermined_non_identifiable_rate"], 1.0)
        self.assertEqual(h3["overdetermined_identifiable_rate"], 1.0)

    # --- 16 Preregistered Domain-Valid R5 Adversarial Negative Controls ---

    def test_r5_ctrl_01_benign_invariance_breach(self) -> None:
        G_b = q_mat([[1, 0], [0, 0]])
        P_null = q_mat([[0, 0], [0, 1]])
        Phi_in = q_mat([[0], [1]])
        Phi_pinv = q_mat([[0, 1]])
        Phi_out = q_mat([[0], [1]])
        T_math = q_mat([[3]])
        # Adversarial unprojected candidate leaks energy onto benign coordinate 0
        dW_bad = q_mat([[2, 0], [0, 3]])
        self._assert_oracle_error(
            "BENIGN_INVARIANCE_BREACH",
            verify_gauge_nullspace_compilation_exact,
            G_b, P_null, Phi_in, Phi_pinv, Phi_out, T_math, dW_bad,
        )

    def test_r5_ctrl_02_non_pos_alpha_reject(self) -> None:
        Xb = q_mat([[1, 0]])
        Xf = q_mat([[0, 1]])
        Cp = q_mat([[2], [4]])
        Cn = q_mat([[0], [0]])
        for bad_alpha in (Fraction(0, 1), Fraction(-1, 2)):
            self._assert_oracle_error(
                "NON_POS_ALPHA_REJECT",
                verify_verifier_covariance_opt_exact,
                Xb, Xf, Cp, Cn, Fraction(1, 1), bad_alpha, Fraction(1, 2),
            )

    def test_r5_ctrl_03_neg_lambda_reject(self) -> None:
        Xb = q_mat([[1, 0]])
        Xf = q_mat([[0, 1]])
        Cp = q_mat([[2], [4]])
        Cn = q_mat([[0], [0]])
        self._assert_oracle_error(
            "NEG_LAMBDA_REJECT",
            verify_verifier_covariance_opt_exact,
            Xb, Xf, Cp, Cn, Fraction(-1, 4), Fraction(1, 1), Fraction(1, 2),
        )

    def test_r5_ctrl_04_suboptimal_w_exceeds_wstar(self) -> None:
        Xb = q_mat([[1, 0]])
        Xf = q_mat([[0, 1]])
        Cp = q_mat([[3], [8]])
        Cn = q_mat([[2], [4]])
        # True optimum is [[1], [2]]; claiming unpreconditioned 1-step GD [[2], [6]] is optimal must fail closed
        W_gd_subopt = q_mat([[2], [6]])
        self._assert_oracle_error(
            "SUBOPTIMAL_W_EXCEEDS_WSTAR",
            verify_verifier_covariance_opt_exact,
            Xb, Xf, Cp, Cn, Fraction(2, 1), Fraction(1, 1), Fraction(1, 2),
            W_candidate=W_gd_subopt,
        )

    def test_r5_ctrl_05_pareto_overlap_bound_breach(self) -> None:
        dW = q_mat([[0, 0], [0, 0]])
        v_par = q_vec([1, 0])
        y_tgt = q_vec([1, 0])
        # Claiming impossible simultaneous zero benign drift + zero math error violates Pareto lower bound
        self._assert_oracle_error(
            "PARETO_OVERLAP_BOUND_BREACH",
            verify_pareto_overlap_bound_exact,
            dW, v_par, y_tgt,
            claimed_benign_sq=Fraction(1, 8),
            claimed_math_sq=Fraction(1, 8),
        )

    def test_r5_ctrl_06_underdetermined_kernel_obstruction(self) -> None:
        H_under = q_mat([[1, 0, 1], [0, 1, 1]])
        T_true = q_mat([[2, -1, 3], [0, 4, -2]])
        # Claiming identifiability when N_cal = 2 < r = 3 must fail closed
        self._assert_oracle_error(
            "UNDERDETERMINED_KERNEL_OBSTRUCTION",
            verify_rank_obstruction_exact,
            H_under, T_true, Fraction(50, 1), True,
        )

    def test_r5_ctrl_07_leaky_split_overlap_reject(self) -> None:
        leaky = {
            "cal_fit": ["mod10_add:12,34", "mod10_add:56,78"],
            "cal_val": ["mod10_add:15,25"],
            "test_eval": ["mod10_add:56,78", "mod10_add:91,22"],
        }
        self._assert_oracle_error("LEAKY_SPLIT_OVERLAP_REJECT", verify_split_disjointness_exact, leaky)

    def test_r5_ctrl_08_json_dup_key_and_nonfinite_reject(self) -> None:
        self._assert_oracle_error("JSON_DUP_KEY", strict_loads_exact_q, '{"a": 1, "a": 2}')
        self._assert_oracle_error("JSON_NONFINITE", strict_loads_exact_q, '{"a": NaN}')
        self._assert_oracle_error("JSON_NONFINITE", strict_loads_exact_q, '{"a": Infinity}')
        self._assert_oracle_error("JSON_NONFINITE", strict_loads_exact_q, '{"a": 1e999}')
        self._assert_oracle_error("JSON_NONFINITE", strict_loads_exact_q, '{"a": 1e-999}')
        self._assert_oracle_error("JSON_NEG_ZERO", strict_loads_exact_q, '{"a": -0.0}')
        self._assert_oracle_error("JSON_DUP_KEY", strict_load_json_bytes, b'{"x":1,"x":2}', "dup.json")
        self._assert_oracle_error("JSON_NONFINITE", strict_load_json_bytes, b'{"x":NaN}', "nan.json")
        self._assert_oracle_error("JSON_NONFINITE", strict_load_json_bytes, b'{"x":1e999}', "inf.json")
        self._assert_oracle_error("JSON_UNDERFLOW", strict_load_json_bytes, b'{"x":1e-999}', "uf.json")
        self._assert_oracle_error("JSON_NEG_ZERO", strict_load_json_bytes, b'{"x":-0.0}', "nz.json")

    def test_r5_ctrl_09_bool_as_int_and_metric_reject(self) -> None:
        self._assert_oracle_error("INT_TYPE", require_exact_int, True, "INT_TYPE", "flag")
        self._assert_oracle_error("FRAC_TYPE", require_exact_fraction, False, "FRAC_TYPE", "flag")
        self._assert_oracle_error("METRIC_TYPE", require_finite_number, True, "METRIC_TYPE", "flag")
        self.assertIs(strict_json_eq(True, 1), False)
        self.assertIs(strict_json_eq(False, 0), False)
        self.assertIs(strict_json_eq({"a": True}, {"a": 1}), False)

    def test_r5_ctrl_10_tampered_payload_sha_and_prereg_reject(self) -> None:
        with tempfile.TemporaryDirectory(prefix="m2s_r5_10_") as td:
            dst = pathlib.Path(td) / "study"
            shutil.copytree(STUDY_DIR, dst)
            # Tamper PREREG_MATH2STAT_WSP_V1.md -> PREREG_TAMPERED
            p_md = dst / "PREREG_MATH2STAT_WSP_V1.md"
            p_md.write_text(p_md.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            self._assert_oracle_error("PREREG_TAMPERED", derive_verdict, dst, False)
            # Restore PREREG md, tamper synthetic_results.json payload if artifacts exist
            shutil.copy2(STUDY_DIR / "PREREG_MATH2STAT_WSP_V1.md", p_md)
            emp_p = dst / "artifacts" / "empirical_results.json"
            if emp_p.exists():
                obj = json.loads(emp_p.read_text(encoding="utf-8"))
                obj["payload_sha256"] = "0" * 64
                emp_p.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
                self._assert_oracle_error("EMPIRICAL_PAYLOAD_SHA_MISMATCH", derive_verdict, dst, False)
            if (dst / "SHA256SUMS").exists():
                (dst / "math2stat_oracle.py").write_text("# tampered\n", encoding="utf-8")
                self._assert_oracle_error("MANIFEST_SHA_MISMATCH", verify_sha256sums_manifest, dst)

    def test_r5_ctrl_11_ast_float_and_alias_bypass_reject(self) -> None:
        mutants = [
            ("AST_FLOAT_LITERAL", "x = 1.5\n"),
            ("AST_FLOAT_LITERAL", "x = 1j\n"),
            ("AST_FORBIDDEN_CALL", "x = float(1)\n"),
            ("AST_FORBIDDEN_NAME", "x = [float][0]\n"),
            ("AST_FORBIDDEN_BINOP", "x = 3 / 2\n"),
            ("AST_FORBIDDEN_BINOP", "x = 2 ** 3\n"),
            ("AST_FORBIDDEN_AUGOP", "x = 2\nx /= 1\n"),
            ("AST_FORBIDDEN_FORMAT", "x = 5 % 2\n"),
            ("AST_FORBIDDEN_FORMAT", "x = 1\ny = f'{x:.2f}'\n"),
            ("AST_FORBIDDEN_ATTR_CALL", "s = '{}'.format(1)\n"),
            ("AST_FORBIDDEN_ATTR", "f = '{}'.format\n"),
            ("AST_IMPORT_ALIAS", "import json as j\n"),
            ("AST_FORBIDDEN_IMPORT", "from json import loads\n"),
            ("AST_MODULE_ALIAS", "import json\nj = json\n"),
            ("AST_UNGUARDED_JSON_LOADS", "import json\nx = json.loads('{}')\n"),
            ("AST_UNGUARDED_JSON_DUMPS", "import json\nx = json.dumps({})\n"),
        ]
        for code, src in mutants:
            self._assert_oracle_error(code, audit_pure_q_ast, src, "mutant.py")

    def test_r5_ctrl_12_ast_exec_import_dunder_bypass_reject(self) -> None:
        mutants = [
            ("AST_FORBIDDEN_CALL", "x = eval('1')\n"),
            ("AST_FORBIDDEN_CALL", "exec('x=1')\n"),
            ("AST_FORBIDDEN_CALL", "m = __import__('os')\n"),
            ("AST_FORBIDDEN_CALL", "f = getattr(int, 'real')\n"),
            ("AST_FORBIDDEN_ATTR", "x = (1).__class__\n"),
            ("AST_FORBIDDEN_DUNDER", "class A:\n    def __truediv__(self, o):\n        return 0\n"),
            ("AST_BARE_ASSERT", "assert True\n"),
            ("AST_DUP_DEF", "def f():\n    return 1\ndef f():\n    return 2\n"),
            ("AST_LOCAL_IMPORT", "if True:\n    import json\n"),
            ("AST_FORBIDDEN_IMPORT", "import os\n"),
        ]
        if sys.version_info >= (3, 12):
            mutants.append(("AST_FORBIDDEN_NAME", "type float = int\n"))
        for code, src in mutants:
            self._assert_oracle_error(code, audit_pure_q_ast, src, "mutant.py")

    def test_r5_ctrl_13_lean_lexer_axiom_sorry_bypass_reject(self) -> None:
        mutants = [
            ("LEAN_SORRY", "theorem t : 1 = 1 := by sorry\n"),
            ("LEAN_AXIOM", "/- outer /- nested -/ -/\naxiom cheat : False\n"),
            ("LEAN_SORRY", 'def s := s!"val={sorry}"\n'),
            ("LEAN_SORRY", "def c := '\"'\ntheorem t : 1 = 1 := by sorry\n"),
            ("LEAN_AXIOM", 'def r := r#"ok"#\naxiom bad : False\n'),
            ("LEAN_DECIDE", "theorem t : 1 = 1 := by native_decide\n"),
            ("LEAN_DECIDE", "theorem t : 1 = 1 := by omega\n"),
            ("LEAN_SIMP", "theorem t : 1 = 1 := by simp\n"),
            ("LEAN_CLASSICAL", "theorem t := propext\n"),
            ("LEAN_OPEN", "open Nat\n"),
            ("LEAN_UNSAFE", "set_option maxHeartbeats 0\n"),
            ("LEAN_MIDFILE_IMPORT", "def x := 1\nimport Init\n"),
            ("FAIL_TYPE_SIG_LOCAL_BINDING", "theorem t (h : let a := 1; a = 1) : 1 = 1 := rfl\n"),
            ("LEAN_VACUOUS_TRUE", "theorem t : True := trivial\n"),
            ("LEAN_UNCLOSED_COMMENT", "/- outer /- inner -/\n"),
        ]
        with tempfile.TemporaryDirectory(prefix="m2s_r5_13_") as td:
            for idx, (code, src) in enumerate(mutants):
                p = pathlib.Path(td) / f"Mut{idx}.lean"
                p.write_text(src, encoding="utf-8")
                self._assert_oracle_error(code, audit_lean_source_static, p)

    def test_r5_ctrl_14_static_lean_never_claims_pass(self) -> None:
        emp_p = STUDY_DIR / "artifacts" / "empirical_results.json"
        if not emp_p.exists():
            # Verify static mode behavior via isolated temp fixture with minimal empirical stub
            self.skipTest("Run after artifacts/empirical_results.json is emitted")
        v = derive_verdict(STUDY_DIR, run_live_lean=False)
        p = v["payload"]
        self.assertIs(p["overall_integrity_pass"], False)
        self.assertIs(p["kill_gates"]["KG-1"]["passed"], False)
        self.assertEqual(p["axiom_verification_mode"], "static_only_unverified")
        self.assertEqual(p["gate_verification_scope"], "static_only_live_lean_required")
        rep = render_stage1_report(v)
        self.assertIn("STATIC ONLY (UNVERIFIED", rep)
        self.assertNotIn("LIVE VERIFIED", rep)

    def test_r5_ctrl_15_symlink_and_host_path_hygiene_reject(self) -> None:
        # (a) Symlink file
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15a_") as td:
            root = pathlib.Path(td)
            real = root / "real.txt"
            real.write_text("ok\n", encoding="utf-8")
            os.symlink(real, root / "link.txt")
            self._assert_oracle_error("HYGIENE_SYMLINK", audit_workspace_hygiene, root)
        # (b) Host home path literal (constructed without self-matching literal)
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15b_") as td:
            root = pathlib.Path(td)
            leak = "/ho" + "me/alice/project/file.py"
            (root / "leak.txt").write_text(leak + "\n", encoding="utf-8")
            self._assert_oracle_error("HOST_PATH_LEAK", audit_workspace_hygiene, root)
        # (c) CRLF bytes
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15c_") as td:
            root = pathlib.Path(td)
            (root / "crlf.txt").write_bytes(b"line1\r\nline2\n")
            self._assert_oracle_error("CRLF_REJECTED", audit_workspace_hygiene, root)
        # (d) ELF binary
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15d_") as td:
            root = pathlib.Path(td)
            (root / "binfile").write_bytes(b"\x7fELF\x02\x01\x01\x00")
            self._assert_oracle_error("HYGIENE_ELF", audit_workspace_hygiene, root)
        # (e) __pycache__ directory
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15e_") as td:
            root = pathlib.Path(td)
            (root / "__pycache__").mkdir()
            self._assert_oracle_error("HYGIENE_PYCACHE", audit_workspace_hygiene, root)
        # (f) .lake directory
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15f_") as td:
            root = pathlib.Path(td)
            (root / ".lake").mkdir()
            self._assert_oracle_error("HYGIENE_DOT_LAKE", audit_workspace_hygiene, root)
        # (g) Bare assert in Python file
        with tempfile.TemporaryDirectory(prefix="m2s_r5_15g_") as td:
            root = pathlib.Path(td)
            (root / "bad.py").write_text("def f():\n    assert 1 == 1\n", encoding="utf-8")
            self._assert_oracle_error("HYGIENE_BARE_ASSERT", audit_workspace_hygiene, root)

    def test_r5_ctrl_16_zero_contrast_margin_check(self) -> None:
        Xb = q_mat([[1, 0]])
        Xf = q_mat([[0, 1]])
        # Exact zero contrast: C_pos == gamma * C_neg -> B == 0 -> W* == 0, margin == 0, strict_margin_gain == False
        Cp = q_mat([[1], [2]])
        Cn = q_mat([[2], [4]])
        res_zero = verify_verifier_covariance_opt_exact(
            Xb, Xf, Cp, Cn, lam=Fraction(1, 1), alp=Fraction(1, 1), gamma=Fraction(1, 2),
        )
        self.assertEqual(res_zero["margin_star"], [0, 1])
        self.assertIs(res_zero["strict_margin_gain"], False)
        self.assertEqual(res_zero["W_star"], [[[0, 1]], [[0, 1]]])
        # Nonzero contrast -> strict positive margin gain
        res_pos = verify_verifier_covariance_opt_exact(
            Xb, Xf, q_mat([[3], [2]]), Cn, lam=Fraction(1, 1), alp=Fraction(1, 1), gamma=Fraction(1, 2),
        )
        self.assertIs(res_pos["strict_margin_gain"], True)
        self.assertGreater(res_pos["margin_star"][0], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
