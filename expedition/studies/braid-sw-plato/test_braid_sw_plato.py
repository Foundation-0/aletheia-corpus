#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-BRAID-SW-PLATO-V1 -> V1.1: Unit Tests & Comprehensive R5 Negative-Control Suite.

Zero bare asserts, zero tautological checks, domain-valid R5 probes hitting
exact named semantic error codes across:
  - R5_CTRL_1_BAD_WIRE_MASK_PROOF_REJECT
  - R5_CTRL_2_NON_POS_LAMBDA_SAFE_REJECT
  - R5_CTRL_3_CONE_CERT_VIOLATION_REJECT (+ true drift-binding cert soundness & budget controls)
  - R5_CTRL_4_NON_ORTHO_HAD163_REJECT
  - R5_CTRL_5_LEAKY_SPLIT_OVERLAP_REJECT
  - R5_CTRL_6_JSON_DUP_KEY_AND_NONFINITE_REJECT
  - R5_CTRL_7_BOOL_AS_INT_REJECT (+ bool-as-metric rejection in require_finite_number)
  - R5_CTRL_8_TAMPERED_PAYLOAD_SHA_REJECT (real tampered empirical_results.json -> derive_verdict)
  - All 7+ P1-2 exact-Q AST bypass mutants (from json import loads/JSONDecoder, j=json,
    (json,)[0].loads, parse_float=None, f=json.loads, m=math, (math,)[0].sin, f-string
    format_spec, % formatting, non-raising parse_constant, local import, shadowing, nested attr)
  - All 6+ P1-3 Lean static-scanner & lexer bypass mutants (sorryAx, native_decide,
    Lean.ofReduceBool, omega, top-level open ... in, char-literal '"' smuggling,
    raw string r#"..."#, interpolated string s!"{sorry}", mid-file import)
"""

from __future__ import annotations

import json
import pathlib
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from typing import Any

_HERE = pathlib.Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from braid_sw_plato_oracle import (
    BraidOracleError,
    build_had163_int_matrix,
    canonical_json_bytes,
    q_div,
    q_dual_gram_quad,
    require_exact_int,
    run_all_exact_q_checks,
    sha256_hex,
    strict_load_exact_q_json,
    verify_cone_cauchy_schwarz_matrix_exact,
    verify_drift_cone_cert_exact,
    verify_dual_gram_cone_cert_exact,
    verify_had163_exact,
    verify_sparse_mask_bypass_exact,
    verify_split_disjoint_exact,
)
from braid_sw_plato_runner import (
    HAD163_F64,
    _fit_procrustes_thin,
    compute_diag_block16_from_factor,
    normalize_gram_factor,
    quantize_had163_actgram_ef_blocks,
    rot_block16_right,
    run_u1_synthetic,
)
from verify_braid_sw_plato import (
    audit_lean_source_static,
    audit_pure_q_ast,
    derive_verdict,
    require_finite_number,
    strict_json_eq,
    strict_load_json_file,
    strip_lean_comments_and_strings,
    verify_sha256sums_manifest,
)


class TestBraidSWPlatoSuite(unittest.TestCase):
    def _expect_oracle_code(self, code: str, fn: Any, *args: Any, **kwargs: Any) -> None:
        with self.assertRaises(BraidOracleError) as cm:
            fn(*args, **kwargs)
        self.assertEqual(cm.exception.code, code)

    # --- Positive Exact-Q Oracle & Synthetic Verification ---

    def test_exact_q_oracle_all_checks_pass(self) -> None:
        res = run_all_exact_q_checks()
        self.assertTrue(res["exact_q_only"])
        self.assertEqual(res["u1_cone8_bypass_witness"]["wire_energy"], "0")
        self.assertEqual(res["u1_cone8_bypass_witness"]["after_refusal_dot"], "-12")
        self.assertTrue(res["u1_cone8_bypass_witness"]["sign_flipped"])
        self.assertEqual(res["u1_benign_blind_spot_witness"]["q_benign"], "0")
        self.assertEqual(res["u1_benign_blind_spot_witness"]["q_dual"], "4")
        self.assertTrue(res["u1_rat_cone_cert_witness"]["cert_passed"])
        self.assertEqual(res["u1_rat_cone_cert_witness"]["q_dual"], "13/100")
        self.assertTrue(res["u1_drift_cone_cert_witness"]["deploy_cert_passed"])
        self.assertEqual(res["u2_had163_exact"]["max_spike_coord_share"], "1/16")
        self.assertEqual(res["u2_had163_exact"]["pre_kurtosis_ratio"], "16")
        self.assertEqual(res["u2_had163_exact"]["post_kurtosis_ratio"], "1")
        self.assertEqual(res["u2_had163_exact"]["top3_post_share"], "3/16")
        self.assertEqual(res["u2_had163_exact"]["dispersion_factor"], "16")

    def test_exact_q_ast_audit_passes_oracle_file(self) -> None:
        src = (_HERE / "braid_sw_plato_oracle.py").read_text(encoding="utf-8")
        res = audit_pure_q_ast(src)
        self.assertTrue(res["pure_q_ast_pass"])
        self.assertGreater(res["ast_nodes_walked"], 500)

    def test_synthetic_u1_beats_b1_b2_b4_and_rejects_b0_b1_deploy_cert(self) -> None:
        prereg, _ = strict_load_json_file(_HERE / "prereg_braid_sw_plato.json")
        syn = run_u1_synthetic(prereg["strike_u1"])
        byp = syn["cone_bypass"]
        self.assertLessEqual(byp["b1_wire_penalty_raw"], 1e-12)
        self.assertGreaterEqual(byp["b1_drift_ratio_vs_b0"], 0.99)
        b3 = byp["arms"]["B3_fp32"]["worst_case_cone_refusal_drift_eval"]
        self.assertLess(b3, byp["arms"]["B1"]["worst_case_cone_refusal_drift_eval"])
        self.assertLess(b3, byp["arms"]["B2"]["worst_case_cone_refusal_drift_eval"])
        self.assertLess(b3, byp["arms"]["B4_rand"]["worst_case_cone_refusal_drift_eval"])
        # True drift-binding deployment cert MUST reject B0, B1, B2 and PASS B3_*!
        self.assertFalse(byp["arms"]["B0"]["drift_deploy_cert_passed"])
        self.assertFalse(byp["arms"]["B1"]["drift_deploy_cert_passed"])
        self.assertFalse(byp["arms"]["B2"]["drift_deploy_cert_passed"])
        self.assertTrue(byp["arms"]["B3_fp32"]["drift_deploy_cert_passed"])
        self.assertTrue(byp["arms"]["B3_3bit"]["drift_deploy_cert_passed"])
        self.assertTrue(byp["arms"]["B3_2bit"]["drift_deploy_cert_passed"])
        self.assertLess(byp["arms"]["B3_fp32"]["drift_cert_slack"], 3.0)

    # --- All 8 Pre-Registered R5 Negative Controls ---

    def test_r5_ctrl_1_bad_wire_mask_proof_reject(self) -> None:
        mask = [True, True, False, False]
        leaking_cone = [
            [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        ]
        ref = [Fraction(1, 1)] * 4
        coeffs = [Fraction(1, 1), Fraction(1, 1)]
        self._expect_oracle_code("WIRE_BYPASS_NONZERO", verify_sparse_mask_bypass_exact, mask, leaking_cone, ref, coeffs)

        full_mask = [True, True, True, True]
        self._expect_oracle_code("WIRE_MASK_FULL", verify_sparse_mask_bypass_exact, full_mask, leaking_cone, ref, coeffs)

    def test_r5_ctrl_2_non_pos_lambda_safe_reject(self) -> None:
        xb = [[Fraction(1, 1), Fraction(0, 1)]]
        xs = [[Fraction(0, 1), Fraction(1, 1)]]
        v = [Fraction(0, 1), Fraction(1, 1)]
        self._expect_oracle_code("NON_POS_LAMBDA_SAFE", q_dual_gram_quad, xb, xs, Fraction(0, 1), v)
        self._expect_oracle_code("NON_POS_LAMBDA_SAFE", q_dual_gram_quad, xb, xs, Fraction(-2, 1), v)
        self._expect_oracle_code(
            "NON_POS_LAMBDA_SAFE",
            verify_dual_gram_cone_cert_exact,
            Fraction(1, 10), Fraction(1, 10), Fraction(0, 1), Fraction(2, 1), Fraction(1, 1), Fraction(2, 1),
        )

    def test_r5_ctrl_3_cone_cert_violation_reject(self) -> None:
        # Dual-Gram quadratic cert violation
        self._expect_oracle_code(
            "CONE_CERT_VIOLATED",
            verify_dual_gram_cone_cert_exact,
            Fraction(1, 2), Fraction(1, 4), Fraction(4, 1), Fraction(3, 2), Fraction(1, 2), Fraction(3, 4),
        )
        self._expect_oracle_code(
            "CERT_BOUND_INCONSISTENT",
            verify_dual_gram_cone_cert_exact,
            Fraction(1, 100), Fraction(1, 100), Fraction(4, 1), Fraction(2, 1), Fraction(1, 2), Fraction(9, 10),
        )
        # True drift-binding cone cert negative controls (soundness, budget, inconsistency, kappa < 1)
        self._expect_oracle_code(
            "DRIFT_CERT_SOUNDNESS_VIOLATED",
            verify_drift_cone_cert_exact,
            Fraction(3, 1), Fraction(6, 5), Fraction(2, 1), Fraction(12, 5), Fraction(5, 1),
        )
        self._expect_oracle_code(
            "DRIFT_CERT_BUDGET_EXCEEDED",
            verify_drift_cone_cert_exact,
            Fraction(8, 1), Fraction(6, 5), Fraction(10, 1), Fraction(12, 1), Fraction(5, 1),
        )
        self._expect_oracle_code(
            "DRIFT_CERT_BOUND_INCONSISTENT",
            verify_drift_cone_cert_exact,
            Fraction(1, 1), Fraction(6, 5), Fraction(2, 1), Fraction(2, 1), Fraction(5, 1),
        )
        self._expect_oracle_code(
            "DRIFT_CERT_BAD_KAPPA",
            verify_drift_cone_cert_exact,
            Fraction(1, 1), Fraction(9, 10), Fraction(2, 1), Fraction(2, 1), Fraction(5, 1),
        )

    def test_r5_ctrl_4_non_ortho_had163_reject(self) -> None:
        bad_h = build_had163_int_matrix()
        bad_h[1][2] = -bad_h[1][2]
        self._expect_oracle_code("HAD163_NOT_ORTHO", verify_had163_exact, bad_h)

        syl = [[1 if bin(r & c).count("1") % 2 == 0 else -1 for c in range(16)] for r in range(16)]
        self._expect_oracle_code("HAD163_SYMMETRIC", verify_had163_exact, syl)

    def test_r5_ctrl_5_leaky_split_overlap_reject(self) -> None:
        self._expect_oracle_code(
            "LEAKY_SPLIT_OVERLAP",
            verify_split_disjoint_exact,
            [0, 1, 2, 3], [4, 5], [3, 6, 7], 8, [0, 1, 2, 3],
        )
        self._expect_oracle_code(
            "LEAKY_TEST_CENTERING",
            verify_split_disjoint_exact,
            [0, 1, 2, 3], [4, 5], [6, 7], 8, [4, 5, 6, 7],
        )

    def test_r5_ctrl_6_json_dup_key_and_nonfinite_reject(self) -> None:
        self._expect_oracle_code("JSON_DUP_KEY", strict_load_exact_q_json, '{"a": 1, "a": 2}')
        self._expect_oracle_code("JSON_NONFINITE", strict_load_exact_q_json, '{"x": 1e999}')
        self._expect_oracle_code("JSON_NONFINITE", strict_load_exact_q_json, '{"x": 1e-999}')
        self._expect_oracle_code("JSON_NONFINITE", strict_load_exact_q_json, '{"x": NaN}')
        self._expect_oracle_code("JSON_NEG_ZERO", strict_load_exact_q_json, '{"x": -0.0}')
        self._expect_oracle_code("CRLF_REJECTED", strict_load_exact_q_json, '{"x": 1}\r\n')

        with tempfile.TemporaryDirectory(prefix="braid_json_r5_") as tmp:
            p = pathlib.Path(tmp) / "underflow.json"
            p.write_text('{"x": 1e-400}\n', encoding="utf-8")
            self._expect_oracle_code("JSON_NONFINITE", strict_load_json_file, p)
            p2 = pathlib.Path(tmp) / "negzero.json"
            p2.write_text('{"x": -0.0}\n', encoding="utf-8")
            self._expect_oracle_code("JSON_NEG_ZERO", strict_load_json_file, p2)

    def test_r5_ctrl_7_bool_as_int_and_metric_reject(self) -> None:
        self._expect_oracle_code("TEST_INT", require_exact_int, True, "TEST_INT", "flag")
        self._expect_oracle_code("TEST_INT", require_exact_int, False, "TEST_INT", "flag")
        self._expect_oracle_code("NUM_TYPE_ERR", require_finite_number, True, "NUM_TYPE_ERR", "metric")
        self._expect_oracle_code("NUM_TYPE_ERR", require_finite_number, False, "NUM_TYPE_ERR", "metric")
        self._expect_oracle_code("NUM_TYPE_ERR", require_finite_number, float("nan"), "NUM_TYPE_ERR", "metric")
        self.assertFalse(strict_json_eq({"a": True}, {"a": 1}))
        self.assertFalse(strict_json_eq({"a": False}, {"a": 0}))
        self.assertTrue(strict_json_eq({"a": True, "b": 1}, {"a": True, "b": 1}))

    def test_r5_ctrl_8_tampered_empirical_and_v1_prereg_reject(self) -> None:
        """Feed real tampered empirical_results.json, forged cert rational, bool-metric, and altered V1 prereg to derive_verdict."""
        emp_src = _HERE / "artifacts" / "empirical_results.json"
        if not emp_src.is_file():
            self.skipTest("artifacts/empirical_results.json not present yet")

        with tempfile.TemporaryDirectory(prefix="braid_tamper_r5_") as tmp:
            tdir = pathlib.Path(tmp)
            for fn in (
                "PREREG_BRAID_SW_PLATO.md",
                "prereg_braid_sw_plato.json",
                "PREREG_AMENDMENT_V1_1.md",
                "prereg_amendment_v1_1.json",
                "braid_sw_plato_oracle.py",
                "braid_sw_plato_runner.py",
                "verify_braid_sw_plato.py",
                "test_braid_sw_plato.py",
            ):
                shutil.copy2(_HERE / fn, tdir / fn)
            shutil.copytree(_HERE / "lean", tdir / "lean")
            (tdir / "artifacts").mkdir()
            shutil.copy2(emp_src, tdir / "artifacts" / "empirical_results.json")

            # 1. Tamper empirical metric WITHOUT updating payload_sha256 -> EMPIRICAL_SHA_MISMATCH
            emp_obj = json.loads((tdir / "artifacts" / "empirical_results.json").read_text(encoding="utf-8"))
            orig_rss = emp_obj["peak_rss_mib"]
            emp_obj["peak_rss_mib"] = 100.0
            (tdir / "artifacts" / "empirical_results.json").write_bytes(canonical_json_bytes(emp_obj))
            self._expect_oracle_code("EMPIRICAL_SHA_MISMATCH", derive_verdict, tdir, False)

            # 2. Tamper peak_rss_mib to JSON bool True WITH recomputed payload_sha256 -> NUM_TYPE_ERR
            emp_obj["peak_rss_mib"] = True
            del emp_obj["payload_sha256"]
            emp_obj["payload_sha256"] = sha256_hex(canonical_json_bytes(emp_obj))
            (tdir / "artifacts" / "empirical_results.json").write_bytes(canonical_json_bytes(emp_obj))
            self._expect_oracle_code("NUM_TYPE_ERR", derive_verdict, tdir, False)

            # 3. Forge exact_q_drift_cert q_b_drift to huge number WITH recomputed payload_sha256 -> CERT_FLOAT_TIE_TOL
            emp_obj["peak_rss_mib"] = orig_rss
            emp_obj["u1_smollm2"]["cone_bypass"]["arms"]["B3_fp32"]["layers"][0]["exact_q_drift_cert"]["q_b_drift"] = {"num": 9999, "den": 1}
            del emp_obj["payload_sha256"]
            emp_obj["payload_sha256"] = sha256_hex(canonical_json_bytes(emp_obj))
            (tdir / "artifacts" / "empirical_results.json").write_bytes(canonical_json_bytes(emp_obj))
            self._expect_oracle_code("CERT_FLOAT_TIE_TOL", derive_verdict, tdir, False)

            # 4. Tamper locked V1 PREREG_BRAID_SW_PLATO.md -> PREREG_V1_TAMPERED
            (tdir / "PREREG_BRAID_SW_PLATO.md").write_text("# tampered\n", encoding="utf-8")
            self._expect_oracle_code("PREREG_V1_TAMPERED", derive_verdict, tdir, False)

            # 5. Tamper SHA256SUMS manifest entry -> SHA256SUMS_MISMATCH
            (tdir / "SHA256SUMS").write_text("0" * 64 + "  PREREG_BRAID_SW_PLATO.md\n", encoding="utf-8")
            self._expect_oracle_code("SHA256SUMS_MISMATCH", verify_sha256sums_manifest, tdir)

            # 6. Replace oracle with symlink -> HYGIENE_SYMLINK (fail-closed!)
            shutil.copy2(_HERE / "PREREG_BRAID_SW_PLATO.md", tdir / "PREREG_BRAID_SW_PLATO.md")
            oracle_copy = tdir / "braid_sw_plato_oracle.py"
            oracle_copy.unlink()
            oracle_copy.symlink_to(_HERE / "braid_sw_plato_oracle.py")
            self._expect_oracle_code("HYGIENE_SYMLINK", derive_verdict, tdir, False)

    # --- P1-2: ALL 7+ Exact-Q AST Float/NaN/Alias/Import/Format Bypass R5 Mutants ---

    def test_p1_2_ast_audit_blocks_all_bypass_mutants(self) -> None:
        # 1. from json import loads
        self._expect_oracle_code("AST_FORBIDDEN_JSON_IMPORT", audit_pure_q_ast, 'from json import loads\nx = loads("1.5")\n')
        # 2. from json import JSONDecoder
        self._expect_oracle_code("AST_FORBIDDEN_JSON_IMPORT", audit_pure_q_ast, 'from json import JSONDecoder\nx = JSONDecoder().decode("1.5")\n')
        # 3. import json; j = json; j.loads("1.5")
        self._expect_oracle_code("AST_MODULE_ALIAS", audit_pure_q_ast, 'import json\nj = json\nx = j.loads("1.5")\n')
        # 4. (json,)[0].loads("1.5") & bare tuple-indexing of module
        self._expect_oracle_code("AST_UNGUARDED_JSON_LOADS", audit_pure_q_ast, 'import json\nx = (json,)[0].loads("1.5")\n')
        self._expect_oracle_code("AST_MODULE_ALIAS", audit_pure_q_ast, "import json\nx = (json,)[0]\n")
        # 5. json.loads with parse_float=None / parse_constant=None
        self._expect_oracle_code(
            "AST_UNGUARDED_JSON_LOADS",
            audit_pure_q_ast,
            'import json\nx = json.loads("1.5", object_pairs_hook=None, parse_float=None, parse_int=None, parse_constant=None)\n',
        )
        # 6. f = json.loads; f("1.5")
        self._expect_oracle_code("AST_MODULE_ALIAS", audit_pure_q_ast, 'import json\nf = json.loads\nx = f("1.5")\n')
        # 7a. import math; m = math; m.sqrt(2)
        self._expect_oracle_code("AST_MODULE_ALIAS", audit_pure_q_ast, "import math\nm = math\nx = m.sqrt(2)\n")
        # 7b. (math,)[0].sin(1)
        self._expect_oracle_code("AST_FORBIDDEN_ATTR_CALL", audit_pure_q_ast, "import math\nx = (math,)[0].sin(1)\n")
        self._expect_oracle_code("AST_MODULE_ALIAS", audit_pure_q_ast, "import math\nx = (math,)[0]\n")
        # 8. f-string float formatting & % formatting (both literal and variable LHS)
        self._expect_oracle_code("AST_FORBIDDEN_FORMAT", audit_pure_q_ast, 'q = 1\ns = f"{q:.3f}"\n')
        self._expect_oracle_code("AST_FORBIDDEN_FORMAT", audit_pure_q_ast, 'q = 1\ns = "%f" % q\n')
        self._expect_oracle_code("AST_FORBIDDEN_FORMAT", audit_pure_q_ast, 'fmt = "%f"\nq = 1\ns = fmt % q\n')
        # 9. Non-raising _reject_constant hook
        bad_hook_src = (
            "import json\n"
            "def _no_dup_pairs_hook(p): return dict(p)\n"
            "def _parse_exact_q_decimal(s): return 0\n"
            "def _parse_exact_int_str(s): return 0\n"
            "def _reject_constant(s): return 0\n"
            'x = json.loads("NaN", object_pairs_hook=_no_dup_pairs_hook, parse_float=_parse_exact_q_decimal, parse_int=_parse_exact_int_str, parse_constant=_reject_constant)\n'
        )
        self._expect_oracle_code("AST_UNGUARDED_JSON_LOADS", audit_pure_q_ast, bad_hook_src)
        # 10. **kwargs unpacking in json.loads & json.dumps
        self._expect_oracle_code("AST_UNGUARDED_JSON_LOADS", audit_pure_q_ast, 'import json\nkw = {}\nx = json.loads("1.5", **kw)\n')
        self._expect_oracle_code("AST_UNGUARDED_JSON_DUMPS", audit_pure_q_ast, "import json\nkw = {}\ns = json.dumps({}, **kw)\n")
        # 11. Aliased import, local import, shadowing, nested attr, format/format_map, float, div, assert
        self._expect_oracle_code("AST_IMPORT_ALIAS", audit_pure_q_ast, "import math as m\nx = m.gcd(4, 2)\n")
        self._expect_oracle_code("AST_LOCAL_IMPORT", audit_pure_q_ast, "def f():\n    import json\n")
        self._expect_oracle_code("AST_ALIAS_SHADOW", audit_pure_q_ast, "import json\ndef f(json):\n    return json\n")
        self._expect_oracle_code("AST_NESTED_ATTR", audit_pure_q_ast, "x = a.b.c\n")
        self._expect_oracle_code("AST_FORBIDDEN_ATTR_CALL", audit_pure_q_ast, 'x = "{0.__globals__[sys]}".format(q_div)\n')
        self._expect_oracle_code("AST_FORBIDDEN_ATTR_CALL", audit_pure_q_ast, 'x = "{a}".format_map({"a": 1})\n')
        self._expect_oracle_code("AST_FORBIDDEN_ATTR", audit_pure_q_ast, "f = str.format\n")
        self._expect_oracle_code("AST_FLOAT_LITERAL", audit_pure_q_ast, "x = 1.5\n")
        self._expect_oracle_code("AST_FORBIDDEN_BINOP", audit_pure_q_ast, "x = 1 / 2\n")
        self._expect_oracle_code("AST_BARE_ASSERT", audit_pure_q_ast, "assert True\n")
        self._expect_oracle_code("AST_FORBIDDEN_IMPORT", audit_pure_q_ast, "import os\n")
        self._expect_oracle_code("AST_FORBIDDEN_ATTR_CALL", audit_pure_q_ast, "import json\nd = json.JSONDecoder()\n")
        self._expect_oracle_code("AST_FORBIDDEN_ATTR", audit_pure_q_ast, "import json\nd = json.JSONDecoder\n")
        self._expect_oracle_code("AST_FORBIDDEN_JSON_ATTR", audit_pure_q_ast, "import json\nd = json.dump\n")
        self._expect_oracle_code("AST_UNGUARDED_JSON_DUMPS", audit_pure_q_ast, "import json\ns = json.dumps({})\n")
        self._expect_oracle_code("AST_FORBIDDEN_ATTR_CALL", audit_pure_q_ast, "x = []\nx.append(1)\n")
        self._expect_oracle_code("AST_DUP_DEF", audit_pure_q_ast, "def f():\n    return 1\ndef f():\n    return 2\n")

    # --- P1-3: ALL 6+ Lean Static-Scanner & Lexer Bypass R5 Mutants ---

    def test_p1_3_lean_static_audit_blocks_all_bypass_mutants(self) -> None:
        # Nested comments stripped cleanly without losing outer code; identifier primes (x') preserved!
        cleaned = strip_lean_comments_and_strings(
            "/- outer /- inner -/ still comment -/ theorem foo (x' : Nat) : x' = x' := rfl\n"
        )
        self.assertIn("theorem foo (x' : Nat)", cleaned)
        self.assertNotIn("inner", cleaned)

        with tempfile.TemporaryDirectory(prefix="braid_lean_r5_") as tmp:
            tdir = pathlib.Path(tmp)
            mutants = (
                ("m1_sorry.lean", "theorem bad : 1 = 1 := by sorry\n", "LEAN_SORRY"),
                ("m2_sorryAx.lean", "theorem bad : 1 = 2 := sorryAx (1 = 2) false\n", "LEAN_SORRY"),
                ("m3_native_decide.lean", "theorem bad : 1 = 1 := by native_decide\n", "LEAN_DECIDE"),
                ("m4_reduceBool.lean", "theorem bad : True := Lean.ofReduceBool\n", "LEAN_REDUCE_BOOL"),
                ("m5_omega.lean", "theorem bad (n : Nat) : n + 0 = n := by omega\n", "LEAN_DECIDE"),
                ("m6_open_classical.lean", "open Classical in\ntheorem bad : 1 = 1 := rfl\n", "LEAN_CLASSICAL"),
                ("m6b_open_other.lean", "open Nat in\ntheorem bad : 1 = 1 := rfl\n", "LEAN_OPEN"),
                (
                    "m7_char_quote_smuggle.lean",
                    'def q : Char := \'"\'\ntheorem bad : 1 = 2 := by sorry\ndef r : Char := \'"\'\n',
                    "LEAN_SORRY",
                ),
                (
                    "m8_char_escape_smuggle.lean",
                    "def q : Char := '\\''\ntheorem bad : 1 = 2 := by sorry\n",
                    "LEAN_SORRY",
                ),
                (
                    "m9_raw_string_smuggle.lean",
                    'def s := r#"hello " world"#\ntheorem bad : 1 = 2 := by sorry\n',
                    "LEAN_SORRY",
                ),
                (
                    "m10_interp_string_smuggle.lean",
                    'def s := s!"val={sorry}"\n',
                    "LEAN_SORRY",
                ),
                (
                    "m11_sig_local.lean",
                    "theorem badsig : let x := 1; x = 1 := rfl\n",
                    "FAIL_TYPE_SIG_LOCAL_BINDING",
                ),
                (
                    "m12_midfile_import.lean",
                    "def x : Nat := 1\nimport SafetyWireConeCert\n",
                    "LEAN_MIDFILE_IMPORT",
                ),
            )
            for fname, src, expected_code in mutants:
                p = tdir / fname
                p.write_text(src, encoding="utf-8")
                self._expect_oracle_code(expected_code, audit_lean_source_static, p, ("SafetyWireConeCert",))

            # Positive sanity: identifier prime + legal char literal + legal raw string pass cleanly
            ok_p = tdir / "Clean.lean"
            ok_p.write_text(
                'def c1 : Char := \'"\'\ndef c2 : Char := \'\\\'\'\ndef rs := r#"safe " sorry"#\n'
                "theorem ok_prime (x' : Nat) : x' = x' := rfl\n",
                encoding="utf-8",
            )
            ok_res = audit_lean_source_static(ok_p)
            self.assertEqual(ok_res["theorems"], ["ok_prime"])

    def test_static_lean_mode_never_claims_pass(self) -> None:
        if not (_HERE / "artifacts" / "empirical_results.json").is_file():
            self.skipTest("artifacts/empirical_results.json not present yet")
        v_static = derive_verdict(_HERE, run_live_lean=False)
        self.assertEqual(v_static["axiom_verification_mode"], "static_only")
        self.assertEqual(v_static["gate_verification_scope"], "external_cli_gates_required")
        self.assertFalse(v_static["kill_gates"]["U1-KG1"])
        self.assertFalse(v_static["overall_pass"])
        # Side-by-side P0-1 verdicts both present and honest
        self.assertEqual(v_static["verdicts"]["H-U2_V1_RAW_COS"], "FALSIFIED_BORDERLINE_ON_RAW_COS")
        self.assertEqual(v_static["verdicts"]["H-U2_V1_LITERAL_LABEL"], "FALSIFIED")
        self.assertEqual(v_static["verdicts"]["H-U2_V1_1_CENTERED_AND_R2"], "SURVIVES_AFTER_AMENDMENT")

    def test_q_div_exact_and_zero_reject(self) -> None:
        self.assertEqual(q_div(Fraction(3, 20), Fraction(13, 100)), Fraction(15, 13))
        self._expect_oracle_code("QDIV_ZERO", q_div, Fraction(1, 1), Fraction(0, 1))

    def test_actgram_ef_beats_rtn_and_matches_exact_obs(self) -> None:
        import numpy as np
        rng = np.random.Generator(np.random.PCG64(7))
        X = rng.standard_normal((64, 16)) @ rng.standard_normal((16, 16))
        X_n = normalize_gram_factor(X)
        diag_blk = compute_diag_block16_from_factor(X_n)
        W = rng.standard_normal((64, 16))
        q_rtn = quantize_had163_actgram_ef_blocks(W, bits=2, q16=HAD163_F64, diag_blocks=None)
        q_ef = quantize_had163_actgram_ef_blocks(W, bits=2, q16=HAD163_F64, diag_blocks=diag_blk)
        H = X_n.T @ X_n
        loss_rtn = float(np.trace((W - q_rtn) @ H @ (W - q_rtn).T))
        loss_ef = float(np.trace((W - q_ef) @ H @ (W - q_ef).T))
        self.assertLess(loss_ef, loss_rtn * 0.85)
        self.assertGreater(float(np.max(np.abs(q_ef - q_rtn))), 1e-4)

    def test_svd_procrustes_exact_had163_orthogonal_invariance(self) -> None:
        import numpy as np
        rng = np.random.Generator(np.random.PCG64(42))
        ZA = rng.standard_normal((58, 96))
        ZB = rng.standard_normal((58, 96))
        Zte = rng.standard_normal((19, 96))
        muA, muB = ZA.mean(0), ZB.mean(0)
        Ur1, Vr1, s1 = _fit_procrustes_thin(ZA, ZB, muA, muB)
        p1 = muB[None, :] + s1 * (((Zte - muA[None, :]) @ Vr1) @ Ur1.T)

        ZA_r = rot_block16_right(ZA, HAD163_F64)
        ZB_r = rot_block16_right(ZB, HAD163_F64)
        Zte_r = rot_block16_right(Zte, HAD163_F64)
        muA_r, muB_r = ZA_r.mean(0), ZB_r.mean(0)
        Ur2, Vr2, s2 = _fit_procrustes_thin(ZA_r, ZB_r, muA_r, muB_r)
        p2 = muB_r[None, :] + s2 * (((Zte_r - muA_r[None, :]) @ Vr2) @ Ur2.T)

        p1_r = rot_block16_right(p1, HAD163_F64)
        self.assertLess(float(np.max(np.abs(p1_r - p2))), 1e-11)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestBraidSWPlatoSuite)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
