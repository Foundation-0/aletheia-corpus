#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PLATONIC-WSP-INTERP-V1: Unit & R5 Adversarial Negative-Control Test Suite (18 R5 controls, 0 bare asserts).

Run via:
  python3 -I -B -W error test_platonic_interp.py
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

import platonic_interp_oracle as oracle  # noqa: E402
import platonic_interp_verify as verify  # noqa: E402


class TestExactQOracleAndR5Controls(unittest.TestCase):
    """Domain parity + all 18 pre-registered R5 fail-closed adversarial negative controls."""

    def _expect_verify_code(self, expected_code: str, fn: object, *args: object, **kwargs: object) -> None:
        with self.assertRaises(verify.PlatonicVerifyError) as ctx:
            fn(*args, **kwargs)  # type: ignore[operator]
        self.assertEqual(ctx.exception.code, expected_code)

    # --- Positive Functional & Exact-Q Parity Tests ---

    def test_exact_q_oracle_passes_and_ast_clean(self) -> None:
        out = oracle.run_oracle()
        self.assertTrue(out["domain_1_platonic_key"]["rk2_exact_verified"])
        self.assertTrue(out["domain_1_platonic_key"]["rk3_cocycle_verified"])
        self.assertTrue(out["domain_2_core_nuisance"]["pythagorean_verified"])
        self.assertEqual(out["domain_2_core_nuisance"]["zero_witness_full_dot"], {"num": 0, "den": 1})
        self.assertEqual(out["domain_2_core_nuisance"]["neg_witness_full_dot"], {"num": -16, "den": 1})
        self.assertEqual(out["domain_2_core_nuisance"]["sink_uncentered_dot"], {"num": 19998, "den": 1})
        self.assertEqual(out["domain_2_core_nuisance"]["sink_centered_dot"], {"num": -2, "den": 1})
        self.assertTrue(out["domain_3_had163"]["r2_invariance_exact"])
        self.assertEqual(out["domain_3_had163"]["spike1_linf_ratio_rot"], {"num": 1, "den": 16})
        self.assertTrue(out["domain_4_gdual"]["gdual_had163_invariant"])
        verify.verify_payload_sha256(out, "oracle_out")
        mod, ast_info = verify.load_and_audit_oracle(STUDY_DIR)
        self.assertTrue(ast_info["pure_q_ast_pass"])
        self.assertGreater(ast_info["ast_nodes_walked"], 500)
        self.assertEqual(mod.run_oracle()["payload_sha256"], out["payload_sha256"])

    def test_exact_q_split_overlap_fail_closed(self) -> None:
        with self.assertRaises(oracle.PlatonicOracleError) as ctx:
            oracle.verify_split_disjointness([0, 1, 2], [2, 3], [4, 5], 6)
        self.assertEqual(ctx.exception.err_code, "SPLIT_OVERLAP")

    def test_strict_json_eq_type_strictness(self) -> None:
        self.assertFalse(verify.strict_json_eq(True, 1))
        self.assertFalse(verify.strict_json_eq(False, 0))
        self.assertFalse(verify.strict_json_eq(1, 1.0))
        self.assertTrue(verify.strict_json_eq({"a": [1, True, 0.5]}, {"a": [1, True, 0.5]}))
        with self.assertRaises(verify.PlatonicVerifyError):
            verify.require_finite_number(True, "NUM_ERR", "flag")

    # --- 18 Pre-Registered R5 Adversarial Negative Controls ---

    def test_R5_CTRL_01_FLOAT_IN_ORACLE(self) -> None:
        src = "def f():\n    return 0.5\n"
        self._expect_verify_code("AST_FLOAT_LITERAL", verify.audit_pure_q_ast, src, "mut.py")

    def test_R5_CTRL_02_BARE_ASSERT_IN_ORACLE(self) -> None:
        src = "def f(x):\n    assert x > 0\n    return x\n"
        self._expect_verify_code("AST_BARE_ASSERT", verify.audit_pure_q_ast, src, "mut.py")

    def test_R5_CTRL_03_DIV_OP_IN_ORACLE(self) -> None:
        src = "def f(a, b):\n    return a / b\n"
        self._expect_verify_code("AST_FORBIDDEN_BINOP", verify.audit_pure_q_ast, src, "mut.py")

    def test_R5_CTRL_04_POW_FLOAT_IN_ORACLE(self) -> None:
        src_pow = "def f(a):\n    return a ** 2\n"
        self._expect_verify_code("AST_FORBIDDEN_BINOP", verify.audit_pure_q_ast, src_pow, "mut.py")
        src_call = "def f(a):\n    return pow(a, 2)\n"
        self._expect_verify_code("AST_FORBIDDEN_CALL", verify.audit_pure_q_ast, src_call, "mut.py")

    def test_R5_CTRL_05_NESTED_DUP_DEF_IN_ORACLE(self) -> None:
        src = "def outer():\n    if True:\n        def g():\n            return 1\n        def g():\n            return 2\n"
        self._expect_verify_code("AST_DUP_DEF", verify.audit_pure_q_ast, src, "mut.py")

    def test_R5_CTRL_06_FORBIDDEN_IMPORT_IN_ORACLE(self) -> None:
        src_os = "import os\ndef f():\n    return 1\n"
        self._expect_verify_code("AST_FORBIDDEN_IMPORT", verify.audit_pure_q_ast, src_os, "mut.py")
        src_sqrt = "import math\ndef f(x):\n    return math.sqrt(x)\n"
        self._expect_verify_code("AST_FORBIDDEN_ATTR_CALL", verify.audit_pure_q_ast, src_sqrt, "mut.py")

    def test_R5_CTRL_07_DUNDER_BYPASS_IN_ORACLE(self) -> None:
        src_dunder = "def f(x):\n    return x.__class__\n"
        self._expect_verify_code("AST_FORBIDDEN_ATTR", verify.audit_pure_q_ast, src_dunder, "mut.py")
        src_fmt = "def f(x):\n    return '{}'.format(x)\n"
        self._expect_verify_code("AST_FORBIDDEN_ATTR_CALL", verify.audit_pure_q_ast, src_fmt, "mut.py")

    def test_R5_CTRL_08_JSON_LOADS_UNSAFE_IN_ORACLE(self) -> None:
        src = "import json\ndef f(s):\n    return json.loads(s)\n"
        self._expect_verify_code("AST_UNGUARDED_JSON_LOADS", verify.audit_pure_q_ast, src, "mut.py")

    def test_R5_CTRL_09_ABSENT_ORACLE_FAIL_CLOSED(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self._expect_verify_code("ORACLE_MISSING", verify.load_and_audit_oracle, pathlib.Path(td))

    def test_R5_CTRL_10_SYMLINK_O_NOFOLLOW(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            real_f = tdp / "real.txt"
            real_f.write_text("ok\n", encoding="utf-8")
            link_f = tdp / "link.txt"
            os.symlink(str(real_f), str(link_f))
            self._expect_verify_code("SYMLINK_FORBIDDEN", verify._read_regular_bytes, link_f)
            self._expect_verify_code("SYMLINK_FORBIDDEN", verify.audit_workspace_hygiene, tdp)

    def test_R5_CTRL_11_LEAN_SORRY_IN_CODE(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Bad.lean"
            p.write_text("theorem bad : 1 = 1 := by sorry\n", encoding="utf-8")
            self._expect_verify_code("LEAN_SORRY", verify.audit_lean_source_static, p)
            p2 = pathlib.Path(td) / "BadInterp.lean"
            p2.write_text('def s := s!"hello {sorry}"\n', encoding="utf-8")
            self._expect_verify_code("LEAN_SORRY", verify.audit_lean_source_static, p2)

    def test_R5_CTRL_12_LEAN_NESTED_COMMENT_AXIOM(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_ok = pathlib.Path(td) / "NestedOk.lean"
            p_ok.write_text("/- outer /- inner axiom fake : False -/ still comment -/\ntheorem ok : 1 = 1 := rfl\n", encoding="utf-8")
            res = verify.audit_lean_source_static(p_ok)
            self.assertEqual(res["theorem_count"], 1)
            p_bad = pathlib.Path(td) / "NestedBad.lean"
            p_bad.write_text("/- outer /- inner -/ outer -/ axiom fake : False\n", encoding="utf-8")
            self._expect_verify_code("LEAN_AXIOM", verify.audit_lean_source_static, p_bad)

    def test_R5_CTRL_13_LEAN_RAW_STRING_ESCAPED_NON_AXIOM(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_ok = pathlib.Path(td) / "RawOk.lean"
            p_ok.write_text('def a := r#"sorry axiom"#\ndef c := \'\\\'\'\ntheorem ok : 1 = 1 := rfl\n', encoding="utf-8")
            res = verify.audit_lean_source_static(p_ok)
            self.assertEqual(res["theorem_count"], 1)
            p_bad = pathlib.Path(td) / "RawBad.lean"
            p_bad.write_text('def a := r#"ok"#\ntheorem bad : 1 = 1 := by sorry\n', encoding="utf-8")
            self._expect_verify_code("LEAN_SORRY", verify.audit_lean_source_static, p_bad)

    def test_R5_CTRL_14_LEAN_FORBIDDEN_IMPORT_LEAN(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p1 = pathlib.Path(td) / "BadImp.lean"
            p1.write_text("import Lean.Meta\ntheorem ok : 1 = 1 := rfl\n", encoding="utf-8")
            self._expect_verify_code("LEAN_FORBIDDEN_IMPORT", verify.audit_lean_source_static, p1)
            p2 = pathlib.Path(td) / "MidImp.lean"
            p2.write_text("def x := 1\nimport PlatonicGaugeBridge\n", encoding="utf-8")
            self._expect_verify_code("LEAN_MIDFILE_IMPORT", verify.audit_lean_source_static, p2, ("PlatonicGaugeBridge",))

    def test_R5_CTRL_15_LEAN_PACKAGES_NON_EMPTY(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            for fn in ("PlatonicGaugeBridge.lean", "VerifyAxioms.lean", "lakefile.toml", "lean-toolchain"):
                shutil.copy2(STUDY_DIR / "lean" / fn, tdp / fn)
            (tdp / "lake-manifest.json").write_text('{"version":"1.3.0","packages":[{"name":"mathlib"}]}\n', encoding="utf-8")
            prereg, _ = verify.strict_load_json_file(STUDY_DIR / "prereg_platonic_wsp_interp_v1.json")
            self._expect_verify_code("LEAN_PACKAGES_NONEMPTY", verify.verify_lean_library, tdp, prereg["lean_spec"], False)

    def test_R5_CTRL_16_JSON_NAN_INF_NEG_ZERO_DUP_KEY(self) -> None:
        self._expect_verify_code("JSON_NONFINITE", verify.strict_load_json_bytes, b'{"x": NaN}')
        self._expect_verify_code("JSON_NONFINITE", verify.strict_load_json_bytes, b'{"x": Infinity}')
        self._expect_verify_code("JSON_NONFINITE", verify.strict_load_json_bytes, b'{"x": 1e999}')
        self._expect_verify_code("JSON_FLOAT_UNDERFLOW", verify.strict_load_json_bytes, b'{"x": 1e-999}')
        self._expect_verify_code("JSON_NEG_ZERO", verify.strict_load_json_bytes, b'{"x": -0.0}')
        self._expect_verify_code("JSON_DUP_KEY", verify.strict_load_json_bytes, b'{"x": 1, "x": 2}')

    def test_R5_CTRL_17_PAYLOAD_SHA_TAMPER(self) -> None:
        obj = {"a": 1, "b": "ok"}
        obj["payload_sha256"] = verify.sha256_hex(verify.canonical_json_bytes(obj))
        self.assertEqual(verify.verify_payload_sha256(obj, "ok"), obj["payload_sha256"])
        obj["a"] = 2
        self._expect_verify_code("PAYLOAD_SHA_MISMATCH", verify.verify_payload_sha256, obj, "tampered")

    def test_R5_CTRL_18_HOME_USER_LITERAL_LEAK(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            leak = "/" + "ho" + "me/" + "alice/secret"
            (tdp / "note.txt").write_text(f"path={leak}\n", encoding="utf-8")
            self._expect_verify_code("HOST_PATH_LEAK", verify.audit_workspace_hygiene, tdp)

    def test_R5_EXTRA_ROGUE_STDLIB_SHADOW_PY(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            (tdp / "hashlib.py").write_text("def sha256(x):\n    return None\n", encoding="utf-8")
            self._expect_verify_code("ROGUE_PY_FILE", verify.audit_workspace_hygiene, tdp)

    def test_lean_static_audit_passes_real_library_and_never_claims_live(self) -> None:
        prereg, _ = verify.strict_load_json_file(STUDY_DIR / "prereg_platonic_wsp_interp_v1.json")
        res = verify.verify_lean_library(STUDY_DIR / "lean", prereg["lean_spec"], run_live=False)
        self.assertEqual(res["axiom_verification_mode"], "static_only")
        self.assertFalse(res["live_lean_verified"])
        self.assertGreaterEqual(res["theorem_count"], 120)
        self.assertIsNone(res["leanchecker_rc_lib"])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestExactQOracleAndR5Controls)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
