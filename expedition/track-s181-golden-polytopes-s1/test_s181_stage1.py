#!/usr/bin/env python3
"""Track S181 (EXP-Q75a/b/c) R5 Must-Fail & Verification Suite.

Zero bare asserts, zero unseeded RNG, pure Python 3 stdlib, deterministic across
python3 -I -B, python3 -I -O -B, and python3 -I -B -W error.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s181_golden_polytopes as mod  # noqa: E402

EXACT_ZERO_FLOAT_DEFS = frozenset({
    "QSqrt5",
    "q4_mul",
    "q4_conj",
    "q4_norm_sq",
    "_build_exact_polytopes_qsqrt5",
    "bareiss_det_exact_q",
    "invert_matrix_exact_q",
    "_sphere_monomial_integral_q",
    "_gen_exponents",
    "verify_s3_spherical_design_exact",
    "_build_canonical_e8_roots_q",
    "verify_e8_spherical_7design_exact",
    "_match_dynkin_bourbaki_order",
    "_verify_plastic_ratio_polynomials_exact",
    "run_exp_q75a_exact",
})


class TestS181Stage1(unittest.TestCase):
    """Fail-closed R1-R5 tests for Track S181 EXP-Q75a/b/c."""

    def test_01_ast_purity_zero_asserts_and_zero_floats_in_q75a(self) -> None:
        for fname in ("s181_golden_polytopes.py", "test_s181_stage1.py"):
            src = (TRACK_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(bare_asserts), 0, f"{fname} must have 0 bare asserts")
            if fname == "s181_golden_polytopes.py":
                checked = set()
                for node in tree.body:
                    if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in EXACT_ZERO_FLOAT_DEFS:
                        checked.add(node.name)
                        for sub in ast.walk(node):
                            if isinstance(sub, ast.Constant) and type(sub.value) is float:
                                self.fail(f"float constant in exact function {node.name}")
                            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                                self.fail(f"float() call in exact function {node.name}")
                self.assertEqual(checked, EXACT_ZERO_FLOAT_DEFS)

    def test_02_r5_strict_types_qsqrt5_json_and_symlink_refusals(self) -> None:
        with self.assertRaises(mod.S181Error) as c_bool:
            mod.require_strict_int(True, "n")
        self.assertEqual(c_bool.exception.code, "STRICT_INT_REQUIRED")

        with self.assertRaises(mod.S181Error) as c_flt:
            mod.require_fraction(0.25, "q")
        self.assertEqual(c_flt.exception.code, "FLOAT_FORBIDDEN")

        with self.assertRaises(mod.S181Error) as c_str_flt:
            mod.require_fraction("0.25", "q")
        self.assertEqual(c_str_flt.exception.code, "BAD_FRACTION_STR")

        with self.assertRaises(mod.S181Error) as c_den0:
            mod.require_fraction("1/0", "q")
        self.assertEqual(c_den0.exception.code, "BAD_FRACTION_DEN")

        with self.assertRaises(mod.S181Error) as c_qs_flt:
            mod.QSqrt5(1.0, 0, 1)  # type: ignore[arg-type]
        self.assertEqual(c_qs_flt.exception.code, "QSQRT5_TYPE")

        with self.assertRaises(mod.S181Error) as c_qs_z:
            mod.QSqrt5(1, 0, 0)
        self.assertEqual(c_qs_z.exception.code, "QSQRT5_ZERO_DIV")

        with self.assertRaises(mod.S181Error) as c_qs_inv:
            mod.ZS0.inv()
        self.assertEqual(c_qs_inv.exception.code, "QSQRT5_ZERO_INV")

        with self.assertRaises(mod.S181Error) as c_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S181Error) as c_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S181Error) as c_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S181Error) as c_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S181Error) as c_jf:
            mod.parse_json_bytes_strict(b'{"a":1.5}', "jf", forbid_floats=True)
        self.assertEqual(c_jf.exception.code, "JSON_FLOAT_FORBIDDEN")

        with tempfile.TemporaryDirectory(prefix="s181_r5_") as td:
            root = Path(td)
            real_f = root / "real.json"
            real_f.write_text('{"a": 1}\n', encoding="utf-8")
            sym_f = root / "sym.json"
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S181Error) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

            with self.assertRaises(mod.S181Error) as c_dir:
                mod.read_regular_bytes_nofollow(root)
            self.assertEqual(c_dir.exception.code, "NON_REGULAR_FILE")

    def test_03_exact_qsqrt5_11design_e8_bijection_and_must_fail_mutant(self) -> None:
        res = mod.run_exp_q75a_exact()
        self.assertEqual(res["verdict"], "PROMOTE_TO_STAGE2")
        self.assertEqual(res["icosian_group_2I"]["order"], 120)
        self.assertEqual(res["icosian_group_2I"]["multiplication_closure_pairs_verified"], 14400)
        self.assertTrue(res["icosian_group_2I"]["multiplication_closure_exact"])
        self.assertEqual(res["subgroup_tower_and_h3_quotient"]["index_2t_in_2i_cosets"], 5)
        self.assertEqual(res["subgroup_tower_and_h3_quotient"]["h3_so3_quotient_order"], 60)

        sd = res["spherical_designs_exact"]
        self.assertEqual(sd["B4_hypercube"]["exact_design_strength_t"], 3)
        self.assertEqual(sd["B4_hypercube"]["first_failing_degree"], 4)
        self.assertEqual(sd["D4_24cell_2T"]["exact_design_strength_t"], 5)
        self.assertEqual(sd["D4_24cell_2T"]["first_failing_degree"], 6)
        self.assertEqual(sd["H4_600cell_2I"]["exact_design_strength_t"], 11)
        self.assertEqual(sd["H4_600cell_2I"]["first_failing_degree"], 12)
        self.assertEqual(sd["E8_240roots_S7"]["exact_design_strength_t"], 7)

        mp = res["moody_patera_e8_bijection"]
        self.assertEqual(mp["total_icosians_union"], 240)
        self.assertEqual(mp["e8_gram_det_q"], "1/1")
        self.assertTrue(mp["explicit_bijection_to_240_canonical_e8"])
        self.assertTrue(mp["all_28920_inner_products_preserved"])

        # Must-fail R5 mutant: corrupting one 2I vertex breaks spherical 11-design immediately
        poly = mod._build_exact_polytopes_qsqrt5()
        bad_2i = list(poly["H4_600cell_2I"])
        bad_2i[0] = (mod.ZS0, mod.ZS0, mod.ZS0, mod.ZS0)
        bad_design = mod.verify_s3_spherical_design_exact("mutated_2I", bad_2i, max_degree=4)
        self.assertLess(bad_design["exact_design_strength_t"], 11)

    def test_04_track_s174_decode_cost_audit_and_verdict_tamper_rejection(self) -> None:
        audit = mod.compute_silicon_decode_cost_table()
        expected_methods = {
            "B4_Hypercube_Gain", "D4_24cell_Gain", "H4_600cell_1shell", "H4_BlockH4_600cell_1shell", "E8_Icosian_Gain",
            "B4_Cartesian_2bit", "D4_24cell_10shell", "H4_600cell_2shell", "H4_600cell_PhiShell", "H4_BlockH4_600cell_2shell",
            "E8_Lattice_Ball_2bpw", "A16_BlockH4_2bpw",
            "B4_Unrot_RTN_45bpw", "B4_BlockH4_RTN_45bpw", "D4_Lattice_45bpw", "H4_600cell_2Stage_45bpw",
            "E8_Lattice_45bpw", "SiliQuant_A16_BlockH4_45bpw",
        }
        self.assertTrue(expected_methods.issubset(set(audit.keys())))
        self.assertEqual(audit["SiliQuant_A16_BlockH4_45bpw"]["fp16_lut_bytes"], 0)
        self.assertEqual(audit["SiliQuant_A16_BlockH4_45bpw"]["track_s174_classification"], "SILICON_VIABLE")
        self.assertEqual(audit["H4_600cell_1shell"]["fp16_lut_bytes"], 960)
        self.assertTrue(audit["H4_600cell_1shell"]["lut_le_4kib"])
        self.assertEqual(audit["H4_600cell_1shell"]["slot_waste_fraction_q"], "1/16")
        self.assertEqual(audit["E8_Lattice_Ball_2bpw"]["track_s174_classification"], "GALACTIC_GEOMETRY")

        with tempfile.TemporaryDirectory(prefix="s181_tamper_") as td:
            bad_v = Path(td) / "bad_verdict.json"
            bad_doc = {
                "deterministic_payload_sha256": "0" * 64,
                "payload": {
                    "schema": mod.SCHEMA_VERDICT,
                    "track_id": mod.TRACK_ID,
                    "prereg_sha256": "0" * 64,
                },
            }
            bad_v.write_text(json.dumps(bad_doc) + "\n", encoding="utf-8")
            with self.assertRaises(mod.S181Error) as c_tamper:
                mod.check_verdict_file(bad_v)
            self.assertEqual(c_tamper.exception.code, "VERDICT_SHA_MISMATCH")

    def test_05_cli_selftest_and_live_verdict_if_present(self) -> None:
        out_s = io.StringIO()
        err_s = io.StringIO()
        with redirect_stdout(out_s), redirect_stderr(err_s):
            rc_ok = mod.main(["--selftest"])
            rc_bad = mod.main(["--unknown-flag"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(rc_bad, 2)
        parsed = json.loads(out_s.getvalue())
        self.assertEqual(parsed["status"], "PASS")
        self.assertEqual(parsed["icosian_order"], 120)

        verdict_p = TRACK_DIR / "STAGE1_VERDICT.json"
        if verdict_p.is_file():
            chk = mod.check_verdict_file(verdict_p)
            self.assertEqual(chk["status"], "PASS")


if __name__ == "__main__":
    unittest.main(verbosity=2)
