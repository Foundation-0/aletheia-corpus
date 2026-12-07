#!/usr/bin/env python3
"""Unit, Hygiene, and R5 Adversarial Refusal Tests for Track S176 Stage-1 Harness."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s176_vixhal_stage1 as s176  # noqa: E402


class TrackS176HygieneTests(unittest.TestCase):
    """Static gate checks: zero bare asserts, zero floats, zero home-path leaks, LF line endings."""

    def test_scripts_zero_bare_asserts_zero_floats_zero_home_leaks(self) -> None:
        forbidden_home = "/home/" + "shahid"
        for fname in ("s176_vixhal_stage1.py", "test_s176_stage1.py"):
            path = TRACK_DIR / fname
            raw = s176.read_bytes_nofollow(path)
            self.assertNotIn(b"\r", raw, f"CRLF detected in {fname}")
            text = raw.decode("utf-8")
            self.assertNotIn(forbidden_home, text, f"Home path leak in {fname}")
            tree = ast.parse(text, filename=fname)
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], f"Bare asserts in {fname}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"Float literals in {fname}: {float_consts}")
            self.assertEqual(float_calls, [], f"float() calls in {fname}: {float_calls}")

    def test_prereg_json_strict_no_floats(self) -> None:
        prereg_path = TRACK_DIR / "PREREG_W22_VIXHAL_MATH.json"
        raw = s176.read_bytes_nofollow(prereg_path)
        self.assertNotIn(b"\r", raw)
        obj = s176.loads_strict_no_float_json(raw.decode("utf-8"))
        self.assertEqual(obj["prereg_id"], "PREREG-W22-VIXHAL-MATH")
        self.assertEqual(obj["track_id"], "TRACK-S176")


class ZoneBIoAndCliTests(unittest.TestCase):
    """Zone-B JSON/symlink guards and strict CLI flag refusal tests."""

    def test_strict_json_rejects_floats_nans_and_duplicate_keys(self) -> None:
        with self.assertRaises(s176.Stage1Error) as ctx_f:
            s176.loads_strict_no_float_json('{"a": 1.25}')
        self.assertEqual(ctx_f.exception.code, "JSON_FLOAT_FORBIDDEN")

        with self.assertRaises(s176.Stage1Error) as ctx_n:
            s176.loads_strict_no_float_json('{"a": NaN}')
        self.assertEqual(ctx_n.exception.code, "JSON_FLOAT_FORBIDDEN")

        with self.assertRaises(s176.Stage1Error) as ctx_d:
            s176.loads_strict_no_float_json('{"a": 1, "a": 2}')
        self.assertEqual(ctx_d.exception.code, "JSON_DUPLICATE_KEY")

    def test_open_nofollow_rejects_symlink_target_and_parent(self) -> None:
        with tempfile.TemporaryDirectory(prefix="s176_sym_") as tmp:
            tdir = Path(tmp)
            real_file = tdir / "real.txt"
            real_file.write_text("ok\n", encoding="utf-8")
            sym_file = tdir / "link.txt"
            os.symlink(real_file, sym_file)
            with self.assertRaises(s176.Stage1Error) as ctx:
                s176.read_bytes_nofollow(sym_file)
            self.assertEqual(ctx.exception.code, "SYMLINK_REJECTED")

            real_sub = tdir / "sub"
            real_sub.mkdir()
            (real_sub / "a.txt").write_text("ok\n", encoding="utf-8")
            sym_sub = tdir / "sub_link"
            os.symlink(real_sub, sym_sub)
            with self.assertRaises(s176.Stage1Error) as ctx_p:
                s176.read_bytes_nofollow(sym_sub / "a.txt")
            self.assertEqual(ctx_p.exception.code, "SYMLINK_REJECTED")

    def test_cli_allow_abbrev_false_rejects_abbreviations_and_unknown(self) -> None:
        script = str(TRACK_DIR / "s176_vixhal_stage1.py")
        p_abbr = subprocess.run(
            [sys.executable, "-I", "-B", script, "--ch"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertNotEqual(p_abbr.returncode, 0)
        p_unk = subprocess.run(
            [sys.executable, "-I", "-B", script, "--bogus-flag"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertNotEqual(p_unk.returncode, 0)


class ExpQ52aUnitAndR5Tests(unittest.TestCase):
    """Exact Q(sqrt(15)) algebra, Prop 5.2 tightening, Sturm, Sylvester & R5 controls."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.forms = s176.build_exact_hopf_forms()
        cls.certifier = s176.ExactProp52Certifier(cls.forms)

    def test_tail_bug_audit_and_closed_form_collapse(self) -> None:
        tail = s176.run_tail_bug_audit()
        self.assertTrue(tail["main_buggy_underestimates_n81_to_100"])
        self.assertTrue(tail["pr1_fixed_bounds_infinite_tail"])
        self.assertTrue(tail["r5_main_buggy_rejected"])

        collapse = s176.verify_closed_form_collapse(self.forms)
        self.assertTrue(collapse["max_abs_err_lt_1e_65"])
        self.assertTrue(collapse["fx_fy_exact_u_reflection_symmetry"])

    def test_prop52_sharp_witness_and_r5_refusals(self) -> None:
        res_base = self.certifier.certify(Fraction(1, 100), Fraction(3, 10))
        self.assertTrue(res_base["certified"])
        self.assertLessEqual(res_base["leaf_boxes"], 100)
        self.assertLessEqual(res_base["boxes_checked"], 200)

        res_sharp = self.certifier.certify(Fraction(1, 100), Fraction(589, 1000))
        self.assertTrue(res_sharp["certified"])

        res_ext = self.certifier.certify(Fraction(1, 80), Fraction(3, 10))
        self.assertTrue(res_ext["certified"])

        # R5 negative controls
        r5_wall = self.certifier.certify(Fraction(1, 58), Fraction(0))
        self.assertFalse(r5_wall["certified"])
        self.assertIsNotNone(r5_wall["counterexample_witness"])
        self.assertLess(Fraction(r5_wall["counterexample_witness"]["G_ub"]), Fraction(0))

        r5_over = self.certifier.certify(Fraction(1, 100), Fraction(3, 5))
        self.assertFalse(r5_over["certified"])
        self.assertIsNotNone(r5_over["counterexample_witness"])
        self.assertLess(Fraction(r5_over["counterexample_witness"]["G_ub"]), Fraction(3, 5))

    def test_sylvester_sturm_and_mod_rank_r5_controls(self) -> None:
        H = s176._jet4_clean_room_hessian(Fraction(1, 100), Fraction(1))
        self.assertEqual(s176.sylvester_inertia_rat(H), [4, 0, 0])
        H_bad = [list(row) for row in H]
        H_bad[0][0] -= Fraction(1000)
        self.assertNotEqual(s176.sylvester_inertia_rat(H_bad), [4, 0, 0])

        # Sturm: (u - 1/2)*(u + 1/2) = -1/4 + u^2 has 2 roots in [-1, 1]; u^2 + 1 has 0
        self.assertEqual(
            s176.sturm_root_count_on_closed([Fraction(-1, 4), Fraction(0), Fraction(1)], Fraction(-1), Fraction(1)),
            2,
        )
        self.assertEqual(
            s176.sturm_root_count_on_closed([Fraction(1), Fraction(0), Fraction(1)], Fraction(-1), Fraction(1)),
            0,
        )

        # Modular rank test over F_1073741789
        p = s176.HEPP_PRIMES[0]
        mat3 = [[1, 0, 0], [0, 2, 0], [1, 2, 3]]
        self.assertEqual(s176.mod_rank_int_matrix(mat3, p), 3)
        self.assertEqual(s176.mod_rank_int_matrix(mat3[:2], p), 2)


class ExpQ52bUnitAndR5Tests(unittest.TestCase):
    """Exact graph structure, K4/7-loop Hepp vs brute-force, EPW, Martin/c2 & Lean R5 tests."""

    def test_k4_hepp_and_epw_r5_corruptions(self) -> None:
        k4_spec = s176.SMALL_SPECS[0]
        edges = s176.parse_graph_edges(k4_spec["graph"])
        nv_d, des = s176.decomplete_graph(edges, 0)
        flat_res = s176.hepp_flat_dp_exact(nv_d, des, collect_rank_counts=True)
        brute = s176.hepp_subset_bruteforce_small(nv_d, des)
        self.assertEqual(flat_res["exact_fraction_str"], "84")
        self.assertEqual(Fraction(flat_res["exact_fraction_str"]), brute)

        by_rk = s176.enumerate_graphic_flats_small(nv_d, des)
        epw = s176.epw_poset_exact(by_rk)
        self.assertEqual(epw["total_flats"], 15)
        self.assertEqual(epw["z_1"], 7)

        with self.assertRaises(s176.Stage1Error) as ctx_a:
            s176.epw_poset_exact(by_rk, corrupt_antisym=True)
        self.assertEqual(ctx_a.exception.code, "EPW_ANTISYMMETRY_FAIL")

        with self.assertRaises(s176.Stage1Error) as ctx_p:
            s176.epw_poset_exact(by_rk, corrupt_palindrome=True)
        self.assertEqual(ctx_p.exception.code, "ZPOLY_PALINDROME_FAIL")

    def test_pair3_martin_trees_c2_and_structure_r5_tamper(self) -> None:
        ga_edges = s176.parse_graph_edges(s176.PAIR_SPECS[2][0]["graph"])
        gb_edges = s176.parse_graph_edges(s176.PAIR_SPECS[2][1]["graph"])
        st_a = s176.check_completed_primitive_pure(ga_edges)
        st_b = s176.check_completed_primitive_pure(gb_edges)
        self.assertEqual(st_a["smallest_nontrivial_cut"], 6)
        self.assertEqual(st_b["smallest_nontrivial_cut"], 6)

        m1_a = s176.martin_recursion_exact(ga_edges, 1)
        m1_b = s176.martin_recursion_exact(gb_edges, 1)
        self.assertEqual(m1_a, 71544)
        self.assertEqual(m1_b, 71604)
        self.assertEqual(s176.martin_trees_exact(ga_edges, 0), m1_a)
        self.assertEqual(s176.martin_trees_exact(gb_edges, 0), m1_b)
        self.assertEqual(s176.c2_invariant_exact(m1_a, 2), 0)
        self.assertEqual(s176.c2_invariant_exact(m1_b, 2), 0)

        tampered = list(ga_edges)
        tampered[4] = (tampered[4][0], 14)
        with self.assertRaises(s176.Stage1Error):
            s176.check_completed_primitive_pure(tampered)

    def test_lean_static_audit_and_r5_rejections(self) -> None:
        clean = s176.static_lean_audit(s176.HEPP_KERNEL_CORE_LEAN)
        self.assertTrue(clean["passed"])

        bad_nd = s176.static_lean_audit(s176.HEPP_KERNEL_CORE_LEAN + "\ntheorem t : 1=1 := by native_decide\n")
        self.assertFalse(bad_nd["passed"])
        self.assertIn("LEAN4_NATIVE_DECIDE", bad_nd["findings"])

        bad_sorry = s176.static_lean_audit("theorem t : 1=1 := by sorry\n")
        self.assertFalse(bad_sorry["passed"])
        self.assertIn("LEAN4_SORRY", bad_sorry["findings"])

        bad_imp = s176.static_lean_audit("import Mathlib.Data.Nat.Basic\ndef x := 1\n")
        self.assertFalse(bad_imp["passed"])
        self.assertIn("LEAN4_NON_INIT_IMPORT", bad_imp["findings"])


class ArtifactConsistencyTests(unittest.TestCase):
    """Validate STAGE1_VERDICT.json & STAGE1_REPORT.md bindings and SHA-256 integrity."""

    def test_verdict_and_report_integrity(self) -> None:
        v_path = TRACK_DIR / "STAGE1_VERDICT.json"
        r_path = TRACK_DIR / "STAGE1_REPORT.md"
        if not v_path.exists() or not r_path.exists():
            self.skipTest("STAGE1_VERDICT.json not yet emitted (--write)")

        v_raw = s176.read_bytes_nofollow(v_path)
        r_text = s176.read_bytes_nofollow(r_path).decode("utf-8")
        self.assertNotIn("/home/" + "shahid", v_raw.decode("utf-8"))
        self.assertNotIn("/home/" + "shahid", r_text)

        verdict = s176.loads_strict_no_float_json(v_raw.decode("utf-8"))
        core = {k: val for k, val in verdict.items() if k != "verdict_sha256"}
        recomputed_sha = s176.sha256_bytes(s176.canonical_json_bytes(core))
        self.assertEqual(verdict["verdict_sha256"], recomputed_sha)
        self.assertIn(recomputed_sha, r_text)

        self.assertEqual(verdict["overall_gate_summary"]["EXP-Q52a"], "PROMOTE_TO_STAGE2")
        self.assertEqual(verdict["overall_gate_summary"]["EXP-Q52a_full_N_constructive"], "OBSTRUCTION_IDENTIFIED")
        self.assertEqual(verdict["overall_gate_summary"]["EXP-Q52b"], "PROMOTE_TO_STAGE2")
        self.assertEqual(verdict["overall_gate_summary"]["EXP-Q52b_13loop_lean_0native_under_60s"], "KILL_FALSIFIED")

        qa = verdict["experiments"]["EXP-Q52a"]
        qb = verdict["experiments"]["EXP-Q52b"]
        self.assertEqual(qb["pair3_exact_hepp_flat_dp"]["exact_fraction"], "5237427787193/1944")
        self.assertEqual(qb["s161_flat_flag_bridge_pair3"]["ga_z1_hyperplanes"], 2030)
        self.assertEqual(qb["s161_flat_flag_bridge_pair3"]["gb_z1_hyperplanes"], 1997)
        self.assertTrue(qb["lean4_zero_native_decide_probe"]["core_kernel_compiled_under_60s"])
        self.assertIn("589/1000", r_text)
        self.assertIn("5237427787193/1944", r_text)
        self.assertIn("2030", r_text)
        self.assertIn("1997", r_text)
        self.assertEqual(qa["prop52_box_reduction_vs_upstream"]["upstream_arb_boxes"], 34150)

        # Ensure report matches canonical render deterministically
        self.assertEqual(s176.render_stage1_report(verdict) + "\n", r_text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
