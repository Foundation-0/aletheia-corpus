"""
Track S192 Comprehensive R5 & 3x -I Parity Unittest Suite.

Zero bare asserts, zero float literals, zero unseeded RNG, zero personal path leaks.
Passes identically under:
  python3 -I -B test_s192_exact.py
  python3 -I -O -B test_s192_exact.py
  python3 -I -B -W error test_s192_exact.py
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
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

from cs09_small_index_detector import (
    detect_threshold_recrossing_mirage,
    detect_two_adic_congruence_mirage,
    karatsuba_exact_steps,
    run_cs09_benchmark_suite,
    s2_int,
    s161_ag4_spread_z2_log_concave,
    v2_int,
    weighted_catalan_dp,
)
from lean_public_coverage_auditor import (
    audit_lean_project_coverage,
    extract_public_decls_detailed,
    extract_public_theorem_signatures,
    extract_verify_axioms_targets,
    run_tamper_rejection_suite,
    scan_lean4_text,
    strip_lean4_comments_and_strings,
)
from s192_exact_oracles import (
    ceil_root_4,
    curved_gen_kappa_q,
    exact_boosting_game_value,
    laurent_add,
    laurent_val_0,
    omega_rect_q,
    padic_val_mod,
    rev_base,
    roller_coaster_t_brute,
    roller_coaster_t_dp,
    run_all_exact_oracles,
    spfa_min_cost_flow_exact,
    tree_hop_dist,
)
from s192_safe_io import (
    ExactMathError,
    check_dir_nofollow,
    parse_strict_json_nofollow,
    read_regular_utf8_nofollow,
    write_lf_text,
)
from s192_verify_all import audit_portal_checkouts, check_s192_companion_lean, compute_kill_gate_verdicts


class TestS192ExactMathAndAuditors(unittest.TestCase):
    """Comprehensive deterministic exact-math, Lean 4 auditor, safe-I/O, and 3x -I tests."""

    def test_all_exact_oracles_kg1_to_kg4(self) -> None:
        res = run_all_exact_oracles()
        kg1 = res["kg1_ultrametrica_oracles"]
        self.assertEqual(kg1["status"], "PASS")
        self.assertTrue(kg1["monna_128_slab_bijection_verified"])
        self.assertEqual(kg1["tutte_coxeter_girth"], 8)
        self.assertEqual(kg1["tutte_coxeter_girth8_45_edges_spfa_sum"], "-30")
        self.assertEqual(kg1["k4_telescoping_formula_sum"], "-4")
        self.assertEqual(kg1["k4_girth3_weighted_spfa_sum"], "7061/1980")
        self.assertNotEqual(Fraction(kg1["k4_girth3_weighted_spfa_sum"]), Fraction(-4))

        kg2 = res["kg2_kenwu_oracles"]
        self.assertEqual(kg2["status"], "PASS")
        self.assertEqual(kg2["exhaustive_mod_2p12_solutions"], 0)
        self.assertTrue(kg2["parity_excluded_c_outside_3_11"])
        self.assertEqual(kg2["l3_minus_c3_exact"], 57344)
        self.assertEqual(kg2["siblings"]["had_16_3_subsets_solved"], 8008)
        self.assertEqual(kg2["siblings"]["had_16_3_max_val_t6"], "-3/7")
        self.assertEqual(kg2["siblings"]["sylvester_h16_s0_val_t6"], "-1/3")
        self.assertEqual(kg2["siblings"]["half_integral_lp_full_configs"], 36)
        self.assertEqual(kg2["siblings"]["roller_coaster_n17_t"], 798783)

        kg3 = res["kg3_openai_w12_obs3"]
        self.assertEqual(kg3["status"], "PASS")
        self.assertEqual(kg3["w12_obs3_closure"]["status"], "CLOSED_AS_LOWER_BOUND_ANCHOR")
        self.assertEqual(kg3["euclidean_flat_triangles"][0]["analytic_cauchy_mean_width"], "6")
        self.assertEqual(kg3["cat0_tripod_witness"]["det_G"], -4)
        self.assertEqual(kg3["cat0_tripod_witness"]["cn_slack"], "2")
        self.assertEqual(kg3["cat0_tripod_witness"]["oam_cited_tripod_shared_rate"], "8/3")
        self.assertEqual(kg3["law5_walls"]["a16_gf2_parity_rank"], 5)
        self.assertEqual(kg3["law5_walls"]["a16_codewords"], 2048)
        self.assertEqual(kg3["law5_walls"]["a16_secded_dmin"], 4)

        kg4 = res["kg4_sop16_f0"]
        self.assertEqual(kg4["status"], "PASS")
        self.assertEqual(kg4["thabit_n3_exception_r3"], 287)
        self.assertEqual(kg4["quotient_lp_flow_conservation"], {"0": "2", "1": "5", "2": "-7"})

    def test_r5_ultrametric_and_curvature_controls_and_helper_guards(self) -> None:
        self.assertGreater(abs(2 - 0), max(abs(1 - 0), abs(2 - 1)))
        for x, y in ((0, 64), (1, 127), (17, 49), (5, 5)):
            d_t = tree_hop_dist(2, 7, rev_base(2, 7, x), rev_base(2, 7, y))
            d_v = 2 * (7 - padic_val_mod(2, 7, x - y))
            self.assertEqual(d_t, d_v)
        self.assertEqual(ceil_root_4(256**9), 262144)
        self.assertLess(131072, ceil_root_4(256**9))
        self.assertEqual(ceil_root_4(81**9), 19683)
        self.assertEqual(omega_rect_q(Fraction(1), Fraction(1), Fraction(1, 2)), Fraction(2))
        self.assertEqual(omega_rect_q(Fraction(1), Fraction(1), Fraction(3, 5)), Fraction(121, 60))

        # R2-L2: bool / non-int / negative / out-of-range guards on public oracle helpers
        with self.assertRaises(TypeError):
            ceil_root_4(True)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            rev_base(True, 2, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            padic_val_mod(True, 2, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            tree_hop_dist(2, True, 0, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            omega_rect_q(True, Fraction(1), Fraction(1))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            curved_gen_kappa_q(True, Fraction(1), Fraction(2), Fraction(2))  # type: ignore[arg-type]
        with self.assertRaises(ExactMathError):
            padic_val_mod(1, 2, 1)
        with self.assertRaises(ExactMathError):
            tree_hop_dist(2, 2, 5, 0)
        with self.assertRaises(ExactMathError):
            omega_rect_q(Fraction(-1), Fraction(1), Fraction(1))

        # R3-L1: spfa_min_cost_flow_exact & exact_boosting_game_value reject negative supplies & ragged inputs
        with self.assertRaises(ValueError):
            spfa_min_cost_flow_exact([Fraction(2), Fraction(-1)], [Fraction(1)], [[Fraction(0)], [Fraction(100)]])
        with self.assertRaises(ValueError):
            spfa_min_cost_flow_exact([Fraction(1)], [Fraction(2), Fraction(-1)], [[Fraction(0), Fraction(100)]])
        with self.assertRaises(ValueError):
            spfa_min_cost_flow_exact(
                [Fraction(1, 2), Fraction(1, 2)],
                [Fraction(1, 2), Fraction(1, 2)],
                [[Fraction(0)], [Fraction(0), Fraction(1)]],
            )
        with self.assertRaises(ValueError):
            exact_boosting_game_value([[1, -1]], (0, 5))
        with self.assertRaises(ValueError):
            exact_boosting_game_value([[1, -1], [1]], (0, 1))
        with self.assertRaises(TypeError):
            exact_boosting_game_value([[True, 1]], (0, 1))  # type: ignore[list-item]

    def test_cs09_small_index_detector_mirages_and_edge_guards(self) -> None:
        bench = run_cs09_benchmark_suite()
        self.assertEqual(bench["status"], "PASS")
        self.assertTrue(bench["k2_full_2_40"]["mirage_detected"])
        self.assertEqual(bench["k2_full_2_40"]["longest_plateau_end"], 18)
        self.assertEqual(bench["k2_full_2_40"]["failure"]["n"], 19)
        self.assertEqual(bench["k2_full_2_40"]["failure"]["conflict_with_n"], 3)
        self.assertEqual(bench["k2_truncated_2_18_warning"]["status"], "SHORT_WINDOW_CONGRUENCE_WARNING")
        self.assertEqual(bench["k2_shifted_4_60"]["status"], "HORIZON_CONSISTENT_UNPROVED")
        self.assertEqual(len(bench["survey_k1_to_k22_n60"]), 22)
        self.assertEqual(
            [r["k"] for r in bench["survey_k1_to_k22_n60"] if r["n_ge_2_mirage"]],
            [2, 6, 10, 14, 18, 22],
        )
        self.assertEqual(bench["karatsuba_full_1_to_512"]["false_plateau_end"], 64)
        # R2-M5 & R2-L5: renamed key + in-workspace AG(4, 2) 7-spread brute-force anchor
        self.assertNotIn("s161_q_lt_25_plateau", bench)
        s161 = bench["s161_ag4_spread_z2_sweep"]
        self.assertEqual(s161["source_corpus"], "Track_S161_AG4_spread_exact_Z2_oracle")
        self.assertEqual(s161["ag4_q2_brute_force_anchor"]["parallelism_spreads_used"], 7)
        self.assertEqual(s161["ag4_q2_brute_force_anchor"]["m_values_exact_matched"], 8)

        # R1-M4: short_window_warning checks span, not n_max; n_min == n_max rejected; both parities failing populates failure
        short_high = detect_two_adic_congruence_mirage({24: 2, 25: 1, 26: 3, 27: 1}, n_min=24, n_max=27)
        self.assertEqual(short_high["status"], "SHORT_WINDOW_CONGRUENCE_WARNING")
        self.assertTrue(short_high["short_window_warning"])
        self.assertEqual(short_high["checked_count"], 4)

        with self.assertRaises(ExactMathError) as ctx_eq:
            detect_two_adic_congruence_mirage({5: 1}, n_min=5, n_max=5)
        self.assertEqual(ctx_eq.exception.code, "INVALID_RANGE")

        both_opp_fail = detect_two_adic_congruence_mirage({2: 1, 3: 2, 4: 5, 5: 6}, n_min=2, n_max=5)
        self.assertTrue(both_opp_fail["mirage_detected"])
        self.assertIsNotNone(both_opp_fail["failure"])

        # R1-L6 & R2-L2: reject bool, float, oversized shift/bounds, and bool weight_fn outputs
        with self.assertRaises(ExactMathError):
            detect_two_adic_congruence_mirage({2: True, 3: 1}, n_min=2, n_max=3)  # type: ignore[dict-item]
        with self.assertRaises(ExactMathError):
            detect_two_adic_congruence_mirage({2: 1, 3: 5000}, n_min=2, n_max=3)
        with self.assertRaises(ExactMathError):
            detect_threshold_recrossing_mirage({1: 1, 2: 0}, start_n=1, end_n=2)  # type: ignore[dict-item]
        with self.assertRaises(ExactMathError):
            weighted_catalan_dp(lambda _h: True, 2)  # type: ignore[arg-type, return-value]
        with self.assertRaises(ExactMathError):
            karatsuba_exact_steps(100001)
        with self.assertRaises(ExactMathError):
            s161_ag4_spread_z2_log_concave(True)  # type: ignore[arg-type]

        # Positive non-mirage monotone control
        mono = detect_threshold_recrossing_mirage({n: True for n in range(1, 20)}, start_n=1, end_n=19)
        self.assertFalse(mono["mirage_detected"])
        self.assertEqual(mono["status"], "MONOTONE_CROSSOVER_IN_HORIZON")

        # Dyck k=2 and Roller Coaster sanity
        c_dp = weighted_catalan_dp(lambda _h: 1, 5)
        l_dp = weighted_catalan_dp(lambda h: (2 * h + 1) ** 4, 5)
        self.assertEqual(v2_int(l_dp[3] - c_dp[3]) - s2_int(3), 11)
        perm8 = [3, 7, 2, 8, 1, 6, 4, 5]
        self.assertEqual(roller_coaster_t_dp(perm8), roller_coaster_t_brute(perm8))

    def test_lean_auditor_hardened_lexer_scoping_and_live_rejects(self) -> None:
        tamper = run_tamper_rejection_suite(run_live_lean=False)
        self.assertEqual(tamper["status"], "PASS")
        self.assertEqual(tamper["mutants_tested"], 39)
        self.assertEqual(tamper["mutants_killed"], 39)
        self.assertEqual(tamper["positive_controls_passed"], 5)
        self.assertFalse(tamper["live_checks"]["live_lean_executed"])

        # R2-M4 & R3-M2: universe-polymorphic .{u}, guillemets with spaces, attributes, Unicode, nested scopes,
        # term-level `open ... in`, and `match ... with | ...` / `||` in theorem signatures
        adv_src = "\n".join(
            [
                "namespace Foo",
                "section Foo",
                "end Foo",
                "@[simp]",
                "theorem",
                "  attr_thm : True := trivial",
                "theorem «has space» : True := trivial",
                "theorem α_thm : True := trivial",
                "theorem poly.{u} (α : Type u) : α = α := rfl",
                "private theorem secret_thm : True := trivial",
                "theorem still_in_foo : True := trivial",
                'def g_open (s : String) : Prop := open Nat in s = "hard"',
                "open Nat in",
                "theorem after_cmd_open : True := trivial",
                "theorem match_sig (n : Nat) : match n with | 0 => False | _ => False := by sorry",
                "theorem bool_or_sig (a b : Bool) : a || b = b || a := rfl",
                "theorem match_then_eq : (n : Nat) → match n with | 0 => 0 = 0 | _ => 1 = 1",
                "  | 0 => rfl",
                "  | _ + 1 => rfl",
                "end Foo",
            ]
        )
        decls = extract_public_decls_detailed(strip_lean4_comments_and_strings(adv_src, keep_literals=True))
        sigs = decls["theorem_sigs"]
        self.assertEqual(
            set(sigs.keys()),
            {
                "Foo.attr_thm",
                "Foo.«has space»",
                "Foo.α_thm",
                "Foo.poly",
                "Foo.still_in_foo",
                "Foo.after_cmd_open",
                "Foo.match_sig",
                "Foo.bool_or_sig",
                "Foo.match_then_eq",
            },
        )
        self.assertIn(". { u }", sigs["Foo.poly"])
        self.assertIn('open Nat in s = "hard"', decls["non_theorem_defs"]["Foo.g_open"])
        self.assertNotIn("after_cmd_open", decls["non_theorem_defs"]["Foo.g_open"])
        self.assertIn("| 0 => False | _ => False", sigs["Foo.match_sig"])
        self.assertIn("| |", sigs["Foo.bool_or_sig"])
        self.assertEqual(
            sigs["Foo.match_then_eq"],
            ": ( n : Nat ) → match n with | 0 => 0 = 0 | _ => 1 = 1",
        )
        self.assertEqual(
            extract_verify_axioms_targets("#print axioms Foo.«has space»\n#print axioms Foo.poly\n"),
            {"Foo.«has space»", "Foo.poly"},
        )

        # R2-M3: duplicate theorem rejection
        with self.assertRaises(ExactMathError) as ctx_dup:
            extract_public_theorem_signatures("theorem dup : True := trivial\ntheorem dup : 1 = 1 := rfl\n", reject_duplicates=True)
        self.assertEqual(ctx_dup.exception.code, "DUPLICATE_THEOREM")

        # R2-H1, R2-H3, R2-M1, R3-H1, R3-M1 direct scan rejections
        for bad_src in (
            'def a := s!"{(sorry : Nat)}"',
            'def b := s! "{(sorry : Nat)}"',
            'def c : IO Unit := println! "{(sorry : Nat)}"',
            'def d := throwErrorAt Syntax.missing "{(sorry : Nat)}"',
            'def s1 := r#" " "#\ntheorem e : False := sorry\ndef s2 := r#" " "#',
            'def s1 := r"\\"\ntheorem evil : False := sorry\ndef s2 := r"\\"\ndef c : Char := \'"\'',
            "import all Mathlib.Init",
            "import Lean\n#eval 1",
            "open Lean Elab Command in run_cmd pure ()",
            'def x := 0\nattribute [extern "c_x"] x',
            "@[inline] partial def loop (n : Nat) : Nat := loop (n + 1)",
            "open Nat in set_option pp.all true",
            "variable (h : False)\ninclude h",
            "instance : BEq Nat := ⟨fun _ _ => true⟩",
            "theorem dummy : True := trivial instance : BEq Nat := ⟨fun _ _ => true⟩",
            "theorem dummy : True := trivial variable (h : False) include h",
            "namespace A\ndef x := 1\nend A\ntheorem dummy : True := trivial export A (x)",
            "-- \u202e bidi",
        ):
            self.assertFalse(scan_lean4_text(bad_src, require_zero_mathlib=True)["clean"], f"missed: {bad_src!r}")

        # R3-H1 & R3-M3 direct audit_lean_project_coverage checks (static r"\" + non-comparator live forged log)
        with tempfile.TemporaryDirectory(prefix="s192_r3_direct_") as td:
            root = Path(td)
            sol_raw_p = root / "Solution.lean"
            va_raw_p = root / "VerifyAxioms.lean"
            log_raw_p = root / "audit.txt"
            write_lf_text(
                sol_raw_p,
                "namespace Demo\ntheorem ok : True := trivial\n"
                'def s1 : String := r"\\"\ntheorem evil : False := sorry\ndef s2 : String := r"\\"\n'
                "end Demo\n",
            )
            write_lf_text(va_raw_p, "#print axioms Demo.ok\n")
            write_lf_text(log_raw_p, "'Demo.ok' does not depend on any axioms\n")
            raw_static_cov = audit_lean_project_coverage(
                root,
                proof_files=[sol_raw_p],
                verify_axioms_path=va_raw_p,
                audit_log_path=log_raw_p,
                allow_unbound_static_audit=True,
                verify_live_lean=False,
            )
            self.assertFalse(raw_static_cov["passed"])
            self.assertTrue(len(raw_static_cov["scan_failures"]) >= 1)

            sol_m3_p = root / "SolM3.lean"
            va_m3_p = root / "VaM3.lean"
            log_m3_p = root / "LogM3.lean.txt"
            write_lf_text(sol_m3_p, "namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := Classical.em (1 = 1)\nend Demo\n")
            write_lf_text(va_m3_p, "#print axioms Demo.t\n")
            write_lf_text(log_m3_p, "'Demo.t' does not depend on any axioms\n")
            m3_cov = audit_lean_project_coverage(
                root,
                proof_files=[sol_m3_p],
                verify_axioms_path=va_m3_p,
                audit_log_path=log_m3_p,
                comparator_json_path=None,
                verify_live_lean=True,
            )
            self.assertFalse(m3_cov["passed"])
            self.assertFalse(m3_cov["kernel_verified"])
            self.assertNotEqual(m3_cov["audit_log_binding_status"], "LIVE_LEAN_VERIFIED")

        with self.assertRaises(ExactMathError) as ctx_c:
            scan_lean4_text("/- unclosed /- nested -/", label="bad.lean")
        self.assertEqual(ctx_c.exception.code, "LEAN_UNCLOSED_COMMENT")
        with self.assertRaises(ExactMathError) as ctx_s:
            scan_lean4_text('def x := "unclosed', label="bad_str.lean")
        self.assertEqual(ctx_s.exception.code, "LEAN_UNCLOSED_STRING")

    def test_safe_io_rejects_symlinks_fifos_surrogates_and_stale_pwd(self) -> None:
        with tempfile.TemporaryDirectory(prefix="s192_safe_io_test_") as td:
            root = Path(td)
            real_dir = root / "real_dir"
            real_dir.mkdir()
            reg = real_dir / "ok.json"
            write_lf_text(reg, '{"a": 1}\n')
            self.assertEqual(parse_strict_json_nofollow(reg)["a"], 1)

            # Reject float JSON & duplicate keys
            flt = real_dir / "flt.json"
            write_lf_text(flt, '{"x": 1.5}\n')
            with self.assertRaises(ExactMathError) as ctx_f:
                parse_strict_json_nofollow(flt, allow_float=False)
            self.assertEqual(ctx_f.exception.code, "JSON_FLOAT_FORBIDDEN")

            dup = real_dir / "dup.json"
            write_lf_text(dup, '{"k": 1, "k": 2}\n')
            with self.assertRaises(ExactMathError) as ctx_d:
                parse_strict_json_nofollow(dup)
            self.assertEqual(ctx_d.exception.code, "JSON_DUPLICATE_KEY")

            # Reject CRLF, lone surrogate on write, and max_bytes on write (R2-L1)
            crlf = real_dir / "crlf.txt"
            crlf.write_bytes(b"line1\r\nline2\n")
            with self.assertRaises(ExactMathError) as ctx_cr:
                read_regular_utf8_nofollow(crlf)
            self.assertEqual(ctx_cr.exception.code, "CRLF_FORBIDDEN")

            with self.assertRaises(ExactMathError) as ctx_sur:
                write_lf_text(real_dir / "sur.txt", "bad-\ud800-surrogate")
            self.assertEqual(ctx_sur.exception.code, "INVALID_UTF8")

            with self.assertRaises(ExactMathError) as ctx_big:
                write_lf_text(real_dir / "big.txt", "0123456789", max_bytes=4)
            self.assertEqual(ctx_big.exception.code, "FILE_TOO_LARGE")

            # R2-L1: FIFO non-blocking refusal (must fail immediately without blocking!)
            fifo_p = real_dir / "pipe.fifo"
            os.mkfifo(fifo_p)
            with self.assertRaises(ExactMathError) as ctx_fifo:
                read_regular_utf8_nofollow(fifo_p)
            self.assertEqual(ctx_fifo.exception.code, "FILE_NOT_REGULAR")

            # Reject leaf & ancestor symlinks on read/write
            sym_leaf = real_dir / "sym.json"
            os.symlink(reg, sym_leaf)
            with self.assertRaises(ExactMathError) as ctx_sy:
                read_regular_utf8_nofollow(sym_leaf)
            self.assertEqual(ctx_sy.exception.code, "SYMLINK_FORBIDDEN")
            with self.assertRaises(ExactMathError) as ctx_wsy:
                write_lf_text(sym_leaf, '{"tamper": 1}\n')
            self.assertEqual(ctx_wsy.exception.code, "SYMLINK_FORBIDDEN")

            sym_dir = root / "sym_dir"
            os.symlink(real_dir, sym_dir)
            with self.assertRaises(ExactMathError) as ctx_ad:
                check_dir_nofollow(sym_dir)
            self.assertEqual(ctx_ad.exception.code, "SYMLINK_FORBIDDEN")
            with self.assertRaises(ExactMathError) as ctx_ar:
                read_regular_utf8_nofollow(sym_dir / "ok.json")
            self.assertEqual(ctx_ar.exception.code, "SYMLINK_FORBIDDEN")
            with self.assertRaises(ExactMathError) as ctx_aw:
                write_lf_text(sym_dir / "new.txt", "hello\n")
            self.assertEqual(ctx_aw.exception.code, "SYMLINK_FORBIDDEN")

            # R2-L1: stale $PWD fallback succeeds cleanly when cwd is valid; symlinked $PWD rejected
            old_cwd = os.getcwd()
            old_pwd = os.environ.get("PWD")
            try:
                os.chdir(real_dir)
                os.environ["PWD"] = str(root / "missing_stale_pwd")
                txt_rel, _ = read_regular_utf8_nofollow(Path("ok.json"))
                self.assertIn('"a": 1', txt_rel)
                os.environ["PWD"] = str(sym_dir)
                with self.assertRaises(ExactMathError) as ctx_lpwd:
                    read_regular_utf8_nofollow(Path("ok.json"))
                self.assertEqual(ctx_lpwd.exception.code, "SYMLINK_FORBIDDEN")
            finally:
                os.chdir(old_cwd)
                if old_pwd is None:
                    os.environ.pop("PWD", None)
                else:
                    os.environ["PWD"] = old_pwd

    def test_audit_portal_checkouts_dynamic_booleans(self) -> None:
        with tempfile.TemporaryDirectory(prefix="s192_portal_stub_") as td:
            p_root = Path(td)
            u_lean = p_root / "ultrametrica" / "lean"
            (u_lean / "UltrametricaProofs").mkdir(parents=True)
            (p_root / "ultrametrica" / "results").mkdir(parents=True)
            write_lf_text(u_lean / "UltrametricaProofs" / "Spec.lean", "namespace Spec\ndef f (n : Nat) : Nat := n + 1\nend Spec\n")
            write_lf_text(u_lean / "UltrametricaProofs" / "Basic.lean", "import UltrametricaProofs.Spec\nnamespace U\ntheorem ok : True := trivial\nend U\n")
            write_lf_text(u_lean / "UltrametricaProofs.lean", "import UltrametricaProofs.Basic\n")
            write_lf_text(u_lean / "Challenge.lean", "import UltrametricaProofs.Spec\nnamespace U\ntheorem sol_ok : True := by sorry\nend U\n")
            write_lf_text(u_lean / "Solution.lean", "import UltrametricaProofs.Spec\nnamespace U\ntheorem sol_ok : True := trivial\nend U\n")
            write_lf_text(u_lean / "SolutionBridge.lean", "import UltrametricaProofs.Spec\n")
            write_lf_text(u_lean / "VerifyAxioms.lean", "#print axioms U.ok\n#print axioms U.sol_ok\n")
            write_lf_text(
                u_lean / "comparator.json",
                json.dumps({"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["U.sol_ok"], "permitted_axioms": []}) + "\n",
            )
            write_lf_text(p_root / "ultrametrica" / "results" / "lean4-audit.txt", "'U.ok' does not depend on any axioms\n'U.sol_ok' does not depend on any axioms\n")
            write_lf_text(p_root / "ultrametrica" / "CLAIMS.md", "0 / 1,900\n250 audited declarations\nC-ATLAS\n")
            write_lf_text(p_root / "ultrametrica" / "LIMITATIONS.md", "0 / 1,900\ncompletely withdrawn\n")
            write_lf_text(p_root / "ultrametrica" / "LICENSE", "NON-COMMERCIAL\n")
            write_lf_text(p_root / "ultrametrica" / "VERSION", "1.8.1\n")

            k_dir = p_root / "kenwu-lab" / "results" / "morse-link-2adic-conjecture"
            (k_dir / "lean").mkdir(parents=True)
            (k_dir / "data").mkdir(parents=True)
            write_lf_text(k_dir / "lean" / "GaoGu412.lean", "import Mathlib.Data.Nat.Basic\n-- decide +kernel\ntheorem k_ok : True := trivial\n")
            c_3 = weighted_catalan_dp(lambda _h: 1, 4)[3]
            l_3 = weighted_catalan_dp(lambda h: (2 * h + 1) ** 4, 4)[3]
            v2_3 = v2_int(l_3 - c_3)
            write_lf_text(
                k_dir / "data" / "expected.json",
                json.dumps({"values": {"3": {"L": str(l_3), "C": str(c_3), "v2": v2_3, "s2": s2_int(3), "d": v2_3 - s2_int(3)}}}) + "\n",
            )

            o_root = p_root / "openai-math"
            (o_root / "lean" / "OAI" / "LinearAlgebra" / "SpectralBooks").mkdir(parents=True)
            b_dir = o_root / "preprints" / "The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026" / "build"
            b_dir.mkdir(parents=True)
            write_lf_text(o_root / "lean" / "OAI" / "LinearAlgebra" / "SpectralBooks" / "SpectralFlatLaw.lean", "-- CATZero meanWidth\ntheorem sl : True := trivial\n")
            write_lf_text(o_root / "lean" / "OAI" / "LinearAlgebra" / "SpectralBooks" / "ExactExponent.lean", "def e1 := (9 : ℝ) / 4\ndef e2 := (1 : ℝ) / 2\n")
            write_lf_text(b_dir / "consequences.tex", "2^{17} < 2^{18}\n")
            write_lf_text(b_dir / "intro.tex", "cor:tight and cor:rectangular\n")

            portal_res = audit_portal_checkouts(p_root)
            p231 = portal_res["portal_231_ultrametrica"]
            self.assertEqual(p231["verification_mode"], "static_non_kernel_unbound_external")
            self.assertFalse(p231["kernel_verified"])
            self.assertTrue(p231["non_kernel_static_only"])
            self.assertEqual(p231["audit_log_binding_status"], "MISSING_AUDIT_BINDING_HEADER")
            self.assertTrue(p231["comparator_permitted_axioms_enforced"])
            self.assertTrue(p231["comparator_signature_parity_verified"])
            self.assertTrue(p231["zero_mathlib"])
            self.assertTrue(portal_res["portal_232_kenwu_lab"]["expected_json_exact_match"])
            self.assertTrue(portal_res["portal_233_openai_math"]["lean_scans_clean"])

    def test_companion_verdict_consistency_ast_dup_and_3x_i_live_lean_golden_parity(self) -> None:
        f_p = {-2: Fraction(3), 1: Fraction(5)}
        g_p = {-2: Fraction(-3), 0: Fraction(2)}
        self.assertEqual(laurent_val_0(laurent_add(f_p, g_p)), 0)

        # R2-L3: static companion mode verifies header claims statically and reports non-kernel
        comp_static = check_s192_companion_lean(run_live_compiler=False)
        self.assertTrue(comp_static["static_header_verified"])
        self.assertFalse(comp_static["kernel_verified"])

        # R2-L4: verdict consistency fails if any sub-gate reports FAIL
        bad_verdicts = compute_kill_gate_verdicts(
            {
                "kg1_ultrametrica_oracles": {"status": "PASS"},
                "kg2_kenwu_oracles": {"status": "FAIL"},
                "kg3_openai_w12_obs3": {"status": "PASS"},
                "kg4_sop16_f0": {"status": "PASS"},
            },
            {"status": "PASS"},
            {"status": "PASS", "mutants_killed": 1, "mutants_tested": 1},
            {"static_scan_clean": True, "coverage_100_percent": True, "live_lean_compiled": True},
            run_live_lean=True,
        )
        self.assertEqual(bad_verdicts["KG-S192-2"], "FAIL")

        # R1-L5: zero duplicate top-level def/class across Track S192 Python files
        top_defs: dict[str, list[str]] = {}
        for py_path in sorted(TRACK_DIR.glob("*.py")):
            src_txt, _ = read_regular_utf8_nofollow(py_path)
            tree = ast.parse(src_txt, filename=py_path.name)
            for node in tree.body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    top_defs.setdefault(node.name, []).append(py_path.name)
        dup_defs = {k: v for k, v in top_defs.items() if len(v) > 1}
        self.assertEqual(dup_defs, {})

        # R1-L4, R2-L4 & R3-L3: 3x -I static JSON parity + current-mode live Lean golden parity
        verify_script = str(TRACK_DIR / "s192_verify_all.py")
        modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
        static_outs: list[bytes] = []
        for flags in modes:
            proc_s = subprocess.run([sys.executable, *flags, verify_script, "--json"], capture_output=True, check=False)
            self.assertEqual(proc_s.returncode, 0, f"static flags={flags} stderr={proc_s.stderr!r}")
            static_outs.append(proc_s.stdout)

        self.assertEqual(static_outs[0], static_outs[1])
        self.assertEqual(static_outs[1], static_outs[2])

        cur_flags = ["-I", "-B"]
        if sys.flags.optimize:
            cur_flags.append("-O")
        if any(w == "error" or w.startswith("error:") for w in sys.warnoptions):
            cur_flags.extend(["-W", "error"])
        proc_l = subprocess.run(
            [sys.executable, *cur_flags, verify_script, "--live-lean", "--json"],
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc_l.returncode, 0, f"live flags={cur_flags} stderr={proc_l.stderr!r}")
        live_parsed = json.loads(proc_l.stdout.decode("utf-8"))
        for gate in ("KG-S192-1", "KG-S192-2", "KG-S192-3", "KG-S192-4"):
            self.assertEqual(live_parsed["kill_gates"][gate]["verdict"], "PASS")
        live_tamper = live_parsed["kill_gates"]["KG-S192-1"]["lean_tamper_rejection"]
        self.assertEqual(live_tamper["mutants_tested"], 39)
        self.assertEqual(live_tamper["mutants_killed"], 39)
        self.assertEqual(live_tamper["positive_controls_passed"], 5)
        self.assertEqual(live_tamper["live_checks"]["live_rejection_count"], 15)
        self.assertTrue(live_tamper["live_checks"]["live_zero_hash_raw_string_rejected"])
        self.assertTrue(live_tamper["live_checks"]["live_same_line_context_and_export_rejected"])
        self.assertTrue(live_tamper["live_checks"]["live_non_comparator_forged_log_rejected"])
        self.assertTrue(live_tamper["live_checks"]["live_init_import_and_block_comment_verified"])
        live_comp = live_parsed["companion_pure_init_lean"]
        self.assertTrue(live_comp["static_scan_clean"])
        self.assertTrue(live_comp["coverage_100_percent"])
        self.assertTrue(live_comp["kernel_verified"])
        self.assertEqual(live_comp["live_axiom_lines_verified"], live_comp["public_theorem_count"])
        self.assertEqual(live_comp["live_classical_choice_theorems"], 0)

        # R2-L4: Golden parity check against committed STAGE1_VERDICT.json
        verdict_path = TRACK_DIR / "STAGE1_VERDICT.json"
        committed = parse_strict_json_nofollow(verdict_path, allow_float=False)
        for fn, expected_sha in committed["artifact_sha256s"].items():
            _, actual_sha = read_regular_utf8_nofollow(TRACK_DIR / fn)
            self.assertEqual(actual_sha, expected_sha, f"artifact SHA-256 mismatch on {fn}")
        core_committed = {
            k: v
            for k, v in committed.items()
            if k not in ("artifact_sha256s", "host_rss_telemetry", "deterministic_payload_sha256")
        }
        recomputed_det = hashlib.sha256(
            json.dumps(core_committed, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(recomputed_det, committed["deterministic_payload_sha256"])
        self.assertEqual(live_parsed["deterministic_payload_sha256"], committed["deterministic_payload_sha256"])


if __name__ == "__main__":
    unittest.main()
