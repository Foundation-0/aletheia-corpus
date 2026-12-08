"""Deterministic, zero-bare-assert verification suite for the Eriksson MIT/Apache-2.0
Fail-Closed License Gate and Pure-Init Lean 4.36.0 AST Non-Vacuity Classifier.

Runs identically under ``python3 -I -B``, ``python3 -I -O -B``, and
``python3 -I -B -W error`` with bit-identical JSON payload SHA-256.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from license_gate import (  # noqa: E402
    LicenseGateError,
    audit_github_repo_manifest,
    evaluate_repo_license,
    verify_license_file_text,
    verify_source_spdx_header,
)
from nonvacuous_classifier import (  # noqa: E402
    classify_lean_source,
    evaluate_labeled_benchmark,
)


class SuiteFailure(Exception):
    """Explicit test failure never stripped by ``python3 -O``."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SuiteFailure(msg)


def run_license_gate_tests(repo_manifest_path: Path | None) -> dict[str, Any]:
    """Verify fail-closed license gate on synthetic adversarial cases + full 494-repo P534 manifest."""
    synthetic_cases = [
        ({"full_name": "ok/mit-repo", "private": False, "visibility": "public", "license": {"spdx_id": "MIT", "key": "mit"}}, "ALLOW", "ALLOW_PERMISSIVE_SPDX"),
        ({"full_name": "ok/apache-repo", "private": False, "visibility": "public", "license": {"spdx_id": "Apache-2.0", "key": "apache-2.0"}}, "ALLOW", "ALLOW_PERMISSIVE_SPDX"),
        ({"full_name": "jbrukh/thomasse-path-conjecture", "private": False, "visibility": "public", "license": None}, "REJECT", "LICENSE_NULL_QUARANTINED"),
        ({"full_name": "jbrukh/thomasse-path-conjecture", "private": False, "visibility": "public", "license": {"spdx_id": "MIT", "key": "mit"}}, "REJECT", "LICENSE_QUARANTINED_REPO"),
        ({"full_name": "lluiseriksson/THE-ERIKSSON-PROGRAMME", "private": False, "visibility": "public", "license": {"spdx_id": "AGPL-3.0", "key": "agpl-3.0"}}, "REJECT", "LICENSE_COPYLEFT_REJECTED"),
        ({"full_name": "lluiseriksson/lean-os-positivity", "private": False, "visibility": "public", "license": {"spdx_id": "NOASSERTION", "key": "other"}}, "REJECT", "LICENSE_NOASSERTION_AGPL_REJECTED"),
        ({"full_name": "lluiseriksson/awards", "private": False, "visibility": "public", "license": {"spdx_id": "NOASSERTION", "key": "other"}}, "REJECT", "LICENSE_NOASSERTION_REJECTED"),
        ({"full_name": "x/gpl3", "private": False, "visibility": "public", "license": {"spdx_id": "GPL-3.0", "key": "gpl-3.0"}}, "REJECT", "LICENSE_COPYLEFT_REJECTED"),
        ({"full_name": "x/cc-by-sa", "private": False, "visibility": "public", "license": {"spdx_id": "CC-BY-SA-4.0", "key": "cc-by-sa-4.0"}}, "REJECT", "LICENSE_COPYLEFT_REJECTED"),
        ({"full_name": "x/cc-by-4", "private": False, "visibility": "public", "license": {"spdx_id": "CC-BY-4.0", "key": "cc-by-4.0"}}, "REJECT", "LICENSE_DISALLOWED_SPDX"),
        ({"full_name": "x/bsd3", "private": False, "visibility": "public", "license": {"spdx_id": "BSD-3-Clause", "key": "bsd-3-clause"}}, "REJECT", "LICENSE_DISALLOWED_SPDX"),
        ({"full_name": "x/private-mit", "private": True, "visibility": "private", "license": {"spdx_id": "MIT", "key": "mit"}}, "REJECT", "LICENSE_PRIVATE_REPO"),
        ({"full_name": "x/key-mismatch", "private": False, "visibility": "public", "license": {"spdx_id": "MIT", "key": "agpl-3.0"}}, "REJECT", "LICENSE_KEY_SPDX_MISMATCH"),
    ]
    for meta, exp_dec, exp_code in synthetic_cases:
        res = evaluate_repo_license(meta)
        check(
            res["decision"] == exp_dec and res["reason_code"] == exp_code,
            f"License case {meta['full_name']}: expected ({exp_dec}, {exp_code}), got ({res['decision']}, {res['reason_code']})",
        )

    # Belt-and-suspenders LICENSE text checks
    mit_text = "MIT License\nPermission is hereby granted, free of charge, to any person obtaining a copy, without restriction, including without limitation..."
    apache_text = "Apache License\nVersion 2.0, January 2004\nhttp://www.apache.org/licenses/"
    check(verify_license_file_text(mit_text, "MIT")["verified"] is True, "Valid MIT text failed")
    check(verify_license_file_text(apache_text, "Apache-2.0")["verified"] is True, "Valid Apache-2.0 text failed")

    for bad_txt, spdx, exp_code in [
        ("GNU AFFERO GENERAL PUBLIC LICENSE Version 3", "MIT", "LICENSE_FILE_COPYLEFT_CONTAMINATED"),
        ("GNU GENERAL PUBLIC LICENSE Version 3", "Apache-2.0", "LICENSE_FILE_COPYLEFT_CONTAMINATED"),
        ("Creative Commons Attribution-ShareAlike 4.0", "MIT", "LICENSE_FILE_COPYLEFT_CONTAMINATED"),
        ("All rights reserved. Proprietary.", "MIT", "LICENSE_FILE_TEXT_MISMATCH"),
        ("", "MIT", "LICENSE_FILE_EMPTY"),
    ]:
        raised = None
        try:
            verify_license_file_text(bad_txt, spdx)
        except LicenseGateError as exc:
            raised = exc.code
        check(raised == exp_code, f"Bad license text expected {exp_code}, got {raised}")

    # Per-file SPDX header checks
    check(verify_source_spdx_header("-- SPDX-License-Identifier: MIT\ntheorem t : 1 = 1 := rfl", "MIT") == "MIT", "Valid SPDX header failed")
    raised_spdx = None
    try:
        verify_source_spdx_header("-- SPDX-License-Identifier: AGPL-3.0-only\n", "MIT")
    except LicenseGateError as exc:
        raised_spdx = exc.code
    check(raised_spdx == "LICENSE_FILE_SPDX_MISMATCH", f"Bad per-file SPDX expected mismatch, got {raised_spdx}")

    p534_summary: dict[str, Any] = {"tested": False}
    if repo_manifest_path is not None and repo_manifest_path.is_file():
        repos = json.loads(repo_manifest_path.read_text(encoding="utf-8"))
        audit = audit_github_repo_manifest(repos)
        check(audit["total_repos"] == 494, f"Expected 494 P534 repos, got {audit['total_repos']}")
        check(audit["allowed_count"] == 433, f"Expected 433 allowed, got {audit['allowed_count']}")
        check(audit["allowed_by_spdx"] == {"Apache-2.0": 4, "MIT": 429}, f"Unexpected SPDX counts {audit['allowed_by_spdx']}")
        check(audit["rejected_count"] == 61, f"Expected 61 rejected, got {audit['rejected_count']}")
        check(audit["null_blocked_count"] == 35, f"Expected 35 null blocked, got {audit['null_blocked_count']}")
        check(audit["total_agpl_blocked"] == 7, f"Expected 7 AGPL blocked, got {audit['total_agpl_blocked']}")
        check(audit["noassertion_blocked_count"] == 23, f"Expected 23 NOASSERTION blocked, got {audit['noassertion_blocked_count']}")
        check("lluiseriksson/THE-ERIKSSON-PROGRAMME" not in audit["allowed_repos"], "AGPL TEP leaked into allowed_repos!")
        p534_summary = {
            "tested": True,
            "total_repos": audit["total_repos"],
            "allowed_count": audit["allowed_count"],
            "rejected_count": audit["rejected_count"],
            "allow_rate_exact": audit["allow_rate_exact"],
            "reject_rate_exact": audit["reject_rate_exact"],
            "allowed_by_spdx": audit["allowed_by_spdx"],
            "null_blocked_count": audit["null_blocked_count"],
            "total_agpl_blocked": audit["total_agpl_blocked"],
            "noassertion_blocked_count": audit["noassertion_blocked_count"],
        }

    return {
        "synthetic_cases_passed": len(synthetic_cases) + 7,
        "p534_manifest_audit": p534_summary,
    }


def build_labeled_nonvacuity_benchmark(
    fkh_path: Path | None,
    d4_path: Path | None,
    twoparity_path: Path | None,
) -> list[dict[str, Any]]:
    """Construct a comprehensive labeled benchmark:
      - Positive genuine mathematical theorems (synthetic + real MIT Track 1A/1B + FKH genuine)
      - Real Eriksson TEP vacuous PR-seal arithmetic patterns (filename-agnostic)
      - Real Eriksson FKH MIT trivial padding theorems
      - Synthetic vacuous traps covering all 8 rejection classes
    """
    cases: list[dict[str, Any]] = []

    # ---- A. Positive genuine Pure-Init controls (synthetic + comment-immunity) ----
    cases.extend(
        [
            {
                "case_id": "pos_nat_add_comm_induction",
                "expected": "ACCEPT",
                "source": (
                    "theorem my_add_comm (a b : Nat) : a + b = b + a := by\n"
                    "  induction a with\n"
                    "  | zero => simp\n"
                    "  | succ n ih => rw [Nat.succ_add, ih, Nat.add_succ]\n"
                ),
            },
            {
                "case_id": "pos_comment_immunity_mentions_sorry_and_0_eq_1",
                "expected": "ACCEPT",
                "source": (
                    "/- Note: unlike vacuous proofs using sorry, native_decide, or 0 = 1,\n"
                    "   this theorem proves genuine non-negativity of squares. -/\n"
                    "theorem sq_nonneg_clean (x : Int) : 0 ≤ x * x := by\n"
                    "  cases Int.le_total 0 x with\n"
                    "  | inl h => exact Int.mul_nonneg h h\n"
                    "  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                ),
            },
            {
                "case_id": "pos_recursive_pow_identity",
                "expected": "ACCEPT",
                "source": (
                    "def sumPow7 : Nat → Nat\n"
                    "  | 0 => 0\n"
                    "  | n + 1 => sumPow7 n + 7 ^ n\n"
                    "theorem geom_pow7 (n : Nat) : 6 * sumPow7 n + 1 = 7 ^ n := by\n"
                    "  induction n with\n"
                    "  | zero => rfl\n"
                    "  | succ k ih => omega\n"
                ),
            },
            {
                "case_id": "pos_existential_nontrivial_witness",
                "expected": "ACCEPT",
                "source": (
                    "def isSquare (n : Nat) : Prop := ∃ k : Nat, k * k = n\n"
                    "theorem nine_is_square : ∃ k : Nat, k * k = 9 := ⟨3, rfl⟩\n"
                ),
            },
            {
                "case_id": "pos_equation_compiler_base_rfl_inductive",
                "expected": "ACCEPT",
                "source": (
                    "def listLen {α : Type} : List α → Nat\n"
                    "  | [] => 0\n"
                    "  | _ :: xs => listLen xs + 1\n"
                    "theorem listLen_append {α : Type} : (xs ys : List α) → listLen (xs ++ ys) = listLen xs + listLen ys\n"
                    "  | [], _ => by simp [listLen]\n"
                    "  | _ :: xs, ys => by simp [listLen, listLen_append xs ys]; omega\n"
                ),
            },
            {
                "case_id": "pos_finite_domain_cert_decide",
                "expected": "ACCEPT",
                "source": (
                    "def unitRoots : List (Int × Int) := [(1, 0), (-1, 0), (0, 1), (0, -1)]\n"
                    "def dot2 (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2\n"
                    "theorem unit_roots_norm2 : ∀ r ∈ unitRoots, dot2 r r = 1 := by decide\n"
                ),
            },
            {
                "case_id": "pos_consistent_interval_hyps",
                "expected": "ACCEPT",
                "source": (
                    "theorem bounded_step (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 10) : 1 ≤ n - 1 := by omega\n"
                ),
            },
            {
                "case_id": "pos_ordered_field_open_rational_interval",
                "expected": "ACCEPT",
                "source": (
                    "def besselQ (n : Nat) (x : F) : F := x\n"
                    "theorem zone_q_ok {F : Type} [LT F] [LE F] [OfNat F 0] [OfNat F 1] [OfNat F 4] [OfNat F 64] [Div F]\n"
                    "    (n : Nat) {x : F} (hx : 0 < x) (hzone : x ≤ 1 / 4) : besselQ n x ≤ 1 / 64 := by\n"
                    "  unfold besselQ\n"
                    "  exact hzone\n"
                ),
            },
        ]
    )

    # ---- B. Real MIT Track 1A / 1B / FKH genuine & FKH padding cases ----
    if d4_path is not None and d4_path.is_file():
        d4_src = d4_path.read_text(encoding="utf-8")
        for nm in [
            "k4_petrie_bianchi_quadratic_identity",
            "k4_hodge_complement_quadratic_identity",
            "k4_hodge_triangle_upper_bound",
            "k4_quartic_newton_identity",
            "d4_root_frame_and_incidence_counts",
            "d4_loop_derived_zero_momentum_duality_and_gap",
            "d4_loop_derived_pipi_hodge_and_sharpness",
            "d4_wf4_degree2_and_degree4_isotropy",
            "d4_rk3_stability_cubic_and_cfl_bounds",
            "d4_opposite_edge_nonperturbative_descent",
            "d4_clover_bivector_orthogonality",
        ]:
            cases.append({"case_id": f"real_d4_{nm}", "expected": "ACCEPT", "source": d4_src, "theorem_name": nm})

    if twoparity_path is not None and twoparity_path.is_file():
        tp_src = twoparity_path.read_text(encoding="utf-8")
        for nm in [
            "flip1_eq_flipSet",
            "parityFin_xor",
            "join_graph_injection",
            "two_parity_local_graph_exact",
            "choose_two",
            "zykov_binomial_convexity",
            "vandermonde_merge_asym",
            "global_rigidity_step",
            "not_sq_ten_nat",
            "E61_inducibility_irrational",
            "E81_cubic_no_rational_root",
        ]:
            cases.append(
                {
                    "case_id": f"real_tp_{nm}",
                    "expected": "ACCEPT",
                    "source": tp_src,
                    "theorem_name": nm,
                    "allowed_local_prefixes": ("TwoParity",),
                }
            )

    if fkh_path is not None and fkh_path.is_file():
        fkh_src = fkh_path.read_text(encoding="utf-8")
        for nm in [
            "nfixA_symmetric",
            "nfixA_odd_order_regular",
            "nfixBC_two_consecutive",
            "nfixD_line_parabolic_odd",
            "fundamental_rank_degree_parity",
            "e6_regular_family_coord0",
            "e6_regular_family_coord5",
            "wall_center_scaling",
        ]:
            cases.append({"case_id": f"real_fkh_pos_{nm}", "expected": "ACCEPT", "source": fkh_src, "theorem_name": nm})
        for nm, exp_r in [
            ("common_sign_exact_match_both_zero", "TRIVIAL_TAUTOLOGY"),
            ("nfixE6_regular_nodes", "DEFINITIONAL_ONLY_WRAPPER"),
            ("nfixE6_interior_one", "DEFINITIONAL_ONLY_WRAPPER"),
            ("e6_p1_bottom_degree", "GROUND_NUMERIC_TAUTOLOGY"),
            ("e6_regular_family_coord_mid", "TRIVIAL_TAUTOLOGY"),
        ]:
            cases.append(
                {
                    "case_id": f"real_fkh_vac_{nm}",
                    "expected": "REJECT",
                    "expected_reason": exp_r,
                    "source": fkh_src,
                    "theorem_name": nm,
                }
            )

    # ---- C. Real P534 Eriksson TEP vacuous PR-seal arithmetic shapes (filename-agnostic!) ----
    tep_shapes = [
        ("tep_pr515_sum_2162", "theorem pr_count_sum : 1960 + 28 + 174 = 2162 := by decide"),
        ("tep_pr515_gt_7700", "theorem thm_milestone : 7723 > 7700 := by decide"),
        ("tep_pr515_mul_1960", "theorem mul_factor : 1960 = 10 * 196 := by decide"),
        ("tep_pr515_mul_218", "theorem cert_218 : 218 = 2 * 109 := by decide"),
        ("tep_ym232_sub_3", "theorem ym_sub : 11 - 8 = 3 := by decide"),
        ("tep_ym232_mul_16", "theorem ym_mul : 8 * 2 = 16 := by decide"),
        ("tep_ym232_mul_72", "theorem ym_dim : 24 * 3 = 72 := by decide"),
        ("tep_ym232_diff_45", "theorem ym_diff : 9 * 9 - 9 * 4 = 45 := by decide"),
        ("tep_triple_discrete_400", "theorem sq_twenty : 20 * 20 = 400 := by decide"),
        (
            "tep_const_def_wrapped_pr_seal",
            "def prMods : Nat := 1960\ndef targetMods : Nat := 2162\n"
            "theorem wrapped_seal : prMods + 28 + 174 = targetMods := by decide",
        ),
    ]
    for cid, src in tep_shapes:
        cases.append(
            {
                "case_id": cid,
                "expected": "REJECT",
                "expected_reason": "GROUND_NUMERIC_TAUTOLOGY",
                "source": src,
            }
        )

    # ---- D. Synthetic vacuous & escape traps across all 8 rule classes ----
    synthetic_traps = [
        ("trap_contra_false_hyp", "CONTRADICTORY_HYPOTHESIS", "theorem t (h : False) : 0 = 1 := False.elim h"),
        ("trap_contra_zero_eq_one", "CONTRADICTORY_HYPOTHESIS", "theorem t (h : 0 = 1) : 2 = 3 := by cases h"),
        ("trap_contra_empty_type", "CONTRADICTORY_HYPOTHESIS", "theorem t (x : Empty) : 1 = 2 := nomatch x"),
        ("trap_contra_fin0", "CONTRADICTORY_HYPOTHESIS", "theorem t (x : Fin 0) : 1 = 2 := Fin.elim0 x"),
        ("trap_contra_nat_lt_zero", "CONTRADICTORY_HYPOTHESIS", "theorem t (n : Nat) (h : n < 0) : n = 99 := by omega"),
        ("trap_contra_nat_succ_zero", "CONTRADICTORY_HYPOTHESIS", "theorem t (n : Nat) (h : n + 1 = 0) : n = 5 := by omega"),
        ("trap_contra_eq_pair", "CONTRADICTORY_HYPOTHESIS", "theorem t (x : Int) (h1 : x = 2) (h2 : x = 3) : x = 0 := by omega"),
        ("trap_contra_interval_empty", "CONTRADICTORY_HYPOTHESIS", "theorem t (x : Int) (h1 : x < 5) (h2 : x ≥ 5) : x = 0 := by omega"),
        ("trap_contra_irrefl_ne", "CONTRADICTORY_HYPOTHESIS", "theorem t (x : Nat) (h : x ≠ x) : x = 1 := absurd rfl h"),
        ("trap_contra_p_and_not_p", "CONTRADICTORY_HYPOTHESIS", "theorem t (P : Prop) (h1 : P) (h2 : ¬ P) : 0 = 1 := absurd h1 h2"),
        ("trap_contra_order_cycle", "CONTRADICTORY_HYPOTHESIS", "theorem t (a b : Nat) (h1 : a < b) (h2 : b ≤ a) : a = b := by omega"),
        ("trap_contra_ordered_field_open_zero", "CONTRADICTORY_HYPOTHESIS", "theorem t {F : Type} [LT F] [LE F] [OfNat F 0] (x : F) (h1 : 0 < x) (h2 : x ≤ 0) : 0 = 1 := by sorry"),
        ("trap_triv_true_intro", "TRIVIAL_TAUTOLOGY", "theorem t : True := True.intro"),
        ("trap_triv_refl_eq", "TRIVIAL_TAUTOLOGY", "theorem t (x : Nat) : x = x := rfl"),
        ("trap_triv_p_imp_p", "TRIVIAL_TAUTOLOGY", "theorem t (P : Prop) : P → P := fun h => h"),
        ("trap_triv_and_proj", "TRIVIAL_TAUTOLOGY", "theorem t (A B : Prop) (h : A ∧ B) : A := h.1"),
        ("trap_triv_add_zero", "TRIVIAL_TAUTOLOGY", "theorem t (x : Nat) : x + 0 = x := rfl"),
        ("trap_triv_mul_one", "TRIVIAL_TAUTOLOGY", "theorem t (x : Int) : 1 * x = x := by rw [Int.one_mul]"),
        ("trap_escape_sorry", "FORBIDDEN_ESCAPE", "theorem t (n : Nat) : n + 1 > n := by sorry"),
        ("trap_escape_admit", "FORBIDDEN_ESCAPE", "theorem t (n : Nat) : n + 1 > n := by admit"),
        ("trap_escape_native_decide", "FORBIDDEN_ESCAPE", "def f (n : Nat) := n + 1\ntheorem t : f 3 = 4 := by native_decide"),
        ("trap_escape_custom_axiom", "FORBIDDEN_ESCAPE", "axiom magic : ∀ n : Nat, n = 0\ntheorem t (n : Nat) : n = 0 := magic n"),
        ("trap_escape_skip_kernel", "FORBIDDEN_ESCAPE", "set_option debug.skipKernelTC true in\ntheorem t (n : Nat) : n + 1 > n := by omega"),
        ("trap_non_init_mathlib", "NON_PURE_INIT_IMPORT", "import Mathlib.Data.Nat.Basic\ntheorem t (n : Nat) : n + 1 > n := by omega"),
        ("trap_non_init_batteries", "NON_PURE_INIT_IMPORT", "import Batteries.Data.List.Basic\ntheorem t (n : Nat) : n + 1 > n := by omega"),
        ("trap_exist_wildcard", "UNREFERENCED_EXISTENTIAL_SHELL", "theorem t : ∃ _ : Nat, True := ⟨0, trivial⟩"),
        ("trap_exist_unused_var", "UNREFERENCED_EXISTENTIAL_SHELL", "theorem t : ∃ x : Nat, 1 + 1 = 2 := ⟨0, rfl⟩"),
        ("trap_exist_refl_body", "UNREFERENCED_EXISTENTIAL_SHELL", "theorem t : ∃ x : Nat, x = x := ⟨0, rfl⟩"),
        ("trap_exist_const_witness", "UNREFERENCED_EXISTENTIAL_SHELL", "theorem t : ∃ x : Nat, x = 0 := ⟨0, rfl⟩"),
        ("trap_def_wrapper_alias", "DEFINITIONAL_ONLY_WRAPPER", "theorem base (n : Nat) : n + 1 > n := by omega\ntheorem alias_dup (n : Nat) : n + 1 > n := base"),
        ("trap_def_wrapper_unfold", "DEFINITIONAL_ONLY_WRAPPER", "def inc (x : Nat) : Nat := x + 1\ntheorem inc_def (x : Nat) : inc x = x + 1 := rfl"),
        ("trap_uninst_pred_shell", "UNINSTANTIATED_PREDICATE_SHELL", "theorem t (P : Nat → Prop) (h : P 0) : 2 + 2 = 4 := rfl"),
    ]
    for cid, exp_r, src in synthetic_traps:
        cases.append(
            {
                "case_id": cid,
                "expected": "REJECT",
                "expected_reason": exp_r,
                "source": src,
            }
        )
    return cases


def main() -> int:
    # Locate optional local P534 cached files relative to study directory (no host-path literals!)
    expedition_root = _HERE.parent.parent
    eriksson_dir = expedition_root / "scratch" / "portals_nedo_eriksson" / "eriksson"
    all_repos_path = eriksson_dir / "all_repos.json"
    fkh_path = eriksson_dir / "fkh_cycle1203.lean"
    d4_path = eriksson_dir / "d4_grad_flow.lean"
    tp_path = eriksson_dir / "tp_436_test" / "TwoParity" / "MainTheorems.lean"

    lic_res = run_license_gate_tests(all_repos_path if all_repos_path.is_file() else None)
    cases = build_labeled_nonvacuity_benchmark(
        fkh_path if fkh_path.is_file() else None,
        d4_path if d4_path.is_file() else None,
        tp_path if tp_path.is_file() else None,
    )
    bench = evaluate_labeled_benchmark(cases)
    check(
        bench["all_cases_matched"],
        f"Benchmark mismatches: {json.dumps(bench['mismatches'], indent=2)}",
    )
    check(bench["vacuity_precision_exact"] == "1/1", f"Precision != 1/1: {bench['vacuity_precision_exact']}")
    check(bench["vacuity_recall_exact"] == "1/1", f"Recall != 1/1: {bench['vacuity_recall_exact']}")
    check(bench["fn_vacuous_leaked"] == 0, f"Vacuous leakage > 0: {bench['fn_vacuous_leaked']}")
    check(bench["fp_genuine_rejected"] == 0, f"False rejections > 0: {bench['fp_genuine_rejected']}")

    # Also verify full-file classification rates on real cached MIT files if present
    real_files: dict[str, Any] = {}
    for tag, fp, pref in [
        ("fkh_cycle1203", fkh_path, ()),
        ("d4_grad_flow", d4_path, ()),
        ("two_parity_main", tp_path, ("TwoParity",)),
    ]:
        if fp.is_file():
            rep = classify_lean_source(fp.read_text(encoding="utf-8"), allowed_local_prefixes=pref, rel_path=fp.name)
            real_files[tag] = {
                "total": rep["total_theorems"],
                "accepted": rep["accepted_count"],
                "rejected": rep["rejected_count"],
                "accept_rate_exact": rep["accept_rate_exact"],
                "reject_rate_exact": rep["reject_rate_exact"],
                "rejection_reason_counts": rep["rejection_reason_counts"],
            }

    payload = {
        "suite": "EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-SUITE",
        "license_gate_tests": lic_res,
        "nonvacuity_benchmark": {k: v for k, v in bench.items() if k != "cases"},
        "real_mit_file_rates": real_files,
        "status": "PASS",
    }
    raw = (json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
