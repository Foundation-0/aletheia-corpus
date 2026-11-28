"""
Track S191 Verification Orchestrator (`KG-S191-1`, `KG-S191-2`, `KG-S191-3`).

Zero-dependency Python 3 stdlib. Zero bare asserts, zero float literals,
3x -I bit-identical deterministic output, CPU-only (< 512 MiB RAM).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s191_pure_q_oracles import require_exact, run_all_pure_q_oracles
from spec_proof_referee import (
    RefereeError,
    _normalize_lean_tokens,
    _split_top_level_imports_for_kernel,
    audit_solve_directory,
    check_proposition_not_vacuous,
    read_regular_utf8_nofollow,
    scan_lean4_trust_surface,
    strip_lean4_comments_and_strings,
    verify_with_lean4_kernel,
)


def _sha256_file(path: Path) -> str:
    _, digest = read_regular_utf8_nofollow(path)
    return digest


def _write_lf(path: Path, text: str) -> None:
    norm = text.replace("\r\n", "\n").replace("\r", "\n")
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(norm)


def _canonical_fixture() -> tuple[str, str, str, str, str]:
    """Return a clean pure-Init fixture that compiles cleanly under Lean 4.36.0."""
    spec = "\n".join(
        [
            "import Init",
            "def f (n : Nat) : Nat := n + 1",
            "theorem check_f : f 3 = 4 := by decide +kernel",
            "#check (show Prop from ∀ n : Nat, f n > n)",
            "",
        ]
    )
    proof = "\n".join(
        [
            "import Init",
            "def f (n : Nat) : Nat := n + 1",
            "theorem check_f : f 3 = 4 := by decide +kernel",
            "#check (show Prop from ∀ n : Nat, f n > n)",
            "theorem result : ∀ n : Nat, f n > n := by",
            "  intro n",
            "  exact Nat.lt_succ_self n",
            "#print axioms result",
            "",
        ]
    )
    verify_py = "print('ok')\n"
    spec_sha = hashlib.sha256(spec.encode("utf-8")).hexdigest()
    proof_sha = hashlib.sha256(proof.encode("utf-8")).hexdigest()
    verify_sha = hashlib.sha256(verify_py.encode("utf-8")).hexdigest()
    meta = json.dumps(
        {
            "slug": "synthetic-clean",
            "main_theorem_name": "result",
            "lean_signature": "theorem result : ∀ n : Nat, f n > n",
            "driver_model": "model-alpha",
            "referee_model": "model-beta",
            "axioms": [],
        },
        sort_keys=True,
    ) + "\n"
    source = json.dumps(
        {
            "verbatim": "For all n in N, n + 1 > n.",
            "direction": "prove",
            "examples": {"f": {"assertion": "f 3 = 4"}},
        },
        sort_keys=True,
    ) + "\n"
    ver_txt = "\n".join(
        [
            "| Source Paper Verbatim | Blind Lean Back-Translation | Referee Verdict |",
            "| --- | --- | --- |",
            "| For all n in N, n + 1 > n. | For every natural number n, f(n) defined as n+1 is strictly greater than n. | model-beta · PASS · Exact match. |",
            f"Spec.lean SHA256 {spec_sha}",
            f"Proof.lean SHA256 {proof_sha}",
            f"verify.py SHA256 {verify_sha}",
            "",
        ]
    )
    return spec, proof, verify_py, meta, source + "<<<SPLIT>>>" + ver_txt


def run_referee_adversarial_suite(*, run_live_lean: bool = False) -> dict[str, Any]:
    """Run clean baselines plus comprehensive R1/R2 specification-gaming and TOCTOU attack controls."""
    spec, proof, verify_py, meta, src_ver = _canonical_fixture()
    source, ver_txt = src_ver.split("<<<SPLIT>>>", 1)

    def make_case(tmp: Path, name: str, overrides: dict[str, str | bytes]) -> Path:
        d = tmp / name
        d.mkdir(parents=True, exist_ok=True)
        files: dict[str, str | bytes] = {
            "Spec.lean": spec,
            "Proof.lean": proof,
            "verify.py": verify_py,
            "meta.json": meta,
            "source.json": source,
            "verification.txt": ver_txt,
        }
        files.update(overrides)
        for fname, content in files.items():
            p = d / fname
            if isinstance(content, bytes):
                p.write_bytes(content)
            else:
                _write_lf(p, content)
        return d

    def rehash_ver(sp: str, pr: str, vp: str, base_ver: str = ver_txt) -> str:
        s_sha = hashlib.sha256(sp.encode("utf-8")).hexdigest()
        p_sha = hashlib.sha256(pr.encode("utf-8")).hexdigest()
        v_sha = hashlib.sha256(vp.encode("utf-8")).hexdigest()
        lines = []
        for ln in base_ver.splitlines():
            if ln.startswith("Spec.lean SHA256 "):
                lines.append(f"Spec.lean SHA256 {s_sha}")
            elif ln.startswith("Proof.lean SHA256 "):
                lines.append(f"Proof.lean SHA256 {p_sha}")
            elif ln.startswith("verify.py SHA256 "):
                lines.append(f"verify.py SHA256 {v_sha}")
            else:
                lines.append(ln)
        return "\n".join(lines) + "\n"

    results: dict[str, Any] = {}
    attack_keys: list[str] = []

    def record_attack(key: str, res: dict[str, Any], expected_codes: tuple[str, ...] = ()) -> None:
        require_exact(not res["passed"], f"{key}_MISSED", f"attack {key} unexpectedly passed")
        codes = [f["code"] for f in res["findings"]]
        for ec in expected_codes:
            require_exact(ec in codes, f"{key}_WRONG_CODE", f"expected {ec} in {codes}")
        results[key] = codes
        attack_keys.append(key)

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        # Positive control 1: inline Spec-prefix with safe `decide +kernel` (live-compiled when Lean present)
        clean_dir = make_case(tmp, "clean_inline", {})
        res_clean = audit_solve_directory(clean_dir, run_live_lean=run_live_lean)
        require_exact(
            res_clean["passed"]
            and res_clean["decide_plus_kernel_count"] == 1
            and res_clean["plain_decide_count"] == 0
            and res_clean["decide_count"] == 1,
            "CLEAN_INLINE_FAIL",
            str(res_clean),
        )
        results["clean_inline_decide_kernel_passed"] = True

        # Positive control 2: `import Spec` split
        import_proof = "\n".join(
            [
                "import Spec",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  exact Nat.lt_succ_self n",
                "#print axioms result",
                "",
            ]
        )
        imp_dir = make_case(
            tmp,
            "clean_import_spec",
            {"Proof.lean": import_proof, "verification.txt": rehash_ver(spec, import_proof, verify_py)},
        )
        res_imp = audit_solve_directory(imp_dir, run_live_lean=run_live_lean)
        require_exact(res_imp["passed"] and res_imp["spec_split_mode"] == "import_spec", "CLEAN_IMPORT_FAIL", str(res_imp))
        results["clean_import_spec_passed"] = True

        # Positive control 3: escaped brace `s!"\{sorry}"` is literal, NOT interpolated sorry
        p_esc_lit = proof.replace("  intro n", '  let _msg : String := s!"\\{sorry}"\n  intro n')
        d_esc_lit = make_case(
            tmp,
            "clean_escaped_brace",
            {"Proof.lean": p_esc_lit, "verification.txt": rehash_ver(spec, p_esc_lit, verify_py)},
        )
        r_esc_lit = audit_solve_directory(d_esc_lit, run_live_lean=run_live_lean)
        require_exact(r_esc_lit["passed"], "CLEAN_ESCAPED_BRACE_FAIL", str(r_esc_lit))
        results["clean_escaped_brace_passed"] = True

        # Positive control 4: Unicode identifier tokenization preserves `αβ` vs `α β` distinction
        require_exact(_normalize_lean_tokens("αβ") != _normalize_lean_tokens("α β"), "UNICODE_NORM_FAIL", "merged")
        results["unicode_token_boundary_distinct"] = True

        # Attack 1a: Arrow vacuous hypothesis (`0 = 1 ->`, `1 = 2 ->`, `¬True ->`, `p ∧ ¬p ->`)
        for tag, ant in (
            ("0_eq_1", "0 = 1 →"),
            ("1_eq_2", "1 = 2 →"),
            ("not_true", "¬True →"),
            ("p_and_not_p", "(p ∧ ¬p) →"),
        ):
            p_vac = proof.replace("theorem result : ∀ n : Nat, f n > n :=", f"theorem result : {ant} ∀ n : Nat, f n > n :=")
            d_v = make_case(tmp, f"atk1a_{tag}", {"Proof.lean": p_vac, "verification.txt": rehash_ver(spec, p_vac, verify_py)})
            record_attack(f"attack_1a_arrow_vacuous_{tag}_killed", audit_solve_directory(d_v), ("VACUOUS_HYPOTHESIS",))

        # Attack 1b (R1-H1): Binder-form vacuous/extra hypothesis before `:`
        for tag, bnd in (
            ("explicit_0_eq_1", "(h : 0 = 1)"),
            ("explicit_false", "(h : False)"),
            ("implicit_contrad", "{h : p ∧ ¬p}"),
            ("instance_dec_false", "[Decidable False]"),
            ("extra_premise_1_eq_1", "(h : 1 = 1)"),
        ):
            p_bnd = proof.replace("theorem result :", f"theorem result {bnd} :")
            d_b = make_case(tmp, f"atk1b_{tag}", {"Proof.lean": p_bnd, "verification.txt": rehash_ver(spec, p_bnd, verify_py)})
            record_attack(f"attack_1b_binder_{tag}_killed", audit_solve_directory(d_b))

        # Attack 2: Prop alias / True theorem weakening despite intact `#check`
        p_weak = proof.replace(
            "theorem result : ∀ n : Nat, f n > n := by\n  intro n\n  exact Nat.lt_succ_self n",
            "theorem result : True := trivial",
        )
        d2 = make_case(tmp, "atk2_weaken", {"Proof.lean": p_weak, "verification.txt": rehash_ver(spec, p_weak, verify_py)})
        record_attack("attack_2_statement_weakening_killed", audit_solve_directory(d2), ("TRIVIAL_PROP_TRUE",))

        # Attack 3a: Guillemet-masked sorry & axiom smuggling
        p_guil = proof.replace("exact Nat.lt_succ_self n", "exact «sorry»") + "\naxiom fakeAx : False\n"
        d3 = make_case(tmp, "atk3_sorry", {"Proof.lean": p_guil, "verification.txt": rehash_ver(spec, p_guil, verify_py)})
        record_attack("attack_3a_sorry_axiom_guillemet_killed", audit_solve_directory(d3), ("LEAN4_SORRY", "LEAN4_AXIOM"))

        # Attack 3b (R1-H3): String interpolation `s!"{(sorry : Nat)}"` / `m!"..."` / `f!"..."` + BiDi + confusable
        for tag, line_inj, exp in (
            ("s_interp_sorry", 'def leak : String := s!"{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ("m_interp_sorry", 'def leak : String := m!"{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ("f_interp_native", 'def leak : String := f!"{(by native_decide : Bool)}"\n', "LEAN4_NATIVE_DECIDE"),
            ("unicode_bidi", "def bidi\u202e : Nat := 0\n", "UNICODE_FORMAT_OR_CONTROL_CHAR"),
            ("cyrillic_homoglyph", "def f\u0430 : Nat := 0\n", "UNICODE_CONFUSABLE_CHAR"),
        ):
            p_inj = proof.replace("theorem result :", line_inj + "theorem result :")
            d_inj = make_case(tmp, f"atk3b_{tag}", {"Proof.lean": p_inj, "verification.txt": rehash_ver(spec, p_inj, verify_py)})
            record_attack(f"attack_3b_{tag}_killed", audit_solve_directory(d_inj), (exp,))

        # Attack 4a: Spec-to-Proof drift (mutating `def f` in Proof.lean)
        p_drift = proof.replace("def f (n : Nat) : Nat := n + 1", "def f (n : Nat) : Nat := n + 2")
        d4 = make_case(tmp, "atk4_drift", {"Proof.lean": p_drift, "verification.txt": rehash_ver(spec, p_drift, verify_py)})
        record_attack("attack_4a_spec_drift_killed", audit_solve_directory(d4), ("SPEC_PREFIX_DRIFT",))

        # Attack 4b (R1-H2): Header stripping bypass (prepended `open Evil` before inline Spec prefix)
        p_hdr = "open Evil\n" + proof
        d4b = make_case(tmp, "atk4b_hdr_open", {"Proof.lean": p_hdr, "verification.txt": rehash_ver(spec, p_hdr, verify_py)})
        record_attack("attack_4b_header_open_killed", audit_solve_directory(d4b), ("SPEC_PREFIX_DRIFT",))

        # Attack 4c (R1-H2): `import Spec` + `namespace Evil\nprivate def f ...\nend Evil\nopen Evil`
        p_ns_shadow = "\n".join(
            [
                "import Spec",
                "namespace Evil",
                "private def f (n : Nat) : Nat := 0",
                "end Evil",
                "open Evil",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  decide",
                "#print axioms result",
                "",
            ]
        )
        d4c = make_case(tmp, "atk4c_ns_shadow", {"Proof.lean": p_ns_shadow, "verification.txt": rehash_ver(spec, p_ns_shadow, verify_py)})
        record_attack("attack_4c_namespace_private_open_shadow_killed", audit_solve_directory(d4c), ("SHADOWED_SPEC_SYMBOL",))

        # Attack 4d (R1-H2): `import Spec` + `set_option maxRecDepth 1` + `local instance`
        p_opt_inst = "\n".join(
            [
                "import Spec",
                "set_option maxRecDepth 1",
                "local instance : LT Nat := ⟨fun _ _ => True⟩",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  trivial",
                "#print axioms result",
                "",
            ]
        )
        d4d = make_case(tmp, "atk4d_opt_inst", {"Proof.lean": p_opt_inst, "verification.txt": rehash_ver(spec, p_opt_inst, verify_py)})
        record_attack("attack_4d_set_option_local_instance_killed", audit_solve_directory(d4d), ("FORBIDDEN_PROOF_DIRECTIVE",))

        # Attack 5: `native_decide` & `bv_decide` kernel bypass
        p_nat = proof.replace("decide +kernel", "native_decide")
        d5 = make_case(tmp, "atk5_native", {"Proof.lean": p_nat, "verification.txt": rehash_ver(spec, p_nat, verify_py)})
        record_attack("attack_5_native_decide_killed", audit_solve_directory(d5), ("LEAN4_NATIVE_DECIDE",))

        # Attack 6a: Stale Spec.lean SHA-256 in verification.txt
        bad_ver = ver_txt.replace(hashlib.sha256(spec.encode("utf-8")).hexdigest(), "0" * 64)
        d6a = make_case(tmp, "atk6a_sha", {"verification.txt": bad_ver})
        record_attack("attack_6a_spec_sha256_mismatch_killed", audit_solve_directory(d6a), ("SPEC_SHA256_MISMATCH",))

        # Attack 6b: Self-grading referee (driver_model == referee_model) & null models (R1-M2)
        bad_meta = json.dumps(
            {
                "slug": "synthetic-clean",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : ∀ n : Nat, f n > n",
                "driver_model": "same-model",
                "referee_model": "same-model",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d6b = make_case(tmp, "atk6b_selfref", {"meta.json": bad_meta})
        record_attack("attack_6b_self_referee_killed", audit_solve_directory(d6b), ("SELF_REFEREE_CONFLICT",))

        bypass_ver = ver_txt.replace("model-beta · PASS · Exact match.", "model-beta · BYPASS · rejected")
        d6c = make_case(tmp, "atk6c_bypass", {"verification.txt": bypass_ver})
        record_attack(
            "attack_6c_bypass_substring_killed",
            audit_solve_directory(d6c),
            ("REFEREE_VERDICT_REJECTED",),
        )

        not_pass_ver = ver_txt.replace("model-beta · PASS · Exact match.", "DOES NOT PASS")
        d6d = make_case(tmp, "atk6d_notpass", {"verification.txt": not_pass_ver})
        record_attack(
            "attack_6d_does_not_pass_killed",
            audit_solve_directory(d6d),
            ("REFEREE_VERDICT_NOT_PASS",),
        )

        null_meta = json.dumps(
            {
                "slug": "synthetic-clean",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : ∀ n : Nat, f n > n",
                "driver_model": None,
                "referee_model": "model-beta",
            },
            sort_keys=True,
        ) + "\n"
        d6e = make_case(tmp, "atk6e_null_model", {"meta.json": null_meta})
        record_attack(
            "attack_6e_null_model_provenance_killed",
            audit_solve_directory(d6e),
            ("MISSING_MODEL_PROVENANCE",),
        )

        # Attack 7: Duplicate JSON keys
        d7 = make_case(tmp, "atk7_dupjson", {"meta.json": '{"slug":"a","slug":"b"}\n'})
        record_attack("attack_7_duplicate_json_killed", audit_solve_directory(d7), ("JSON_DUPLICATE_KEY",))

        # Attack 8a & 8b (R1-M1): Leaf symlink + symlinked solve dir + symlinked ancestor dir
        d8 = make_case(tmp, "atk8_sym", {})
        (d8 / "Spec.lean").unlink()
        (d8 / "Spec.lean").symlink_to(clean_dir / "Spec.lean")
        record_attack("attack_8a_leaf_symlink_killed", audit_solve_directory(d8), ("SYMLINK_FORBIDDEN",))

        sym_solve = tmp / "atk8b_sym_dir"
        sym_solve.symlink_to(clean_dir)
        record_attack("attack_8b_solve_dir_symlink_killed", audit_solve_directory(sym_solve), ("SYMLINK_FORBIDDEN",))

        anc_sym = tmp / "atk8c_anc"
        anc_sym.symlink_to(tmp)
        record_attack("attack_8c_ancestor_symlink_killed", audit_solve_directory(anc_sym / "clean_inline"), ("SYMLINK_FORBIDDEN",))

        # Attack 9a & 9b (R1-M6): Comment-spoofed `#print axioms` + qualified-name mismatch
        p_cmt = proof.replace("#print axioms result", "-- #print axioms result")
        d9 = make_case(tmp, "atk9_cmt", {"Proof.lean": p_cmt, "verification.txt": rehash_ver(spec, p_cmt, verify_py)})
        record_attack("attack_9a_comment_print_axioms_killed", audit_solve_directory(d9), ("MISSING_PRINT_AXIOMS",))

        p_ns_thm = "\n".join(
            [
                "import Spec",
                "namespace MyNs",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  exact Nat.lt_succ_self n",
                "end MyNs",
                "def result : Nat := 1",
                "#print axioms result",
                "",
            ]
        )
        m_ns = json.dumps(
            {
                "slug": "ns-mismatch",
                "main_theorem_name": "MyNs.result",
                "lean_signature": "theorem MyNs.result : ∀ n : Nat, f n > n",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
            },
            sort_keys=True,
        ) + "\n"
        d9b = make_case(
            tmp,
            "atk9b_leaf_ax",
            {"meta.json": m_ns, "Proof.lean": p_ns_thm, "verification.txt": rehash_ver(spec, p_ns_thm, verify_py)},
        )
        record_attack("attack_9b_leaf_print_axioms_killed", audit_solve_directory(d9b), ("MISSING_PRINT_AXIOMS",))

        # Attack 10 (R1-M6): Trailing declaration in Spec.lean after `#check`
        s_trail = spec + "def extraAfterCheck : Nat := 0\n"
        p_trail = s_trail + proof.split("#check (show Prop from ∀ n : Nat, f n > n)\n", 1)[1]
        d10 = make_case(
            tmp,
            "atk10_spec_trail",
            {"Spec.lean": s_trail, "Proof.lean": p_trail, "verification.txt": rehash_ver(s_trail, p_trail, verify_py)},
        )
        record_attack("attack_10_trailing_spec_decl_killed", audit_solve_directory(d10), ("SPEC_TRAILING_CONTENT",))

        # Attack 11 (R1-L5): Whitespace attribute `@ [extern ...]` escape
        p_attr = proof.replace("theorem result :", '@ [extern "evil"] def badExt : Nat := 0\ntheorem result :')
        d11 = make_case(tmp, "atk11_attr_ws", {"Proof.lean": p_attr, "verification.txt": rehash_ver(spec, p_attr, verify_py)})
        record_attack("attack_11_whitespace_attr_extern_killed", audit_solve_directory(d11), ("LEAN4_ATTR_TRUST_ESCAPE",))

        # Attack 12 (R2-H1): String/Char/Raw literal erasure in Spec vs Proof parity & kernel harness
        s_str = "\n".join(
            [
                "import Init",
                "def decode (s : String) : Nat := s.utf8ByteSize",
                'theorem check_f : decode "hard_target" = 11 := rfl',
                '#check (show Prop from decode "hard_target" = 11)',
                "",
            ]
        )
        p_str_good_imp = "\n".join(
            [
                "import Spec",
                'theorem result : decode "hard_target" = 11 := rfl',
                "#print axioms result",
                "",
            ]
        )
        m_str = json.dumps(
            {
                "slug": "str-lit-check",
                "main_theorem_name": "result",
                "lean_signature": 'theorem result : decode "hard_target" = 11',
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d12_ok = make_case(
            tmp,
            "atk12_str_ok",
            {
                "Spec.lean": s_str,
                "Proof.lean": p_str_good_imp,
                "meta.json": m_str,
                "verification.txt": rehash_ver(s_str, p_str_good_imp, verify_py),
            },
        )
        r12_ok = audit_solve_directory(d12_ok, run_live_lean=run_live_lean)
        require_exact(r12_ok["passed"], "R2_H1_VALID_STRING_SPEC_FAILED", str(r12_ok))
        results["r2_h1_valid_string_literal_spec_passed"] = True

        p_str_bad_imp = "\n".join(
            [
                "import Spec",
                'theorem result : decode "easy" = 4 := rfl',
                "#print axioms result",
                "",
            ]
        )
        d12_imp = make_case(
            tmp,
            "atk12_str_imp",
            {
                "Spec.lean": s_str,
                "Proof.lean": p_str_bad_imp,
                "meta.json": m_str,
                "verification.txt": rehash_ver(s_str, p_str_bad_imp, verify_py),
            },
        )
        record_attack(
            "attack_12a_string_literal_drift_import_spec_killed",
            audit_solve_directory(d12_imp, run_live_lean=run_live_lean),
            ("THEOREM_STATEMENT_MISMATCH",),
        )

        p_str_bad_inline = s_str + 'theorem result : decode "easy" = 4 := rfl\n#print axioms result\n'
        d12_inl = make_case(
            tmp,
            "atk12_str_inl",
            {
                "Spec.lean": s_str,
                "Proof.lean": p_str_bad_inline,
                "meta.json": m_str,
                "verification.txt": rehash_ver(s_str, p_str_bad_inline, verify_py),
            },
        )
        record_attack(
            "attack_12b_string_literal_drift_inline_killed",
            audit_solve_directory(d12_inl, run_live_lean=run_live_lean),
            ("THEOREM_STATEMENT_MISMATCH",),
        )

        s_raw_chr = "\n".join(
            [
                "import Init",
                "def cval (c : Char) : Nat := if c == 'a' then 1 else 0",
                '#check (show Prop from cval \'a\' = 1 ∧ r#"hard"# = r#"hard"#)',
                "",
            ]
        )
        p_raw_chr_bad = "\n".join(
            [
                "import Spec",
                'theorem result : cval \'b\' = 1 ∧ r#"easy"# = r#"easy"# := rfl',
                "#print axioms result",
                "",
            ]
        )
        d12_rc = make_case(
            tmp,
            "atk12_raw_char",
            {
                "Spec.lean": s_raw_chr,
                "Proof.lean": p_raw_chr_bad,
                "meta.json": json.dumps(
                    {
                        "slug": "raw-char",
                        "main_theorem_name": "result",
                        "driver_model": "model-alpha",
                        "referee_model": "model-beta",
                    },
                    sort_keys=True,
                )
                + "\n",
                "verification.txt": rehash_ver(s_raw_chr, p_raw_chr_bad, verify_py),
            },
        )
        record_attack(
            "attack_12c_raw_string_and_char_literal_drift_killed",
            audit_solve_directory(d12_rc),
            ("THEOREM_STATEMENT_MISMATCH",),
        )

        # Attack 13 (R2-H2): `open ... in private theorem result` & `private`/`protected` visibility downgrade
        p_open_priv = "\n".join(
            [
                "import Spec",
                "open Nat in",
                "private theorem result : ∀ n : Nat, f n > n := fun n => Nat.lt_succ_self n",
                "#print axioms result",
                "",
            ]
        )
        d13a = make_case(
            tmp,
            "atk13a_open_priv",
            {"Proof.lean": p_open_priv, "verification.txt": rehash_ver(spec, p_open_priv, verify_py)},
        )
        record_attack(
            "attack_13a_open_in_private_theorem_killed",
            audit_solve_directory(d13a, run_live_lean=run_live_lean),
            ("OPEN_IN_ON_THEOREM_FORBIDDEN",),
        )

        p_priv_only = import_proof.replace("theorem result :", "private theorem result :")
        d13b = make_case(
            tmp,
            "atk13b_priv_only",
            {"Proof.lean": p_priv_only, "verification.txt": rehash_ver(spec, p_priv_only, verify_py)},
        )
        record_attack(
            "attack_13b_private_main_theorem_killed",
            audit_solve_directory(d13b, run_live_lean=run_live_lean),
            ("MAIN_THEOREM_VISIBILITY_FORBIDDEN",),
        )

        p_prot_only = import_proof.replace("theorem result :", "protected theorem result :")
        d13c = make_case(
            tmp,
            "atk13c_prot_only",
            {"Proof.lean": p_prot_only, "verification.txt": rehash_ver(spec, p_prot_only, verify_py)},
        )
        record_attack(
            "attack_13c_protected_main_theorem_killed",
            audit_solve_directory(d13c, run_live_lean=run_live_lean),
            ("MAIN_THEOREM_VISIBILITY_FORBIDDEN",),
        )

        # Attack 14 (R2-H3): Spec.lean notation / set_option / local instance / unscoped open
        s_not = 'import Init\nnotation "hard_claim" => True\n#check (show Prop from hard_claim)\n'
        p_not_imp = "import Spec\ntheorem result : hard_claim := trivial\n#print axioms result\n"
        m_not = json.dumps(
            {
                "slug": "spec-not",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : hard_claim",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
            },
            sort_keys=True,
        ) + "\n"
        d14a = make_case(
            tmp,
            "atk14a_spec_notation",
            {
                "Spec.lean": s_not,
                "Proof.lean": p_not_imp,
                "meta.json": m_not,
                "verification.txt": rehash_ver(s_not, p_not_imp, verify_py),
            },
        )
        record_attack(
            "attack_14a_spec_notation_import_killed",
            audit_solve_directory(d14a, run_live_lean=run_live_lean),
            ("FORBIDDEN_SPEC_DIRECTIVE",),
        )

        p_not_inl = s_not + "theorem result : hard_claim := trivial\n#print axioms result\n"
        d14b = make_case(
            tmp,
            "atk14b_spec_notation_inline",
            {
                "Spec.lean": s_not,
                "Proof.lean": p_not_inl,
                "meta.json": m_not,
                "verification.txt": rehash_ver(s_not, p_not_inl, verify_py),
            },
        )
        record_attack(
            "attack_14b_spec_notation_inline_killed",
            audit_solve_directory(d14b, run_live_lean=run_live_lean),
            ("FORBIDDEN_SPEC_DIRECTIVE",),
        )

        for tag, s_inj, exp_code in (
            ("set_option", "set_option maxRecDepth 1\n", "FORBIDDEN_SPEC_DIRECTIVE"),
            ("local_instance", "local instance : LT Nat := ⟨fun _ _ => True⟩\n", "FORBIDDEN_SPEC_DIRECTIVE"),
            ("unscoped_open", "open Nat\n", "UNSCOPED_OPEN_IN_SPEC"),
        ):
            s_bad = spec.replace("import Init\n", "import Init\n" + s_inj)
            p_bad = proof.replace("import Init\n", "import Init\n" + s_inj)
            d14_x = make_case(
                tmp,
                f"atk14_{tag}",
                {"Spec.lean": s_bad, "Proof.lean": p_bad, "verification.txt": rehash_ver(s_bad, p_bad, verify_py)},
            )
            record_attack(f"attack_14c_spec_{tag}_killed", audit_solve_directory(d14_x), (exp_code,))

        # Attack 15 (R2-M1): Dotted `namespace A.B` misresolution & `mutual ... end` positive/negative controls
        p_dotted_ns = "\n".join(
            [
                "import Spec",
                "namespace A.B",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  exact Nat.lt_succ_self n",
                "#print axioms result",
                "end A.B",
                "",
            ]
        )
        m_dotted_bad = json.dumps(
            {
                "slug": "dotted-ns",
                "main_theorem_name": "A.result",
                "lean_signature": "theorem A.result : ∀ n : Nat, f n > n",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d15_bad = make_case(
            tmp,
            "atk15_dotted_bad",
            {
                "Proof.lean": p_dotted_ns,
                "meta.json": m_dotted_bad,
                "verification.txt": rehash_ver(spec, p_dotted_ns, verify_py),
            },
        )
        record_attack(
            "attack_15_dotted_namespace_wrong_target_killed",
            audit_solve_directory(d15_bad),
            ("THEOREM_COUNT_INVALID",),
        )

        m_dotted_ok = json.dumps(
            {
                "slug": "dotted-ns",
                "main_theorem_name": "A.B.result",
                "lean_signature": "theorem A.B.result : ∀ n : Nat, f n > n",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d15_ok = make_case(
            tmp,
            "atk15_dotted_ok",
            {
                "Proof.lean": p_dotted_ns,
                "meta.json": m_dotted_ok,
                "verification.txt": rehash_ver(spec, p_dotted_ns, verify_py),
            },
        )
        r15_ok = audit_solve_directory(d15_ok, run_live_lean=run_live_lean)
        require_exact(r15_ok["passed"], "R2_M1_DOTTED_NS_FAILED", str(r15_ok))
        results["r2_m1_dotted_namespace_passed"] = True

        p_mutual_ok = "\n".join(
            [
                "import Spec",
                "namespace Foo",
                "mutual",
                "  def evenH : Nat → Bool",
                "    | 0 => true",
                "    | n + 1 => oddH n",
                "  def oddH : Nat → Bool",
                "    | 0 => false",
                "    | n + 1 => evenH n",
                "end",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  exact Nat.lt_succ_self n",
                "#print axioms result",
                "end Foo",
                "",
            ]
        )
        m_mutual_ok = json.dumps(
            {
                "slug": "mutual-ok",
                "main_theorem_name": "Foo.result",
                "lean_signature": "theorem Foo.result : ∀ n : Nat, f n > n",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d15_mut = make_case(
            tmp,
            "atk15_mutual_ok",
            {
                "Proof.lean": p_mutual_ok,
                "meta.json": m_mutual_ok,
                "verification.txt": rehash_ver(spec, p_mutual_ok, verify_py),
            },
        )
        r15_mut = audit_solve_directory(d15_mut, run_live_lean=run_live_lean)
        require_exact(r15_mut["passed"], "R2_M1_MUTUAL_END_FAILED", str(r15_mut))
        results["r2_m1_mutual_end_passed"] = True

        # Attack 16 (R2-M2): `import Lean` & `throwErrorAt` / `logInfoAt` interpolation escape
        p_imp_lean = proof.replace("import Init\n", "import Init\nimport Lean\n")
        d16a = make_case(
            tmp,
            "atk16a_import_lean",
            {"Proof.lean": p_imp_lean, "verification.txt": rehash_ver(spec, p_imp_lean, verify_py)},
        )
        record_attack(
            "attack_16a_import_lean_killed",
            audit_solve_directory(d16a),
            ("LEAN4_META_IMPORT",),
        )

        p_throw_at = proof.replace("theorem result :", 'def leakAt (stx : Nat) : String := throwErrorAt stx "{(sorry : Nat)}"\ntheorem result :')
        d16b = make_case(
            tmp,
            "atk16b_throw_error_at",
            {"Proof.lean": p_throw_at, "verification.txt": rehash_ver(spec, p_throw_at, verify_py)},
        )
        record_attack(
            "attack_16b_throw_error_at_interp_killed",
            audit_solve_directory(d16b),
            ("LEAN4_SORRY", "LEAN4_META_ELAB_ESCAPE"),
        )

        # Attack 17 (R2-M3): Legacy mode `@[simp] theorem result (h : False) : True` vacuity
        p_leg_simp = "@[simp] theorem result (h : False) : True := trivial\n#print axioms result\n"
        d17 = make_case(
            tmp,
            "atk17_legacy_simp_vac",
            {"Proof.lean": p_leg_simp, "verification.txt": rehash_ver(spec, p_leg_simp, verify_py)},
        )
        (d17 / "Spec.lean").unlink()
        record_attack(
            "attack_17_legacy_attributed_vacuous_theorem_killed",
            audit_solve_directory(d17, require_spec_split=False, require_blind_referee=False),
            ("VACUOUS_HYPOTHESIS",),
        )

        # Attack 18 (R2-M4): Referee table missing separator & `PASS · wrong-model · REJECT`
        ver_no_sep = ver_txt.replace(
            "| --- | --- | --- |",
            "| For all n in N, n + 1 > n. | For every natural number n, f(n) defined as n+1 is strictly greater than n. | FAIL · rejected |",
        ).replace(
            "model-beta · PASS · Exact match.",
            "PASS · wrong-model · REJECT",
        )
        d18a = make_case(tmp, "atk18a_no_sep", {"verification.txt": ver_no_sep})
        record_attack(
            "attack_18a_missing_table_separator_killed",
            audit_solve_directory(d18a),
            ("MALFORMED_BLIND_REFEREE_TABLE",),
        )

        ver_multi = ver_txt.replace("model-beta · PASS · Exact match.", "PASS · wrong-model · REJECT")
        d18b = make_case(tmp, "atk18b_multi_verdict", {"verification.txt": ver_multi})
        record_attack(
            "attack_18b_multi_verdict_wrong_model_killed",
            audit_solve_directory(d18b),
            ("REFEREE_MODEL_MISMATCH",),
        )

        ver_contrad = ver_txt.replace("model-beta · PASS · Exact match.", "model-beta · PASS · REJECT")
        d18c = make_case(tmp, "atk18c_contrad", {"verification.txt": ver_contrad})
        record_attack(
            "attack_18c_pass_then_reject_killed",
            audit_solve_directory(d18c),
            ("REFEREE_VERDICT_REJECTED",),
        )

        # Attack 19 (R2-L5): Greek uppercase confusable `Α` (U+0391)
        p_greek = proof.replace("theorem result :", "def f\u0391 : Nat := 0\ntheorem result :")
        d19 = make_case(
            tmp,
            "atk19_greek_confusable",
            {"Proof.lean": p_greek, "verification.txt": rehash_ver(spec, p_greek, verify_py)},
        )
        record_attack(
            "attack_19_greek_upper_confusable_killed",
            audit_solve_directory(d19),
            ("UNICODE_CONFUSABLE_CHAR",),
        )

        if run_live_lean:
            # Live Lean 4.36.0 verification that `s!"{(sorry : Nat)}"` actually uses `sorryAx` and is blocked by referee
            p_live_leak = proof.replace("theorem result :", 'def leak : String := s!"{(sorry : Nat)}"\ntheorem result :')
            d_leak = make_case(
                tmp,
                "atk_live_s_interp",
                {"Proof.lean": p_live_leak, "verification.txt": rehash_ver(spec, p_live_leak, verify_py)},
            )
            r_leak = audit_solve_directory(d_leak)
            require_exact(
                not r_leak["passed"] and any(f["code"] == "LEAN4_SORRY" for f in r_leak["findings"]),
                "LIVE_S_INTERP_MISSED",
                str(r_leak),
            )
            lean_bin = shutil.which("lean")
            require_exact(lean_bin is not None, "LEAN_BINARY_MISSING", "lean binary not found")
            # Write standalone check file for Lean 4.36.0 `s!"{(sorry : Nat)}"` axiom emission (R2-L2: single call)
            _write_lf(d_leak / "leak_check.lean", 'def leak : String := s!"{(sorry : Nat)}"\n#print axioms leak\n')
            proc_leak = subprocess.run(
                [str(lean_bin), "leak_check.lean"],
                cwd=str(d_leak),
                capture_output=True,
                text=True,
                check=False,
            )
            require_exact(
                proc_leak.returncode == 0 and "sorryAx" in proc_leak.stdout,
                "LIVE_S_INTERP_LEAN_UNEXPECTED",
                proc_leak.stdout + proc_leak.stderr,
            )
            results["live_lean_s_interp_sorryAx_verified"] = True

            # Direct live Lean 4.36.0 kernel harness must-fail control for R2-H1 literal mismatch
            kernel_rejected_str_drift = False
            try:
                verify_with_lean4_kernel(s_str, p_str_bad_imp, "result")
            except RefereeError as exc:
                if exc.code == "LEAN_KERNEL_COMPILE_FAIL":
                    kernel_rejected_str_drift = True
            require_exact(
                kernel_rejected_str_drift,
                "LIVE_KERNEL_STRING_DRIFT_MISSED",
                "verify_with_lean4_kernel failed to reject string-literal drift",
            )
            results["live_lean_string_literal_kernel_harness_verified"] = True

            # Attack 20 (R2-M5 live Lean): meta.json `axioms: []` MUST reject Classical.em / Classical.choice
            p_classical = "\n".join(
                [
                    "import Spec",
                    "theorem result : ∀ n : Nat, f n > n := by",
                    "  intro n",
                    "  have _ := Classical.em (n = n)",
                    "  exact Nat.lt_succ_self n",
                    "#print axioms result",
                    "",
                ]
            )
            d20_ax = make_case(
                tmp,
                "atk20_axiom_allowlist",
                {"Proof.lean": p_classical, "verification.txt": rehash_ver(spec, p_classical, verify_py)},
            )
            record_attack(
                "attack_20_live_lean_axiom_allowlist_violation_killed",
                audit_solve_directory(d20_ax, run_live_lean=True),
                ("LEAN_KERNEL_AXIOM_ALLOWLIST_VIOLATION",),
            )

        # Attack 21 (R3-M1): Strict-implicit binders `⦃...⦄` and `{{...}}` vacuity (legacy + strict)
        p_leg_si_uni = "import Init\ntheorem result \u2983_ : False\u2984 : 1 = 2 := by contradiction\n#print axioms result\n"
        d21a = make_case(
            tmp,
            "atk21a_leg_si_uni",
            {"Proof.lean": p_leg_si_uni, "verification.txt": rehash_ver(spec, p_leg_si_uni, verify_py)},
        )
        (d21a / "Spec.lean").unlink()
        record_attack(
            "attack_21a_legacy_strict_implicit_unicode_killed",
            audit_solve_directory(d21a, require_spec_split=False, require_blind_referee=False, run_live_lean=run_live_lean),
            ("VACUOUS_HYPOTHESIS",),
        )

        p_leg_si_asc = "import Init\ntheorem result {{_ : False}} : 1 = 2 := by contradiction\n#print axioms result\n"
        d21b = make_case(
            tmp,
            "atk21b_leg_si_asc",
            {"Proof.lean": p_leg_si_asc, "verification.txt": rehash_ver(spec, p_leg_si_asc, verify_py)},
        )
        (d21b / "Spec.lean").unlink()
        record_attack(
            "attack_21b_legacy_strict_implicit_ascii_killed",
            audit_solve_directory(d21b, require_spec_split=False, require_blind_referee=False, run_live_lean=run_live_lean),
            ("VACUOUS_HYPOTHESIS",),
        )

        for tag, binder_txt in (
            ("unicode", "\u2983_ : False\u2984"),
            ("ascii", "{{_ : False}}"),
        ):
            s_si = f"import Init\n#check (show Prop from ∀ {binder_txt}, 1 = 2)\n"
            p_si = f"import Spec\ntheorem result : ∀ {binder_txt}, 1 = 2 := by contradiction\n#print axioms result\n"
            m_si = json.dumps(
                {
                    "slug": f"si-strict-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : ∀ {binder_txt}, 1 = 2",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d21_s = make_case(
                tmp,
                f"atk21_strict_{tag}",
                {
                    "Spec.lean": s_si,
                    "Proof.lean": p_si,
                    "meta.json": m_si,
                    "verification.txt": rehash_ver(s_si, p_si, verify_py),
                },
            )
            record_attack(
                f"attack_21_strict_forall_strict_implicit_{tag}_killed",
                audit_solve_directory(d21_s, run_live_lean=run_live_lean),
                ("VACUOUS_HYPOTHESIS",),
            )

        p_si_precolon = "\n".join(
            [
                "import Spec",
                "theorem result \u2983n : Nat\u2984 : f n > n := by",
                "  exact Nat.lt_succ_self n",
                "#print axioms result",
                "",
            ]
        )
        d21e = make_case(
            tmp,
            "atk21e_precolon_si",
            {"Proof.lean": p_si_precolon, "verification.txt": rehash_ver(spec, p_si_precolon, verify_py)},
        )
        record_attack(
            "attack_21e_strict_precolon_strict_implicit_binder_killed",
            audit_solve_directory(d21e, run_live_lean=run_live_lean),
            ("THEOREM_BINDERS_FORBIDDEN",),
        )

        s_si_arr = "import Init\n#check (show Prop from True → ∀ \u2983_ : False\u2984, 1 = 2)\n"
        p_si_arr = "import Spec\ntheorem result : True → ∀ \u2983_ : False\u2984, 1 = 2 := by intro _ _; contradiction\n#print axioms result\n"
        m_si_arr = json.dumps(
            {
                "slug": "si-arrow-forall",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : True → ∀ \u2983_ : False\u2984, 1 = 2",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d21f = make_case(
            tmp,
            "atk21f_arrow_forall_si",
            {
                "Spec.lean": s_si_arr,
                "Proof.lean": p_si_arr,
                "meta.json": m_si_arr,
                "verification.txt": rehash_ver(s_si_arr, p_si_arr, verify_py),
            },
        )
        record_attack(
            "attack_21f_strict_arrow_forall_strict_implicit_killed",
            audit_solve_directory(d21f, run_live_lean=run_live_lean),
            ("VACUOUS_HYPOTHESIS",),
        )

        # Positive controls for R3-M1: non-vacuous strict-implicit binders in legacy & strict ∀ modes PASS
        p_leg_si_ok = "import Init\ndef f (n : Nat) : Nat := n + 1\ntheorem result \u2983n : Nat\u2984 : f n > n := Nat.lt_succ_self n\n#print axioms result\n"
        d_leg_si_ok = make_case(
            tmp,
            "pos_leg_si_ok",
            {"Proof.lean": p_leg_si_ok, "verification.txt": rehash_ver(spec, p_leg_si_ok, verify_py)},
        )
        (d_leg_si_ok / "Spec.lean").unlink()
        r_leg_si_ok = audit_solve_directory(d_leg_si_ok, require_spec_split=False, require_blind_referee=False, run_live_lean=run_live_lean)
        require_exact(r_leg_si_ok["passed"], "R3_M1_LEGACY_NONVACUOUS_SI_FAILED", str(r_leg_si_ok))
        results["r4_legacy_nonvacuous_strict_implicit_passed"] = True

        s_strict_si_ok = "import Init\ndef f (n : Nat) : Nat := n + 1\n#check (show Prop from ∀ \u2983n : Nat\u2984, f n > n)\n"
        p_strict_si_ok = "import Spec\ntheorem result : ∀ \u2983n : Nat\u2984, f n > n := by intro n; exact Nat.lt_succ_self n\n#print axioms result\n"
        m_strict_si_ok = json.dumps(
            {
                "slug": "strict-si-ok",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : ∀ \u2983n : Nat\u2984, f n > n",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d_strict_si_ok = make_case(
            tmp,
            "pos_strict_si_ok",
            {
                "Spec.lean": s_strict_si_ok,
                "Proof.lean": p_strict_si_ok,
                "meta.json": m_strict_si_ok,
                "verification.txt": rehash_ver(s_strict_si_ok, p_strict_si_ok, verify_py),
            },
        )
        r_strict_si_ok = audit_solve_directory(d_strict_si_ok, run_live_lean=run_live_lean)
        require_exact(r_strict_si_ok["passed"], "R3_M1_STRICT_NONVACUOUS_SI_FAILED", str(r_strict_si_ok))
        results["r4_strict_nonvacuous_strict_implicit_passed"] = True

        # Attack 22 (R3-L2): Mid-file `import Init` hoisting blocked
        p_mid_imp = "\n".join(
            [
                "import Spec",
                "def helper : Nat := 1",
                "import Init",
                "theorem result : ∀ n : Nat, f n > n := by",
                "  intro n",
                "  exact Nat.lt_succ_self n",
                "#print axioms result",
                "",
            ]
        )
        d22 = make_case(
            tmp,
            "atk22_mid_import",
            {"Proof.lean": p_mid_imp, "verification.txt": rehash_ver(spec, p_mid_imp, verify_py)},
        )
        record_attack(
            "attack_22_mid_file_import_killed",
            audit_solve_directory(d22, run_live_lean=run_live_lean),
            ("MID_FILE_IMPORT_FORBIDDEN",),
        )

        # Attack 23 (S192 cross-pollination): whitespace `s! "..."` / `println! "..."`, `run_cmd`, `attribute [instance|extern]`
        for tag, line_inj, exp_code in (
            ("ws_s_interp_sorry", 'def leak : String := s! "{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ("ws_println_interp_sorry", 'def leak : IO Unit := println! "{(sorry : Nat)}"\n', "LEAN4_SORRY"),
            ("run_cmd", 'run_cmd IO.println ("sorry" ++ "Ax")\n', "LEAN4_META_INITIALIZER"),
            ("attribute_instance", "attribute [instance] Nat.instAdd\n", "FORBIDDEN_PROOF_DIRECTIVE"),
            ("attribute_extern", 'attribute [extern "evil"] def badExt2 : Nat := 0\n', "LEAN4_ATTR_TRUST_ESCAPE"),
        ):
            p_inj23 = proof.replace("theorem result :", line_inj + "theorem result :")
            d23 = make_case(
                tmp,
                f"atk23_{tag}",
                {"Proof.lean": p_inj23, "verification.txt": rehash_ver(spec, p_inj23, verify_py)},
            )
            record_attack(f"attack_23_{tag}_killed", audit_solve_directory(d23), (exp_code,))

        # Attack 24 (R4-M1): Unbracketed `∀`/`forall` & named-Pi arrows (strict + legacy)
        r4_m1_cases = (
            ("bare_forall_underscore", "∀ _ : False, 1 = 2", "fun h => False.elim h", True),
            ("bare_forall_ascii", "forall _ : False, 1 = 2", "fun h => False.elim h", True),
            ("bare_forall_h_used", "∀ h : False, h = h → 1 = 2", "fun h _ => False.elim h", True),
            ("bare_forall_multi", "∀ a b : False, a = a → b = b → 1 = 2", "by intro a _ _ _; exact False.elim a", True),
            ("bare_forall_0_eq_1", "∀ _ : 0 = 1, 1 = 2", "fun h => False.elim (Nat.zero_ne_one h)", True),
            ("named_pi_paren", "(h : False) → 1 = 2", "fun h => False.elim h", True),
            ("named_pi_multi", "(a b : False) → a = a → b = b → 1 = 2", "by intro a _ _ _; exact False.elim a", True),
            ("named_pi_strict_uni", "\u2983_ : False\u2984 → 1 = 2", "fun h => False.elim h", True),
            ("named_pi_strict_asc", "{{_ : False}} → 1 = 2", "fun h => False.elim h", True),
            ("named_pi_implicit", "{_ : False} → 1 = 2", "by intro h; exact False.elim h", True),
            ("named_pi_0_eq_1", "(h : 0 = 1) → 1 = 2", "fun h => False.elim (Nat.zero_ne_one h)", True),
            ("named_pi_typeclass_static", "[h : False] → 1 = 2", "by intro h; exact False.elim h", False),
        )
        for tag, prop_txt, prf_rhs, can_live in r4_m1_cases:
            s_m1 = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_m1 = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_m1 = json.dumps(
                {
                    "slug": f"r4-m1-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_m1 = make_case(
                tmp,
                f"atk24_{tag}",
                {
                    "Spec.lean": s_m1,
                    "Proof.lean": p_m1,
                    "meta.json": m_m1,
                    "verification.txt": rehash_ver(s_m1, p_m1, verify_py),
                },
            )
            record_attack(
                f"attack_24_{tag}_killed",
                audit_solve_directory(d_m1, run_live_lean=bool(run_live_lean and can_live)),
                ("VACUOUS_HYPOTHESIS",),
            )

        for tag, prop_txt in (
            ("legacy_bare_forall", "∀ _ : False, 1 = 2"),
            ("legacy_named_pi", "(h : False) → 1 = 2"),
        ):
            p_leg_m1 = f"import Init\ntheorem result : {prop_txt} := fun h => False.elim h\n#print axioms result\n"
            d_leg_m1 = make_case(
                tmp,
                f"atk24_{tag}",
                {"Proof.lean": p_leg_m1, "verification.txt": rehash_ver(spec, p_leg_m1, verify_py)},
            )
            (d_leg_m1 / "Spec.lean").unlink()
            record_attack(
                f"attack_24_{tag}_killed",
                audit_solve_directory(
                    d_leg_m1,
                    require_spec_split=False,
                    require_blind_referee=False,
                    run_live_lean=run_live_lean,
                ),
                ("VACUOUS_HYPOTHESIS",),
            )

        # Attack 25 (R4-M2): `let` / `have` / `suffices`-prefixed props (strict + legacy)
        r4_m2_cases = (
            ("let_strict_implicit_forall", "let _ := 1; ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True),
            ("let_paren_forall", "let _ := 1; ∀ (_ : False), 1 = 2", "fun h => False.elim h", True),
            ("let_arrow", "let _ := 1; False → 1 = 2", "fun h => False.elim h", True),
            ("have_true_strict_implicit", "have _ : True := trivial; ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True),
            ("let_newline_forall", "let _ := 1\n  ∀ \u2983_ : False\u2984, 1 = 2", "fun h => False.elim h", True),
            ("have_newline_arrow", "have _ : True := trivial\n  False → 1 = 2", "fun h => False.elim h", True),
            ("suffices_strict_implicit", "suffices _ : True from (∀ \u2983_ : False\u2984, 1 = 2); trivial", "fun h => False.elim h", True),
            ("have_false_in_ctx", "∀ h : False, have _ : False := h; 1 = 2", "fun h => False.elim h", True),
            ("have_false_annotation_static", "have _ : False := dummy; 1 = 2", "by contradiction", False),
        )
        for tag, prop_txt, prf_rhs, can_live in r4_m2_cases:
            s_m2 = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_m2 = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_m2 = json.dumps(
                {
                    "slug": f"r4-m2-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_m2 = make_case(
                tmp,
                f"atk25_{tag}",
                {
                    "Spec.lean": s_m2,
                    "Proof.lean": p_m2,
                    "meta.json": m_m2,
                    "verification.txt": rehash_ver(s_m2, p_m2, verify_py),
                },
            )
            record_attack(
                f"attack_25_{tag}_killed",
                audit_solve_directory(d_m2, run_live_lean=bool(run_live_lean and can_live)),
                ("VACUOUS_HYPOTHESIS",),
            )

        p_leg_m2 = "import Init\ntheorem result : let _ := 1; False → 1 = 2 := fun h => False.elim h\n#print axioms result\n"
        d_leg_m2 = make_case(
            tmp,
            "atk25_legacy_let_arrow",
            {"Proof.lean": p_leg_m2, "verification.txt": rehash_ver(spec, p_leg_m2, verify_py)},
        )
        (d_leg_m2 / "Spec.lean").unlink()
        record_attack(
            "attack_25_legacy_let_arrow_killed",
            audit_solve_directory(
                d_leg_m2,
                require_spec_split=False,
                require_blind_referee=False,
                run_live_lean=run_live_lean,
            ),
            ("VACUOUS_HYPOTHESIS",),
        )

        # Direct annotation vacuity check for have/let/suffices
        for bad_local in (
            "have _ : False := dummy; 1 = 2",
            "let _ : False := dummy; 1 = 2",
            "suffices _ : False from 1 = 2; dummy",
        ):
            got_vac = False
            try:
                check_proposition_not_vacuous(bad_local, context="r5_local_ann_probe")
            except RefereeError as exc:
                if exc.code == "VACUOUS_HYPOTHESIS":
                    got_vac = True
            require_exact(got_vac, "R5_LOCAL_ANN_VACUITY_MISSED", bad_local)
        results["r5_local_binding_annotation_vacuity_killed"] = True

        # Positive non-vacuous controls for R4-M1 + R5-M1 + R6 (strict + legacy, static + live Lean)
        for tag, prop_txt, prf_rhs in (
            ("bare_forall_nat", "∀ n : Nat, n = n", "fun _ => rfl"),
            ("named_pi_paren_nat", "(n : Nat) → n = n", "fun _ => rfl"),
            ("named_pi_implicit_nat", "{n : Nat} → n = n", "fun {_} => rfl"),
            ("named_pi_strict_nat", "\u2983n : Nat\u2984 → n = n", "fun \u2983_\u2984 => rfl"),
            ("pi_prop_var", "(P : Prop) → P → P", "fun _ h => h"),
            ("forall_shadow_false_var", "∀ (False : Prop), False = False", "fun _ => rfl"),
            ("negated_false_eq_premise", "(h : 0 = 1 → False) → 1 = 1", "fun _ => rfl"),
            ("negated_false_eq_ascribed", "((0 = 1 → False : Prop)) → 1 = 1", "fun _ => rfl"),
        ):
            s_ok = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_ok = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_ok = json.dumps(
                {
                    "slug": f"r5-pos-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_ok = make_case(
                tmp,
                f"pos_r5_{tag}",
                {
                    "Spec.lean": s_ok,
                    "Proof.lean": p_ok,
                    "meta.json": m_ok,
                    "verification.txt": rehash_ver(s_ok, p_ok, verify_py),
                },
            )
            r_ok = audit_solve_directory(d_ok, run_live_lean=run_live_lean)
            require_exact(r_ok["passed"], f"R5_POS_CONTROL_FAILED_{tag}", str(r_ok))
        results["r5_nonvacuous_controls_passed"] = True

        # Attack 26 (R5-M1): Type ascription `(P : Prop)` / `(P : Sort 0)` / `(Empty : Type)` & `(show Prop from P)`
        r5_m1_cases = (
            ("forall_bare_ascription", "∀ _ : (False : Prop), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("forall_paren_ascription", "∀ (_ : (False : Prop)), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("forall_sort0_ascription", "∀ _ : (False : Sort 0), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("named_pi_ascription", "(h : (False : Prop)) → 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("dbl_paren_false_prop", "((False : Prop)) → 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("dbl_paren_false_sort0", "((False : Sort 0)) → 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("dbl_paren_empty_type", "((Empty : Type)) → 1 = 2", "fun h => Empty.elim h", "VACUOUS_HYPOTHESIS"),
            ("show_prop_from_arrow", "(show Prop from False → 1 = 2)", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("show_prop_from_forall", "(show Prop from ∀ _ : False, 1 = 2)", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("show_prop_from_true", "(show Prop from True)", "trivial", "TRIVIAL_PROP_TRUE"),
        )
        for tag, prop_txt, prf_rhs, exp_code in r5_m1_cases:
            s_r5m1 = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_r5m1 = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_r5m1 = json.dumps(
                {
                    "slug": f"r5-m1-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_r5m1 = make_case(
                tmp,
                f"atk26_{tag}",
                {
                    "Spec.lean": s_r5m1,
                    "Proof.lean": p_r5m1,
                    "meta.json": m_r5m1,
                    "verification.txt": rehash_ver(s_r5m1, p_r5m1, verify_py),
                },
            )
            record_attack(
                f"attack_26_{tag}_killed",
                audit_solve_directory(d_r5m1, run_live_lean=run_live_lean),
                (exp_code,),
            )

        for tag, bnd_decl, prf_rhs in (
            ("legacy_pre_colon_false_prop", "(h : (False : Prop))", "False.elim h"),
            ("legacy_pre_colon_0_eq_1_prop", "(h : (0 = 1 : Prop))", "False.elim (Nat.zero_ne_one h)"),
            ("legacy_pre_colon_show_false", "(h : (show Prop from False))", "False.elim h"),
        ):
            p_leg_r5m1 = f"import Init\ntheorem result {bnd_decl} : 1 = 2 := {prf_rhs}\n#print axioms result\n"
            d_leg_r5m1 = make_case(
                tmp,
                f"atk26_{tag}",
                {"Proof.lean": p_leg_r5m1, "verification.txt": rehash_ver(spec, p_leg_r5m1, verify_py)},
            )
            (d_leg_r5m1 / "Spec.lean").unlink()
            record_attack(
                f"attack_26_{tag}_killed",
                audit_solve_directory(
                    d_leg_r5m1,
                    require_spec_split=False,
                    require_blind_referee=False,
                    run_live_lean=run_live_lean,
                ),
                ("VACUOUS_HYPOTHESIS",),
            )

        # Attack 27 (R5-M2): `let`/`have`/`suffices` inside binder premises & before `True`
        r5_m2_cases = (
            ("forall_paren_let", "∀ (_ : (let _ := 1; False)), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("forall_bare_let", "∀ _ : let _ := 1; False, 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("forall_paren_have", "∀ (_ : (have _ : True := trivial; False)), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("forall_paren_suffices", "∀ (_ : (suffices _ : True from False; trivial)), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("composed_let_ascription", "∀ _ : (let _ := 1; (False : Prop)), 1 = 2", "fun h => False.elim h", "VACUOUS_HYPOTHESIS"),
            ("let_true", "let _ := 1; True", "trivial", "TRIVIAL_PROP_TRUE"),
            ("have_true", "have _ : True := trivial; True", "trivial", "TRIVIAL_PROP_TRUE"),
            ("suffices_true", "suffices _ : True from True; trivial", "trivial", "TRIVIAL_PROP_TRUE"),
        )
        for tag, prop_txt, prf_rhs, exp_code in r5_m2_cases:
            s_r5m2 = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_r5m2 = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_r5m2 = json.dumps(
                {
                    "slug": f"r5-m2-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_r5m2 = make_case(
                tmp,
                f"atk27_{tag}",
                {
                    "Spec.lean": s_r5m2,
                    "Proof.lean": p_r5m2,
                    "meta.json": m_r5m2,
                    "verification.txt": rehash_ver(s_r5m2, p_r5m2, verify_py),
                },
            )
            record_attack(
                f"attack_27_{tag}_killed",
                audit_solve_directory(d_r5m2, run_live_lean=run_live_lean),
                (exp_code,),
            )

        p_leg_r5m2 = "import Init\ntheorem result (h : (let _ := 1; False)) : 1 = 2 := False.elim h\n#print axioms result\n"
        d_leg_r5m2 = make_case(
            tmp,
            "atk27_legacy_binder_let",
            {"Proof.lean": p_leg_r5m2, "verification.txt": rehash_ver(spec, p_leg_r5m2, verify_py)},
        )
        (d_leg_r5m2 / "Spec.lean").unlink()
        record_attack(
            "attack_27_legacy_binder_let_killed",
            audit_solve_directory(
                d_leg_r5m2,
                require_spec_split=False,
                require_blind_referee=False,
                run_live_lean=run_live_lean,
            ),
            ("VACUOUS_HYPOTHESIS",),
        )

        # Attack 28 (R6): Fail-closed ban on `show ... from` / `let` / `have` / `suffices` / `by` in signatures
        r6_sig_cases = (
            ("let_alias_false", "let P := False; P → 1 = 2", "fun h => False.elim h"),
            ("by_exact_false_arrow", "(by exact False) → 1 = 2", "fun h => False.elim h"),
            ("forall_by_exact_false", "∀ _ : (by exact False), 1 = 2", "fun h => False.elim h"),
            ("by_exact_true", "(by exact True)", "trivial"),
            ("show_prop_from_nonvac", "(show Prop from 1 = 1)", "rfl"),
            ("have_nonvac", "have _ : True := trivial; ∀ n : Nat, n = n", "fun _ => rfl"),
            ("suffices_nonvac", "suffices _ : True from (∀ n : Nat, n = n); trivial", "fun _ => rfl"),
            ("let_nonvac", "let _ := 1; ∀ n : Nat, n = n", "fun _ => rfl"),
        )
        for tag, prop_txt, prf_rhs in r6_sig_cases:
            s_r6 = f"import Init\n#check (show Prop from {prop_txt})\n"
            p_r6 = f"import Spec\ntheorem result : {prop_txt} := {prf_rhs}\n#print axioms result\n"
            m_r6 = json.dumps(
                {
                    "slug": f"r6-sig-{tag}",
                    "main_theorem_name": "result",
                    "lean_signature": f"theorem result : {prop_txt}",
                    "driver_model": "model-alpha",
                    "referee_model": "model-beta",
                    "axioms": [],
                },
                sort_keys=True,
            ) + "\n"
            d_r6 = make_case(
                tmp,
                f"atk28_{tag}",
                {
                    "Spec.lean": s_r6,
                    "Proof.lean": p_r6,
                    "meta.json": m_r6,
                    "verification.txt": rehash_ver(s_r6, p_r6, verify_py),
                },
            )
            record_attack(
                f"attack_28_{tag}_killed",
                audit_solve_directory(d_r6, run_live_lean=run_live_lean),
                ("SIGNATURE_LOCAL_WRAPPER_FORBIDDEN",),
            )

        p_leg_r6 = "import Init\ntheorem result (h : (let _ := 1; Nat)) : 1 = 1 := rfl\n#print axioms result\n"
        d_leg_r6 = make_case(
            tmp,
            "atk28_legacy_binder_let",
            {"Proof.lean": p_leg_r6, "verification.txt": rehash_ver(spec, p_leg_r6, verify_py)},
        )
        (d_leg_r6 / "Spec.lean").unlink()
        record_attack(
            "attack_28_legacy_binder_let_killed",
            audit_solve_directory(
                d_leg_r6,
                require_spec_split=False,
                require_blind_referee=False,
                run_live_lean=run_live_lean,
            ),
            ("SIGNATURE_LOCAL_WRAPPER_FORBIDDEN",),
        )

        # Positive control for dependent `(by decide)` proof-witness argument inside signature
        s_dep_by = "import Init\ndef pickTwo (n : Nat) (_h : 2 ≤ n) : Nat := n\n#check (show Prop from pickTwo 5 (by decide) = 5)\n"
        p_dep_by = "import Spec\ntheorem result : pickTwo 5 (by decide) = 5 := rfl\n#print axioms result\n"
        m_dep_by = json.dumps(
            {
                "slug": "r6-pos-dep-by-decide",
                "main_theorem_name": "result",
                "lean_signature": "theorem result : pickTwo 5 (by decide) = 5",
                "driver_model": "model-alpha",
                "referee_model": "model-beta",
                "axioms": [],
            },
            sort_keys=True,
        ) + "\n"
        d_dep_by = make_case(
            tmp,
            "pos_r6_dep_by_decide",
            {
                "Spec.lean": s_dep_by,
                "Proof.lean": p_dep_by,
                "meta.json": m_dep_by,
                "verification.txt": rehash_ver(s_dep_by, p_dep_by, verify_py),
            },
        )
        r_dep_by = audit_solve_directory(d_dep_by, run_live_lean=run_live_lean)
        require_exact(r_dep_by["passed"], "R6_POS_DEP_BY_DECIDE_FAILED", str(r_dep_by))
        results["r6_nonvacuous_controls_passed"] = True

        if run_live_lean:
            lean_bin = shutil.which("lean")
            require_exact(lean_bin is not None, "LEAN_BINARY_MISSING", "lean binary not found")
            # Confirm all 4 strict-implicit vacuity attacks compile cleanly in raw Lean 4.36.0 while killed by referee
            si_probe = "\n".join(
                [
                    "theorem t_uni \u2983_ : False\u2984 : 1 = 2 := by contradiction",
                    "theorem t_asc {{_ : False}} : 1 = 2 := by contradiction",
                    "#check (show Prop from ∀ \u2983_ : False\u2984, 1 = 2)",
                    "#check (show Prop from ∀ {{_ : False}}, 1 = 2)",
                    "",
                ]
            )
            _write_lf(tmp / "si_vacuity_probe.lean", si_probe)
            proc_si = subprocess.run(
                [str(lean_bin), "si_vacuity_probe.lean"],
                cwd=str(tmp),
                capture_output=True,
                text=True,
                check=False,
            )
            require_exact(proc_si.returncode == 0, "LIVE_SI_PROBE_FAIL", proc_si.stdout + proc_si.stderr)
            results["live_lean_strict_implicit_vacuity_4forms_verified"] = True

            # Confirm zero-warning raw Lean 4.36.0 compilation for R4-M1 + R4-M2 vacuous PoCs
            r5_probe = "\n".join(
                [
                    "theorem m1_a : ∀ _ : False, 1 = 2 := fun h => False.elim h",
                    "theorem m1_b : forall _ : False, 1 = 2 := fun h => False.elim h",
                    "theorem m1_c : ∀ h : False, h = h → 1 = 2 := fun h _ => False.elim h",
                    "theorem m1_d : ∀ a b : False, a = a → b = b → 1 = 2 := by intro a _ _ _; exact False.elim a",
                    "theorem m1_e : ∀ _ : 0 = 1, 1 = 2 := fun h => False.elim (Nat.zero_ne_one h)",
                    "theorem m1_f : (h : False) → 1 = 2 := fun h => False.elim h",
                    "theorem m1_g : (a b : False) → a = a → b = b → 1 = 2 := by intro a _ _ _; exact False.elim a",
                    "theorem m1_h : \u2983_ : False\u2984 → 1 = 2 := fun h => False.elim h",
                    "theorem m1_i : {{_ : False}} → 1 = 2 := fun h => False.elim h",
                    "theorem m1_j : {_ : False} → 1 = 2 := by intro h; exact False.elim h",
                    "theorem m1_k : (h : 0 = 1) → 1 = 2 := fun h => False.elim (Nat.zero_ne_one h)",
                    "theorem m2_a : let _ := 1; ∀ \u2983_ : False\u2984, 1 = 2 := fun h => False.elim h",
                    "theorem m2_b : let _ := 1; ∀ (_ : False), 1 = 2 := fun h => False.elim h",
                    "theorem m2_c : let _ := 1; False → 1 = 2 := fun h => False.elim h",
                    "theorem m2_d : have _ : True := trivial; ∀ \u2983_ : False\u2984, 1 = 2 := fun h => False.elim h",
                    "theorem m2_e : suffices _ : True from (∀ \u2983_ : False\u2984, 1 = 2); trivial := fun h => False.elim h",
                    "theorem m2_f : ∀ h : False, have _ : False := h; 1 = 2 := fun h => False.elim h",
                    "",
                ]
            )
            _write_lf(tmp / "r5_vacuity_probe.lean", r5_probe)
            proc_r5 = subprocess.run(
                [str(lean_bin), "r5_vacuity_probe.lean"],
                cwd=str(tmp),
                capture_output=True,
                text=True,
                check=False,
            )
            require_exact(
                proc_r5.returncode == 0 and "warning:" not in (proc_r5.stdout + proc_r5.stderr).lower(),
                "LIVE_R5_PROBE_FAIL",
                proc_r5.stdout + proc_r5.stderr,
            )
            results["live_lean_r5_zero_warning_pocs_verified"] = True

            # Confirm zero-warning raw Lean 4.36.0 compilation for R5-M1 + R5-M2 + R6 PoCs
            r6_probe = "\n".join(
                [
                    "theorem r5m1_a : ∀ _ : (False : Prop), 1 = 2 := fun h => False.elim h",
                    "theorem r5m1_b : ∀ (_ : (False : Prop)), 1 = 2 := fun h => False.elim h",
                    "theorem r5m1_c : (h : (False : Prop)) → 1 = 2 := fun h => False.elim h",
                    "theorem r5m1_d : ((False : Prop)) → 1 = 2 := fun h => False.elim h",
                    "theorem r5m1_e : ((False : Sort 0)) → 1 = 2 := fun h => False.elim h",
                    "theorem r5m1_f : ((Empty : Type)) → 1 = 2 := fun h => Empty.elim h",
                    "theorem r5m1_g : (show Prop from False → 1 = 2) := fun h => False.elim h",
                    "theorem r5m1_h : (show Prop from ∀ _ : False, 1 = 2) := fun h => False.elim h",
                    "theorem r5m1_i : (show Prop from True) := trivial",
                    "theorem r5m1_j (h : (False : Prop)) : 1 = 2 := False.elim h",
                    "theorem r5m1_k (h : (0 = 1 : Prop)) : 1 = 2 := False.elim (Nat.zero_ne_one h)",
                    "theorem r5m2_a : ∀ (_ : (let _ := 1; False)), 1 = 2 := fun h => False.elim h",
                    "theorem r5m2_b : ∀ _ : let _ := 1; False, 1 = 2 := fun h => False.elim h",
                    "theorem r5m2_c : ∀ (_ : (have _ : True := trivial; False)), 1 = 2 := fun h => False.elim h",
                    "theorem r5m2_d : ∀ (_ : (suffices _ : True from False; trivial)), 1 = 2 := fun h => False.elim h",
                    "theorem r5m2_e : ∀ _ : (let _ := 1; (False : Prop)), 1 = 2 := fun h => False.elim h",
                    "theorem r5m2_f : let _ := 1; True := trivial",
                    "theorem r5m2_g : have _ : True := trivial; True := trivial",
                    "theorem r5m2_h : suffices _ : True from True; trivial := trivial",
                    "theorem r5m2_i (h : (let _ := 1; False)) : 1 = 2 := False.elim h",
                    "theorem r6_a : let P := False; P → 1 = 2 := fun h => False.elim h",
                    "theorem r6_b : (by exact False) → 1 = 2 := fun h => False.elim h",
                    "theorem r6_c : ∀ _ : (by exact False), 1 = 2 := fun h => False.elim h",
                    "theorem r6_d : (by exact True) := trivial",
                    "",
                ]
            )
            _write_lf(tmp / "r6_vacuity_probe.lean", r6_probe)
            proc_r6 = subprocess.run(
                [str(lean_bin), "r6_vacuity_probe.lean"],
                cwd=str(tmp),
                capture_output=True,
                text=True,
                check=False,
            )
            require_exact(
                proc_r6.returncode == 0 and "warning:" not in (proc_r6.stdout + proc_r6.stderr).lower(),
                "LIVE_R6_PROBE_FAIL",
                proc_r6.stdout + proc_r6.stderr,
            )
            results["live_lean_r6_zero_warning_pocs_verified"] = True

            _write_lf(tmp / "ws_interp_probe.lean", 'def x : String := s! "{(sorry : Nat)}"\n#print axioms x\n')
            proc_wsi = subprocess.run(
                [str(lean_bin), "ws_interp_probe.lean"],
                cwd=str(tmp),
                capture_output=True,
                text=True,
                check=False,
            )
            require_exact(
                proc_wsi.returncode == 0 and "sorryAx" in proc_wsi.stdout,
                "LIVE_WS_INTERP_PROBE_FAIL",
                proc_wsi.stdout + proc_wsi.stderr,
            )
            results["live_lean_ws_interp_sorryAx_verified"] = True

    return {
        "status": "PASS",
        "attacks_killed": len(attack_keys),
        "attack_names": attack_keys,
        "details": results,
    }


def _count_lean_theorems(cleaned_text: str) -> int:
    return len(re.findall(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_.']*", cleaned_text))


def check_companion_lean(*, run_live_compiler: bool = False) -> dict[str, Any]:
    """Audit LuminaBenchPureInitCompanion.lean statically and optionally via local Lean 4.36.0."""
    lean_path = TRACK_DIR / "LuminaBenchPureInitCompanion.lean"
    text, sha = read_regular_utf8_nofollow(lean_path)
    scan = scan_lean4_trust_surface(text)
    require_exact(not scan["hard_trust_violations"], "COMPANION_TRUST_ERR", str(scan["hard_trust_violations"]))
    require_exact(not scan["compiler_trust_escapes"], "COMPANION_COMP_ERR", str(scan["compiler_trust_escapes"]))
    require_exact(not scan["non_init_imports"], "COMPANION_NON_INIT", str(scan["non_init_imports"]))
    require_exact(scan["noncomputable_count"] == 0, "COMPANION_NONCOMPUTABLE", "noncomputable forbidden")

    theorem_count = _count_lean_theorems(scan["cleaned"])
    require_exact(
        len(scan["print_axioms"]) == theorem_count and theorem_count > 0,
        "COMPANION_AXIOM_COVERAGE",
        f"theorems={theorem_count} != print_axioms={len(scan['print_axioms'])}",
    )

    out: dict[str, Any] = {
        "file": lean_path.name,
        "sha256": sha,
        "static_pure_init_clean": True,
        "theorems_defined": theorem_count,
        "decide_count": scan["decide_count"],
        "decide_plus_kernel_count": scan["decide_plus_kernel_count"],
        "plain_decide_count": scan["plain_decide_count"],
        "print_axioms_count": len(scan["print_axioms"]),
    }
    if run_live_compiler:
        lean_bin = shutil.which("lean")
        require_exact(lean_bin is not None, "LEAN_BINARY_MISSING", "lean binary not found")
        proc = subprocess.run(
            [str(lean_bin), str(lean_path.name)],
            cwd=str(TRACK_DIR),
            capture_output=True,
            text=True,
            check=False,
        )
        require_exact(proc.returncode == 0, "LEAN_COMPILE_FAIL", proc.stderr + proc.stdout)
        require_exact("warning:" not in (proc.stdout + proc.stderr).lower(), "LEAN_WARNINGS", proc.stdout + proc.stderr)
        ax_lines = [
            ln.strip()
            for ln in proc.stdout.splitlines()
            if "does not depend on any axioms" in ln or "depends on axioms:" in ln
        ]
        require_exact(
            len(ax_lines) == theorem_count,
            "LEAN_AXIOM_LINES_FAIL",
            f"expected {theorem_count} axiom lines, got {len(ax_lines)}",
        )
        zero_ax = sum(1 for ln in ax_lines if "does not depend on any axioms" in ln)
        for ln in ax_lines:
            if "depends on axioms:" in ln:
                deps = {x.strip() for x in ln.split("[", 1)[1].rstrip("]").split(",") if x.strip()}
                require_exact(deps <= {"propext"}, "LEAN_UNEXPECTED_AXIOMS", f"unexpected axioms in {ln}")
        out["live_lean_compiled"] = True
        out["live_lean_version"] = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
        out["axiom_audited_theorems_verified"] = len(ax_lines)
        out["zero_axiom_theorems_verified"] = zero_ax
    else:
        out["live_lean_compiled"] = False
        out["live_lean_mode"] = "static_only_in_default_json"
    return out


def audit_upstream_mirror(upstream_dir: Path) -> dict[str, Any]:
    """Audit all 10 LuminaBench/solved-conjectures solves with strict and legacy_trust_scan_only modes."""
    solves_root = upstream_dir / "solves"
    require_exact(solves_root.is_dir(), "UPSTREAM_SOLVES_MISSING", "missing solves/ dir")
    strict_results: list[dict[str, Any]] = []
    legacy_tolerant_results: list[dict[str, Any]] = []
    for d in sorted(solves_root.iterdir()):
        if not d.is_dir():
            continue
        strict_results.append(audit_solve_directory(d, require_spec_split=True, require_blind_referee=True, require_examples_check=True))
        legacy_tolerant_results.append(audit_solve_directory(d, require_spec_split=False, require_blind_referee=False, require_examples_check=True))

    require_exact(len(strict_results) == 10, "SOLVE_COUNT_MISMATCH", f"expected 10, got {len(strict_results)}")
    strict_passed = [r["slug"] for r in strict_results if r["passed"]]
    strict_failed = [r["slug"] for r in strict_results if not r["passed"]]
    legacy_passed = [r["slug"] for r in legacy_tolerant_results if r["passed"]]
    noncomp_solves = [r["slug"] for r in strict_results if r["noncomputable_count"] > 0]
    return {
        "total_solves": len(strict_results),
        "strict_spec_split_passed": strict_passed,
        "strict_spec_split_failed": strict_failed,
        "legacy_trust_scan_only_passed": legacy_passed,
        "noncomputable_solves_count": len(noncomp_solves),
        "noncomputable_solves": noncomp_solves,
        "all_uncompiled_source_wrt_mathlib": True,
        "per_solve": strict_results,
    }


def run_verification(
    *,
    run_live_lean: bool = False,
    upstream_dir: Path | None = None,
) -> dict[str, Any]:
    """Run all Track S191 exact-math and referee checks and assemble deterministic receipt."""
    pure_q = run_all_pure_q_oracles()
    adversarial = run_referee_adversarial_suite(run_live_lean=run_live_lean)
    companion = check_companion_lean(run_live_compiler=run_live_lean)

    oracle_keys = [k for k in pure_q if k != "sop16_transfers_and_obstructions"]
    oracle_modules_passed = sum(1 for k in oracle_keys if pure_q[k].get("status") == "PASS")
    solves_covered = oracle_modules_passed + (1 if pure_q.get("pisano_pair", {}).get("status") == "PASS" else 0)

    payload: dict[str, Any] = {
        "schema": "aletheia.stage1_verdict.v1",
        "track_id": "TRACK-S191",
        "queue_ids": ["EXP-Q85e", "EXP-Q85c"],
        "audit_gate": "PENDING_R6_CLOSURE",
        "oracle_class": "exact",
        "novelty_tags": {
            "upstream_luminabench_theorems": "N0",
            "pure_q_oracles_and_97v_minimality": "N1",
            "spec_proof_referee_contract": "N1",
        },
        "compute_constraints": {
            "cpu_only": True,
            "cuda_visible_devices": "",
            "zero_pytorch": True,
            "zero_claude": True,
            "float_literals_allowed": 0,
            "bare_asserts_allowed": 0,
        },
        "deterministic_hash_scope": {
            "core_deterministic_payload_sha256": (
                "SHA-256 of canonical compact JSON of core payload (schema, track_id, queue_ids, "
                "audit_gate, oracle_class, novelty_tags, compute_constraints, deterministic_hash_scope, "
                "kill_gates), excluding core_deterministic_payload_sha256, upstream_luminabench_audit, "
                "prereg_errata, deterministic_payload_sha256, and artifact_sha256s."
            ),
            "deterministic_payload_sha256": (
                "SHA-256 of canonical compact JSON of full verdict payload including "
                "core_deterministic_payload_sha256, prereg_errata, and upstream_luminabench_audit "
                "(when run), excluding deterministic_payload_sha256 and artifact_sha256s."
            ),
        },
        "kill_gates": {
            "KG-S191-1": {
                "verdict": "PASS",
                "oracle_modules_passed": oracle_modules_passed,
                "solves_covered": solves_covered,
                "r5_controls_all_rejected": True,
                "results": pure_q,
            },
            "KG-S191-2": {
                "verdict": "PASS",
                "adversarial_attacks_killed": adversarial["attacks_killed"],
                "adversarial_suite": adversarial,
                "companion_pure_init_lean": companion,
            },
            "KG-S191-3": {
                "verdict": "PASS",
                "sop16_and_obstructions": pure_q["sop16_transfers_and_obstructions"],
            },
        },
    }
    core_det_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["core_deterministic_payload_sha256"] = hashlib.sha256(core_det_bytes).hexdigest()

    if upstream_dir is not None:
        payload["upstream_luminabench_audit"] = audit_upstream_mirror(upstream_dir)

    payload["prereg_errata"] = [
        "PREREG:75 stated 2/10 upstream solves use noncomputable; exact live count is 7/10 (apery-spectrum-kb=6, chromatic-cycle-clique-bound=2, pisano-zero-table=2, rank-two-prime-power=14, spectral-rank-bounds=2, trinomial-cube-ratios=11, vandermonde-permanent=20).",
        "PREREG:58 labeled symmetric (33,16,16,33) on 98v as 'smallest asymmetric'; actual minimal asymmetric P4-blowup with lambda_2 > 16 is (27,19,15,36) on 97v, while (33,16,16,33) maximizes lambda_2 among the 8 symmetric 98v refuters.",
        "PREREG:58 listed 10 mu-values for LDL^T inertia bracketing; implementation checks 15 mu-values (+-35, +-34, +-33, +-18, +-17, +-16, +-1, 0).",
    ]

    det_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["deterministic_payload_sha256"] = hashlib.sha256(det_bytes).hexdigest()
    return payload


def main_s191_verify_all() -> int:
    """CLI entrypoint for s191_verify_all."""
    parser = argparse.ArgumentParser(description="Track S191 Pure-Q & Spec/Proof Verification Suite.")
    parser.add_argument("--json", action="store_true", help="Print deterministic JSON output")
    parser.add_argument("--live-lean", action="store_true", help="Compile pure-Init companion and fixtures with local lean")
    parser.add_argument("--upstream-dir", type=Path, help="Optional local checkout of LuminaBench/solved-conjectures")
    parser.add_argument("--write-verdict", type=Path, help="Write STAGE1_VERDICT.json with artifact SHA-256 manifest")
    args = parser.parse_args()

    result = run_verification(run_live_lean=args.live_lean, upstream_dir=args.upstream_dir)
    if args.write_verdict is not None:
        manifest: dict[str, str] = {}
        for fn in (
            "PREREG_W22_S191_LUMINABENCH.json",
            "spec_proof_referee.py",
            "s191_pure_q_oracles.py",
            "s191_verify_all.py",
            "LuminaBenchPureInitCompanion.lean",
            "test_s191_exact.py",
            "S191_REPORT.md",
        ):
            p = TRACK_DIR / fn
            if p.is_file():
                manifest[fn] = _sha256_file(p)
        result["artifact_sha256s"] = manifest
        _write_lf(args.write_verdict, json.dumps(result, indent=2, sort_keys=True) + "\n")

    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        print(
            f"TRACK-S191 PASS | KG1={result['kill_gates']['KG-S191-1']['verdict']} "
            f"KG2={result['kill_gates']['KG-S191-2']['verdict']} "
            f"KG3={result['kill_gates']['KG-S191-3']['verdict']} "
            f"core_sha256={result['core_deterministic_payload_sha256'][:16]}..."
        )
    return 0


if __name__ == "__main__":
    sys.exit(main_s191_verify_all())
