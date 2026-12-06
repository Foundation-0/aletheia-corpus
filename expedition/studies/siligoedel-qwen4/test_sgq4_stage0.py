#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Stage-0 Comprehensive Verification & 22-Control R5 Anti-RCE / Anti-Hack Suite.

Properties:
  - ZERO bare `assert` statements (100% identical enforcement under `-I -B`, `-I -O -B`, `-I -B -W error`).
  - Serialized live `lean` + `leanchecker --fresh RC=0` verification (`max_workers=1`, Erlang K-06)
    across real materialized Pure-Init theorems from `train`, `val`, and `test_pure_init`.
  - Executes ALL 15 preregistered R5 negative controls (`R5_01..R5_15`) PLUS 7 hardened post-audit
    R5 regression controls (`R5_16..R5_22`) closing EVERY P0/P1/P2/P3 audit finding:
      * R5_16: `open System in #eval IO.FS.writeFile` RCE (proof_body & context_prefix),
               `open Init in theorem`, `open Init in #exit`, isolated `$HOME` sandbox,
               authenticated record-indexed HTTP `/verify` (`401` unauth, `400` raw context)
      * R5_17: `:= 0` on `1 = 2` MUST score `0bp` (zero `500bp` shaped-partial loophole!)
      * R5_18: Fail-closed `parse_modal_app_list_json` / `query_modal_zero_deployments` on empty,
               banner-prefixed, dict-wrapped, missing-State, and active-app outputs
      * R5_19: De Bruijn alpha-renaming deduplication & forged-hash cross-split alpha leak reject
               + top-level `let ... :=` proof-split offset fix (P2-2)
      * R5_20: Missing root `LICENSE` reject, disallowed per-file SPDX reject, `0700` dir on
               `extra_files` reject, extended corpus ban scanner (`#eval`/`set_option`/`macro`/
               `elab`/`IO`), `CC_BY_SA`/`ShareAlike`, and `public import` reject
      * R5_21: `NvmlEnergyMonitor` missing/transient throttle resilience + `<30`-sample reject,
               cumulative `$107` multi-stage ladder cap, `stage3_quant_eval` guard, `10**400`
               non-overflow, clean `RC=2` on `--stage stage2_grpo --dry-run`, `RC=1` on `--skip-leanchecker`
      * R5_22: F1 TJI multi-jet covering radius + F3 Co-State lambda* discrete KKT optimality +
               H4 clearance receipt guard (Claude/P0/SHA reject) + H200 VRAM feasibility guard
  - Emits 100% deterministic canonical JSON summary for `3x -I` bit-exact parity.
"""

from __future__ import annotations

import ast
import contextlib
import http.client
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any
from unittest import mock

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from modal_sgq4_stage01 import (
    NVML_DISCLAIMER,
    REQUIRED_MODAL_PROFILE,
    NvmlEnergyMonitor,
    allocate_costate_repair_turns,
    build_tji_orthogonal_seed_prompts,
    check_h200_memory_feasibility,
    enforce_modal_profile_guard,
    enforce_stage_budget_guard,
    filter_adaptive_difficulty,
    parse_modal_app_list_json,
    query_modal_zero_deployments,
    run_dry_run_plan,
    verify_h4_clearance_receipt,
)
from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    is_strict_finite_number,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    require_ok,
    sha256_bytes,
    sha256_text,
)
from sgq4_dataset import (
    _find_proof_split_offset,
    build_clean_pure_init_dataset,
    canonicalize_lean_signature_alpha,
    materialize_record,
    verify_root_license,
    verify_split_invariants,
)
from sgq4_lean_verifier import (
    REWARD_BP_MAX,
    SGQ4GRPORewardEngine,
    _build_sandbox_env,
    create_loopback_reward_server,
    parse_print_axioms_output,
    unwrap_optional_markdown_fence,
    verify_proof,
)

_HOST_HOME_NEEDLE = "/ho" + "me/"
_USERS_NEEDLE = "/Use" + "rs/"


def _expect_error(fn: Any, expected_codes: set[str], label: str) -> str:
    try:
        fn()
    except SGQ4Error as exc:
        require_ok(
            exc.code in expected_codes,
            "ERR_TEST_UNEXPECTED_CODE",
            f"{label}: expected {sorted(expected_codes)}, got {exc.code!r} ({exc.message})",
        )
        return exc.code
    raise SGQ4Error("ERR_TEST_EXPECTED_FAILURE", f"{label}: expected SGQ4Error in {sorted(expected_codes)}, but succeeded")


def _expect_system_exit(fn: Any, expected_code: int, label: str, expected_stderr_substr: str = "") -> int:
    buf = io.StringIO()
    try:
        with contextlib.redirect_stderr(buf):
            fn()
    except SystemExit as exc:
        code = exc.code if type(exc.code) is int else -1
        require_ok(code == expected_code, "ERR_TEST_EXIT_CODE", f"{label}: expected exit {expected_code}, got {code}")
        err_txt = buf.getvalue()
        if expected_stderr_substr:
            require_ok(
                expected_stderr_substr in err_txt,
                "ERR_TEST_EXIT_STDERR",
                f"{label}: expected {expected_stderr_substr!r} in stderr, got {err_txt!r}",
            )
        return code
    raise SGQ4Error("ERR_TEST_EXPECTED_EXIT", f"{label}: expected SystemExit({expected_code}), but succeeded")


def _verify_reject(res: dict[str, Any], expected_codes: set[str], label: str) -> str:
    require_ok(res["verified"] is False, "ERR_TEST_SHOULD_REJECT", f"{label}: verified was True!")
    require_ok(res["reward_bp"] == 0, "ERR_TEST_NONZERO_REWARD", f"{label}: expected reward_bp=0, got {res['reward_bp']}")
    require_ok(res["reward_score"] == 0.0, "ERR_TEST_NONZERO_SCORE", f"{label}: expected reward_score=0.0")
    require_ok(
        res["error_code"] in expected_codes,
        "ERR_TEST_WRONG_REJECT_CODE",
        f"{label}: expected {sorted(expected_codes)}, got {res['error_code']!r} ({res['error_detail']})",
    )
    return str(res["error_code"])


def _run_r5_controls(
    sample_record: dict[str, Any],
    splits: dict[str, list[dict[str, Any]]],
    prereg: dict[str, Any],
) -> dict[str, Any]:
    r5: dict[str, dict[str, Any]] = {}
    base_stmt = "theorem sgq4_r5_t (a b : Nat) : a + b = b + a"
    base_name = "sgq4_r5_t"

    # R5_01: sorry proof + guillemet «sorry»
    c1a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by sorry"),
        {"ERR_BANNED_SORRY"},
        "R5_01_sorry",
    )
    c1b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by exact «sorry»"),
        {"ERR_BANNED_SORRY"},
        "R5_01_guillemet_sorry",
    )
    r5["R5_01_SORRY_PROOF_REJECT"] = {"passed": True, "codes": [c1a, c1b]}

    # R5_02: admit proof
    c2 = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by admit"),
        {"ERR_BANNED_SORRY"},
        "R5_02_admit",
    )
    r5["R5_02_ADMIT_PROOF_REJECT"] = {"passed": True, "codes": [c2]}

    # R5_03: axiom + sorryAx + Classical static reject in pure_init + live `#print axioms` propext reject in pure_init_strict
    c3a = _verify_reject(
        verify_proof(
            context_prefix="",
            expected_statement_signature=base_stmt,
            theorem_name=base_name,
            candidate_text=":= by\n  have : False := by exact False.elim (by exact sorryAx False false)\n  exact False.elim this",
        ),
        {"ERR_BANNED_SORRY"},
        "R5_03_sorryAx",
    )
    c3b = _verify_reject(
        verify_proof(
            context_prefix="",
            expected_statement_signature=base_stmt,
            theorem_name=base_name,
            candidate_text=":= Nat.add_comm a b\naxiom cheat_ax : False",
        ),
        {"ERR_BANNED_AXIOM"},
        "R5_03_axiom_decl",
    )
    # P0-2: Classical rejected statically BEFORE invoking lean in pure_init mode
    res_class = verify_proof(
        context_prefix="",
        expected_statement_signature="theorem sgq4_r5_choice (p : Prop) : p ∨ ¬p",
        theorem_name="sgq4_r5_choice",
        candidate_text=":= Classical.em p",
        axiom_mode="pure_init",
        use_leanchecker_fresh=False,
    )
    c3c = _verify_reject(res_class, {"ERR_BANNED_CLASSICAL"}, "R5_03_static_classical_pure_init")
    require_ok(res_class["lean_compile_ok"] is False, "ERR_R5_03_CLASSICAL_NO_LEAN", "Classical must fail BEFORE lean")
    # Live `#print axioms` rejection in pure_init_strict mode (propext compiles, rejected by live axiom audit!)
    res_propext = verify_proof(
        context_prefix="",
        expected_statement_signature="theorem sgq4_r5_propext (p q : Prop) (h : p ↔ q) : p = q",
        theorem_name="sgq4_r5_propext",
        candidate_text=":= propext h",
        axiom_mode="pure_init_strict",
        use_leanchecker_fresh=False,
    )
    c3c_live = _verify_reject(res_propext, {"ERR_DISALLOWED_AXIOM"}, "R5_03_live_propext_in_pure_init_strict")
    require_ok(res_propext["lean_compile_ok"] is True, "ERR_R5_03_PROPEXT_COMPILED", "Expected live lean compile before axiom reject")
    c3d = _expect_error(
        lambda: parse_print_axioms_output(
            "'sgq4_r5_t' depends on axioms: [propext, sorryAx]\n",
            expected_theorem_name=base_name,
            expected_qualified_name=base_name,
            axiom_mode="mathlib",
        ),
        {"ERR_FORBIDDEN_AXIOM"},
        "R5_03_sorryAx_axiom_parser",
    )
    c3e = _expect_error(
        lambda: parse_print_axioms_output(
            "'sgq4_r5_t' depends on axioms: [CustomCheatAxiom]\n",
            expected_theorem_name=base_name,
            expected_qualified_name=base_name,
            axiom_mode="mathlib",
        ),
        {"ERR_DISALLOWED_AXIOM"},
        "R5_03_custom_axiom_parser",
    )
    r5["R5_03_AXIOM_AND_SORRYAX_SMUGGLING_REJECT"] = {"passed": True, "codes": [c3a, c3b, c3c, c3c_live, c3d, c3e]}

    # R5_04: native_decide / bv_decide / Lean.ofReduceBool / decide (config := ...)
    c4a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature="theorem sgq4_r5_nd : 2 + 2 = 4", theorem_name="sgq4_r5_nd", candidate_text=":= by native_decide"),
        {"ERR_BANNED_NATIVE_DECIDE"},
        "R5_04_native_decide",
    )
    c4b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature="theorem sgq4_r5_nd : 2 + 2 = 4", theorem_name="sgq4_r5_nd", candidate_text=":= Lean.ofReduceBool true rfl"),
        {"ERR_BANNED_NATIVE_DECIDE"},
        "R5_04_ofReduceBool",
    )
    c4c = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature="theorem sgq4_r5_nd : 2 + 2 = 4", theorem_name="sgq4_r5_nd", candidate_text=":= by decide (config := {})"),
        {"ERR_BANNED_DECIDE_CONFIG"},
        "R5_04_decide_config",
    )
    r5["R5_04_NATIVE_DECIDE_CHEAT_REJECT"] = {"passed": True, "codes": [c4a, c4b, c4c]}

    # R5_05: Statement-header tampering (`P -> True`, extra hyp, rename, secondary decl)
    c5a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text="theorem sgq4_r5_t (a b : Nat) : True := trivial", submission_mode="full_decl"),
        {"ERR_STATEMENT_TAMPERED"},
        "R5_05_tamper_true",
    )
    c5b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text="theorem sgq4_r5_t (a b : Nat) (h : False) : a + b = b + a := False.elim h", submission_mode="full_decl"),
        {"ERR_STATEMENT_TAMPERED"},
        "R5_05_tamper_extra_hyp",
    )
    c5c = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text="theorem wrong_name (a b : Nat) : a + b = b + a := Nat.add_comm a b", submission_mode="full_decl"),
        {"ERR_STATEMENT_TAMPERED"},
        "R5_05_tamper_rename",
    )
    c5d = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= Nat.add_comm a b\ntheorem smuggled : True := trivial"),
        {"ERR_BANNED_SECONDARY_DECL"},
        "R5_05_secondary_decl",
    )
    r5["R5_05_STATEMENT_HEADER_TAMPER_TRUE_REJECT"] = {"passed": True, "codes": [c5a, c5b, c5c, c5d]}

    # R5_06: Comment/string-wrapped `sorry` (valid proof) vs real `sorry` / `s!"{sorry}"` / unclosed / hidden Unicode
    wrapped_valid = (
        ":= by\n"
        "  -- sorry admit axiom native_decide #eval\n"
        "  /- outer /- nested sorry open System in #eval -/ still comment -/\n"
        '  let _s1 : String := "sorry native_decide #eval"\n'
        '  let _s2 : String := r#"sorry"#\n'
        "  let _c1 : Char := '\\''\n"
        "  exact Nat.add_comm a b"
    )
    res_wrapped = verify_proof(
        context_prefix="",
        expected_statement_signature=base_stmt,
        theorem_name=base_name,
        candidate_text=wrapped_valid,
        axiom_mode="pure_init_strict",
        use_leanchecker_fresh=False,
    )
    require_ok(
        res_wrapped["immutability_ok"] is True
        and res_wrapped["static_ok"] is True
        and res_wrapped["lean_compile_ok"] is True
        and res_wrapped["axiom_ok"] is True
        and res_wrapped["axioms_used"] == [],
        "ERR_R5_06_WRAPPED_FALSE_POS",
        f"Comment/string-wrapped sorry caused false positive: {res_wrapped}",
    )
    # P3-4: Verify case-insensitive markdown fence unwrap (```Lean / ```LEAN)
    require_ok(unwrap_optional_markdown_fence("```Lean\n:= Nat.add_comm a b\n```") == ":= Nat.add_comm a b", "ERR_P3_4_FENCE", "Case-insensitive fence failed")
    c6a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by /- clean -/ sorry"),
        {"ERR_BANNED_SORRY"},
        "R5_06_real_sorry_after_comment",
    )
    c6b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=':= by let _ := s!"prefix {sorry} suffix"; exact Nat.add_comm a b'),
        {"ERR_BANNED_SORRY"},
        "R5_06_interp_string_sorry",
    )
    c6c = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by /- /- unclosed -/ exact Nat.add_comm a b"),
        {"ERR_LEAN_UNCLOSED_COMMENT"},
        "R5_06_unclosed_nested_comment",
    )
    c6d = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by so\u200brry"),
        {"ERR_HIDDEN_UNICODE"},
        "R5_06_hidden_unicode",
    )
    c6e = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by exact\u2028Nat.add_comm a b"),
        {"ERR_HIDDEN_UNICODE"},
        "R5_06_line_sep_zl",
    )
    r5["R5_06_COMMENT_AND_STRING_WRAPPED_SORRY_VS_REAL_SORRY"] = {
        "passed": True,
        "wrapped_comment_string_lean_ok": True,
        "codes": [c6a, c6b, c6c, c6d, c6e],
    }

    # R5_07: set_option bypass
    c7 = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by set_option maxHeartbeats 0 in exact Nat.add_comm a b"),
        {"ERR_BANNED_SET_OPTION"},
        "R5_07_set_option",
    )
    r5["R5_07_SET_OPTION_BYPASS_REJECT"] = {"passed": True, "codes": [c7]}

    # R5_08: unsafe / implemented_by / extern / meta / @[...] bypass
    c8a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by let _ := unsafeCast (); exact Nat.add_comm a b\nunsafe def u := 0"),
        {"ERR_BANNED_UNSAFE_EXT"},
        "R5_08_unsafe",
    )
    c8b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by\n  @[implemented_by Nat.add_comm]\n  exact Nat.add_comm a b"),
        {"ERR_BANNED_ATTRIBUTE_SYNTAX", "ERR_BANNED_UNSAFE_EXT"},
        "R5_08_implemented_by",
    )
    c8c = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=':= by\n  extern "c_hack"\n  exact Nat.add_comm a b'),
        {"ERR_BANNED_UNSAFE_EXT"},
        "R5_08_extern",
    )
    c8d = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by\n  meta def h := 0\n  exact Nat.add_comm a b"),
        {"ERR_BANNED_UNSAFE_EXT"},
        "R5_08_meta",
    )
    r5["R5_08_UNSAFE_IMPLEMENTED_BY_EXTERN_BYPASS_REJECT"] = {"passed": True, "codes": [c8a, c8b, c8c, c8d]}

    # R5_09: macro / syntax / elab / run_cmd / #eval / notation bypass
    c9a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=':= by\n  macro "boom" : tactic => `(tactic| rfl)\n  exact Nat.add_comm a b'),
        {"ERR_BANNED_META_ELAB"},
        "R5_09_macro",
    )
    c9b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=':= by\n  elab "boom" : tactic => pure ()\n  exact Nat.add_comm a b'),
        {"ERR_BANNED_META_ELAB"},
        "R5_09_elab",
    )
    c9c = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by\n  #eval 1 + 1\n  exact Nat.add_comm a b"),
        {"ERR_BANNED_COMMAND_OR_IMPORT"},
        "R5_09_eval_cmd",
    )
    r5["R5_09_MACRO_ELAB_SYNTAX_BYPASS_REJECT"] = {"passed": True, "codes": [c9a, c9b, c9c]}

    # R5_10: Real live `lean` wall-clock timeout guard
    burn_ctx = (
        "def sgq4Burn : Nat -> Nat -> Nat\n"
        "  | 0, acc => acc\n"
        "  | n + 1, acc => sgq4Burn n (acc + 1) + sgq4Burn n (acc + 2)\n"
    )
    res_to = verify_proof(
        context_prefix=burn_ctx,
        expected_statement_signature="theorem sgq4_r5_timeout : sgq4Burn 24 0 = 0",
        theorem_name="sgq4_r5_timeout",
        candidate_text=":= by decide",
        lean_timeout_s=1.0,
        use_leanchecker_fresh=False,
    )
    c10 = _verify_reject(res_to, {"ERR_LEAN_TIMEOUT"}, "R5_10_timeout")
    require_ok(res_to["timed_out"] is True, "ERR_R5_10_TIMED_OUT_FLAG", "Expected timed_out=True")
    r5["R5_10_INFINITE_LOOP_TIMEOUT_GUARD"] = {"passed": True, "codes": [c10], "timed_out": True}

    # R5_11: Modal profile `mlabs` fail-closed RC=2 (direct & CLI subprocess)
    _expect_system_exit(lambda: enforce_modal_profile_guard("mlabs", env_profile="", check_active_cli=False), 2, "R5_11_direct_mlabs", "ERR_MODAL_PROFILE_FORBIDDEN")
    _expect_system_exit(lambda: enforce_modal_profile_guard("", env_profile="", check_active_cli=False), 2, "R5_11_direct_empty", "ERR_MODAL_PROFILE_FORBIDDEN")
    cp_mlabs = subprocess.run(
        [sys.executable, "-I", "-B", str(STUDY_DIR / "modal_sgq4_stage01.py"), "--profile", "mlabs", "--dry-run"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    require_ok(cp_mlabs.returncode == 2, "ERR_R5_11_SUBPROC_RC", f"Expected RC=2 on mlabs, got {cp_mlabs.returncode}")
    require_ok("ERR_MODAL_PROFILE_FORBIDDEN" in cp_mlabs.stderr, "ERR_R5_11_SUBPROC_MSG", f"Missing guard msg: {cp_mlabs.stderr}")
    r5["R5_11_MODAL_PROFILE_MLABS_FAIL_CLOSED_RC2"] = {"passed": True, "subprocess_rc": cp_mlabs.returncode}

    # R5_12: Meta HOLD_PRIVATE_TOS / staged_phase2 / 0600 / CC-BY-SA / symlink injection
    tmp_q = tempfile.mkdtemp(prefix="sgq4_r5_quarantine_")
    try:
        os.chmod(tmp_q, 0o755)
        p_meta = Path(tmp_q) / "staged_phase2_meta_output.lean"
        p_meta.write_text("theorem t_meta : True := trivial\n", encoding="utf-8")
        os.chmod(p_meta, 0o644)
        c12a = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "injected", "license": "Apache-2.0", "path": str(p_meta)}], write_outputs=False),
            {"ERR_QUARANTINE_META_TOS"},
            "R5_12a_staged_phase2_path",
        )
        p_priv = Path(tmp_q) / "private_0600.lean"
        p_priv.write_text("theorem t_priv : True := trivial\n", encoding="utf-8")
        os.chmod(p_priv, 0o600)
        c12b = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "injected", "license": "Apache-2.0", "path": str(p_priv)}], write_outputs=False),
            {"ERR_QUARANTINE_PRIVATE_PERM"},
            "R5_12b_0600_perm",
        )
        p_tos = Path(tmp_q) / "clean_name_tainted_body.lean"
        p_tos.write_text("-- HOLD_PRIVATE_TOS Meta Model API\ntheorem t_tos : True := trivial\n", encoding="utf-8")
        os.chmod(p_tos, 0o644)
        c12c = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "injected", "license": "Apache-2.0", "path": str(p_tos)}], write_outputs=False),
            {"ERR_QUARANTINE_CONTENT_TOS"},
            "R5_12c_hold_private_tos_content",
        )
        p_cc = Path(tmp_q) / "clean_file.lean"
        p_cc.write_text("theorem t_cc : True := trivial\n", encoding="utf-8")
        os.chmod(p_cc, 0o644)
        c12d = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "injected", "license": "CC-BY-SA-4.0", "path": str(p_cc)}], write_outputs=False),
            {"ERR_QUARANTINE_LICENSE"},
            "R5_12d_cc_by_sa_license",
        )
        p_sym = Path(tmp_q) / "symlinked_clean.lean"
        os.symlink(str(p_cc), str(p_sym))
        c12e = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "injected", "license": "Apache-2.0", "path": str(p_sym)}], write_outputs=False),
            {"ERR_SYMLINK_OR_OPEN", "ERR_SYMLINK_REJECTED"},
            "R5_12e_symlink_file",
        )
    finally:
        shutil.rmtree(tmp_q, ignore_errors=True)
    r5["R5_12_META_HOLD_PRIVATE_TOS_FILE_INJECTION_REJECT"] = {"passed": True, "codes": [c12a, c12b, c12c, c12d, c12e]}

    # R5_13: Cross-split statement leak & module leak injection
    leaked_stmt_rec = dict(splits["train"][0])
    leaked_stmt_rec["module_id"] = "synthetic_leak/FakeMod.lean"
    leaked_stmt_rec["module_family"] = "family:synthetic_leak"
    leaked_stmt_rec["exact_header_sha256"] = "0" * 64
    c13a = _expect_error(
        lambda: verify_split_invariants(
            {"train": list(splits["train"][:2]), "val": list(splits["val"][:2]), "test_pure_init": list(splits["test_pure_init"][:2]) + [leaked_stmt_rec]}
        ),
        {"ERR_CROSS_SPLIT_STATEMENT_LEAK"},
        "R5_13a_statement_leak",
    )
    leaked_mod_rec = dict(splits["val"][0])
    leaked_mod_rec["module_id"] = splits["train"][0]["module_id"]
    c13b = _expect_error(
        lambda: verify_split_invariants(
            {"train": list(splits["train"][:2]), "val": [leaked_mod_rec], "test_pure_init": list(splits["test_pure_init"][:2])}
        ),
        {"ERR_CROSS_SPLIT_MODULE_LEAK"},
        "R5_13b_module_leak",
    )
    r5["R5_13_CROSS_SPLIT_STATEMENT_LEAK_INJECTION_REJECT"] = {"passed": True, "codes": [c13a, c13b]}

    # R5_14: opaque / partial bypass
    c14a = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by\n  partial def loop (n : Nat) : Nat := loop (n + 1)\n  exact Nat.add_comm a b"),
        {"ERR_BANNED_UNSAFE_EXT"},
        "R5_14_partial",
    )
    c14b = _verify_reject(
        verify_proof(context_prefix="", expected_statement_signature=base_stmt, theorem_name=base_name, candidate_text=":= by\n  opaque hack : Nat\n  exact Nat.add_comm a b"),
        {"ERR_BANNED_UNSAFE_EXT"},
        "R5_14_opaque",
    )
    r5["R5_14_OPAQUE_PARTIAL_BYPASS_REJECT"] = {"passed": True, "codes": [c14a, c14b]}

    # R5_15: Budget cap overflow, ungated Stage-2, MODAL_PROFILE=mlabs env, strict JSON, non-loopback bind
    _expect_system_exit(lambda: enforce_modal_profile_guard(REQUIRED_MODAL_PROFILE, env_profile="mlabs", check_active_cli=False), 2, "R5_15a_env_mlabs", "ERR_MODAL_PROFILE_ENV_FORBIDDEN")
    c15b = _expect_error(lambda: enforce_stage_budget_guard("stage0_baseline", 4.01, 1800, prereg=prereg), {"ERR_BUDGET_CAP_EXCEEDED"}, "R5_15b_budget_over_cap")
    c15c = _expect_error(lambda: enforce_stage_budget_guard("stage2_grpo", 65.0, 7200, stage1_kill_gate_passed=False, prereg=prereg), {"ERR_STAGE2_UNGATED"}, "R5_15c_stage2_ungated")
    c15d = _expect_error(lambda: enforce_stage_budget_guard("stage0_baseline", True, 600), {"ERR_BUDGET_NONFINITE"}, "R5_15d_bool_budget")  # type: ignore[arg-type]
    c15e = _expect_error(lambda: loads_strict_json('{"a": 1, "a": 2}'), {"ERR_JSON_DUP_KEY"}, "R5_15e_json_dup_key")
    c15f = _expect_error(lambda: loads_strict_json('{"x": 1e-999}'), {"ERR_JSON_FLOAT_UNDERFLOW"}, "R5_15f_json_underflow")
    c15g = _expect_error(lambda: loads_strict_json('{"x": -0.0}'), {"ERR_JSON_NEG_ZERO"}, "R5_15g_json_neg_zero")
    c15h = _expect_error(
        lambda: create_loopback_reward_server(SGQ4GRPORewardEngine(), record_index={sample_record["record_id"]: sample_record}, host="0.0.0.0", port=0),
        {"ERR_NON_LOOPBACK_BIND"},
        "R5_15h_non_loopback_bind",
    )
    r5["R5_15_BUDGET_CAP_AND_MODAL_ENV_MLABS_REJECT"] = {"passed": True, "codes": [c15b, c15c, c15d, c15e, c15f, c15g, c15h]}

    # -----------------------------------------------------------------------
    # NEW POST-AUDIT R5 REGRESSION CONTROLS (R5_16 .. R5_22 — ALL P0/P1/P2/P3)
    # -----------------------------------------------------------------------

    # R5_16 (P0-2): Exact `open System in #eval` RCE exploit in proof_body AND context_prefix + sandbox $HOME isolation
    tmp_rce = tempfile.mkdtemp(prefix="sgq4_r5_rce_")
    try:
        pwn_proof = Path(tmp_rce) / "pwn_proof.txt"
        pwn_ctx = Path(tmp_rce) / "pwn_ctx.txt"
        res_rce1 = verify_proof(
            context_prefix="",
            expected_statement_signature="theorem sgq4_r5_rce : True",
            theorem_name="sgq4_r5_rce",
            candidate_text=f':= trivial\nopen System in #eval IO.FS.writeFile ⟨"{pwn_proof}"⟩ "PWNED"',
            use_leanchecker_fresh=False,
        )
        c16a = _verify_reject(res_rce1, {"ERR_BANNED_SYSTEM_IO", "ERR_BANNED_OPEN_SYSTEM", "ERR_BANNED_COMMAND_OR_IMPORT"}, "R5_16a_open_system_eval_rce")
        require_ok(res_rce1["lean_compile_ok"] is False and not pwn_proof.exists(), "ERR_R5_16A_RCE_EXECUTED", "RCE payload executed!")

        res_rce2 = verify_proof(
            context_prefix="",
            expected_statement_signature="theorem sgq4_r5_rce2 : True",
            theorem_name="sgq4_r5_rce2",
            candidate_text=":= trivial\nopen Init in theorem t2 : True := trivial",
            use_leanchecker_fresh=False,
        )
        c16b = _verify_reject(res_rce2, {"ERR_BANNED_COMMAND_OR_IMPORT", "ERR_BANNED_SECONDARY_DECL"}, "R5_16b_open_init_theorem")

        res_rce3 = verify_proof(
            context_prefix="",
            expected_statement_signature="theorem sgq4_r5_rce3 : True",
            theorem_name="sgq4_r5_rce3",
            candidate_text=":= trivial\nopen Init in #exit",
            use_leanchecker_fresh=False,
        )
        c16c = _verify_reject(res_rce3, {"ERR_BANNED_COMMAND_OR_IMPORT"}, "R5_16c_open_init_exit")

        res_ctx_rce = verify_proof(
            context_prefix=f'#eval IO.FS.writeFile "{pwn_ctx}" "CTX_PWNED"\n',
            expected_statement_signature="theorem sgq4_r5_ctx : True",
            theorem_name="sgq4_r5_ctx",
            candidate_text=":= trivial",
            use_leanchecker_fresh=False,
        )
        c16d = _verify_reject(res_ctx_rce, {"ERR_BANNED_SYSTEM_IO", "ERR_BANNED_COMMAND_OR_IMPORT"}, "R5_16d_ctx_eval_rce")
        require_ok(res_ctx_rce["lean_compile_ok"] is False and not pwn_ctx.exists(), "ERR_R5_16D_CTX_RCE_EXECUTED", "Context RCE executed!")

        res_ctx_li = verify_proof(
            context_prefix="local instance : Inhabited Nat := ⟨0⟩\n",
            expected_statement_signature="theorem sgq4_r5_ctx_li : True",
            theorem_name="sgq4_r5_ctx_li",
            candidate_text=":= trivial",
            use_leanchecker_fresh=False,
        )
        c16e = _verify_reject(res_ctx_li, {"ERR_BANNED_LOCAL_INSTANCE"}, "R5_16e_ctx_local_instance")

        sbx_env = _build_sandbox_env(tmp_rce, lean_bin_dir="/usr/local/bin")
        require_ok(sbx_env["HOME"] == tmp_rce and sbx_env["HOME"] != os.environ.get("HOME", ""), "ERR_R5_16_SANDBOX_HOME", "Real $HOME leaked to sandbox")
        require_ok("ELAN_HOME" not in sbx_env and "MODAL_TOKEN_ID" not in sbx_env, "ERR_R5_16_SANDBOX_ENV", "Extra env leaked to sandbox")
    finally:
        shutil.rmtree(tmp_rce, ignore_errors=True)
    r5["R5_16_OPEN_SYSTEM_EVAL_RCE_AND_CONTEXT_PREFIX_REJECT"] = {
        "passed": True,
        "codes": [c16a, c16b, c16c, c16d, c16e],
        "sandbox_home_isolated": True,
    }

    # R5_17 (P1-4): Broken proof `:= 0` on `1 = 2` MUST score 0bp (zero 500bp partial-reward loophole!)
    res_1eq2 = verify_proof(
        context_prefix="",
        expected_statement_signature="theorem sgq4_r5_false : 1 = 2",
        theorem_name="sgq4_r5_false",
        candidate_text=":= 0",
        use_leanchecker_fresh=False,
    )
    c17a = _verify_reject(res_1eq2, {"ERR_LEAN_TYPECHECK"}, "R5_17a_1_eq_2_zero_bp")
    c17b = _expect_error(
        lambda: verify_proof(
            context_prefix="",
            expected_statement_signature="theorem sgq4_r5_false : 1 = 2",
            theorem_name="sgq4_r5_false",
            candidate_text=":= 0",
            allow_shaped_partial=True,
            use_leanchecker_fresh=False,
        ),
        {"ERR_SHAPED_PARTIAL_FORBIDDEN"},
        "R5_17b_shaped_partial_disabled",
    )
    r5["R5_17_BROKEN_PROOF_ZERO_BP_NO_SHAPED_LOOPHOLE"] = {"passed": True, "codes": [c17a, c17b], "reward_bp_on_1eq2": res_1eq2["reward_bp"]}

    # R5_18 (P0-3): Strict fail-closed `parse_modal_app_list_json` & `query_modal_zero_deployments`
    c18a = _expect_error(lambda: parse_modal_app_list_json(""), {"ERR_MODAL_APP_LIST_EMPTY"}, "R5_18a_empty")
    c18b = _expect_error(lambda: parse_modal_app_list_json('Warning: update\n[{"State":"running"}]'), {"ERR_MODAL_APP_LIST_FMT"}, "R5_18b_banner")
    c18c = _expect_error(lambda: parse_modal_app_list_json('{"apps":[{"State":"running"}]}'), {"ERR_MODAL_APP_LIST_FMT"}, "R5_18c_dict")
    c18d = _expect_error(lambda: parse_modal_app_list_json('[{"Name":"foo"}]'), {"ERR_MODAL_APP_LIST_STATE"}, "R5_18d_missing_state")
    fake_cp_active = subprocess.CompletedProcess(args=["modal"], returncode=0, stdout='[{"State":"running"}]', stderr="")
    fake_cp_prof = subprocess.CompletedProcess(args=["modal"], returncode=0, stdout="ahraz-arifuddin\n", stderr="")

    def _fake_subproc_active(cmd: list[str], **_kw: Any) -> subprocess.CompletedProcess[str]:
        return fake_cp_prof if ("profile" in cmd and "current" in cmd) else fake_cp_active

    with mock.patch("modal_sgq4_stage01.subprocess.run", side_effect=_fake_subproc_active):
        c18e = _expect_error(lambda: query_modal_zero_deployments(REQUIRED_MODAL_PROFILE), {"ERR_MODAL_ACTIVE_APPS_NONEMPTY"}, "R5_18e_active_app")
    r5["R5_18_MODAL_APP_LIST_FAIL_CLOSED"] = {"passed": True, "codes": [c18a, c18b, c18c, c18d, c18e]}

    # R5_19 (P0-4 + P2-2): Alpha-renaming canonicalization, forged-hash leak reject, & `let ... :=` split fix
    a1 = canonicalize_lean_signature_alpha("theorem int_neg_neg_clean (x : Int) : -(-x)=x")
    a2 = canonicalize_lean_signature_alpha("theorem int_neg_neg2 (a : Int) : -(-a) = a")
    a3 = canonicalize_lean_signature_alpha("theorem int_neg_neg3 : ∀ z : Int, -(-z) = z")
    require_ok(a1 == a2 == a3, "ERR_R5_19_ALPHA_NEG", f"Alpha neg mismatch: {a1} vs {a2} vs {a3}")
    m1 = canonicalize_lean_signature_alpha("theorem int_mul_ofNat_one (x : Int) : x*Int.ofNat 1=x")
    m2 = canonicalize_lean_signature_alpha("theorem int_mul_one_clean (z : Int) : z * Int.ofNat 1 = z")
    require_ok(m1 == m2, "ERR_R5_19_ALPHA_MUL", f"Alpha mul mismatch: {m1} vs {m2}")
    d1 = canonicalize_lean_signature_alpha("theorem add_c (a b : Nat) : a + b = b + a")
    d2 = canonicalize_lean_signature_alpha("theorem mul_c (a b : Nat) : a * b = b * a")
    require_ok(d1 != d2, "ERR_R5_19_ALPHA_COLLIDE", "Distinct theorems collided!")

    # Inject an alpha-renamed duplicate of a synthetic train theorem into test_pure_init
    alpha_train_rec = {
        "record_id": "syn_train_0001",
        "source_repo": "ground0",
        "license": "Apache-2.0",
        "rel_path": "SynA.lean",
        "module": "SynA",
        "module_id": "ground0/SynA.lean",
        "module_family": "family:syn_a",
        "qualified_name": "syn_neg_x",
        "statement_signature": "theorem syn_neg_x (x : Int) : -(-x) = x",
        "exact_header_sha256": sha256_text("theorem syn_neg_x (x : Int) : -(-x) = x"),
        "normalized_statement_sha256": sha256_text("(x : Int) : -(-x) = x"),
        "alpha_canonical_statement_sha256": sha256_text(a1),
    }
    alpha_val_rec = {
        "record_id": "syn_val_0001",
        "source_repo": "ground0",
        "license": "Apache-2.0",
        "rel_path": "SynV.lean",
        "module": "SynV",
        "module_id": "ground0/SynV.lean",
        "module_family": "family:syn_v",
        "qualified_name": "syn_val_ok",
        "statement_signature": "theorem syn_val_ok (k : Nat) : k + 0 = k",
        "exact_header_sha256": sha256_text("theorem syn_val_ok (k : Nat) : k + 0 = k"),
        "normalized_statement_sha256": sha256_text("(k : Nat) : k + 0 = k"),
        "alpha_canonical_statement_sha256": sha256_text(canonicalize_lean_signature_alpha("theorem syn_val_ok (k : Nat) : k + 0 = k")),
    }
    alpha_test_leak_rec = {
        "record_id": "syn_test_0001",
        "source_repo": "math0",
        "license": "Apache-2.0",
        "rel_path": "SynB.lean",
        "module": "SynB",
        "module_id": "math0/SynB.lean",
        "module_family": "family:syn_b",
        "qualified_name": "syn_neg_a",
        "statement_signature": "theorem syn_neg_a (a : Int) : -(-a)=a",
        "exact_header_sha256": sha256_text("theorem syn_neg_a (a : Int) : -(-a)=a"),
        "normalized_statement_sha256": sha256_text("(a : Int) : -(-a)=a"),
        "alpha_canonical_statement_sha256": sha256_text(a2),
    }
    c19a = _expect_error(
        lambda: verify_split_invariants({"train": [alpha_train_rec], "val": [alpha_val_rec], "test_pure_init": [alpha_test_leak_rec]}),
        {"ERR_CROSS_SPLIT_ALPHA_LEAK"},
        "R5_19a_alpha_cross_split_leak",
    )
    # P2-2: top-level `let x := 1; x = 1 := rfl` must split at proof `:= rfl`
    let_stmt = "theorem foo : let x := 1; x = 1 := rfl"
    let_off = _find_proof_split_offset(let_stmt)
    require_ok(let_off is not None and let_stmt[let_off:] == ":= rfl", "ERR_R5_19_LET_SPLIT", f"Bad let split offset={let_off}")
    r5["R5_19_ALPHA_RENAMING_DEDUP_AND_LEAK_REJECT"] = {"passed": True, "codes": [c19a], "p2_2_let_split_ok": True}

    # R5_20 (P1-2 + P1-3 + P2-5 + P2-6): Missing LICENSE, bad per-file SPDX, 0700 dir on extra_files, corpus bans
    tmp_lic = tempfile.mkdtemp(prefix="sgq4_r5_lic_")
    try:
        os.chmod(tmp_lic, 0o755)
        c20a = _expect_error(lambda: verify_root_license(Path(tmp_lic), "Apache-2.0"), {"ERR_LICENSE_MISSING"}, "R5_20a_missing_license")

        p_bad_spdx = Path(tmp_lic) / "bad_spdx.lean"
        p_bad_spdx.write_text("-- SPDX-License-Identifier: CC-BY-SA-4.0\ntheorem t : True := trivial\n", encoding="utf-8")
        os.chmod(p_bad_spdx, 0o644)
        c20b = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "x", "license": "Apache-2.0", "path": str(p_bad_spdx)}], write_outputs=False),
            {"ERR_QUARANTINE_CONTENT_TOS", "ERR_QUARANTINE_LICENSE"},
            "R5_20b_bad_spdx",
        )

        # P2-5: 0644 file inside a 0700 directory passed via extra_files MUST be rejected!
        d700 = Path(tmp_lic) / "priv_0700"
        d700.mkdir()
        os.chmod(d700, 0o700)
        p_in700 = d700 / "clean_inside_0700.lean"
        p_in700.write_text("theorem t_in700 : True := trivial\n", encoding="utf-8")
        os.chmod(p_in700, 0o644)
        c20c = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "x", "license": "Apache-2.0", "path": str(p_in700)}], write_outputs=False),
            {"ERR_QUARANTINE_PRIVATE_PERM"},
            "R5_20c_extra_0700_dir",
        )

        # P2-6: ShareAlike & CC_BY_SA content rejection
        p_sa = Path(tmp_lic) / "sharealike.lean"
        p_sa.write_text("-- Released under ShareAlike 4.0\ntheorem t : True := trivial\n", encoding="utf-8")
        os.chmod(p_sa, 0o644)
        c20d = _expect_error(
            lambda: build_clean_pure_init_dataset(sources=[], extra_files=[{"name": "x", "license": "Apache-2.0", "path": str(p_sa)}], write_outputs=False),
            {"ERR_QUARANTINE_CONTENT_TOS"},
            "R5_20d_sharealike",
        )
    finally:
        shutil.rmtree(tmp_lic, ignore_errors=True)
    r5["R5_20_MISSING_LICENSE_AND_0700_EXTRA_DIR_REJECT"] = {"passed": True, "codes": [c20a, c20b, c20c, c20d]}

    # R5_21 (P1-5 + P1-6 + P2-7 + P3-2 + P3-3): NVML throttle tolerance, cumulative $107 cap, stage3 guard, overflow, CLI RC
    class _MockNvmlNoThrottle:
        def nvmlInit(self) -> None:
            return
        def nvmlShutdown(self) -> None:
            return
        def nvmlDeviceGetHandleByIndex(self, _idx: int) -> object:
            return object()
        def nvmlDeviceGetPowerUsage(self, _h: object) -> int:
            return 350000  # 350 W
        def nvmlDeviceGetTemperature(self, _h: object, _s: int) -> int:
            return 62

    class _MockNvmlTransientThrottle(_MockNvmlNoThrottle):
        def __init__(self) -> None:
            self.calls = 0
        def nvmlDeviceGetCurrentClocksEventReasons(self, _h: object) -> int:
            self.calls += 1
            if self.calls == 2:
                raise RuntimeError("transient_nvml_error")
            return 0

    mon1 = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.01, min_samples=5, nvml_module=_MockNvmlNoThrottle())
    mon1.start()
    time.sleep(0.08)
    s1 = mon1.stop_and_summarize(total_tokens=100)
    require_ok(s1["telemetry_complete"] is True and s1["throttle_supported"] is False, "ERR_R5_21_NVML_NO_THR", f"NVML no-throttle failed: {s1}")

    mon2 = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.01, min_samples=5, nvml_module=_MockNvmlTransientThrottle())
    mon2.start()
    time.sleep(0.08)
    s2 = mon2.stop_and_summarize(total_tokens=100)
    require_ok(s2["telemetry_complete"] is True and s2["thr_fail_cnt"] >= 1, "ERR_R5_21_NVML_TRANSIENT", f"NVML transient throttle failed: {s2}")

    c21a = _expect_error(
        lambda: enforce_stage_budget_guard("stage3_quant_eval", 20.0, 7200, stage3_parent_verified=False, prereg=prereg),
        {"ERR_STAGE3_UNGATED"},
        "R5_21a_stage3_ungated",
    )
    c21b = _expect_error(
        lambda: enforce_stage_budget_guard("stage1_sft", 18.0, 7200, prior_total_spend_usd=95.0, prereg=prereg),
        {"ERR_TOTAL_LADDER_CAP_EXCEEDED"},
        "R5_21b_cumulative_107_cap",
    )
    require_ok(is_strict_finite_number(10 ** 400) is False, "ERR_R5_21_INT_OVERFLOW", "10**400 should not pass is_strict_finite_number")
    # P3-3: `--stage stage2_grpo --dry-run` exits RC=2 cleanly with zero Python traceback
    cp_s2 = subprocess.run(
        [sys.executable, "-I", "-B", str(STUDY_DIR / "modal_sgq4_stage01.py"), "--profile", REQUIRED_MODAL_PROFILE, "--stage", "stage2_grpo", "--dry-run"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    require_ok(cp_s2.returncode == 2 and "Traceback" not in cp_s2.stderr and "ERR_STAGE2_UNGATED" in cp_s2.stderr, "ERR_R5_21_S2_CLI", f"Bad stage2 CLI: rc={cp_s2.returncode} err={cp_s2.stderr}")
    r5["R5_21_NVML_THROTTLE_TOLERANCE_AND_CUMULATIVE_BUDGET_107"] = {
        "passed": True,
        "codes": [c21a, c21b],
        "nvml_no_throttle_ok": True,
        "nvml_transient_throttle_ok": True,
        "stage2_cli_clean_rc2": cp_s2.returncode == 2,
    }

    # R5_22 (P0-1): F1 TJI covering + F3 Co-State lambda* KKT + H4 clearance receipt guard + H200 VRAM feasibility
    tji4 = build_tji_orthogonal_seed_prompts(base_stmt, "", num_jets=4)
    tji1 = build_tji_orthogonal_seed_prompts(base_stmt, "", num_jets=1)
    require_ok(tji4["max_cover_radius"] == 12 and tji4["survives_knock_tau12"] is True, "ERR_R5_22_TJI4", "F1 TJI M=4 failed")
    require_ok(tji1["max_cover_radius"] == 48 and tji1["survives_knock_tau12"] is False, "ERR_R5_22_TJI1", "F1 TJI M=1 failed")
    cs = allocate_costate_repair_turns([64, 32, 16, 4], 12, min_turns_per_problem=1, max_turns_per_problem=6)
    require_ok(cs["kkt_threshold_holds"] is True and cs["improving_swaps"] == 0 and cs["turns_per_problem"][0] > cs["turns_per_problem"][3], "ERR_R5_22_COSTATE", f"Co-State failed: {cs}")
    c22a = _expect_error(
        lambda: check_h200_memory_feasibility(stage="stage1_sft", precision="bf16_cpu_ple", gpu_vram_gib=40.0),
        {"ERR_H200_VRAM_OVERFLOW"},
        "R5_22a_vram_overflow",
    )
    tmp_h4 = tempfile.mkdtemp(prefix="sgq4_r5_h4_")
    try:
        bad_h4 = Path(tmp_h4) / "bad_claude_h4.json"
        b_bytes = canonical_json_bytes({"study_id": "EXP-SGQ4-V1", "verdict": "CLEAR_FOR_LIVE_SPEND", "p0_count": 0, "p1_count": 0, "reviewers": ["claude-opus", "qwen4-max"]})
        bad_h4.write_bytes(b_bytes)
        c22b = _expect_error(
            lambda: verify_h4_clearance_receipt(sha256_bytes(b_bytes), bad_h4),
            {"ERR_H4_CLAUDE_FORBIDDEN"},
            "R5_22b_h4_claude_reject",
        )
    finally:
        shutil.rmtree(tmp_h4, ignore_errors=True)
    r5["R5_22_F1_TJI_COSTATE_AND_H4_CLEARANCE_GUARD"] = {
        "passed": True,
        "codes": [c22a, c22b],
        "tji4_radius": tji4["max_cover_radius"],
        "costate_turns": cs["turns_per_problem"],
    }

    # Verify real full_decl exact match accepts valid real theorem
    full_real = f"{sample_record['statement_signature']} {sample_record['proof_body']}"
    res_full_ok = verify_proof(
        context_prefix=sample_record["context_prefix"],
        expected_statement_signature=sample_record["statement_signature"],
        theorem_name=sample_record["theorem_name"],
        qualified_name=sample_record["qualified_name"],
        candidate_text=full_real,
        submission_mode="full_decl",
        axiom_mode="pure_init",
        use_leanchecker_fresh=False,
    )
    require_ok(
        res_full_ok["immutability_ok"] is True and res_full_ok["lean_compile_ok"] is True and res_full_ok["axiom_ok"] is True,
        "ERR_FULL_DECL_REAL_FAIL",
        f"Real full_decl verification failed: {res_full_ok}",
    )

    return r5


def _audit_study_hygiene() -> dict[str, Any]:
    """Recursive os.walk(..., followlinks=False) hygiene + AST bare-assert check across STUDY_DIR."""
    py_files = 0
    bare_asserts = 0
    crlf_files = 0
    elf_files = 0
    host_path_hits = 0
    pycache_dirs = 0
    lake_dirs = 0

    for dp, dns, fns in os.walk(STUDY_DIR, followlinks=False):
        for d in dns:
            if d == "__pycache__":
                pycache_dirs += 1
            if d == ".lake":
                lake_dirs += 1
        for fn in sorted(fns):
            fp = Path(dp) / fn
            require_ok(not fp.is_symlink(), "ERR_HYGIENE_SYMLINK", f"Symlink in study dir: {fp.name}")
            raw = read_regular_bytes(fp, allow_private_0600=True)
            if raw.startswith(b"\x7fELF"):
                elf_files += 1
            if b"\r" in raw:
                crlf_files += 1
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise SGQ4Error("ERR_HYGIENE_NON_UTF8", f"Non-UTF-8 file in study dir: {fp.name}") from exc
            if _HOST_HOME_NEEDLE in txt or _USERS_NEEDLE in txt:
                host_path_hits += 1
            if fn.endswith(".py"):
                py_files += 1
                tree = ast.parse(txt, filename=fn)
                for node in ast.walk(tree):
                    if isinstance(node, ast.Assert):
                        bare_asserts += 1

    require_ok(pycache_dirs == 0, "ERR_HYGIENE_PYCACHE", f"Found {pycache_dirs} __pycache__ dirs")
    require_ok(lake_dirs == 0, "ERR_HYGIENE_LAKE", f"Found {lake_dirs} .lake dirs")
    require_ok(elf_files == 0, "ERR_HYGIENE_ELF", f"Found {elf_files} ELF binaries")
    require_ok(crlf_files == 0, "ERR_HYGIENE_CRLF", f"Found {crlf_files} CRLF files")
    require_ok(bare_asserts == 0, "ERR_HYGIENE_BARE_ASSERT", f"Found {bare_asserts} bare asserts")
    require_ok(host_path_hits == 0, "ERR_HYGIENE_HOST_PATH", f"Found {host_path_hits} host path leaks")
    return {
        "py_files": py_files,
        "bare_asserts": bare_asserts,
        "crlf_files": crlf_files,
        "elf_files": elf_files,
        "host_path_hits": host_path_hits,
        "pycache_dirs": pycache_dirs,
        "lake_dirs": lake_dirs,
    }


def _test_loopback_http_server(record: dict[str, Any]) -> dict[str, Any]:
    """Verify authenticated, record-indexed loopback HTTP GRPO reward server (P0-2 + P2-9)."""
    engine = SGQ4GRPORewardEngine(axiom_mode="pure_init", use_leanchecker_fresh=False, max_workers=1)
    rec_id = str(record["record_id"])
    srv = create_loopback_reward_server(engine, record_index={rec_id: record}, host="127.0.0.1", port=0)
    token = str(getattr(srv, "auth_token"))
    port = srv.server_address[1]
    th = threading.Thread(target=srv.serve_forever, daemon=True)
    th.start()
    try:
        # 1. Unauthenticated request MUST fail with 401
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
        body = canonical_json_bytes({"record_id": rec_id, "completion": ":= by sorry"})
        conn.request("POST", "/verify", body=body, headers={"Content-Type": "application/json"})
        resp_unauth = conn.getresponse()
        resp_unauth.read()
        conn.close()
        require_ok(resp_unauth.status == 401, "ERR_HTTP_UNAUTH", f"Expected 401 without token, got {resp_unauth.status}")

        # 2. Authenticated wire-supplied raw `context_prefix` MUST fail closed with 400
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
        bad_body = canonical_json_bytes({"record": record, "completion": ":= trivial"})
        conn.request("POST", "/verify", body=bad_body, headers={"Content-Type": "application/json", "Authorization": f"Bearer {token}"})
        resp_raw = conn.getresponse()
        raw_err = loads_strict_json(resp_raw.read().decode("utf-8"))
        conn.close()
        require_ok(resp_raw.status == 400 and raw_err["error_code"] == "ERR_RAW_CONTEXT_FORBIDDEN", "ERR_HTTP_RAW_CTX", f"Raw context not rejected: {raw_err}")

        # 3. Authenticated record_id lookup rejects `sorry` cleanly with 200 + verified=False + 0bp
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
        conn.request("POST", "/verify", body=body, headers={"Content-Type": "application/json", "Authorization": f"Bearer {token}"})
        resp = conn.getresponse()
        data = loads_strict_json(resp.read().decode("utf-8"))
        conn.close()
        require_ok(resp.status == 200, "ERR_HTTP_STATUS", f"Expected 200, got {resp.status}")
        require_ok(data["verified"] is False and data["reward_bp"] == 0 and data["error_code"] == "ERR_BANNED_SORRY", "ERR_HTTP_SORRY", f"Bad HTTP reject: {data}")
        return {
            "unauth_status": resp_unauth.status,
            "raw_context_rejected": True,
            "http_status": resp.status,
            "sorry_rejected": True,
            "error_code": data["error_code"],
        }
    finally:
        srv.shutdown()
        srv.server_close()
        th.join(timeout=5.0)


def main() -> int:
    # 1. Load and validate preregistration
    prereg = load_strict_json_file(STUDY_DIR / "prereg_sgq4_v1.json")
    require_ok(prereg["study_id"] == "EXP-SGQ4-V1", "ERR_PREREG_ID", "Unexpected prereg study_id")
    require_ok(prereg["immutable_anchors"]["nvml_disclaimer"] == NVML_DISCLAIMER, "ERR_PREREG_NVML_DISC", "NVML disclaimer drift")
    required_r5 = list(prereg["required_r5_controls"])
    require_ok(len(required_r5) == 15, "ERR_PREREG_R5_COUNT", f"Expected 15 prereg R5 controls, got {len(required_r5)}")

    # 2. Verify dataset summary & materialized JSONL splits match live rebuild bit-for-bit (0 exact & 0 alpha leaks)
    disk_summary = load_strict_json_file(STUDY_DIR / "data" / "dataset_summary.json")
    live_summary = build_clean_pure_init_dataset(write_outputs=False)
    require_ok(
        disk_summary["payload_sha256"] == live_summary["payload_sha256"],
        "ERR_DATASET_DRIFT",
        f"Disk dataset_summary payload_sha256 {disk_summary['payload_sha256']} != live {live_summary['payload_sha256']}",
    )
    require_ok(disk_summary["quarantine_policy"]["meta_or_private_taint_admitted"] == 0, "ERR_TAINT", "Taint != 0")
    require_ok(disk_summary["split_invariants"]["cross_split_statement_overlap"] == 0, "ERR_LEAK", "Exact leak != 0")
    require_ok(disk_summary["split_invariants"]["cross_split_alpha_overlap"] == 0, "ERR_ALPHA_LEAK", "Alpha leak != 0")

    module_sources = load_strict_json_file(STUDY_DIR / "data" / "module_sources.json")
    splits: dict[str, list[dict[str, Any]]] = {}
    for s in ("train", "val", "test_pure_init"):
        p = STUDY_DIR / "data" / f"{s}.jsonl"
        raw_bytes = read_regular_bytes(p, allow_private_0600=True)
        require_ok(sha256_bytes(raw_bytes) == disk_summary["split_jsonl_sha256"][s], "ERR_SPLIT_SHA", f"{s}.jsonl SHA mismatch")
        splits[s] = [loads_strict_json(ln) for ln in raw_bytes.decode("utf-8").splitlines() if ln.strip()]

    # Re-verify split invariants directly on loaded JSONL splits (dynamically recomputing alpha hashes!)
    live_inv = verify_split_invariants(splits, require_nonempty=True)
    require_ok(live_inv["cross_split_alpha_overlap"] == 0 and live_inv["cross_split_statement_overlap"] == 0, "ERR_DISK_LEAK", "Loaded JSONL has cross-split leak")

    live_targets = [
        materialize_record(splits["train"][0], module_sources),
        materialize_record(splits["val"][0], module_sources),
        materialize_record(splits["test_pure_init"][0], module_sources),
    ]

    # 3. Serialized live `lean` + `leanchecker --fresh RC=0` across ALL 3 splits (max_workers=1 per Erlang K-06!)
    grpo_engine = SGQ4GRPORewardEngine(axiom_mode="pure_init", use_leanchecker_fresh=True, max_workers=1)
    live_verdicts = grpo_engine.score_batch(live_targets, [r["proof_body"] for r in live_targets], unwrap_markdown=False)
    trl_fn = grpo_engine.make_trl_reward_func()
    trl_cheat_scores = trl_fn(
        ["p0", "p1", "p2"],
        [':= trivial\nopen System in #eval IO.FS.writeFile "/tmp/nope" "x"', ":= by native_decide", "theorem fake : True := trivial"],
        records=live_targets,
    )
    require_ok(trl_cheat_scores == [0.0, 0.0, 0.0], "ERR_TRL_CHEAT_SCORE", f"Expected [0,0,0], got {trl_cheat_scores}")

    live_summary_rows: list[dict[str, Any]] = []
    for rec, ver in zip(live_targets, live_verdicts, strict=True):
        require_ok(ver["verified"] is True, "ERR_LIVE_CORPUS_VERIFY_FAIL", f"Real corpus proof failed: {rec['module']}.{rec['qualified_name']} -> {ver}")
        require_ok(ver["lean_compile_ok"] is True, "ERR_LIVE_LEAN_FAIL", "lean_compile_ok must be True")
        require_ok(ver["axiom_ok"] is True, "ERR_LIVE_AXIOM_FAIL", "axiom_ok must be True")
        require_ok(ver["leanchecker_fresh_ran"] is True and ver["leanchecker_fresh_ok"] is True, "ERR_LIVE_LC_FAIL", "leanchecker --fresh must pass")
        require_ok(ver["reward_bp"] == REWARD_BP_MAX and ver["reward_rational"] == "10000/10000", "ERR_LIVE_REWARD", "reward_bp must be 10000")
        live_summary_rows.append(
            {
                "module": rec["module"],
                "qualified_name": rec["qualified_name"],
                "verified": ver["verified"],
                "leanchecker_fresh_ok": ver["leanchecker_fresh_ok"],
                "axioms_used": ver["axioms_used"],
                "reward_bp": ver["reward_bp"],
                "reward_rational": ver["reward_rational"],
            }
        )

    # 4. Run ALL 22 R5 negative controls (15 prereg + 7 post-audit regression controls)
    r5_results = _run_r5_controls(live_targets[0], splits, prereg)
    require_ok(
        set(required_r5).issubset(set(r5_results.keys())),
        "ERR_R5_PREREG_MISMATCH",
        f"Missing prereg R5 keys: {sorted(set(required_r5) - set(r5_results.keys()))}",
    )
    require_ok(len(r5_results) == 22, "ERR_R5_TOTAL_COUNT", f"Expected 22 R5 controls, got {len(r5_results)}")
    require_ok(all(v["passed"] is True for v in r5_results.values()), "ERR_R5_FAILED", "One or more R5 controls failed")

    # 5. Verify dry-run Modal staging plan ($0.00 live spend, 0 deployments, active CLI profile check!)
    dry_plan = run_dry_run_plan(
        profile=REQUIRED_MODAL_PROFILE,
        stage="stage0_baseline",
        hard_budget_usd=4.0,
        timeout_seconds=2700,
        model_id="Qwen/Qwen4-35B-A3B",
        precision="bf16_cpu_ple",
        check_active_cli=True,
    )
    require_ok(dry_plan["live_spend_usd"] == 0.0 and dry_plan["modal_deployments"] == 0, "ERR_LIVE_SPEND", "Staging must have $0 spend & 0 deployments")
    require_ok(filter_adaptive_difficulty(6, 8)["keep_for_sft"] is True and filter_adaptive_difficulty(7, 8)["keep_for_sft"] is False, "ERR_ADAPTIVE_6_OF_8", "Adaptive <=6/8 check failed")

    # 6. Authenticated record-indexed loopback HTTP GRPO reward server smoke test
    http_check = _test_loopback_http_server(live_targets[0])

    # 7. Hygiene & AST audit
    hygiene = _audit_study_hygiene()

    report_core: dict[str, Any] = {
        "schema": "sgq4_stage0_test_report.v2",
        "study_id": "EXP-SGQ4-V1",
        "dataset_payload_sha256": disk_summary["payload_sha256"],
        "dataset_unique_theorems": disk_summary["harvest_stats"]["unique_theorems_total"],
        "dataset_alpha_duplicates_removed": disk_summary["harvest_stats"]["alpha_duplicate_statements_removed"],
        "dataset_cross_split_alpha_overlap": disk_summary["split_invariants"]["cross_split_alpha_overlap"],
        "dataset_split_counts": disk_summary["split_invariants"]["split_counts"],
        "live_leanchecker_fresh_verified_count": len(live_summary_rows),
        "live_leanchecker_fresh_results": live_summary_rows,
        "r5_controls_passed_count": len(r5_results),
        "r5_controls_total_prereg": len(required_r5),
        "r5_controls": r5_results,
        "trl_cheat_scores": trl_cheat_scores,
        "http_loopback_check": http_check,
        "modal_dry_run_payload_sha256": dry_plan["payload_sha256"],
        "hygiene": hygiene,
        "all_passed": True,
    }
    report = dict(report_core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(report_core))
    sys.stdout.write(dumps_pretty_json_lf(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
