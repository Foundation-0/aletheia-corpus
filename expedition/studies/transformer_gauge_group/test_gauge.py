"""Unit and domain-valid R5 falsification test suite for EXP-TRANSFORMER-GAUGE-GROUP.

Zero bare asserts, zero self-throws, zero disk-verdict parity coupling (clean for
`aletheia mutate verify_gauge.py --max-mutants 0`).
"""

from __future__ import annotations

import math
from pathlib import Path
import sys
import tempfile
from typing import Any, Sequence

import numpy as np


STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import bench_gauge as bg
import oracle
import verify_gauge as vg


def _check(cond: bool, msg: str) -> None:
    if type(cond) is not bool or not cond:
        raise RuntimeError(f"[TEST_FAIL] {msg}")


def _expect_err(fn: Any, expected_code: str) -> None:
    try:
        fn()
    except vg.VerifyError as exc:
        _check(exc.code == expected_code, f"expected {expected_code}, got {exc.code}: {exc.message}")
        return
    raise RuntimeError(f"[TEST_FAIL] expected VerifyError({expected_code}), but succeeded")


def _record_control(controls: list[str], cid: str) -> None:
    _check(cid not in controls, f"duplicate control id {cid}")
    controls.append(cid)


def _mk_scope_block(w_id: int, w_r2: int, w_diag: int) -> dict[str, Any]:
    return {
        "NVFP4_g16": {"full_free_gl_seed_wins": {"vs_Id": w_id, "vs_QuaRot_R2_O": w_r2, "vs_Diag_only": w_diag}},
        "INT4_g64": {"full_free_gl_seed_wins": {"vs_Id": w_id, "vs_QuaRot_R2_O": w_r2, "vs_Diag_only": w_diag}},
        "BW16_int_g64": {"full_free_gl_seed_wins": {"vs_Id": w_id, "vs_QuaRot_R2_O": w_r2, "vs_Diag_only": w_diag}},
    }


def _mk_bench(
    max_pq: Any = 1e-12,
    probe_min: float = 0.02,
    extra_gl: Any = 0,
    online_ops: Any = 1,
    w_diag: int = 5,
    wr_adv: float = 0.7,
    wr_wins: int = 5,
    did_adv: float = 0.5,
    did_wins: int = 5,
    direct_adv: float = 0.05,
    direct_wins: int = 3,
    direct_status: str = "PARTIAL",
    n_seeds: int = 5,
) -> dict[str, Any]:
    eops = {"Id": 0, "QuaRot_R2_O": 0, "Diag_only": 0, "Full_Free_GL": extra_gl, "Online_U64_Ref": online_ops}
    return {
        "data_provenance": "synthetic_proxy",
        "spectrum_calibration": "wc_opti_r05_heavy_tailed_outlier_proxy",
        "gpu_used": False,
        "seeds": list(range(1, n_seeds + 1)),
        "max_prequant_diff_all": max_pq,
        "all_prequant_equiv_le_1e12": True,
        "obstruction_probes": {
            "probes_max_abs_diff": {
                "gqa_broadcast_mismatch": probe_min,
                "qknorm_non_orth_cstar": 0.5,
                "qknorm_nonuniform_so2": 0.5,
                "rope_non_cstar_diag": 0.5,
                "swiglu_nondiag_shear": 0.5,
            }
        },
        "qknorm_residual_so2_logit_gains": {
            qn: {
                "within_regime_vs_diag_mean_db": wr_adv,
                "within_regime_vs_diag_seed_wins": wr_wins,
                "direct_vs_nonuniform_mean_db": direct_adv if qn == "INT4_g64" else 1.1,
                "direct_vs_nonuniform_seed_wins": direct_wins if qn == "INT4_g64" else 5,
                "direct_vs_nonuniform_status": direct_status if qn == "INT4_g64" else "PASS",
                "did_vs_id_mean_db": did_adv,
                "did_vs_id_seed_wins": did_wins,
            }
            for qn in ("NVFP4_g16", "INT4_g64", "BW16_int_g64")
        },
        "regimes": {
            "no_qk_norm": {
                "extra_runtime_ops": eops,
                "scopes": {"W4_only": _mk_scope_block(5, 5, w_diag), "W4_KV4": _mk_scope_block(5, 5, w_diag)},
            },
            "qk_norm_pair_uniform": {
                "extra_runtime_ops": eops,
                "scopes": {"W4_only": _mk_scope_block(5, 5, 3), "W4_KV4": _mk_scope_block(5, 5, 3)},
            },
            "qk_norm_nonuniform": {
                "extra_runtime_ops": eops,
                "scopes": {"W4_only": _mk_scope_block(5, 5, 3), "W4_KV4": _mk_scope_block(5, 5, 3)},
            },
        },
    }


def _mk_full_render_verdict(ora: dict[str, Any], live: bool) -> dict[str, Any]:
    mb = {"Id": 10.0, "QuaRot_R2_O": 11.0, "Diag_only": 18.0, "Full_Free_GL": 19.0, "Online_U64_Ref": 20.0}
    ml = {"Id": 5.0, "QuaRot_R2_O": 5.0, "Diag_only": 14.0, "Full_Free_GL": 16.0, "Online_U64_Ref": 16.0}
    sc_entry = {
        "mean_block_sqnr_db": mb,
        "mean_logit_sqnr_db": ml,
        "full_free_gl_gain_db_vs_id": 9.0,
        "full_free_gl_gain_db_vs_r2": 8.0,
        "full_free_gl_gain_db_vs_diag": 1.0,
        "full_free_gl_seed_wins": {"vs_Id": 5, "vs_QuaRot_R2_O": 5, "vs_Diag_only": 5},
    }
    bnc = _mk_bench()
    for reg in ("no_qk_norm", "qk_norm_pair_uniform", "qk_norm_nonuniform"):
        for sc in ("W4_only", "W4_KV4"):
            for qn in ("NVFP4_g16", "INT4_g64", "BW16_int_g64"):
                bnc["regimes"][reg]["scopes"][sc][qn] = dict(sc_entry)
    lean: dict[str, Any]
    if live:
        lean = {
            "axiom_verification_mode": "live_lean_4.36.0",
            "toolchain": "leanprover/lean4:v4.36.0",
            "packages_count": 0,
            "theorem_count": vg.EXPECTED_THEOREM_COUNT,
            "verify_axioms_coverage": vg.EXPECTED_THEOREM_COUNT,
            "lake_build_warning_as_error_rc": 0,
            "leanchecker_fresh_gaugegroup_rc": 0,
            "leanchecker_fresh_verifyaxioms_rc": 0,
            "axiom_histogram": {"[]": 5, "[propext]": 16, "[propext, Quot.sound]": 122},
            "forbidden_axioms_count": 0,
            "live_verified": True,
        }
    else:
        lean = {
            "axiom_verification_mode": "static_only",
            "toolchain": "leanprover/lean4:v4.36.0",
            "packages_count": 0,
            "theorem_count": vg.EXPECTED_THEOREM_COUNT,
            "verify_axioms_coverage": vg.EXPECTED_THEOREM_COUNT,
            "live_verified": False,
        }
    ora_ast = {"ast_pure": True, "imports": ["__future__", "fractions", "math", "sys", "typing"]}
    py_hyg = {"files_checked": 4, "bare_asserts": 0, "crlf": 0, "host_path_leaks": 0}
    kgs = vg.evaluate_kill_gates(lean, ora, bnc, ora_ast)
    return {
        "schema": "transformer_gauge_stage1_verdict.v1",
        "study_id": "EXP-TRANSFORMER-GAUGE-GROUP",
        "novelty_claim": "N1",
        "preregistration_sha256": "a" * 64,
        "gate_verification_scope": {
            "in_script": ["KG-1", "KG-2", "KG-3", "KG-4"] if live else ["KG-2", "KG-3", "KG-4"],
            "external_cli_gates_required": ["KG-5"] if live else ["KG-1", "KG-5"],
        },
        "source_sha256": {
            "lean/GaugeGroup.lean": "1" * 64,
            "lean/VerifyAxioms.lean": "2" * 64,
            "lean/lakefile.toml": "3" * 64,
            "lean/lake-manifest.json": "4" * 64,
            "lean/lean-toolchain": "5" * 64,
            "oracle.py": "6" * 64,
            "bench_gauge.py": "7" * 64,
        },
        "oracle_ast_purity": ora_ast,
        "python_hygiene": py_hyg,
        "lean_verification": lean,
        "exact_q_oracle": ora,
        "cpu_benchmark": bnc,
        "kill_gates": kgs,
    }


def run_all_tests() -> dict[str, Any]:
    controls: list[str] = []

    # 1. Exact-Q oracle & AST purity
    ora = oracle.run_all_exact_oracle_checks()
    _check(ora["overall_pass"] is True, "exact-Q oracle failed")
    oracle_src = (STUDY_DIR / "oracle.py").read_text(encoding="utf-8")
    ora_ast = vg.audit_oracle_ast_purity(oracle_src)
    _check(ora_ast["ast_pure"] is True, "oracle AST purity failed")

    # 2. Static Lean audit & hygiene
    gauge_src = (vg.LEAN_DIR / "GaugeGroup.lean").read_text(encoding="utf-8")
    verify_src = (vg.LEAN_DIR / "VerifyAxioms.lean").read_text(encoding="utf-8")
    tc_txt = (vg.LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8")
    mf_txt = (vg.LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8")
    lf_txt = (vg.LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    st_lean = vg.audit_lean_sources_static(gauge_src, verify_src, tc_txt, mf_txt, lf_txt)
    _check(st_lean["theorem_count"] == vg.EXPECTED_THEOREM_COUNT, "theorem count mismatch")
    py_hyg = vg.audit_python_hygiene(
        [STUDY_DIR / "oracle.py", STUDY_DIR / "bench_gauge.py", STUDY_DIR / "verify_gauge.py", STUDY_DIR / "test_gauge.py"]
    )
    _check(py_hyg["files_checked"] == 4, "expected 4 python files")

    # R5-01..R5-09: Domain-valid exact-Q algebraic positive + obstruction invariants
    _check(ora["family1_gqa_vo"]["gqa_gl_invariance_residual"] == "0/1", "R5-01 F1 inv")
    _record_control(controls, "R5-01_f1_gqa_gl_invariance")
    _check(ora["family1_gqa_vo"]["gqa_broadcast_obstruction_err"] != "0/1", "R5-02 F1 broadcast")
    _record_control(controls, "R5-02_f1_gqa_broadcast_obstruction")
    _check(
        ora["family2_rope_qknorm"]["non_cstar_same_pos_residual"] == "0/1"
        and ora["family2_rope_qknorm"]["non_cstar_rel_pos_obstruction_err"] != "0/1",
        "R5-03 F2 RoPE non-C*",
    )
    _record_control(controls, "R5-03_f2_rope_non_cstar_rel_pos")
    _check(ora["family2_rope_qknorm"]["qknorm_non_orth_ratio_gap"] != "0/1", "R5-04 F2 norm ratio")
    _record_control(controls, "R5-04_f2_qknorm_non_orth_ratio")
    _check(ora["family2_rope_qknorm"]["qknorm_nonuniform_gamma_so2_comm_err"] != "0/1", "R5-05 F2 gamma comm")
    _record_control(controls, "R5-05_f2_qknorm_nonuniform_gamma")
    _check(
        ora["family2_rope_qknorm"]["qknorm_eps0_scalar_residual"] == "0/1"
        and ora["family2_rope_qknorm"]["qknorm_eps_pos_scalar_obstruction_err"] != "0/1",
        "R5-06 F2 eps split",
    )
    _record_control(controls, "R5-06_f2_qknorm_eps_split")
    _check(ora["family3_swiglu_preln"]["swiglu_nondiag_obstruction_err"] != "0/1", "R5-07 F3 non-diag")
    _record_control(controls, "R5-07_f3_swiglu_nondiag_obstruction")
    _check(ora["family3_swiglu_preln"]["silu_gate_min_obstruction_gap"] != "0/1", "R5-08 F3 SiLU gate")
    _record_control(controls, "R5-08_f3_silu_gate_obstruction")
    _check(ora["family3_swiglu_preln"]["preln_branch_rigidity_err"] != "0/1", "R5-09 F3 Pre-LN")
    _record_control(controls, "R5-09_f3_preln_branch_rigidity")

    # R5-10: Oracle AST purity negative controls (incl. ImportFrom & aliased math, P2-7)
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = 1.5\n"), "ORACLE_FLOAT_CONST")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = 1j\n"), "ORACLE_FLOAT_CONST")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = 1 / 2\n"), "ORACLE_DIV_OR_POW")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = 2 ** 3\n"), "ORACLE_DIV_OR_POW")
    _expect_err(lambda: vg.audit_oracle_ast_purity("import numpy\n"), "ORACLE_FORBIDDEN_IMPORT")
    _expect_err(lambda: vg.audit_oracle_ast_purity("from json import loads\n"), "ORACLE_FORBIDDEN_IMPORT")
    _expect_err(lambda: vg.audit_oracle_ast_purity("from math import *\n"), "ORACLE_WILDCARD_IMPORT")
    _expect_err(lambda: vg.audit_oracle_ast_purity("from math import sqrt\n"), "ORACLE_FORBIDDEN_MATH_ATTR")
    _expect_err(lambda: vg.audit_oracle_ast_purity("from typing import eval\n"), "ORACLE_FORBIDDEN_NAME")
    _expect_err(lambda: vg.audit_oracle_ast_purity("import math\nx = math.sqrt(2)\n"), "ORACLE_FORBIDDEN_MATH_ATTR")
    _expect_err(lambda: vg.audit_oracle_ast_purity("import math as m\nx = m.sqrt(2)\n"), "ORACLE_FORBIDDEN_MATH_ATTR")
    _check(vg.audit_oracle_ast_purity("from math import gcd, isqrt\nx = gcd(6, 9)\n")["ast_pure"] is True, "allowed from math")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = float(1)\n"), "ORACLE_FORBIDDEN_NAME")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = a.__globals__\n"), "ORACLE_FORBIDDEN_ATTR")
    _expect_err(lambda: vg.audit_oracle_ast_purity("assert True\n"), "ORACLE_BARE_ASSERT")
    _expect_err(lambda: vg.audit_oracle_ast_purity("x = 1\r\n"), "ORACLE_CRLF")
    _expect_err(lambda: vg.audit_oracle_ast_purity(f"p = '{vg.HOST_PATH_NEEDLE}u'\n"), "ORACLE_HOST_PATH")
    _expect_err(lambda: vg.audit_oracle_ast_purity("def broken(:\n"), "ORACLE_SYNTAX")
    _record_control(controls, "R5-10_oracle_ast_purity_controls")

    # R5-11: Lean lexer (nested comments, raw/interp/char literals, P2-5) & banned tokens (P2-6)
    lexer_sample = (
        '/- outer /- inner sorry -/ still -/ -- line sorry\n'
        'def s1 := "sorry \\"escaped\\""\n'
        'def r0 := r"sorry"\n'
        'def r1 := r#"sorry\npartial"#\n'
        "def c1 := '\"'\n"
        "def c2 := '\\''\n"
        "def c3 := '\\x41'\n"
        "def c4 := '\\u0041'\n"
        'def si := s!"literal sorry \\"q\\"\\n{let x\' := {a := 1}; x\'} tail"\n'
        'theorem ok : True := trivial\n'
    )
    stripped = vg.strip_lean_comments_and_strings(lexer_sample)
    _check("sorry" not in stripped and "partial" not in stripped and "theorem ok" in stripped and "x'" in stripped, "lean lexer ok")
    # Hidden banned token inside interpolated expression `{sorry}` MUST remain exposed!
    interp_exposed = vg.strip_lean_comments_and_strings('def bad := s!"ok {sorry}"\n')
    _check("sorry" in interp_exposed, "interpolated code expression must stay exposed")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("/- unclosed /- nested -/\n"), "LEAN_UNCLOSED_COMMENT")
    _expect_err(lambda: vg.strip_lean_comments_and_strings('def s := "unclosed\n'), "LEAN_UNCLOSED_STRING")
    _expect_err(lambda: vg.strip_lean_comments_and_strings('def s := s!"unclosed {x}\n'), "LEAN_UNCLOSED_STRING")
    _expect_err(lambda: vg.strip_lean_comments_and_strings('def s := s!"unclosed {x\n'), "LEAN_UNCLOSED_STRING")
    _expect_err(lambda: vg.strip_lean_comments_and_strings('def s := r#"unclosed"\n'), "LEAN_UNCLOSED_RAW_STRING")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("def c := ''\n"), "LEAN_UNCLOSED_CHAR")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("def c := '''\n"), "LEAN_UNCLOSED_CHAR")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("def c := '\n'\n"), "LEAN_UNCLOSED_CHAR")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("def c := '\\"), "LEAN_UNCLOSED_CHAR")
    _expect_err(lambda: vg.strip_lean_comments_and_strings("def c := 'a\n"), "LEAN_UNCLOSED_CHAR")
    for banned_tok in ("sorry", "implemented_by", "extern", "partial", "sorryAx", "Lean.ofReduceNat"):
        _expect_err(
            lambda bt=banned_tok: vg.audit_lean_sources_static(
                gauge_src + f"\n-- test\ndef bad_{bt.replace('.', '_')} := {bt}\n",
                verify_src,
                tc_txt,
                mf_txt,
                lf_txt,
            ),
            "LEAN_BANNED_TOKEN",
        )
    _expect_err(
        lambda: vg.audit_lean_sources_static("import Mathlib\n" + gauge_src, verify_src, tc_txt, mf_txt, lf_txt),
        "LEAN_FORBIDDEN_IMPORT",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src, verify_src, "leanprover/lean4:v4.35.0\n", mf_txt, lf_txt),
        "LEAN_TOOLCHAIN_MISMATCH",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src, verify_src, tc_txt, '{"packages":[{"name":"mathlib"}]}', lf_txt),
        "LEAN_NONEMPTY_PACKAGES",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src, verify_src, tc_txt, '{"version":"1.1.0"}', lf_txt),
        "LEAN_MANIFEST_SCHEMA",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src, verify_src, tc_txt, mf_txt, 'name = "bad"\n'),
        "LEAN_LAKEFILE_TARGETS",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src + "\ntheorem qEq_refl : True := trivial\n", verify_src, tc_txt, mf_txt, lf_txt),
        "LEAN_DUP_THEOREM",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src + "\ntheorem extra_t : True := trivial\n", verify_src, tc_txt, mf_txt, lf_txt),
        "LEAN_THEOREM_COUNT",
    )
    _expect_err(
        lambda: vg.audit_lean_sources_static(gauge_src, "\n".join(verify_src.splitlines()[:-1]) + "\n", tc_txt, mf_txt, lf_txt),
        "LEAN_VERIFY_COVERAGE",
    )
    _record_control(controls, "R5-11_lean_lexer_and_static_audit")

    # R5-12: Live Lean axiom parser, leanchecker resolver, & subprocess rc guards
    ax_good = (
        "'GaugeGroup.t1' does not depend on any axioms\n"
        "'GaugeGroup.t2' depends on axioms: [propext, Quot.sound]\n"
    )
    hist_ok = vg.parse_live_lean_axioms(ax_good, expected_count=2)
    _check(hist_ok["[]"] == 1 and hist_ok["[propext, Quot.sound]"] == 1, "parse_live_lean_axioms ok")
    _expect_err(lambda: vg.parse_live_lean_axioms(ax_good, expected_count=3), "LEAN_AXIOM_COUNT_MISMATCH")
    _expect_err(
        lambda: vg.parse_live_lean_axioms("'GaugeGroup.t1' depends on axioms: [propext, Classical.choice]\n", expected_count=1),
        "LEAN_FORBIDDEN_AXIOM",
    )
    _expect_err(
        lambda: vg.parse_live_lean_axioms("'GaugeGroup.t1' depends on axioms: [Lean.ofReduceNat]\n", expected_count=1),
        "LEAN_FORBIDDEN_AXIOM",
    )
    vg.check_subproc_zero(0, "LEAN_BUILD_FAIL", "lake build")
    _expect_err(lambda: vg.check_subproc_zero(1, "LEAN_BUILD_FAIL", "lake build"), "LEAN_BUILD_FAIL")
    _expect_err(lambda: vg.check_subproc_zero(True, "LEAN_BUILD_FAIL", "lake build"), "LEAN_BUILD_FAIL")  # type: ignore[arg-type]
    _expect_err(
        lambda: vg.resolve_leanchecker(preferred_path=Path("/nonexistent_leanchecker_xyz"), which_fn=lambda _: None),
        "LEANCHECKER_MISSING",
    )
    found_mock = vg.resolve_leanchecker(preferred_path=Path("/nonexistent_leanchecker_xyz"), which_fn=lambda _: "/bin/true")
    _check(found_mock == "/bin/true", "resolve_leanchecker fallback failed")
    _record_control(controls, "R5-12_lean_axiom_parser_and_subproc")

    # R5-13: Strict JSON parser, parse_float_strict, and check_finite_no_neg_zero controls
    _check(vg.parse_float_strict("0.0") == 0.0 and vg.parse_float_strict("1.25") == 1.25, "parse_float_strict ok")
    _expect_err(lambda: vg.parse_float_strict("-0.0"), "JSON_NEG_ZERO")
    _expect_err(lambda: vg.parse_float_strict("1e999"), "JSON_FLOAT_OVERFLOW")
    _expect_err(lambda: vg.parse_float_strict("1e-999"), "JSON_FLOAT_UNDERFLOW")
    parsed_ok = vg.load_strict_json_text('{"a":0.0,"b":1,"c":[true,null,"x"]}')
    _check(parsed_ok["a"] == 0.0 and parsed_ok["b"] == 1, "valid strict json failed")
    _expect_err(lambda: vg.load_strict_json_text(123), "JSON_TEXT_TYPE")  # type: ignore[arg-type]
    _expect_err(lambda: vg.load_strict_json_text('{"a":1}\r\n'), "JSON_CRLF")
    _expect_err(lambda: vg.load_strict_json_text('{"a":1,"a":2}'), "JSON_DUP_KEY")
    _expect_err(lambda: vg.load_strict_json_text('{"a":NaN}'), "JSON_INVALID_CONST")
    _expect_err(lambda: vg.load_strict_json_text('{"a":Infinity}'), "JSON_INVALID_CONST")
    _expect_err(lambda: vg.load_strict_json_text('{"a":-0.0}'), "JSON_NEG_ZERO")
    _expect_err(lambda: vg.load_strict_json_text("{bad"), "JSON_PARSE_ERR")
    _expect_err(lambda: vg.check_finite_no_neg_zero({"x": float("nan")}), "JSON_NONFINITE")
    _expect_err(lambda: vg.check_finite_no_neg_zero([-0.0]), "JSON_NEG_ZERO")
    _expect_err(lambda: vg.check_finite_no_neg_zero({1: "a"}), "JSON_KEY_STR")
    _record_control(controls, "R5-13_strict_json_parser")

    # R5-14: strict_json_eq & strict numeric guards
    _check(vg.strict_json_eq({"a": [1, True, 0.0]}, {"a": [1, True, 0.0]}), "strict eq ok")
    _check(not vg.strict_json_eq(True, 1), "bool != int")
    _check(not vg.strict_json_eq(1, 1.0), "int != float")
    _check(not vg.strict_json_eq(0.0, -0.0), "+0.0 != -0.0")
    _check(not vg.strict_json_eq([1], [1, 2]), "list len")
    _check(not vg.strict_json_eq({"a": 1}, {"a": 1, "b": 2}), "dict len")
    _check(not vg.strict_json_eq({"a": 1}, {"b": 1}), "dict key")
    _check(not vg.strict_json_eq({"a": 1}, {"a": 2}), "dict val")
    _check(vg.is_strict_int(7) and not vg.is_strict_int(True), "is_strict_int")
    _check(vg.is_strict_num(1) and vg.is_strict_num(1.5) and not vg.is_strict_num(True), "is_strict_num")
    _check(vg.validate_sha256_hex("0" * 64, "ok") == "0" * 64, "validate_sha256_hex ok")
    _expect_err(lambda: vg.validate_sha256_hex("0" * 63, "short"), "SHA_HEX")
    _expect_err(lambda: vg.validate_sha256_hex("g" * 64, "nonhex"), "SHA_HEX")
    _record_control(controls, "R5-14_strict_json_eq_and_sha_hex")

    # R5-15 & R5-16: Kill-gate evaluator + check_expected_kill_gates controls (P1-1, P2-9, P2-10)
    mock_lean_live = {
        "axiom_verification_mode": "live_lean_4.36.0",
        "packages_count": 0,
        "theorem_count": vg.EXPECTED_THEOREM_COUNT,
        "verify_axioms_coverage": vg.EXPECTED_THEOREM_COUNT,
        "lake_build_warning_as_error_rc": 0,
        "leanchecker_fresh_gaugegroup_rc": 0,
        "leanchecker_fresh_verifyaxioms_rc": 0,
        "forbidden_axioms_count": 0,
        "live_verified": True,
    }
    kg_ok = vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(), ora_ast)
    _check(kg_ok["overall_in_script_pass"] is True, "valid mock kill gates should pass")
    _check(kg_ok["KG-4b_direct_cross_regime_5of5_all_quantizers"] is False, "direct INT4 3/5 must report False honestly")
    _check(kg_ok["KG-4b_direct_cross_regime_status_by_quantizer"]["INT4_g64"] == "PARTIAL", "direct INT4 PARTIAL status")
    kg_all_direct = vg.evaluate_kill_gates(
        mock_lean_live, ora, _mk_bench(direct_wins=5, direct_status="PASS"), ora_ast
    )
    _check(kg_all_direct["KG-4b_direct_cross_regime_5of5_all_quantizers"] is True, "direct 5/5 all True")
    mock_lean_static = dict(mock_lean_live, axiom_verification_mode="static_only", live_verified=False)
    kg_static = vg.evaluate_kill_gates(mock_lean_static, ora, _mk_bench(), ora_ast)
    _check(kg_static["KG-1_pure_init_lean"] is False and kg_static["overall_in_script_pass"] is False, "static KG-1")

    vg.check_expected_kill_gates(kg_ok, run_live_lean=True)
    vg.check_expected_kill_gates(kg_static, run_live_lean=False)
    _expect_err(lambda: vg.check_expected_kill_gates(kg_static, run_live_lean=True), "CHECK_KILL_GATE_FAIL")
    _expect_err(lambda: vg.check_expected_kill_gates(kg_ok, run_live_lean=False), "CHECK_STATIC_FAKE_LIVE")
    _expect_err(lambda: vg.check_expected_kill_gates(dict(kg_ok, **{"KG-2_exact_q_oracle": False}), True), "CHECK_KILL_GATE_FAIL")
    _expect_err(lambda: vg.check_expected_kill_gates(dict(kg_ok, **{"KG-3_prequant_equiv_and_obstructions": False}), False), "CHECK_KILL_GATE_FAIL")
    _expect_err(lambda: vg.check_expected_kill_gates(dict(kg_ok, **{"KG-4_calibrated_cpu_bench": False}), False), "CHECK_KILL_GATE_FAIL")
    _expect_err(lambda: vg.check_expected_kill_gates(dict(kg_ok, overall_in_script_pass=False), True), "CHECK_KILL_GATE_FAIL")
    _record_control(controls, "R5-15_kill_gate_enforcement_and_framing")

    _expect_err(lambda: vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(max_pq="bad"), ora_ast), "KG3_TYPE")
    _expect_err(lambda: vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(n_seeds=4), ora_ast), "KG4_SEEDS")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(max_pq=1.01e-12), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "pq > 1e-12")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(extra_gl=1), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "extra_gl=1")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(extra_gl=0.0), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "extra_gl=0.0 float rejected")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(extra_gl=False), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "extra_gl=False bool rejected")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(online_ops=0), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "online_ops=0 rejected")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(online_ops=True), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "online_ops=True bool rejected")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(probe_min=1e-2), ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "probe == 1e-2")
    b_wrong_probe = _mk_bench()
    b_wrong_probe["obstruction_probes"]["probes_max_abs_diff"].pop("swiglu_nondiag_shear")
    b_wrong_probe["obstruction_probes"]["probes_max_abs_diff"]["bogus_probe"] = 1.0
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, b_wrong_probe, ora_ast)["KG-3_prequant_equiv_and_obstructions"] is False, "wrong probe key rejected")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(w_diag=4), ora_ast)["KG-4_calibrated_cpu_bench"] is False, "w_diag=4")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(wr_adv=0.0), ora_ast)["KG-4b_qknorm_obstruction_and_residual_so2"] is False, "wr_adv=0")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(wr_wins=4), ora_ast)["KG-4b_qknorm_obstruction_and_residual_so2"] is False, "wr_wins=4")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(did_adv=0.0), ora_ast)["KG-4b_qknorm_obstruction_and_residual_so2"] is False, "did_adv=0")
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, _mk_bench(did_wins=4), ora_ast)["KG-4b_qknorm_obstruction_and_residual_so2"] is False, "did_wins=4")
    b_nu_bad = _mk_bench()
    b_nu_bad["regimes"]["qk_norm_nonuniform"]["scopes"]["W4_only"]["INT4_g64"]["full_free_gl_seed_wins"]["vs_Id"] = 4
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, b_nu_bad, ora_ast)["KG-4b_qknorm_obstruction_and_residual_so2"] is False, "nu vs_Id=4")
    b_fp4_bad = _mk_bench()
    b_fp4_bad["regimes"]["no_qk_norm"]["scopes"]["W4_only"]["NVFP4_g16"]["full_free_gl_seed_wins"]["vs_Id"] = 4
    _check(vg.evaluate_kill_gates(mock_lean_live, ora, b_fp4_bad, ora_ast)["KG-4a_no_qk_norm_sweep"] is False, "fp4 vs_Id=4")
    _record_control(controls, "R5-16_kill_gate_boundary_falsification")

    # R5-17: Hygiene, atomic_write_text, write_sha256sums & verify_sha256sums controls (P2-8)
    with tempfile.TemporaryDirectory(prefix="tgg_r5_fs_") as tmp:
        td = Path(tmp)
        ok_f = td / "ok.txt"
        vg.atomic_write_text(ok_f, "clean\n")
        _check(ok_f.read_text(encoding="utf-8") == "clean\n", "atomic write ok")
        _expect_err(lambda: vg.atomic_write_text(td / "bad_crlf.txt", "a\r\n"), "HYGIENE_CRLF")
        _expect_err(lambda: vg.atomic_write_text(td / "bad_hp.txt", f"{vg.HOST_PATH_NEEDLE}u\n"), "HYGIENE_HOST_PATH")

        p_crlf = td / "c.py"
        p_crlf.write_bytes(b"x = 1\r\n")
        _expect_err(lambda: vg.audit_python_hygiene([p_crlf]), "PY_CRLF")
        p_hp = td / "h.py"
        p_hp.write_text(f"p = '{vg.HOST_PATH_NEEDLE}u'\n", encoding="utf-8")
        _expect_err(lambda: vg.audit_python_hygiene([p_hp]), "PY_HOST_PATH")
        p_as = td / "a.py"
        p_as.write_text("assert True\n", encoding="utf-8")
        _expect_err(lambda: vg.audit_python_hygiene([p_as]), "PY_BARE_ASSERT")

        sha_f = td / "SHA256SUMS"
        _expect_err(lambda: vg.write_sha256sums(td, sha_f, tracked_files=("ok.txt", "missing.txt")), "SHA_WRITE_MISSING")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_MISSING")
        sha_f.write_bytes(b"bad\r\n")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_CRLF")
        sha_f.write_text("malformed_no_double_space\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_FORMAT")
        sha_f.write_text(f"{'z'*64}  ok.txt\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_HEX")
        sha_f.write_text(f"{'0'*64}  missing.txt\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("missing.txt",)), "SHA_TARGET_MISSING")
        sha_f.write_text(f"{'0'*64}  ok.txt\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_MISMATCH")
        good_h = vg.sha256_file(ok_f)
        sha_f.write_text(f"{good_h}  ok.txt\n{good_h}  ok.txt\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",)), "SHA_DUP_PATH")
        vg.write_sha256sums(td, sha_f, tracked_files=("ok.txt",))
        _expect_err(lambda: vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt", "other.txt")), "SHA_TRACKED_SET_MISMATCH")
        res_sha = vg.verify_sha256sums(sha_f, td, expected_files=("ok.txt",))
        _check(res_sha["checked_files"] == 1 and res_sha["pass"] is True, "verify_sha256sums ok")
        _record_control(controls, "R5-17_hygiene_and_sha256sums_controls")

        # R5-18: verify_disk_artifacts live + strict --static-lean tamper controls (P1-3)
        v_live = _mk_full_render_verdict(ora, live=True)
        r_live = vg.render_stage1_report(v_live)
        _check("`PASS`" in r_live and "leanchecker --fresh GaugeGroup" in r_live and "`PARTIAL`" in r_live, "live report text")
        v_stat = _mk_full_render_verdict(ora, live=False)
        r_stat = vg.render_stage1_report(v_stat)
        _check("NOT_RUN (static_only mode)" in r_stat and "NOT_VERIFIED_LIVE" in r_stat, "static report text")

        vp = td / "V.json"
        rp = td / "R.md"
        _expect_err(lambda: vg.verify_disk_artifacts(v_live, vp, rp, True), "CHECK_NO_VERDICT")
        vp.write_bytes(vg.canonical_json_bytes(v_live))
        _expect_err(lambda: vg.verify_disk_artifacts(v_live, vp, rp, True), "CHECK_NO_REPORT")
        rp.write_text(r_live, encoding="utf-8")
        vg.verify_disk_artifacts(v_live, vp, rp, True)
        vg.verify_disk_artifacts(v_stat, vp, rp, False)
        # Static mode against a static-mode disk artifact also passes
        vp_s = td / "VS.json"
        rp_s = td / "RS.md"
        vp_s.write_bytes(vg.canonical_json_bytes(v_stat))
        rp_s.write_text(r_stat, encoding="utf-8")
        vg.verify_disk_artifacts(v_stat, vp_s, rp_s, False)

        # Non-canonical formatting triggers CHECK_CANONICAL_BYTES in BOTH live and static modes
        vp.write_text(" " + vp.read_text(encoding="utf-8"), encoding="utf-8")
        _expect_err(lambda: vg.verify_disk_artifacts(v_live, vp, rp, True), "CHECK_CANONICAL_BYTES")
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_CANONICAL_BYTES")

        # Live verdict & report tamper controls
        v_tamper = dict(v_live, novelty_claim="N2")
        vp.write_bytes(vg.canonical_json_bytes(v_tamper))
        _expect_err(lambda: vg.verify_disk_artifacts(v_live, vp, rp, True), "CHECK_VERDICT_MISMATCH")
        # Strict static-mode tamper controls (P1-3):
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_FIELD_MISMATCH")

        v_extra_key = dict(v_live, rogue_field=1)
        vp.write_bytes(vg.canonical_json_bytes(v_extra_key))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_KEYS_MISMATCH")

        v_bad_sha = dict(v_live, source_sha256=dict(v_live["source_sha256"], **{"oracle.py": "0" * 64}))
        vp.write_bytes(vg.canonical_json_bytes(v_bad_sha))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_FIELD_MISMATCH")

        v_bad_lean_cnt = dict(v_live, lean_verification=dict(v_live["lean_verification"], theorem_count=10))
        vp.write_bytes(vg.canonical_json_bytes(v_bad_lean_cnt))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_LEAN_MISMATCH")

        v_bad_lean_type = dict(v_live, lean_verification="not_a_dict")
        vp.write_bytes(vg.canonical_json_bytes(v_bad_lean_type))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_LEAN_MISMATCH")

        v_bad_mode = dict(v_live, lean_verification=dict(v_live["lean_verification"], axiom_verification_mode="bogus"))
        vp.write_bytes(vg.canonical_json_bytes(v_bad_mode))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_LEAN_MODE")

        v_bad_scope = dict(v_live, gate_verification_scope={"in_script": ["KG-2"], "external_cli_gates_required": []})
        vp.write_bytes(vg.canonical_json_bytes(v_bad_scope))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_SCOPE_MISMATCH")

        v_bad_kg = dict(v_live, kill_gates=dict(v_live["kill_gates"], **{"KG-4_calibrated_cpu_bench": False}))
        vp.write_bytes(vg.canonical_json_bytes(v_bad_kg))
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_STATIC_KG_MISMATCH")

        # Tampered report text triggers CHECK_REPORT_MISMATCH in BOTH live and static modes
        vp.write_bytes(vg.canonical_json_bytes(v_live))
        rp.write_text(r_live + "tamper\n", encoding="utf-8")
        _expect_err(lambda: vg.verify_disk_artifacts(v_live, vp, rp, True), "CHECK_REPORT_MISMATCH")
        _expect_err(lambda: vg.verify_disk_artifacts(v_stat, vp, rp, False), "CHECK_REPORT_MISMATCH")
        _record_control(controls, "R5-18_disk_artifacts_live_and_static_parity")

    # R5-19: bench_gauge.py lattice CVP (_cvp_d16, _cvp_bw16_int) & _safe_dstar controls (P2-11)
    rng = np.random.default_rng(202699)
    u_test = rng.normal(0.0, 2.5, size=(12, 16))
    # Include a deterministic odd-sum near-integer vector to force parity flip branch
    u_test[0] = np.array([1.4, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    z_d16 = bg._cvp_d16(u_test)
    _check(z_d16.shape == u_test.shape, "D16 shape mismatch")
    _check(bool(np.all(z_d16 == np.rint(z_d16))), "D16 output must be integer")
    _check(bool(np.all((np.sum(z_d16.astype(np.int64), axis=-1) & 1) == 0)), "D16 even-sum parity violated")
    # For u_test[0] = (1.4, 0, ..., 0), closest D16 point is (2, 0, ..., 0) (dist^2 = 0.36 vs 1.96)
    _check(float(z_d16[0, 0]) == 2.0 and float(np.sum(np.abs(z_d16[0, 1:]))) == 0.0, "D16 optimality failed")

    bw_pts = bg._cvp_bw16_int(u_test)
    _check(bw_pts.shape == u_test.shape, "BW16 shape mismatch")
    _check(bool(np.all(bw_pts == np.rint(bw_pts))), "BW16 output must be integer")
    for row in bw_pts.astype(np.int64):
        c_bits = (row & 1).tolist()
        mask = 0
        for pos, val in enumerate(c_bits):
            if val:
                mask |= 1 << pos
        _check(mask in bg.RM14_MASKS, "BW16 codeword not in RM(1,4)")
        half_rem = (row - np.array(c_bits, dtype=np.int64)) // 2
        _check(int(np.sum(half_rem)) % 2 == 0, "BW16 remainder not in 2 D16")
    # Idempotence on exact BW16 points and recovery under small perturbation
    bw_idemp = bg._cvp_bw16_int(bw_pts)
    _check(float(np.max(np.abs(bw_idemp - bw_pts))) == 0.0, "BW16 CVP must be idempotent")
    bw_pert = bg._cvp_bw16_int(bw_pts + 0.15)
    _check(float(np.max(np.abs(bw_pert - bw_pts))) == 0.0, "BW16 CVP must recover small perturbation")

    # _safe_dstar exact formula, unit geometric mean, and zero-floor stability
    d_exact = bg._safe_dstar(np.array([16.0, 1.0]), np.array([1.0, 16.0]))
    _check(abs(float(d_exact[0]) - 2.0) <= 1e-12 and abs(float(d_exact[1]) - 0.5) <= 1e-12, "_safe_dstar formula")
    _check(abs(math.prod(float(x) for x in d_exact) - 1.0) <= 1e-12, "_safe_dstar unit gmean")
    d_zero = bg._safe_dstar(np.array([0.0, 4.0, 1e-20]), np.array([0.0, 1.0, 9.0]))
    _check(bool(np.all(np.isfinite(d_zero)) and np.all(d_zero > 0.0)), "_safe_dstar floor stability")
    _record_control(controls, "R5-19_bench_lattice_cvp_and_dstar")

    # R5-20: bench_gauge.py pre-folding, exact pre-quant equivalence, runtime-op count, & wrong-inv falsification
    x_tiny = bg.make_token_batch(bg.PREREG_SEEDS[0], 99, 2)
    for reg in ("no_qk_norm", "qk_norm_pair_uniform"):
        blk0 = bg.make_synthetic_proxy_block(bg.PREREG_SEEDS[0], reg)
        y_ref, l_ref, st_ref = bg.forward_block(blk0, x_tiny)
        _check(st_ref["runtime_extra_ops"] == 0, "base block runtime_extra_ops != 0")
        for arm in ("Id", "QuaRot_R2_O", "Diag_only", "Full_Free_GL", "Online_U64_Ref"):
            ablk = bg.build_arm_block(blk0, x_tiny, arm)
            y_a, l_a, st_a = bg.forward_block(ablk, x_tiny)
            diff = max(float(np.max(np.abs(y_ref - y_a))), float(np.max(np.abs(l_ref - l_a))))
            _check(diff <= 1e-12, f"pre-folding equiv failed on {reg}/{arm}: {diff:.3e}")
            expected_ops = 1 if arm == "Online_U64_Ref" else 0
            _check(st_a["runtime_extra_ops"] == expected_ops, f"runtime_extra_ops mismatch on {reg}/{arm}")
        # Wrong-inverse falsification control: omit W_O inverse on Full_Free_GL -> large error > 1e-2
        bad_blk = bg.build_arm_block(blk0, x_tiny, "Full_Free_GL")
        bad_blk["W_O"] = blk0["W_O"].copy()
        y_bad, _, _ = bg.forward_block(bad_blk, x_tiny)
        _check(float(np.max(np.abs(y_ref - y_bad))) > 1e-2, "wrong-inverse falsification must fail > 1e-2")
    _record_control(controls, "R5-20_bench_prefolding_and_wrong_inv")

    return {
        "schema": "transformer_gauge_r5_tests.v1",
        "r5_controls_passed": len(controls),
        "r5_control_ids": controls,
        "oracle_ast_pure": True,
        "lean_static_theorem_count": st_lean["theorem_count"],
        "overall_pass": True,
    }


def main(argv: Sequence[str] | None = None) -> int:
    _ = argv
    res = run_all_tests()
    sys.stdout.write(vg.canonical_json_bytes(res).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
