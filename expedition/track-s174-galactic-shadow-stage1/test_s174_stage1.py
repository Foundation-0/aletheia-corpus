#!/usr/bin/env python3
"""Track S174 (EXP-Q60) R5 Adversarial & Boundary Verification Suite.

Zero bare asserts, zero floats, zero unseeded RNG, 100% deterministic under -I -B / -I -O -B / -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile


_THIS_DIR = Path(__file__).resolve().parent


def _load_stage1_module():
    mod_path = _THIS_DIR / "s174_galactic_stage1.py"
    spec = importlib.util.spec_from_file_location("s174_galactic_stage1", mod_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["s174_galactic_stage1"] = mod
    spec.loader.exec_module(mod)
    return mod


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def expect_gate_error(fn, expected_code: str | None = None) -> None:
    try:
        fn()
    except Exception as exc:
        code = getattr(exc, "code", None)
        check(code is not None, f"expected Stage1GateError, got {type(exc).__name__}: {exc}")
        if expected_code is not None:
            check(code == expected_code, f"expected code {expected_code}, got {code}")
        return
    raise RuntimeError(f"TEST_FAIL: expected Stage1GateError ({expected_code}) but call succeeded")


def main() -> int:
    m = _load_stage1_module()

    # 1. Strict type & rational validation boundaries (R1-R3)
    check(m.require_strict_int(1, "x", min_value=1) == 1, "min_value boundary 1==1")
    expect_gate_error(lambda: m.require_strict_int(True, "x"), "STRICT_INT_REQUIRED")
    expect_gate_error(lambda: m.require_strict_int(1.0, "x"), "STRICT_INT_REQUIRED")
    expect_gate_error(lambda: m.require_strict_int(0, "x", min_value=1), "INT_OUT_OF_RANGE")

    check(m.require_fraction("3/4", "f", positive=True) == Fraction(3, 4), "fraction string")
    check(m.require_fraction(Fraction(0, 1), "f", non_negative=True) == Fraction(0, 1), "fraction 0 non_negative")
    expect_gate_error(lambda: m.require_fraction(True, "f"), "BOOL_FORBIDDEN")
    expect_gate_error(lambda: m.require_fraction(0.5, "f"), "FLOAT_FORBIDDEN")
    expect_gate_error(lambda: m.require_fraction("", "f"), "FLOAT_TEXT_FORBIDDEN")
    expect_gate_error(lambda: m.require_fraction("1.5", "f"), "FLOAT_TEXT_FORBIDDEN")
    expect_gate_error(lambda: m.require_fraction("1e3", "f"), "FLOAT_TEXT_FORBIDDEN")
    expect_gate_error(lambda: m.require_fraction("1/0", "f"), "BAD_FRACTION_STRING")
    expect_gate_error(lambda: m.require_fraction([1], "f"), "BAD_FRACTION_TYPE")
    expect_gate_error(lambda: m.require_fraction(0, "f", positive=True), "FRACTION_NOT_POSITIVE")
    expect_gate_error(lambda: m.require_fraction(-1, "f", non_negative=True), "FRACTION_NEGATIVE")

    # 2. Strict JSON & file I/O guards
    expect_gate_error(lambda: m.loads_strict_no_float_json(b'{"a": 1.5}'), "JSON_FLOAT_FORBIDDEN")
    expect_gate_error(lambda: m.loads_strict_no_float_json(b'{"a": NaN}'), "JSON_CONST_FORBIDDEN")
    expect_gate_error(lambda: m.loads_strict_no_float_json(b'{"a": 1, "a": 2}'), "JSON_DUP_KEY")
    expect_gate_error(lambda: m.read_regular_nofollow(_THIS_DIR / "does_not_exist.json"), "UNREADABLE_FILE")
    expect_gate_error(lambda: m.read_regular_nofollow(_THIS_DIR), "NON_REGULAR_FILE")

    with tempfile.TemporaryDirectory() as td:
        p_big = Path(td) / "big.txt"
        m.atomic_write_lf(p_big, "a\r\nb\r\n")
        raw = m.read_regular_nofollow(p_big, max_bytes=4)
        check(raw == b"a\nb\n", "LF normalization check at exact st_size == max_bytes")
        expect_gate_error(lambda: m.read_regular_nofollow(p_big, max_bytes=3), "FILE_TOO_LARGE")
        try:
            m.atomic_write_lf(Path(td), "should_fail")
        except OSError:
            pass
        else:
            raise RuntimeError("TEST_FAIL: atomic_write_lf on directory path must raise OSError")

    # 3. Horizon comparisons (exact_int vs pow2_bound, boundary ties)
    h1 = m.validate_horizon_bound({"kind": "exact_int", "value_int": 8})
    h2 = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "3", "tower_height": 1})
    check(h1["value_int"] == 8 and h2["value_int"] == 8, "exact_int/pow2 equivalence")
    check(not m.compare_horizon_gt(h1, h2), "8 > 8 must be False")
    check(m.compare_horizon_gt(m.validate_horizon_bound(9), h1), "9 > 8 must be True")
    h_big = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "5000", "tower_height": 2})
    h_tower3 = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "6000", "tower_height": 3})
    check(m.compare_horizon_gt(h_tower3, h_big), "tower 3 > tower 2")
    check(not m.compare_horizon_gt(h_big, h_tower3), "tower 2 > tower 3 False")
    check(m.compare_horizon_gt(h_big, h1), "pow2_5000 > 8")
    check(not m.compare_horizon_gt(h1, h_big), "8 > pow2_5000 False")
    h_big2 = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "5001", "tower_height": 2})
    check(m.compare_horizon_gt(h_big2, h_big), "pow2_5001 > pow2_5000")
    # Overlap boundary: exact_int non-pow2 (9 -> log2 in [3,4)) vs pow2_bound(3 -> 8) and pow2_bound(4 -> 16)
    h_pow3 = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "3", "tower_height": 2})
    h_pow4 = m.validate_horizon_bound({"kind": "pow2_bound", "log2_exp": "4", "tower_height": 2})
    h_9 = m.validate_horizon_bound(9)
    check(m.compare_horizon_gt(h_9, h_pow3), "9 > 2^3")
    check(not m.compare_horizon_gt(h_9, h_pow4), "9 > 2^4 is False")
    check(not m.compare_horizon_gt(h_pow3, h_9), "2^3 > 9 is False")
    check(m.compare_horizon_gt(h_pow4, h_9), "2^4 > 9")
    expect_gate_error(lambda: m.validate_horizon_bound({"kind": "bad"}), "UNKNOWN_HORIZON_KIND")

    # 4. Cost model validation & power/polylog/affine exact edges
    expect_gate_error(lambda: m.validate_cost_spec("not_dict", "c"), "BAD_COST_SPEC")
    expect_gate_error(lambda: m.validate_cost_spec({"kind": "unknown"}, "c"), "BAD_COST_KIND")

    # Power ratio < 1, == 1, > 1, equal exponents, inverted exponents
    r_lt = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "1/2", "exponent": "1"},
        {"kind": "power", "coeff": "1", "exponent": "2"},
        1,
    )
    check(r_lt["status"] == "TERRESTRIAL_CROSSOVER" and r_lt["n_star"]["value_int_str"] == "1", "ratio < 1 -> N*=1")

    r_eq_ratio = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "1", "exponent": "1"},
        {"kind": "power", "coeff": "1", "exponent": "2"},
        1,
    )
    check(r_eq_ratio["status"] == "GALACTIC_SHADOW" and r_eq_ratio["n_star"]["value_int_str"] == "2", "ratio == 1 -> N*=2")

    r_same_exp_win = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "1", "exponent": "2"},
        {"kind": "power", "coeff": "2", "exponent": "2"},
        1,
    )
    check(r_same_exp_win["status"] == "TERRESTRIAL_CROSSOVER" and r_same_exp_win["n_star"]["value_int_str"] == "1", "same exp c_a<c_b -> N*=1")

    r_same_exp_tie = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "2", "exponent": "2"},
        {"kind": "power", "coeff": "2", "exponent": "2"},
        10,
    )
    check(r_same_exp_tie["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "same exp tie -> NO_ASYMPTOTIC_ADVANTAGE")

    # _eval_power_ratio_lt direct boundaries (delta < 0, == 0, > 0)
    check(m._eval_power_ratio_lt(Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(1, 1), 2), "delta<0 true at n=2")
    check(not m._eval_power_ratio_lt(Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(1, 1), 4), "delta<0 tie false at n=4")
    check(m._eval_power_ratio_lt(Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 1), 5), "delta==0 true")
    check(m._eval_power_ratio_lt(Fraction(2, 1), Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), 3), "delta>0 true at n=3")
    check(not m._eval_power_ratio_lt(Fraction(2, 1), Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), 2), "delta>0 tie false at n=2")

    # Large pow2-ratio bracket (> MAX_EXACT_INT_EXP) + exact est_exp_ub == MAX_EXACT_INT_EXP boundary
    r_pow2_gt = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "2", "exponent": "1"},
        {"kind": "power", "coeff": "1", "exponent": "5001/5000"},
        10,
    )
    check(
        r_pow2_gt["status"] == "GALACTIC_SHADOW" and r_pow2_gt["n_star"]["log2_upper_q"] == "5120001/1024",
        "exact pow2 > MAX_EXACT_INT_EXP bracket",
    )
    r_est_eq = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "3", "exponent": "1"},
        {"kind": "power", "coeff": "1", "exponent": "32781/32768"},
        10,
    )
    check(r_est_eq["status"] == "GALACTIC_SHADOW" and r_est_eq["n_star"]["value_int_str"] is not None, "exact est_exp_ub == 4096 boundary")

    # Large non-pow2 power ratio bracket (> MAX_EXACT_INT_EXP)
    r_huge_nonpow2 = m.detect_galactic_shadow(
        {"kind": "power", "coeff": "3", "exponent": "1"},
        {"kind": "power", "coeff": "1", "exponent": "10001/10000"},
        10,
    )
    check(r_huge_nonpow2["status"] == "GALACTIC_SHADOW" and r_huge_nonpow2["n_star"]["value_int_str"] is None, "huge non-pow2 bracket")

    # Direct _eval_polylog_dyadic_lt domain boundary (m + offset < 1)
    expect_gate_error(
        lambda: m._eval_polylog_dyadic_lt(
            {"coeff": Fraction(1), "log_exponent": Fraction(1), "log_offset": 0},
            {"coeff": Fraction(1), "log_exponent": Fraction(1), "log_offset": 0},
            0,
        ),
        "POLYLOG_DOMAIN",
    )

    # Polylog dyadic edges: na > nb, na==nb & ba>=bb, na < nb
    r_pl_nondom1 = m.detect_galactic_shadow(
        {"kind": "polylog_dyadic", "coeff": "1", "n_exponent": "2", "log_exponent": "1", "log_offset": 0},
        {"kind": "polylog_dyadic", "coeff": "1", "n_exponent": "1", "log_exponent": "2", "log_offset": 0},
        16,
    )
    check(r_pl_nondom1["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "polylog na > nb")
    r_pl_nondom2 = m.detect_galactic_shadow(
        {"kind": "polylog_dyadic", "coeff": "1", "n_exponent": "1", "log_exponent": "2", "log_offset": 0},
        {"kind": "polylog_dyadic", "coeff": "10", "n_exponent": "1", "log_exponent": "1", "log_offset": 0},
        16,
    )
    check(r_pl_nondom2["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "polylog ba >= bb")
    r_pl_n_gap = m.detect_galactic_shadow(
        {"kind": "polylog_dyadic", "coeff": "16", "n_exponent": "1", "log_exponent": "1", "log_offset": 0},
        {"kind": "polylog_dyadic", "coeff": "1", "n_exponent": "2", "log_exponent": "1", "log_offset": 0},
        32,
    )
    check(r_pl_n_gap["status"] == "TERRESTRIAL_CROSSOVER" and r_pl_n_gap["n_star"]["log2_lower_q"] == "5/1", "polylog na<nb N*=32==N_phys")

    # Affine edges: qa>qb, sa>sb, equal quad/slope (fa<fb vs fa>=fb)
    r_af_nd1 = m.detect_galactic_shadow(
        {"kind": "affine_linear", "fixed": "0", "slope": "1", "quad": "2"},
        {"kind": "affine_linear", "fixed": "10", "slope": "10", "quad": "1"},
        10,
    )
    check(r_af_nd1["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "affine qa > qb")
    r_af_nd2 = m.detect_galactic_shadow(
        {"kind": "affine_linear", "fixed": "0", "slope": "5", "quad": "0"},
        {"kind": "affine_linear", "fixed": "10", "slope": "2", "quad": "0"},
        10,
    )
    check(r_af_nd2["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "affine sa > sb")
    r_af_eq_win = m.detect_galactic_shadow(
        {"kind": "affine_linear", "fixed": "1", "slope": "2", "quad": "0"},
        {"kind": "affine_linear", "fixed": "2", "slope": "2", "quad": "0"},
        1,
    )
    check(r_af_eq_win["status"] == "TERRESTRIAL_CROSSOVER", "affine fa < fb")
    r_af_eq_tie = m.detect_galactic_shadow(
        {"kind": "affine_linear", "fixed": "2", "slope": "2", "quad": "0"},
        {"kind": "affine_linear", "fixed": "2", "slope": "2", "quad": "0"},
        10,
    )
    check(r_af_eq_tie["status"] == "NO_ASYMPTOTIC_ADVANTAGE", "affine fa >= fb")

    # Incompatible models
    expect_gate_error(
        lambda: m.detect_galactic_shadow(
            {"kind": "power", "coeff": "1", "exponent": "1"},
            {"kind": "affine_linear", "fixed": "0", "slope": "1", "quad": "0"},
            10,
        ),
        "INCOMPATIBLE_COST_MODELS",
    )
    expect_gate_error(
        lambda: m.detect_galactic_shadow(
            {"kind": "tower_cutoff", "valid_from_log2_exp": "100", "tower_height": 2},
            {"kind": "affine_linear", "fixed": "0", "slope": "1", "quad": "0"},
            10,
        ),
        "TOWER_INCOMPATIBLE",
    )

    # 5. Dark-mode shadow & Schur pushforward checks (singular vs full-rank vs zero M_BB, negative boundaries)
    sh_zero = m.dark_mode_shadow_and_schur_exact(
        [[Fraction(4), Fraction(1)], [Fraction(1), Fraction(0)]], (1,)
    )
    check(sh_zero["dim_dark"] == 1 and sh_zero["r_cross"] == 1 and sh_zero["schur_q"] == [["4/1"]], "zero M_BB")
    sh_full = m.dark_mode_shadow_and_schur_exact(
        [[Fraction(5), Fraction(2)], [Fraction(2), Fraction(2)]], (1,)
    )
    check(sh_full["dim_dark"] == 0 and sh_full["r_cross"] == 0 and sh_full["schur_q"] == [["3/1"]], "full-rank M_BB")
    sh_idx0 = m.dark_mode_shadow_and_schur_exact(
        [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(5)]], (0,)
    )
    check(sh_idx0["dim_dark"] == 0 and sh_idx0["schur_q"] == [["9/2"]], "elim idx 0 boundary")
    expect_gate_error(lambda: m._qinv_sym([[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]), "SINGULAR_SUBMATRIX")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1)]], (0,)), "SMALL_MATRIX")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1), Fraction(0)], [Fraction(0)]], (1,)), "NON_SQUARE_MATRIX")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1), Fraction(2)], [Fraction(0), Fraction(1)]], (1,)), "SHADOW_NOT_SYM")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]], (0, 1)), "BAD_ELIM_SET")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]], (-1,)), "SHADOW_OOB")
    expect_gate_error(lambda: m.dark_mode_shadow_and_schur_exact([[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]], (3,)), "SHADOW_OOB")
    expect_gate_error(
        lambda: m.run_lipton_demillo_sayward_coupling("def gate_kernel(*a):\n    return 'WRONG'\n"),
        "LDS_BASELINE_FAIL",
    )

    # 6. Full Stage-1 verdict check (both EXP-Q60a and EXP-Q60b must PROMOTE_TO_STAGE2)
    verdict_doc, _ = m.build_stage1_verdict_and_report(_THIS_DIR)
    check(verdict_doc["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", f"unexpected overall verdict: {verdict_doc['overall_stage1_verdict']}")
    check(verdict_doc["exp_q60a"]["kg_a1_passed"] is True, "KG-A1 failed")
    check(verdict_doc["exp_q60b"]["kg_b1_passed"] is True, "KG-B1 failed")
    check(m.main(["--check", "--track-dir", str(_THIS_DIR)]) == 0, "CLI --check failed")

    # Bad prereg_id must fail closed
    with tempfile.TemporaryDirectory() as td_pr:
        tp = Path(td_pr)
        m.atomic_write_lf(tp / "PREREG_W22_GALACTIC_SHADOW.json", json.dumps({"prereg_id": "WRONG"}))
        expect_gate_error(lambda: m.build_stage1_verdict_and_report(tp), "BAD_PREREG_ID")

    # Verify PREREG SHA matches
    prereg_sha = m.sha256_bytes(m.read_regular_nofollow(_THIS_DIR / "PREREG_W22_GALACTIC_SHADOW.json"))
    check(verdict_doc["prereg_sha256"] == prereg_sha, "prereg sha mismatch")

    sys.stdout.write(json.dumps({"passed": True, "checks": "ALL_STAGE1_R5_CHECKS_PASSED", "prereg_sha256": prereg_sha}, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
