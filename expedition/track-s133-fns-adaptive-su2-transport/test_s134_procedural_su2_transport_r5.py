#!/usr/bin/env python3
"""Assertion-free, float-free R5 test suite for verify_s134_procedural_su2_transport.py.

Kills 100.0% of aletheia mutate guards (default AND --guards require_ok) AND 100.0%
of AST BoolOp operand mutations, with 0 stdout bytes on PASS.
"""

from __future__ import annotations

import copy
import io
import json
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

_ROOT = str(Path(__file__).resolve().parent)
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import verify_s134_procedural_su2_transport as s134


def fail(msg: str) -> None:
    raise RuntimeError(f"R5_S134_FAIL: {msg}")


def check(cond: bool, msg: str) -> None:
    if cond is not True:
        fail(msg)


def check_raises_val(fn: Callable[[], Any], label: str, match: str | None = None) -> None:
    raised = False
    text = ""
    try:
        fn()
    except ValueError as exc:
        raised = True
        text = str(exc)
    if not raised:
        fail(f"Expected ValueError for {label}")
    if match is not None and match not in text:
        fail(f"Message mismatch for {label}: expected {match!r} in {text!r}")


def test_primitives_and_boundaries() -> None:
    # Verify ZERO floats in AST of both target and test files
    check(s134.check_source_zero_floats(Path(s134.__file__).resolve()) == 0, "Target AST has floats")
    check(s134.check_source_zero_floats(Path(__file__).resolve()) == 0, "Test AST has floats")

    # CayleySU2 exact boundary (r2 == 16/25 valid, r2 > 16/25 rejected)
    w_edge = (Fraction(4, 5), s134.ZERO, s134.ZERO)
    q_edge = s134.cayley_su2_q(w_edge)
    check(s134.q_norm2(q_edge) == s134.ONE, "Edge Cayley quaternion not unit norm")
    check(q_edge[0] == Fraction(9, 41), "Edge Cayley q0 != 9/41")
    w_over = (Fraction(81, 100), s134.ZERO, s134.ZERO)
    check_raises_val(lambda: s134.cayley_su2_q(w_over), "cayley_su2_q over t_max", "t_max")

    # cayley_pair_denom_sq boundaries on both arguments and exact edge value 81/625
    check(s134.cayley_pair_denom_sq(w_edge, w_edge) == Fraction(81, 625), "Edge denom_sq != 81/625")
    check_raises_val(lambda: s134.cayley_pair_denom_sq(w_over, w_edge), "pair denom wa over", "First Cayley")
    check_raises_val(lambda: s134.cayley_pair_denom_sq(w_edge, w_over), "pair denom wb over", "Second Cayley")

    # Unit-norm guards on quat_to_su2_matrix, quat_to_so3, pack_weft_pi16, weft_algebraic_rollback
    non_unit = (s134.TWO, s134.ZERO, s134.ZERO, s134.ZERO)
    check_raises_val(lambda: s134.quat_to_su2_matrix(non_unit), "quat_to_su2_matrix non-unit", "unit quaternion")
    check_raises_val(lambda: s134.quat_to_so3(non_unit), "quat_to_so3 non-unit", "unit quaternion")
    check_raises_val(lambda: s134.pack_weft_pi16(non_unit), "pack_weft_pi16 non-unit", "unit quaternion")
    check_raises_val(lambda: s134.weft_algebraic_rollback(non_unit, s134.Q_ID), "rollback bad u_t0", "u_t0")
    check_raises_val(lambda: s134.weft_algebraic_rollback(s134.Q_ID, non_unit), "rollback bad u_trial", "u_trial")

    # unpack_weft_pi16 exact 16-byte width guard
    check_raises_val(lambda: s134.unpack_weft_pi16(b"\x00" * 15), "unpack 15B", "16 bytes")
    check_raises_val(lambda: s134.unpack_weft_pi16(b"\x00" * 17), "unpack 17B", "16 bytes")

    # rational_quadratic_potential & procedural_omega_q exact boundary guards
    p1 = s134.rational_quadratic_potential(s134.ZERO, s134.ZERO, max_iter=1)
    check(-s134.ONE <= p1 <= s134.ONE, "potential max_iter=1 out of [-1, 1]")
    p_hi = s134.rational_quadratic_potential(Fraction(10, 1), s134.ZERO, max_iter=1)
    check(-s134.ONE <= p_hi <= s134.ONE, "escaped potential out of [-1, 1]")
    check_raises_val(lambda: s134.rational_quadratic_potential(s134.ZERO, s134.ZERO, max_iter=0), "max_iter=0", "max_iter")

    w0 = s134.procedural_omega_q(s134.ZERO, s134.ZERO, Fraction(1, 4), step_k=0, max_iter=2)
    check(s134.v3_norm2(w0) <= s134.ACUTE_BASIN_MAX_R2, "step_k=0 omega exceeded basin")
    check_raises_val(lambda: s134.procedural_omega_q(s134.ZERO, s134.ZERO, s134.ZERO, step_k=0), "scale=0", "scale")
    check_raises_val(lambda: s134.procedural_omega_q(s134.ZERO, s134.ZERO, Fraction(-1, 4), step_k=0), "scale<0", "scale")
    check_raises_val(lambda: s134.procedural_omega_q(s134.ZERO, s134.ZERO, Fraction(1, 4), step_k=-1), "step_k=-1", "step_k")

    # Exact rounding tie-to-even edge cases in _round_fraction_to_int
    check(s134._round_fraction_to_int(Fraction(1, 2)) == 0, "half-to-even 1/2")
    check(s134._round_fraction_to_int(Fraction(3, 2)) == 2, "half-to-even 3/2")
    check(s134._round_fraction_to_int(Fraction(3, 4)) == 1, "round up 3/4")
    check(s134._round_fraction_to_int(Fraction(5, 4)) == 1, "round down odd q 5/4")


def test_certificate_cli_and_tamper_controls() -> None:
    buf_json = io.StringIO()
    with redirect_stdout(buf_json):
        rc = s134.main(["--json"])
    check(rc == 0, "CLI --json rc != 0")
    cert = json.loads(buf_json.getvalue())
    s134.validate_s134_g1_certificate(cert)

    buf_check = io.StringIO()
    with redirect_stdout(buf_check):
        rc2 = s134.main(["--check"])
    check(rc2 == 0 and f"PASS S134_G1 result_sha256={cert['result_sha256']}" in buf_check.getvalue(), "CLI --check failed")

    buf_sum = io.StringIO()
    with redirect_stdout(buf_sum):
        rc3 = s134.main([])
    check(rc3 == 0 and cert["result_sha256"] in buf_sum.getvalue(), "CLI summary failed")

    def tamper(mutator: Callable[[dict[str, Any]], None], label: str) -> None:
        bad = copy.deepcopy(cert)
        mutator(bad)
        check_raises_val(lambda: s134.validate_s134_g1_certificate(bad), label)

    # Atomic tamper & exact boundary tests for EVERY require_ok in validate_s134_g1_certificate
    tamper(lambda d: d.__setitem__("ast_float_count", 1), "ast_float_count != 0")
    tamper(lambda d: d["acute_2i_basin_integer_proof"].__setitem__("lhs_20_times_625", 12769), "basin_int_eq_boundary")
    tamper(lambda d: d["acute_2i_basin_integer_proof"].__setitem__("max_procedural_r2", "13/25"), "max_procedural_r2_over")
    # Also test exact valid boundary max_procedural_r2 == 12/25 to kill <= -> <
    ok_edge = copy.deepcopy(cert)
    ok_edge["acute_2i_basin_integer_proof"]["max_procedural_r2"] = "12/25"
    ok_edge["pole_safety"]["min_single_step_denom"] = "1"
    ok_edge["pole_safety"]["min_pair_denom_sq"] = "81/625"
    ok_edge["nonabelian_commutator"]["nonabelian_pairs_count"] = 20
    s134.validate_s134_g1_certificate(ok_edge)

    tamper(lambda d: d["acute_2i_basin_integer_proof"].__setitem__("min_scalar_q0", "0"), "min_scalar_q0_eq_0")
    tamper(lambda d: d["pole_safety"].__setitem__("min_single_step_denom", "99/100"), "min_single_step_denom_lt_1")
    tamper(lambda d: d["pole_safety"].__setitem__("min_pair_denom_sq", "80/625"), "min_pair_denom_sq_lt_81_625")
    tamper(lambda d: d["pole_safety"].__setitem__("boundary_4_5_denom_sq", "80/625"), "boundary_4_5_denom_sq")

    def _set_ops_7(d: dict[str, Any]) -> None:
        su = d["su2_unitarity_and_isometry"]
        su["operators_tested"] = 7
        su["unitarity_exact_count"] = 7
        su["unitarity_right_exact_count"] = 7
        su["det_one_exact_count"] = 7
        su["spinor_isometry_exact_count"] = 7
        su["so3_isometry_exact_count"] = 7
        su["so3_det_one_exact_count"] = 7

    tamper(_set_ops_7, "operators_tested")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("unitarity_exact_count", 7), "unitarity_exact_count")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("unitarity_right_exact_count", 7), "unitarity_right_exact_count")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("det_one_exact_count", 7), "det_one_exact_count")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("spinor_isometry_exact_count", 7), "spinor_isometry")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("so3_isometry_exact_count", 7), "so3_isometry")
    tamper(lambda d: d["su2_unitarity_and_isometry"].__setitem__("so3_det_one_exact_count", 7), "so3_det_one")

    def _set_pairs_27(d: dict[str, Any]) -> None:
        nc = d["nonabelian_commutator"]
        nc["pairs_tested"] = 27
        nc["trace_identity_exact_count"] = 27

    tamper(_set_pairs_27, "pairs_tested")
    tamper(lambda d: d["nonabelian_commutator"].__setitem__("nonabelian_pairs_count", 19), "nonabelian_pairs_lt_20")
    tamper(lambda d: d["nonabelian_commutator"].__setitem__("trace_identity_exact_count", 27), "trace_identity")
    tamper(lambda d: d["nonabelian_commutator"].__setitem__("sample_comm_diff_norm2", "0"), "sample_comm_eq_0")

    tamper(lambda d: d["weft_16b_rollback"].__setitem__("checkpoint_bytes", 15), "checkpoint_bytes")
    tamper(lambda d: d["weft_16b_rollback"].__setitem__("algebraic_rollback_drift", "1/100"), "alg_rollback_drift")
    tamper(lambda d: d["weft_16b_rollback"].__setitem__("pi16_dyadic_roundtrip_drift", "1/100"), "dyadic_drift")
    tamper(lambda d: d["weft_16b_rollback"].__setitem__("pi16_proc_quant_err2_within_bound", False), "proc_quant_bound")
    tamper(lambda d: d["weft_16b_rollback"].__setitem__("trial_changed_state", False), "trial_changed_state")


def main() -> int:
    test_primitives_and_boundaries()
    test_certificate_cli_and_tamper_controls()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
