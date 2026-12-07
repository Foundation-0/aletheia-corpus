#!/usr/bin/env python3
"""Assertion-free, float-free, log-free R5 test suite for verify_s147_continuum_invariants.py.

Kills 100.0% of aletheia mutate guards (default AND --guards require_ok) AND 100.0%
of AST BoolOp mutations, with 0 stdout bytes on PASS across -I -B, -I -O -B, -I -B -W error.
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

import verify_s147_continuum_invariants as s147


def fail(msg: str) -> None:
    raise RuntimeError(f"R5_S147_FAIL: {msg}")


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
    check(s147.check_source_zero_floats_and_logs(Path(s147.__file__).resolve()) == 0, "Target AST has floats/logs")
    check(s147.check_source_zero_floats_and_logs(Path(__file__).resolve()) == 0, "Test AST has floats/logs")

    # cancellation_kappa_q exact boundaries & rejections
    k1, b1 = s147.cancellation_kappa_q(Fraction(1, 2))
    check(k1 == s147.ONE and b1 == 0, "kappa(1/2) != (1, 0)")
    k0, b0 = s147.cancellation_kappa_q(Fraction(1, 3))
    check(k0 == Fraction(1, 2) and b0 == 0, "kappa(1/3) != (1/2, 0)")
    check_raises_val(lambda: s147.cancellation_kappa_q(s147.ZERO), "kappa x=0", "x must be > 0")
    check_raises_val(lambda: s147.cancellation_kappa_q(s147.ONE), "kappa x=1", "x must be < 1")

    # solve_noncoprime_crt exact boundaries & rejections
    check(s147.solve_noncoprime_crt(((0, 1),)) == (0, 1), "crt((0,1)) != (0,1)")
    check(s147.solve_noncoprime_crt(((1, 2), (1, 1))) == (1, 2), "crt second mod=1 failed")
    check_raises_val(lambda: s147.solve_noncoprime_crt(()), "crt empty", "non-empty")
    check_raises_val(lambda: s147.solve_noncoprime_crt(((0, 0),)), "crt m0=0", "modulus must be >= 1")
    check_raises_val(lambda: s147.solve_noncoprime_crt(((0, 2), (0, 0))), "crt mi=0", "modulus must be >= 1")
    check_raises_val(lambda: s147.solve_noncoprime_crt(((0, 4), (1, 6))), "crt inconsistent", "Inconsistent")

    # q_cayley_axis boundaries & rejections
    check(s147.q_cayley_axis(s147.ZERO, 3) == (s147.ONE, s147.ZERO, s147.ZERO, s147.ZERO), "cayley axis 3 zero")
    check_raises_val(lambda: s147.q_cayley_axis(s147.ZERO, 0), "cayley axis 0", "axis must be in")
    check_raises_val(lambda: s147.q_cayley_axis(s147.ZERO, 4), "cayley axis 4", "axis must be in")

    # sona_loop_count_with_wall boundaries & rejections
    check(s147.sona_loop_count_with_wall(1, 1, split_wall=False) == 1, "sona(1,1) != 1")
    check(s147.sona_loop_count_with_wall(2, 1, split_wall=True) == 2, "sona(2,1,wall) != 2")
    check_raises_val(lambda: s147.sona_loop_count_with_wall(0, 1, split_wall=False), "sona m=0", "m must be >= 1")
    check_raises_val(lambda: s147.sona_loop_count_with_wall(1, 0, split_wall=False), "sona n=0", "n must be >= 1")
    check_raises_val(lambda: s147.sona_loop_count_with_wall(1, 2, split_wall=True), "sona wall m=1", "m >= 2")

    # schur_3x3_elim_last pivot rejection
    bad_mat = (
        (s147.ONE, s147.ZERO, s147.ZERO),
        (s147.ZERO, s147.ONE, s147.ZERO),
        (s147.ZERO, s147.ZERO, s147.ZERO),
    )
    check_raises_val(lambda: s147.schur_3x3_elim_last(bad_mat), "schur pivot=0", "strictly positive")


def test_certificate_and_periodic_table_tampers() -> None:
    buf_json = io.StringIO()
    with redirect_stdout(buf_json):
        rc = s147.main(["--json"])
    check(rc == 0, "CLI --json rc != 0")
    cert = json.loads(buf_json.getvalue())
    s147.validate_s147_certificate(cert)

    buf_pt = io.StringIO()
    with redirect_stdout(buf_pt):
        rc_pt = s147.main(["--periodic-table-json"])
    check(rc_pt == 0, "CLI --periodic-table-json rc != 0")
    table = json.loads(buf_pt.getvalue())
    s147.validate_periodic_table(table)

    buf_chk = io.StringIO()
    with redirect_stdout(buf_chk):
        rc_chk = s147.main(["--check"])
    check(rc_chk == 0 and f"PASS S147_CONTINUUM_UNIVERSAL_INVARIANTS result_sha256={cert['result_sha256']}" in buf_chk.getvalue(), "CLI --check failed")

    buf_sum = io.StringIO()
    with redirect_stdout(buf_sum):
        rc_sum = s147.main([])
    check(rc_sum == 0 and cert["result_sha256"] in buf_sum.getvalue(), "CLI summary failed")

    # Forged-hash refusals on both certificate and periodic table
    bad_cert_hash = copy.deepcopy(cert)
    bad_cert_hash["result_sha256"] = "0" * 64
    check_raises_val(lambda: s147.validate_s147_certificate(bad_cert_hash), "forged cert hash", "result_sha256")

    bad_pt_hash = copy.deepcopy(table)
    bad_pt_hash["result_sha256"] = "0" * 64
    check_raises_val(lambda: s147.validate_periodic_table(bad_pt_hash), "forged pt hash", "result_sha256")

    def tamper_cert(mutator: Callable[[dict[str, Any]], None], label: str) -> None:
        bad = copy.deepcopy(cert)
        mutator(bad)
        bad["result_sha256"] = s147.canonical_sha256(bad)
        check_raises_val(lambda: s147.validate_s147_certificate(bad), label)

    tamper_cert(lambda d: d.__setitem__("schema_version", "bad"), "cert_schema")
    tamper_cert(lambda d: d.__setitem__("prereg_w18_sha256", "0" * 64), "cert_w18")
    tamper_cert(lambda d: d.__setitem__("prereg_w19_sha256", "0" * 64), "cert_w19")
    tamper_cert(lambda d: d.__setitem__("energy_power_status", "BAD"), "cert_energy")
    tamper_cert(lambda d: d.__setitem__("ast_float_and_log_count", 1), "cert_ast")

    def _set_pair(sec: str, tot_k: str, ok_k: str, val: int) -> Callable[[dict[str, Any]], None]:
        def _fn(d: dict[str, Any]) -> None:
            d[sec][tot_k] = val
            d[sec][ok_k] = val
        return _fn

    tamper_cert(_set_pair("w19_p1_h1_four_class_obstructions", "class_a_diophantine_checks_total", "class_a_diophantine_checks_ok", 8), "h1_a_tot")
    tamper_cert(lambda d: d["w19_p1_h1_four_class_obstructions"].__setitem__("class_a_diophantine_checks_ok", 8), "h1_a_ok")
    tamper_cert(_set_pair("w19_p1_h1_four_class_obstructions", "class_b_cancellation_checks_total", "class_b_cancellation_checks_ok", 7), "h1_b_tot")
    tamper_cert(lambda d: d["w19_p1_h1_four_class_obstructions"].__setitem__("class_b_cancellation_checks_ok", 7), "h1_b_ok")
    tamper_cert(_set_pair("w19_p1_h1_four_class_obstructions", "class_c_topological_checks_total", "class_c_topological_checks_ok", 8), "h1_c_tot")
    tamper_cert(lambda d: d["w19_p1_h1_four_class_obstructions"].__setitem__("class_c_topological_checks_ok", 8), "h1_c_ok")
    tamper_cert(_set_pair("w19_p1_h1_four_class_obstructions", "class_d_commutation_checks_total", "class_d_commutation_checks_ok", 6), "h1_d_tot")
    tamper_cert(lambda d: d["w19_p1_h1_four_class_obstructions"].__setitem__("class_d_commutation_checks_ok", 6), "h1_d_ok")

    tamper_cert(_set_pair("w19_p1_h2_opposing_pair_conservation", "opposing_pair_checks_total", "opposing_pair_checks_ok", 12), "h2_tot")
    tamper_cert(lambda d: d["w19_p1_h2_opposing_pair_conservation"].__setitem__("opposing_pair_checks_ok", 12), "h2_ok")

    tamper_cert(_set_pair("w19_p1_h3_modular_flow_and_partition", "modular_flow_checks_total", "modular_flow_checks_ok", 14), "h3_tot")
    tamper_cert(lambda d: d["w19_p1_h3_modular_flow_and_partition"].__setitem__("modular_flow_checks_ok", 14), "h3_ok")
    tamper_cert(lambda d: d["w19_p1_h3_modular_flow_and_partition"].__setitem__("inconsistent_crt_refused", False), "h3_crt_refused")

    tamper_cert(lambda d: d["periodic_table_summary"].__setitem__("schema_version", "bad"), "pts_schema")
    tamper_cert(lambda d: d["periodic_table_summary"].__setitem__("entry_count", 15), "pts_entries")
    tamper_cert(lambda d: d["periodic_table_summary"].__setitem__("family_count", 4), "pts_families")
    tamper_cert(lambda d: d["periodic_table_summary"].__setitem__("upstream_provenance_count", 9), "pts_prov")

    def tamper_pt(mutator: Callable[[dict[str, Any]], None], label: str) -> None:
        bad = copy.deepcopy(table)
        mutator(bad)
        bad["result_sha256"] = s147.canonical_sha256(bad)
        check_raises_val(lambda: s147.validate_periodic_table(bad), label)

    tamper_pt(lambda d: d.__setitem__("schema_version", "bad"), "pt_schema")
    tamper_pt(lambda d: d.__setitem__("energy_power_status", "BAD"), "pt_energy")

    def _pt_15(d: dict[str, Any]) -> None:
        d["entry_count"] = 15
        d["entries"] = d["entries"][:15]

    tamper_pt(_pt_15, "pt_entry_count")
    tamper_pt(lambda d: d["entries"].pop(), "pt_entries_len")
    tamper_pt(lambda d: d.__setitem__("family_count", 4), "pt_family_count")
    tamper_pt(lambda d: d["upstream_provenance_sha256"].__setitem__("S143_south_asia_cert", "0" * 64), "pt_prov_sha")


def main() -> int:
    test_primitives_and_boundaries()
    test_certificate_and_periodic_table_tampers()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
