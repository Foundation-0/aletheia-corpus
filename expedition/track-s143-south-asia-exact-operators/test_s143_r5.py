#!/usr/bin/env python3
"""Assertion-free, float-free, log-free R5 test suite for verify_s143_south_asia_operators.py.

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

import verify_s143_south_asia_operators as s143


def fail(msg: str) -> None:
    raise RuntimeError(f"R5_S143_FAIL: {msg}")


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
    # AST zero-float and zero-log check on both target and test suite
    check(s143.check_source_zero_floats_and_logs(Path(s143.__file__).resolve()) == 0, "Target AST has floats/logs")
    check(s143.check_source_zero_floats_and_logs(Path(__file__).resolve()) == 0, "Test AST has floats/logs")

    # Pillar 1: Pingala nasta/uddista/dvir-ardha/Meru/FWHT exact boundaries & rejections
    check(s143.pingala_nasta(1, 1) == (0,), "nasta(1,1) != (0,)")
    check(s143.pingala_nasta(1, 2) == (1,), "nasta(1,2) != (1,)")
    check(s143.pingala_nasta(3, 5) == (0, 0, 1), "nasta(3,5) != (0,0,1)")
    check_raises_val(lambda: s143.pingala_nasta(0, 1), "nasta n=0", "n must be >= 1")
    check_raises_val(lambda: s143.pingala_nasta(2, 0), "nasta k=0", "rank k must be >= 1")
    check_raises_val(lambda: s143.pingala_nasta(2, 5), "nasta k>2^n", "exceeds 2^n")

    check(s143.pingala_uddista((0,)) == 1, "uddista((0,)) != 1")
    check(s143.pingala_uddista((1, 1, 0)) == 4, "uddista((1,1,0)) != 4")
    check_raises_val(lambda: s143.pingala_uddista(()), "uddista empty", "non-empty")
    check_raises_val(lambda: s143.pingala_uddista((2,)), "uddista bad bit", "0 (guru) or 1 (laghu)")

    check(s143.pingala_dvir_ardha_pow2(0) == (1, 0), "dvir_ardha(0) != (1, 0)")
    check(s143.pingala_dvir_ardha_pow2(8) == (256, 4), "dvir_ardha(8) != (256, 4)")
    check_raises_val(lambda: s143.pingala_dvir_ardha_pow2(-1), "dvir_ardha(-1)", "exponent n")

    check(s143.meru_prastara_row(0) == (1,), "meru(0) != (1,)")
    check(s143.meru_prastara_row(4) == (1, 4, 6, 4, 1), "meru(4) mismatch")
    check_raises_val(lambda: s143.meru_prastara_row(-1), "meru(-1)", "row index")

    check(s143.fwht_int([5]) == [5], "fwht([5]) != [5]")
    check(s143.fwht_int([1, 2, 3, 4]) == [10, -2, -4, 0], "fwht4 mismatch")
    check_raises_val(lambda: s143.fwht_int([]), "fwht empty", "non-empty")
    check_raises_val(lambda: s143.fwht_int([1, 2, 3]), "fwht non-pow2", "power of 2")

    # Pillar 2: Panini decode_pratyahara_interval boundaries & rejections
    slots, mend = s143.build_sivasutra_slots()
    s0, e0, ps0 = s143.decode_pratyahara_interval(slots, mend, "a", "N1")
    check(s0 == 0 and e0 == 2 and ps0 == frozenset(("a", "i", "u")), "aN interval mismatch")
    check_raises_val(lambda: s143.decode_pratyahara_interval(slots, mend, "a", "BAD"), "bad marker", "Unknown it-marker")
    check_raises_val(lambda: s143.decode_pratyahara_interval(slots, mend, "h", "N1"), "start after marker", "not found before")

    # Pillar 3: Madhava exact boundaries & rejections
    check(s143.leibniz_partial_sum_q(1) == s143.ONE, "S0(1) != 1")
    check_raises_val(lambda: s143.leibniz_partial_sum_q(0), "S0(0)", "n must be >= 1")
    check(s143.madhava_r1_q(1) == Fraction(1, 4), "R1(1) != 1/4")
    check_raises_val(lambda: s143.madhava_r1_q(0), "R1(0)", "n must be >= 1")
    check(s143.madhava_r2_q(1) == Fraction(1, 5), "R2(1) != 1/5")
    check_raises_val(lambda: s143.madhava_r2_q(0), "R2(0)", "n must be >= 1")
    check(s143.madhava_r3_q(1) == Fraction(2, 9), "R3(1) != 2/9")
    check_raises_val(lambda: s143.madhava_r3_q(0), "R3(0)", "n must be >= 1")
    check(s143.madhava_accelerated_pi_q(1, 0) == s143.FOUR, "pi(1,0) != 4")
    check(s143.madhava_accelerated_pi_q(2, 1) == Fraction(19, 6), "pi(2,1) != 19/6")
    check_raises_val(lambda: s143.madhava_accelerated_pi_q(0, 1), "pi n=0", "n must be >= 1")
    check_raises_val(lambda: s143.madhava_accelerated_pi_q(1, 4), "pi bad order", "order must be in")

    check(s143.interval_abs_err_bounds(Fraction(2, 1), Fraction(2, 1), Fraction(2, 1)) == (s143.ZERO, s143.ZERO), "eq bracket")
    check(s143.interval_abs_err_bounds(Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)) == (Fraction(1, 1), Fraction(2, 1)), "lo err")
    check(s143.interval_abs_err_bounds(Fraction(4, 1), Fraction(2, 1), Fraction(3, 1)) == (Fraction(1, 1), Fraction(2, 1)), "hi err")
    check_raises_val(lambda: s143.interval_abs_err_bounds(s143.ONE, Fraction(3, 1), Fraction(2, 1)), "bad bracket", "lo <= hi")


def test_certificate_cli_and_tamper_controls() -> None:
    buf_json = io.StringIO()
    with redirect_stdout(buf_json):
        rc = s143.main(["--json"])
    check(rc == 0, "CLI --json rc != 0")
    cert = json.loads(buf_json.getvalue())
    s143.validate_s143_certificate(cert)

    buf_check = io.StringIO()
    with redirect_stdout(buf_check):
        rc2 = s143.main(["--check"])
    check(rc2 == 0 and f"PASS S143_SOUTH_ASIA_EXACT_OPERATORS result_sha256={cert['result_sha256']}" in buf_check.getvalue(), "CLI --check failed")

    buf_sum = io.StringIO()
    with redirect_stdout(buf_sum):
        rc3 = s143.main([])
    check(rc3 == 0 and cert["result_sha256"] in buf_sum.getvalue(), "CLI summary failed")

    # Forged-hash refusal
    bad_hash = copy.deepcopy(cert)
    bad_hash["result_sha256"] = "0" * 64
    check_raises_val(lambda: s143.validate_s143_certificate(bad_hash), "forged hash", "result_sha256")

    # Exact valid boundary certificate (kills >= -> > and > -> >= mutants!)
    ok_edge = copy.deepcopy(cert)
    ok_edge["p3_madhava_kerala_antyasamskara"]["n50_speedup_r3_floor"] = 10**8
    ok_edge["p3_madhava_kerala_antyasamskara"]["n25_to_n50_doubling_ratio_floors"][3] = 100
    ok_edge["p3_madhava_kerala_antyasamskara"]["n50_r3_beats_zu_355_113_factor_floor"] = 10**4
    ok_edge["result_sha256"] = s143.canonical_cert_sha256(ok_edge)
    s143.validate_s143_certificate(ok_edge)

    def tamper(mutator: Callable[[dict[str, Any]], None], label: str) -> None:
        bad = copy.deepcopy(cert)
        mutator(bad)
        bad["result_sha256"] = s143.canonical_cert_sha256(bad)
        check_raises_val(lambda: s143.validate_s143_certificate(bad), label)

    # Top-level guards
    tamper(lambda d: d.__setitem__("schema_version", "bad"), "schema_version")
    tamper(lambda d: d.__setitem__("prereg_w18_sha256", "0" * 64), "prereg_w18")
    tamper(lambda d: d.__setitem__("prereg_w19_sha256", "0" * 64), "prereg_w19")
    tamper(lambda d: d.__setitem__("energy_power_status", "BAD"), "energy_status")
    tamper(lambda d: d.__setitem__("ast_float_and_log_count", 1), "ast_bad")

    # Pillar 1 guards
    def _p1_meters_509(d: dict[str, Any]) -> None:
        d["p1_pingala_prosody_fwht"]["meters_checked"] = 509
        d["p1_pingala_prosody_fwht"]["bijection_and_le_index_exact_count"] = 509

    tamper(_p1_meters_509, "p1_meters")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("bijection_and_le_index_exact_count", 509), "p1_bij")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("meru_prastara_rows_exact_count", 7), "p1_meru")

    def _p1_dvir_31(d: dict[str, Any]) -> None:
        p1 = d["p1_pingala_prosody_fwht"]
        p1["dvir_ardha_exponents_tested"] = 31
        p1["dvir_ardha_exact_count"] = 31
        p1["dvir_ardha_ologn_bound_count"] = 31

    tamper(_p1_dvir_31, "p1_dvir_n")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("dvir_ardha_exact_count", 31), "p1_dvir_val")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("dvir_ardha_ologn_bound_count", 31), "p1_dvir_ologn")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("gray_n8_hamming1_exact_count", 255), "p1_gray")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("fwht256_involution_exact_count", 255), "p1_inv")
    tamper(lambda d: d["p1_pingala_prosody_fwht"].__setitem__("fwht256_nasta_character_parity_exact_count", 255), "p1_parity")

    # Pillar 2 guards
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("sivasutra_count", 13), "p2_sivasutra")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("slot_count", 42), "p2_slot")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("distinct_phoneme_count", 41), "p2_phoneme")

    def _p2_prat_42(d: dict[str, Any]) -> None:
        p2 = d["p2_panini_sivasutra_c1p"]
        p2["pratyahara_count"] = 42
        p2["c1p_size_exact_count"] = 42
        p2["c1p_zero_false_inclusion_count"] = 42

    tamper(_p2_prat_42, "p2_prat_n")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("c1p_size_exact_count", 42), "p2_c1p_sz")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("c1p_zero_false_inclusion_count", 42), "p2_c1p_inc")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("tucker_c3_sets_verified", False), "p2_tucker_sets")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("tucker_c3_valid_single_copy_permutations", 1), "p2_tucker_0")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("tucker_c3_duplicate_h_resolves", False), "p2_dup_h")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("random_null_permutations", 199), "p2_null_n")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("random_null_full_43_hits", 1), "p2_null_hits")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("descriptor_compression_ratio", "4"), "p2_desc_ratio_eq4")
    tamper(lambda d: d["p2_panini_sivasutra_c1p"].__setitem__("total_compression_ratio", "5/2"), "p2_tot_ratio_eq2_5")

    # Pillar 3 guards
    def _p3_nt_48(d: dict[str, Any]) -> None:
        p3 = d["p3_madhava_kerala_antyasamskara"]
        p3["telescoping_ns_tested"] = 48
        p3["delta1_closed_form_exact_count"] = 48
        p3["delta2_closed_form_exact_count"] = 48
        p3["delta3_closed_form_exact_count"] = 48
        p3["strict_r2_lt_r3_lt_r1_count"] = 48

    tamper(_p3_nt_48, "p3_nt")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("delta1_closed_form_exact_count", 48), "p3_d1")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("delta2_closed_form_exact_count", 48), "p3_d2")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("delta3_closed_form_exact_count", 48), "p3_d3")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("strict_r2_lt_r3_lt_r1_count", 48), "p3_order")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("enclosure_s2_lt_pi_lt_s3_lt_s1_at_n50", False), "p3_enc")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("n50_speedup_r3_floor", 10**8 - 1), "p3_speedup")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"]["n25_to_n50_doubling_ratio_floors"].__setitem__(3, 99), "p3_double")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("n50_r3_beats_zu_355_113_factor_floor", 10**4 - 1), "p3_zu")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("archimedes_zu_kashi_bracket_consistent", False), "p3_arch")
    tamper(lambda d: d["p3_madhava_kerala_antyasamskara"].__setitem__("n50_e3_max_err_lt_1e_11", False), "p3_err")


def main() -> int:
    test_primitives_and_boundaries()
    test_certificate_cli_and_tamper_controls()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
