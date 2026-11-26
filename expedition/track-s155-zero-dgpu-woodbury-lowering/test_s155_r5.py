#!/usr/bin/env python3
"""Assertion-free, float-free, log-free R5 test suite for verify_s155_zero_dgpu_woodbury_lowering.py.

Emits 0 stdout bytes on PASS across -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import copy
import io
import json
import sys
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

_ROOT = str(Path(__file__).resolve().parent)
if _ROOT not in sys.path:
    sys.path.append(_ROOT)

import verify_s155_zero_dgpu_woodbury_lowering as s155


def fail(msg: str) -> None:
    raise RuntimeError(f"S155_R5_FAIL: {msg}")


def check(cond: bool, msg: str) -> None:
    if cond is not True:
        fail(msg)


def check_raises_val(fn: Callable[[], Any], label: str, match: str) -> None:
    raised = False
    text = ""
    try:
        fn()
    except ValueError as exc:
        raised = True
        text = str(exc)
    if not raised:
        fail(f"Expected ValueError for {label}")
    if match not in text:
        fail(f"Message mismatch for {label}: expected {match!r} in {text!r}")


def test_ast_and_runtime_guards() -> None:
    check(s155.check_source_zero_floats_and_logs(Path(s155.__file__).resolve()) == 0, "Verifier AST has forbidden constructs")
    check(s155.check_source_zero_floats_and_logs(Path(__file__).resolve()) == 0, "Test AST has forbidden constructs")

    bad_snippets = (
        ("div_op", "x = 1 / 2\n"),
        ("math_sqrt", "import math\nx = math.sqrt(2)\n"),
        ("from_math_sin", "from math import sin\nx = sin(1)\n"),
        ("float_lit", "x = 0.5\n"),
        ("float_call", "x = float(1)\n"),
        ("frac_str", "from fractions import Fraction\nx = Fraction('0.5')\n"),
        ("frac_kw", "from fractions import Fraction\nx = Fraction(numerator=1, denominator=2)\n"),
        ("frac_2arg_str", "from fractions import Fraction\nx = Fraction('1', 2)\n"),
        ("attr_frac", "import fractions\nx = fractions.Fraction(1, 2)\n"),
    )
    with tempfile.TemporaryDirectory() as td:
        for name, code in bad_snippets:
            p = Path(td, f"{name}.py")
            p.write_text(code, encoding="utf-8")
            check(s155.check_source_zero_floats_and_logs(p) > 0, f"AST guard missed {name}")
        good_p = Path(td, "good.py")
        good_p.write_text("from math import gcd, isqrt\nfrom fractions import Fraction\nx = Fraction(gcd(4, 6), isqrt(9))\n", encoding="utf-8")
        check(s155.check_source_zero_floats_and_logs(good_p) == 0, "AST guard false positive")

    rt_float = json.loads("0.5")
    check_raises_val(lambda: s155.assert_no_floats_or_energy_claims({"k": [1, (2, rt_float)]}), "rt float", "Runtime float forbidden")
    check_raises_val(lambda: s155.assert_no_floats_or_energy_claims({"rapl_mj_per_tok": 1}), "energy key", "Forbidden laptop energy token")
    check_raises_val(lambda: s155.assert_no_floats_or_energy_claims("12.3 mJ/tok"), "energy str", "Forbidden laptop energy token")


def test_primitives_and_boundaries() -> None:
    check(s155.q_div(Fraction(3, 4), Fraction(2, 5)) == Fraction(15, 8), "q_div")
    check_raises_val(lambda: s155.q_div(s155.ONE, s155.ZERO), "q_div zero", "Rational division by zero")

    check(s155.parse_q_str("3/1", "ok") == Fraction(3, 1), "parse_q_str ok")
    check_raises_val(lambda: s155.parse_q_str(123, "x"), "parse non-str", "must be a string")
    check_raises_val(lambda: s155.parse_q_str("3", "x"), "parse bad fmt", "must have 'num/den' format")
    check_raises_val(lambda: s155.parse_q_str("3/0", "x"), "parse den=0", "denominator must be >= 1")

    check(s155.is_hex64("0123456789abcdef" * 4) is True, "hex64 valid")
    check(s155.is_hex64(123) is False, "hex64 non-str")
    check(s155.is_hex64("0" * 63) is False, "hex64 len 63")
    check(s155.is_hex64("g" + "0" * 63) is False, "hex64 non-hex")

    id2 = ((s155.ONE, s155.ZERO), (s155.ZERO, s155.ONE))
    check_raises_val(lambda: s155.gated_deltanet_step_q(id2, (s155.ONE, s155.ZERO), (s155.ONE, s155.ZERO), s155.ZERO, s155.ONE), "gamma=0", "gamma must be > 0")
    check_raises_val(lambda: s155.gated_deltanet_step_q(id2, (s155.ONE, s155.ZERO), (s155.ONE, s155.ZERO), s155.ONE, s155.ZERO), "eta=0", "eta must be > 0")

    check(s155.a16_secded_syndrome(0) == 0 and s155.a16_secded_syndrome(65535) == 0, "secded bounds")
    check_raises_val(lambda: s155.a16_secded_syndrome(-1), "secded <0", "w16 must be >= 0")
    check_raises_val(lambda: s155.a16_secded_syndrome(65536), "secded >=65536", "w16 must be < 65536")

    c_ok = tuple(-8 if i == 0 else (7 if i == 1 else 0) for i in range(32))
    x_ok = tuple(-127 if i == 0 else (127 if i == 1 else 0) for i in range(32))
    d1, d2 = s155.vpdpbusd_bias_dot_exact(c_ok, x_ok)
    check(d1 == d2, "vpdpbusd extremes")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact((0,), x_ok), "c len", "c_nibbles must have length 32")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact(c_ok, (0,)), "x len", "xq_s8 must have length 32")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact((-9,) + c_ok[1:], x_ok), "c<-8", "nibble c must be >= -8")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact((8,) + c_ok[1:], x_ok), "c>7", "nibble c must be <= 7")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact(c_ok, (-128,) + x_ok[1:]), "x<-127", "xq must be >= -127")
    check_raises_val(lambda: s155.vpdpbusd_bias_dot_exact(c_ok, (128,) + x_ok[1:]), "x>127", "xq must be <= 127")


def test_cli_and_receipt_tampers() -> None:
    buf_chk = io.StringIO()
    with redirect_stdout(buf_chk):
        rc = s155.main(["--check"])
    check(rc == 0 and "PASS S155_ZERO_DGPU_WOODBURY_LOWERING" in buf_chk.getvalue(), "CLI --check failed")

    buf_json = io.StringIO()
    with redirect_stdout(buf_json):
        rc_j = s155.main(["--json"])
    check(rc_j == 0, "CLI --json rc != 0")
    cert = json.loads(buf_json.getvalue())
    check(cert["ast_float_div_and_log_count"] == 0, "AST count != 0")
    check(cert["algebraic_lowering"]["algebra_checks_ok"] == 13, "Algebra checks != 13")
    s155.validate_verifier_certificate(cert)

    bad_cert_ast = copy.deepcopy(cert)
    bad_cert_ast["ast_float_div_and_log_count"] = 1
    bad_cert_ast["result_sha256"] = s155.canonical_sha256(bad_cert_ast, "result_sha256")
    check_raises_val(lambda: s155.validate_verifier_certificate(bad_cert_ast), "cert ast", "zero floats, ast.Div")

    bad_cert_alg = copy.deepcopy(cert)
    bad_cert_alg["algebraic_lowering"]["algebra_checks_ok"] = 12
    bad_cert_alg["result_sha256"] = s155.canonical_sha256(bad_cert_alg, "result_sha256")
    check_raises_val(lambda: s155.validate_verifier_certificate(bad_cert_alg), "cert alg", "Algebraic lowering check failure")

    bad_cert_sha = copy.deepcopy(cert)
    bad_cert_sha["result_sha256"] = "0" * 64
    check_raises_val(lambda: s155.validate_verifier_certificate(bad_cert_sha), "cert sha", "Verifier certificate result_sha256 mismatch")

    # Mutually exclusive CLI flags
    mux_exited = False
    mux_err = io.StringIO()
    with redirect_stderr(mux_err):
        try:
            s155.main(["--json", "--check"])
        except SystemExit as exc:
            mux_exited = exc.code != 0
    check(mux_exited, "CLI mux flags not rejected")

    # Missing receipt fails closed
    check_raises_val(
        lambda: s155.build_verifier_certificate(Path("/tmp/nonexistent_s155_receipt_999999.json")),
        "missing receipt",
        "Missing live receipt file",
    )

    receipt_path = Path(__file__).resolve().parent.joinpath("s155_zero_dgpu_woodbury_results.json")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

    # Bad receipt_sha256 without rehash
    bad_hash = copy.deepcopy(receipt)
    bad_hash["receipt_sha256"] = "0" * 64
    check_raises_val(lambda: s155.validate_live_receipt(bad_hash), "bad sha", "Receipt receipt_sha256 mismatch")

    def tamper(mutator: Callable[[dict[str, Any]], None], label: str, match: str) -> None:
        bad = copy.deepcopy(receipt)
        mutator(bad)
        bad["receipt_sha256"] = s155.canonical_sha256(bad, "receipt_sha256")
        check_raises_val(lambda: s155.validate_live_receipt(bad), label, match)

    tamper(lambda d: d.__setitem__("schema_version", "bad"), "schema", "Receipt schema_version mismatch")
    tamper(lambda d: d.__setitem__("energy_power_status", "CLAIMED"), "energy", "Energy policy status mismatch")
    tamper(lambda d: d.__setitem__("compute_mode", "GPU"), "compute", "Compute mode must be CPU_ONLY_ZERO_DGPU")
    tamper(lambda d: d.__setitem__("prereg_w13_sha256", "0" * 63), "prereg63", "prereg_w13_sha256 must be 64-hex")
    tamper(lambda d: d.__setitem__("prereg_w13_sha256", "0" * 64), "prereg_bad", "prereg_w13_sha256 mismatch")

    tamper(lambda d: d["silikernels_source"].__setitem__("sha256", "0" * 63), "src63", "silikernels_source.sha256 must be 64-hex")
    tamper(lambda d: d["silikernels_source"].__setitem__("sha256", "0" * 64), "src_bad", "silikernels_source.sha256 mismatch")
    tamper(lambda d: d["silikernels_source"].__setitem__("gcc_warnings", 1), "gcc_warn", "gcc_warnings must be 0")
    tamper(lambda d: d["silikernels_source"].__setitem__("isa_vpdpbusd_count", 0), "no_vpdp", "isa_vpdpbusd_count must be >= 1")
    tamper(lambda d: d["silikernels_source"].__setitem__("isa_vpopcntq_count", 0), "no_vpop", "isa_vpopcntq_count must be >= 1")

    # Boundary: isa_vpdpbusd_count == 1 and isa_vpopcntq_count == 1 accepted (kills >= 1 -> > 1)
    ok_isa = copy.deepcopy(receipt)
    ok_isa["silikernels_source"]["isa_vpdpbusd_count"] = 1
    ok_isa["silikernels_source"]["isa_vpopcntq_count"] = 1
    ok_isa["receipt_sha256"] = s155.canonical_sha256(ok_isa, "receipt_sha256")
    s155.validate_live_receipt(ok_isa)

    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("weight_bytes", 1), "wbytes", "weight_bytes mismatch")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("state_bytes", 1), "sbytes", "state_bytes mismatch")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("total_live_bytes", 1), "tbytes", "total_live_bytes mismatch")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("total_a16_codewords", 1), "cw", "total_a16_codewords mismatch")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("weft_per_spinor_bytes", 32), "weft16", "weft_per_spinor_bytes must be 16")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("weft_total_holonomy_bytes", 1), "weft_tot", "weft_total_holonomy_bytes mismatch")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("pack_syndrome_errors", 1), "pack_err", "pack_syndrome_errors must be 0")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("runtime_syndrome_faults", 1), "rt_err", "runtime_syndrome_faults must be 0")
    tamper(lambda d: d["arena_and_a16_geometry"].__setitem__("secded_16sec_120ded_pass", False), "secded", "secded_16sec_120ded_pass must be True")

    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("c11_scalar_logits_fnv1a64", "0" * 16), "fnv", "AVX-512 vs scalar FNV-1a mismatch")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("greedy_tokens_pytorch_qact", [0] * 8), "greedy", "C11 vs PyTorch greedy tokens mismatch")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("max_abs_logit_diff_c11_vs_pytorch_qact_q", "1/10000"), "logit_diff", "Logit parity diff exceeds 1e-4")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("weft_injected_ded_corrupted_logit_diff_q", "1/1000"), "corrupt_diff", "Injected DED fault perturbation too small")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("weft_rollback_max_abs_logit_diff_q", "1/1000"), "rb_logit", "Weft rollback logit drift must be 0/1")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("weft_rollback_max_abs_hidden_diff_q", "1/1000"), "rb_hidden", "Weft rollback hidden drift must be 0/1")
    tamper(lambda d: d["live_parity_and_weft_rollback"].__setitem__("weft_rollback_greedy_match_count", 7), "rb_greedy", "Weft rollback must match all 8 greedy tokens")

    tamper(lambda d: d["live_benchmarks"]["single_stream_1t_vs_pytorch_fp32_steelman"].__setitem__("triples_cand_beats_both_ctl", 5), "t1_fp32", "1T FP32 must win 6/6 triples")
    tamper(lambda d: d["live_benchmarks"]["single_stream_1t_vs_pytorch_qact_parity"].__setitem__("triples_cand_beats_both_ctl", 5), "t1_qact", "1T qact must win 6/6 triples")
    tamper(lambda d: d["live_benchmarks"]["multithread_8t_vs_pytorch_fp32_steelman"].__setitem__("triples_cand_beats_both_ctl", 5), "t8_fp32", "8T FP32 must win 6/6 triples")

    # Dynamic Law-4 gate tamper refusal (forged CONFIRMED verdict rejected!)
    tamper(lambda d: d["gates"].__setitem__("g_speedup_ge_4x_single_stream_1t", True), "forged_gate", "g_speedup_ge_4x_single_stream_1t mismatch")
    tamper(lambda d: d["gates"].__setitem__("g_logit_parity_lt_1e4", False), "g_par", "g_logit_parity_lt_1e4 must be True")
    tamper(lambda d: d["gates"].__setitem__("g_secded_zero_syndromes_and_selftest", False), "g_sec", "g_secded_zero_syndromes_and_selftest must be True")
    tamper(lambda d: d["gates"].__setitem__("g_weft_16b_zero_drift_rollback", False), "g_weft", "g_weft_16b_zero_drift_rollback must be True")
    tamper(lambda d: d["gates"].__setitem__("g_energy_rapl_subgate", "PASS"), "g_en", "g_energy_rapl_subgate mismatch")
    tamper(lambda d: d["gates"].__setitem__("overall_verdict", "CONFIRMED"), "forged_verdict", "overall_verdict does not match dynamic Law-4 derivation")

    # Confirm exact boundary speedup == 4/1 derives True + CONFIRMED dynamically
    ok_4x = copy.deepcopy(receipt)
    ok_4x["live_benchmarks"]["single_stream_1t_vs_pytorch_fp32_steelman"]["median_speedup_q"] = "4/1"
    ok_4x["live_benchmarks"]["single_stream_1t_vs_pytorch_qact_parity"]["median_speedup_q"] = "4/1"
    ok_4x["gates"]["g_speedup_ge_4x_single_stream_1t"] = True
    ok_4x["gates"]["overall_verdict"] = "CONFIRMED_COMPUTE_AND_PARITY_GATES__ENERGY_SUBGATE_POLICY_SUSPENDED"
    ok_4x["receipt_sha256"] = s155.canonical_sha256(ok_4x, "receipt_sha256")
    res_4x = s155.validate_live_receipt(ok_4x)
    check(res_4x["g_speedup_ge_4x_single_stream_1t_steelman"] is True, "4/1 boundary failed")


def main() -> int:
    test_ast_and_runtime_guards()
    test_primitives_and_boundaries()
    test_cli_and_receipt_tampers()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
