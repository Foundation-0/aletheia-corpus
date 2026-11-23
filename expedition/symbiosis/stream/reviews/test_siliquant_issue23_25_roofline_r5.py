#!/usr/bin/env python3
"""Zero-bare-assert R5 adversarial & mutation-killing test suite for siliquant_issue23_25_roofline_verifier.py."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import siliquant_issue23_25_roofline_verifier as rv


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"R5_CHECK_FAILED: {msg}")


def _expect_err(code: str, fn: object, *args: object, **kwargs: object) -> None:
    if not callable(fn):
        raise RuntimeError("fn must be callable")
    try:
        fn(*args, **kwargs)
    except rv.RooflineError as exc:
        if exc.code != code:
            raise RuntimeError(f"Expected RooflineError({code}), got {exc.code}: {exc.detail}") from exc
        return
    raise RuntimeError(f"Expected RooflineError({code}), but call succeeded")


def _flip_hex(h: str) -> str:
    return ("0" if h[0] != "0" else "1") + h[1:]


class _IntSub(int):
    pass


class _StrSub(str):
    pass


class _DictSub(dict):
    pass


class _PathSub(type(Path("."))):
    pass


class TestRooflineVerifierR5(unittest.TestCase):
    def test_zero_bare_asserts_and_zero_floats_in_verifier(self) -> None:
        v_src = (_HERE / "siliquant_issue23_25_roofline_verifier.py").read_text(encoding="utf-8")
        t_src = Path(__file__).read_text(encoding="utf-8")
        v_tree = ast.parse(v_src)
        t_tree = ast.parse(t_src)
        _check([n.lineno for n in ast.walk(v_tree) if isinstance(n, ast.Assert)] == [], "zero asserts in verifier")
        _check([n.lineno for n in ast.walk(t_tree) if isinstance(n, ast.Assert)] == [], "zero asserts in test")
        _check(
            [n.lineno for n in ast.walk(v_tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)] == [],
            "zero float constants in verifier",
        )

    def test_zone_b_primitives_json_and_paths(self) -> None:
        _check(rv.require_str("", "s") == "", "empty str default ok")
        _check(rv.require_str("ok", "s", non_empty=True) == "ok", "non-empty str ok")
        _expect_err("EMPTY_STR", rv.require_str, "", "s", non_empty=True)
        _expect_err("INVALID_STR_TYPE", rv.require_str, _StrSub("a"), "s")
        _expect_err("INVALID_STR_TYPE", rv.require_str, 1, "s")
        _expect_err("INVALID_UTF8_SURROGATE", rv.require_str, chr(0xD800), "s")

        _check(rv.require_bool(True, "b") is True and rv.require_bool(False, "b") is False, "bool ok")
        _expect_err("INVALID_BOOL_TYPE", rv.require_bool, 1, "b")

        max_ok = (1 << 2048) - 1
        _check(rv.require_int(max_ok, "n") == max_ok, "2048-bit boundary ok")
        _expect_err("INT_BIT_LIMIT_EXCEEDED", rv.require_int, 1 << 2048, "n")
        _expect_err("INVALID_INT_TYPE", rv.require_int, True, "n")
        _expect_err("INVALID_INT_TYPE", rv.require_int, _IntSub(1), "n")
        _check(rv.require_int(5, "n", min_value=5, max_value=5) == 5, "min/max boundary ok")
        _expect_err("INT_BELOW_MIN", rv.require_int, 4, "n", min_value=5)
        _expect_err("INT_ABOVE_MAX", rv.require_int, 6, "n", max_value=5)
        _expect_err("INVALID_BOUND_TYPE", rv.require_int, 5, "n", min_value=True)
        _expect_err("INVALID_BOUND_TYPE", rv.require_int, 5, "n", max_value=True)

        _check(rv.require_positive_q(2, "q") == Fraction(2, 1), "int positive q")
        _check(rv.require_positive_q(Fraction(3, 4), "q") == Fraction(3, 4), "Fraction positive q")
        _expect_err("INT_BELOW_MIN", rv.require_positive_q, 0, "q")
        _expect_err("INT_BELOW_MIN", rv.require_positive_q, Fraction(-1, 2), "q")
        _expect_err("INVALID_RATIONAL_TYPE", rv.require_positive_q, "3/4", "q")
        _expect_err("INVALID_RATIONAL_TYPE", rv.fmt_q, 1)
        _expect_err("INVALID_RATIONAL_TYPE", rv.fmt_dec, 1)

        # Round-half-even exact integer formatting checks
        _check(rv.fmt_dec(Fraction(5, 2), 0) == "2", "half-even 2.5 -> 2")
        _check(rv.fmt_dec(Fraction(7, 2), 0) == "4", "half-even 3.5 -> 4")
        _check(rv.fmt_dec(Fraction(1, 3), 4) == "0.3333", "1/3 -> 0.3333")
        _check(rv.fmt_dec(Fraction(2, 3), 4) == "0.6667", "2/3 -> 0.6667")
        _check(rv.fmt_dec(Fraction(-1, 4), 2) == "-0.25", "-1/4 -> -0.25")
        _check(rv.fmt_dec(Fraction(-1, 1000), 1) == "0.0", "negative rounding to 0 omits minus")

        h = "0123456789abcdef" * 4
        _check(rv.constant_time_hex64_equal(h, h) is True, "hex64 eq")
        _check(rv.constant_time_hex64_equal(h, _flip_hex(h)) is False, "hex64 neq")
        _expect_err("INVALID_HEX64_LEN", rv.require_hex64_ascii, "a" * 63, "h")
        _expect_err("INVALID_HEX64_LEN", rv.require_hex64_ascii, "a" * 65, "h")
        _expect_err("INVALID_HEX64_CHAR", rv.require_hex64_ascii, "A" * 64, "h")

        _check(rv.require_exact_dict({"a": 1}, "d") == {"a": 1}, "dict ok")
        _expect_err("INVALID_DICT_TYPE", rv.require_exact_dict, _DictSub({"a": 1}), "d")
        _expect_err("INVALID_STR_TYPE", rv.require_exact_dict, {1: "a"}, "d")

        rv.validate_json_value({"n": None, "b": True, "i": 1, "s": "x", "l": [1, 2]}, max_depth=2)
        _expect_err("JSON_DEPTH_EXCEEDED", rv.validate_json_value, {"a": {"b": 1}}, max_depth=1)
        _expect_err("UNSUPPORTED_JSON_TYPE", rv.validate_json_value, {"t": (1, 2)})
        _expect_err("INVALID_UTF8_SURROGATE", rv.validate_json_value, {"x": chr(0xD800)})

        _check(rv.parse_strict_json_text('{"a":1}', max_bytes=7) == {"a": 1}, "exact max_bytes ok")
        _check(rv.parse_strict_json_text("[1,2]", require_object=False) == [1, 2], "list ok")
        _expect_err("INVALID_BOOL_TYPE", rv.parse_strict_json_text, "{}", require_object=1)
        _expect_err("JSON_ROOT_NOT_OBJECT", rv.parse_strict_json_text, "[1]", require_object=True)
        _expect_err("JSON_TOO_LARGE", rv.parse_strict_json_text, '{"a":1}', max_bytes=6)
        _expect_err("JSON_DUPLICATE_KEY", rv.parse_strict_json_text, '{"a":1,"a":2}')
        _expect_err("JSON_FLOAT_FORBIDDEN", rv.parse_strict_json_text, '{"a":1.0}')
        _expect_err("JSON_CONSTANT_FORBIDDEN", rv.parse_strict_json_text, '{"a":NaN}')
        _expect_err("INT_DIGIT_LIMIT_EXCEEDED", rv.parse_strict_json_text, '{"a":' + "9" * 5000 + "}")
        _expect_err("JSON_SYNTAX_ERROR", rv.parse_strict_json_text, "{bad")
        _expect_err("INT_DIGIT_LIMIT_EXCEEDED", rv._parse_bounded_json_int, "-" + "9" * 621)
        _check(rv._parse_bounded_json_int("0" * 619 + "1") == 1, "620-digit exact boundary ok")
        _check(rv._parse_bounded_json_int("-5") == -5, "negative bounded int ok")

        _expect_err("INVALID_PATH_TYPE", rv.require_safe_path, _PathSub("."))
        _expect_err("INVALID_PATH_TYPE", rv.require_safe_path, "str")
        _expect_err("INVALID_PATH_NUL", rv.require_safe_path, Path("a\x00b"))
        rv._check_unnormalized_symlinks(Path(""))

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real = root / "ok.txt"
            real.write_bytes(b"hello\n")
            raw, txt = rv.read_strict_utf8_file(real, max_bytes=6)
            _check(raw == b"hello\n" and txt == "hello\n", "exact file read ok")
            _expect_err("FILE_TOO_LARGE", rv.read_strict_utf8_file, real, max_bytes=5)

            crlf = root / "crlf.txt"
            crlf.write_bytes(b"a\r\nb\n")
            _expect_err("CR_LINE_ENDINGS_FORBIDDEN", rv.read_strict_utf8_file, crlf)

            bad_u8 = root / "bad.bin"
            bad_u8.write_bytes(b"\xff\xfe")
            _expect_err("INVALID_UTF8", rv.read_strict_utf8_file, bad_u8)

            _expect_err("FILE_OPEN_ERROR", rv.read_strict_utf8_file, root / "missing.txt")
            d_sub = root / "real_dir"
            d_sub.mkdir()
            (d_sub / "c.txt").write_bytes(b"ok\n")
            _expect_err("NOT_REGULAR_FILE", rv.read_strict_utf8_file, d_sub)

            sym = root / "sym.txt"
            sym.symlink_to(real)
            _expect_err("SYMLINK_FORBIDDEN", rv.read_strict_utf8_file, sym)

            sym_dir = root / "sym_dir"
            sym_dir.symlink_to(d_sub)
            _expect_err("SYMLINK_ANCESTOR_FORBIDDEN", rv.read_strict_utf8_file, sym_dir / "c.txt")
            # Unnormalized sym_dir/../real_dir/c.txt caught BEFORE any normalization!
            _expect_err("SYMLINK_ANCESTOR_FORBIDDEN", rv.read_strict_utf8_file, Path(f"{sym_dir}/../real_dir/c.txt"))

            # Symlinked PWD on relative path rejected; absolute path & unrelated/missing PWD allowed
            old_cwd = os.getcwd()
            old_pwd = os.environ.get("PWD")
            try:
                os.chdir(d_sub)
                os.environ["PWD"] = str(sym_dir)
                _expect_err("SYMLINK_ANCESTOR_FORBIDDEN", rv.require_safe_path, Path("c.txt"))
                rv.require_safe_path(real)
                os.environ["PWD"] = str(root / "nonexistent_pwd")
                rv.require_safe_path(Path("c.txt"))
                os.environ["PWD"] = str(root)
                rv.require_safe_path(Path("c.txt"))
            finally:
                os.chdir(old_cwd)
                if old_pwd is None:
                    os.environ.pop("PWD", None)
                else:
                    os.environ["PWD"] = old_pwd

            # FIFO non-blocking read & write refusal (zero hang!)
            fifo = root / "pipe.json"
            os.mkfifo(fifo)
            _expect_err("NOT_REGULAR_FILE", rv.read_strict_utf8_file, fifo)
            rfd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            try:
                _expect_err("NOT_REGULAR_FILE", rv.write_strict_file, fifo, b"{}\n")
            finally:
                os.close(rfd)

            _expect_err("FILE_WRITE_ERROR", rv.write_strict_file, root / "no_such_dir" / "out.json", b"{}\n")
            with patch.object(rv.os, "fdopen", side_effect=OSError("io fail")):
                _expect_err("FILE_READ_ERROR", rv.read_strict_utf8_file, real)
                _expect_err("FILE_WRITE_ERROR", rv.write_strict_file, root / "out_err.json", b"{}\n")

    def test_exact_six_pillars_and_falsifiers(self) -> None:
        cert = rv.build_certificate()
        _check(cert["measured_kernel_tok_s_present"] is False, "no measured tok/s")
        _check(cert["measured_tco_present"] is False, "no measured TCO")
        p = cert["payload"]

        # Pillar 1: exact ridge points & HBM ratios
        hw = p["hardware_spec_part_e"]
        _check(hw["bf16_ridge_flop_per_byte_q"] == "197000/819", "BF16 ridge")
        _check(hw["int8_ridge_op_per_byte_q"] == "394000/819", "INT8 ridge")

        f136 = p["pillar1_tpu_v5e_formats"]["EBG32_b136s8_HBG"]
        _check(f136["bw_speedup_vs_q4km_q"] == "16/15", "4.50 vs 4.80 exact 16/15")
        _check(f136["hbm_weights_per_sec_q"] == "1456000000000", "1456 G w/s")
        _check(f136["bf16_ridge_batch_q"] == "24625/364", "ridge batch 67.651")
        _check(f136["b1_mxu_utilization_q"] == "364/24625", "B=1 MXU util")

        f88 = p["pillar1_tpu_v5e_formats"]["EBG32_b88s8_HBG"]
        _check(f88["bw_speedup_vs_q4km_q"] == "8/5", "3.00 vs 4.80 exact 8/5")
        _check(f88["hbm_weights_per_sec_q"] == "2184000000000", "2184 G w/s")
        _check(f88["bf16_ridge_batch_q"] == "24625/546", "ridge batch 45.101")

        # Pillar 2: exact AUDIT-103R2 parity on Gemma-4-E4B & Qwen2.5-1.5B + batch compute wall
        g4 = p["pillar2_models_and_batch_sweep"]["Gemma-4-E4B"]["formats"]
        _check(g4["EBG32_b136s8_HBG"]["b1_bw_ceiling_tok_s_q"] == "364", "4B 4.50b B=1 = 364 tok/s")
        _check(g4["Q4_K_M"]["b1_bw_ceiling_tok_s_q"] == "1365/4", "4B Q4_K_M B=1 = 341.25 tok/s")
        _check(g4["EBG32_b88s8_HBG"]["b1_bw_ceiling_tok_s_q"] == "546", "4B 3.00b B=1 = 546 tok/s")
        _check(g4["EBG32_b136s8_HBG"]["batch_sweep"]["B64"]["limiter"] == "hbm_bandwidth", "B=64 BW-bound")
        _check(g4["EBG32_b136s8_HBG"]["batch_sweep"]["B68"]["limiter"] == "mxu_compute", "B=68 MXU-bound")
        _check(g4["Q4_K_M"]["batch_sweep"]["B73"]["limiter"] == "mxu_compute", "Q4 B=73 MXU-bound")
        _check(
            g4["EBG32_b136s8_HBG"]["batch_sweep"]["B73"]["effective_tok_s_dec3"]
            == g4["Q4_K_M"]["batch_sweep"]["B73"]["effective_tok_s_dec3"],
            "B=73 identical MXU ceiling",
        )

        # Direct two-ceiling decoder bottleneck test (kills decoder comparison branch)
        dec_lim = rv.compute_two_ceiling_tok_s(4_000_000_000, Fraction(9, 2), 1, decode_weights_per_sec=1_000_000_000)
        _check(dec_lim["limiter"] == "decoder_throughput" and dec_lim["effective_tok_s_q"] == "1/4", "decoder limited")
        dec_fast = rv.compute_two_ceiling_tok_s(4_000_000_000, Fraction(9, 2), 1, decode_weights_per_sec=2_000_000_000_000)
        _check(dec_fast["limiter"] == "hbm_bandwidth", "fast decoder stays HBM-limited")

        # Pillar 3: VMEM residency & CPU falsifier
        p3 = p["pillar3_audit112r_116r_vmem_and_cpu"]
        _check(p3["audit112r_136b_shrink_ratio_q"] == "1864884/9475", "136b shrink exact")
        _check(p3["audit112r_88b_shrink_ratio_q"] == "45892/183", "88b shrink exact")
        _check(p3["register_widths"]["ebg32_b88s8_fits_native_tpu_vpu_u32"] is True, "88b u32")
        _check(p3["register_widths"]["ebg32_b136s8_fits_native_tpu_vpu_u32"] is False, "136b needs u64")
        _check(p3["cpu_falsifier_audit116r"]["cpu_falsifier_triggered"] is True, "CPU falsifier stands")

        # Pillar 4: Block-H2 == WHT_8 3x cut
        p4 = p["pillar4_audit119br_block_h2"]
        _check(p4["transform_op_reduction_ratio_q"] == "3", "exact 3x cut")
        _check(p4["adjoint_4096x1024_block_h2_ops_per_weight_q"] == "1/4096", "adjoint 1/4096")

        # Pillar 5: Exact theta-series complete-shell slack & 0-bit conformal wings
        p5 = p["pillar5_audit121ar_conformal_wings"]
        _check(p5["rate_3p0_used_m_le_18"] == 7_659_601 and p5["rate_3p0_unused_slack"] == 729_007, "3.0b slack exact")
        _check(p5["rate_4p5_used_m_le_151"] == 34_179_445_441 and p5["rate_4p5_unused_slack"] == 180_292_927, "4.5b slack exact")
        _check(p5["wing_fits_3p0_slack"] is True and p5["wing_fits_4p5_slack"] is True, "wings fit slack")
        _check(p5["extra_per_8block_bits"] == 0 and p5["extra_hbm_bytes_per_token"] == 0, "zero extra bits")

        # Pillar 6: Zero-unpack Stage-2 norm verification
        p6 = p["pillar6_audit121f_zero_unpack_stage2"]
        _check(p6["speedup_88b_q"] == "191/9" and p6["speedup_136b_q"] == "191/12", "S21f exact op ratios")
        _check(p6["per_model_one_time_verify_ops"]["Qwen2.5-1.5B"]["superblocks_32w"] == 48_241_072, "Qwen 32w blocks")

        # Pre-registered falsifier gates F1..F4 (including boundary kills for all BoolOp subconditions!)
        fw = p["preregistered_falsifier_witnesses"]
        _check(fw["F1_cpu_guide_a_136b_vs_q4km"]["can_beat_q4km_serving_tok_s"] is False, "F1 CPU fails")
        _check(fw["F2_tpu_v5e_136b_below_q4km_breakeven"]["can_beat_q4km_serving_tok_s"] is False, "F2 below Q4 fails")
        _check(fw["F2_tpu_v5e_136b_at_hbm_saturation"]["can_beat_q4km_serving_tok_s"] is True, "F2 at sat passes")
        _check(fw["F2_tpu_v5e_136b_at_hbm_saturation"]["decode_saturates_own_hbm"] is True, "F2 saturates own HBM")
        _check(fw["F3_tpu_v5e_136b_compute_bound_B73"]["can_beat_q4km_serving_tok_s"] is False, "F3 compute bound fails")
        _check(fw["F4_tpu_v5e_88b_at_hbm_saturation_B1"]["can_beat_q4km_serving_tok_s"] is True, "F4 88b passes")
        # Direct boundary tests killing (r_q < q4_q) and decode_beats_q4_bw and in_bw_bound_regime
        f_eq = rv.evaluate_serving_falsifiers(bpw=Fraction(24, 5), measured_decode_weights_per_sec=2_000_000_000_000, batch_size=1)
        _check(f_eq["can_beat_q4km_serving_tok_s"] is False, "equal bpw cannot beat Q4_K_M")
        f_slow = rv.evaluate_serving_falsifiers(bpw=Fraction(9, 2), measured_decode_weights_per_sec=1_365_000_000_000, batch_size=1)
        _check(f_slow["decode_beats_q4km_hbm_ceiling"] is False and f_slow["can_beat_q4km_serving_tok_s"] is False, "exact Q4 tie does not strictly beat")

    def test_certificate_verification_cli_and_symlink_pwd(self) -> None:
        cert = rv.build_certificate()
        v = rv.verify_certificate_dict(copy.deepcopy(cert))
        _check(v["valid"] is True and v["certificate_sha256"] == cert["certificate_sha256"], "in-memory verify ok")

        bad_keys = copy.deepcopy(cert)
        bad_keys["rogue"] = 1
        _expect_err("CERT_KEYS_MISMATCH", rv.verify_certificate_dict, bad_keys)

        bad_psha = copy.deepcopy(cert)
        bad_psha["payload_sha256"] = _flip_hex(cert["payload_sha256"])
        _expect_err("PAYLOAD_SHA_MISMATCH", rv.verify_certificate_dict, bad_psha)

        bad_csha = copy.deepcopy(cert)
        bad_csha["certificate_sha256"] = _flip_hex(cert["certificate_sha256"])
        _expect_err("CERTIFICATE_SHA_MISMATCH", rv.verify_certificate_dict, bad_csha)

        tamp_p = copy.deepcopy(cert)
        tamp_p["payload"]["hardware_spec_part_e"]["hbm_bytes_per_sec"] = 1
        tamp_p["payload_sha256"] = rv.canonical_sha256(tamp_p["payload"])
        tamp_p["certificate_sha256"] = rv.canonical_sha256({k: v for k, v in tamp_p.items() if k != "certificate_sha256"})
        _expect_err("PAYLOAD_RECOMPUTATION_MISMATCH", rv.verify_certificate_dict, tamp_p)

        tamp_m = copy.deepcopy(cert)
        tamp_m["novelty_tier"] = "N2"
        tamp_m["certificate_sha256"] = rv.canonical_sha256({k: v for k, v in tamp_m.items() if k != "certificate_sha256"})
        _expect_err("CERT_RECOMPUTATION_MISMATCH", rv.verify_certificate_dict, tamp_m)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cpath = root / "cert.json"
            buf = io.StringIO()
            with patch.object(sys, "stdout", buf):
                rc = rv.main(["--write", str(cpath)])
            _check(rc == 0 and "OK wrote" in buf.getvalue(), "CLI write ok")

            buf = io.StringIO()
            with patch.object(sys, "stdout", buf):
                rc = rv.main(["--check", str(cpath)])
            _check(rc == 0 and "OK verified" in buf.getvalue(), "CLI check text ok")

            buf = io.StringIO()
            with patch.object(sys, "stdout", buf):
                rc = rv.main(["--check", str(cpath), "--json"])
            _check(rc == 0 and json.loads(buf.getvalue())["valid"] is True, "CLI check json ok")

            buf = io.StringIO()
            with patch.object(sys, "stdout", buf):
                rc = rv.main(["--standalone"])
            _check(rc == 0 and "OK siliquant-roofline" in buf.getvalue(), "CLI standalone text ok")

            buf = io.StringIO()
            with patch.object(sys, "stdout", buf):
                rc = rv.main(["--standalone", "--json"])
            _check(rc == 0 and json.loads(buf.getvalue())["certificate_sha256"] == cert["certificate_sha256"], "CLI standalone json ok")

            pretty = root / "pretty.json"
            pretty.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
            err = io.StringIO()
            with patch.object(sys, "stderr", err):
                rc = rv.main(["--check", str(pretty)])
            _check(rc == 1 and "FAIL NON_CANONICAL_CERT_BYTES" in err.getvalue(), "CLI non-canonical rejected")

            sym = root / "sym.json"
            sym.symlink_to(cpath)
            err = io.StringIO()
            with patch.object(sys, "stderr", err):
                rc = rv.main(["--write", str(sym)])
            _check(rc == 1 and "FAIL SYMLINK_FORBIDDEN" in err.getvalue(), "CLI write symlink refused")

            # Strict argv validation
            for bad_argv, code in (
                ([123], "INVALID_STR_TYPE"),
                ([_StrSub("--standalone")], "INVALID_STR_TYPE"),
                ([chr(0xD800)], "INVALID_UTF8_SURROGATE"),
                ("bad", "INVALID_ARGV_TYPE"),
            ):
                eb = io.StringIO()
                with patch.object(sys, "stderr", eb):
                    rc_bad = rv.main(bad_argv)  # type: ignore[arg-type]
                _check(rc_bad == 1 and f"FAIL {code}" in eb.getvalue(), f"bad argv {code}")

            # Live subprocess check inside symlinked PWD fails closed with rc=1
            real_d = root / "real_d"
            real_d.mkdir()
            (real_d / "c.json").write_bytes(rv.canonical_json_bytes(cert) + b"\n")
            sym_d = root / "sym_d"
            sym_d.symlink_to(real_d)
            p_sym = subprocess.run(
                [sys.executable, "-I", "-O", "-B", "-W", "error", str(_HERE / "siliquant_issue23_25_roofline_verifier.py"), "--check", "c.json"],
                cwd=sym_d,
                env={**os.environ, "PWD": str(sym_d)},
                capture_output=True,
                text=True,
                check=False,
            )
            _check(p_sym.returncode == 1 and "SYMLINK_ANCESTOR_FORBIDDEN" in p_sym.stderr, "live symlinked PWD rc=1")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    raise SystemExit(0 if res.wasSuccessful() else 1)
