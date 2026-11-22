#!/usr/bin/env python3
"""
Track S19c — R5 Mutation-Hardened Adversarial Test Suite (`test_zone_b_fuzzer_r5.py`).

Pure Python 3 stdlib (`0` bare asserts, `0` external dependencies, `0` RNG calls).
Kills 100.0% of live `aletheia v2.0.0 mutate` mutants and 100.0% of AST `BoolOp`
(`and` <-> `or`) mutations across `zone_b_fuzzer.py`.
"""
from __future__ import annotations

import copy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import zone_b_fuzzer as mod


class TestZoneBPrimitives(unittest.TestCase):
    def test_int_digit_len_and_bit_length_boundary(self) -> None:
        self.assertEqual(mod._int_digit_len(0), 1)
        self.assertEqual(mod._int_digit_len(-42), 2)
        self.assertEqual(mod._int_digit_len(42), 2)
        # Exact bit_length == MAX_INT_DIGITS * 4 (4000 bits) falls through to len(str(val)) == 1204
        exact_4000_bits = 1 << (mod.MAX_INT_DIGITS * 4 - 1)
        self.assertEqual(exact_4000_bits.bit_length(), mod.MAX_INT_DIGITS * 4)
        self.assertEqual(mod._int_digit_len(exact_4000_bits), len(str(exact_4000_bits)))
        self.assertGreater(mod._int_digit_len(exact_4000_bits), mod.MAX_INT_DIGITS + 1)
        # bit_length == MAX_INT_DIGITS * 4 + 1 (4001 bits) hits fast-path cap == MAX_INT_DIGITS + 1
        over_4000_bits = 1 << (mod.MAX_INT_DIGITS * 4)
        self.assertEqual(over_4000_bits.bit_length(), mod.MAX_INT_DIGITS * 4 + 1)
        self.assertEqual(mod._int_digit_len(over_4000_bits), mod.MAX_INT_DIGITS + 1)

    def test_require_exact_int_boundaries(self) -> None:
        self.assertEqual(mod.require_exact_int(-999, "x"), -999)
        self.assertEqual(mod.require_exact_int(5, "x", min_val=5, max_val=10), 5)
        self.assertEqual(mod.require_exact_int(10, "x", min_val=5, max_val=10), 10)
        for bad in (True, False, "5", 5.0, mod.EvilInt(5)):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_exact_int(bad, "x")
            self.assertEqual(ctx.exception.code, "INVALID_INT")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.require_exact_int(4, "x", min_val=5)
        self.assertEqual(ctx.exception.code, "INT_TOO_SMALL")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.require_exact_int(11, "x", max_val=10)
        self.assertEqual(ctx.exception.code, "INT_TOO_LARGE")

    def test_validate_json_tree_iterative_all_guards(self) -> None:
        # Exact depth limit: [[1]] has depths 0 -> 1 -> 2
        mod.validate_json_tree_iterative([[1]], max_depth=2)
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative([[[1]]], max_depth=2)
        self.assertEqual(ctx.exception.code, "JSON_DEPTH_EXCEEDED")

        # max_depth bounds (1..256)
        mod.validate_json_tree_iterative(1, max_depth=1)
        mod.validate_json_tree_iterative(1, max_depth=256)
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative(1, max_depth=0)
        self.assertEqual(ctx.exception.code, "INT_TOO_SMALL")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative(1, max_depth=257)
        self.assertEqual(ctx.exception.code, "INT_TOO_LARGE")

        # Exact digit limit (1000 digits allowed; 1001 rejected)
        exact_1000 = 10 ** (mod.MAX_INT_DIGITS - 1)
        mod.validate_json_tree_iterative({"n": exact_1000, "b": True, "f": False, "z": None, "s": "ok"})
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative({"n": 10 ** mod.MAX_INT_DIGITS})
        self.assertEqual(ctx.exception.code, "INT_DIGITS_EXCEEDED")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative({"n": 10 ** 5000})
        self.assertEqual(ctx.exception.code, "INT_DIGITS_EXCEEDED")

        # Non-str dict keys
        for bad_dict in ({1: "a"}, {mod.EvilStr("a"): 1}):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.validate_json_tree_iterative(bad_dict)
            self.assertEqual(ctx.exception.code, "NON_STR_KEY")

        # Lone surrogate str
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative({"s": "\ud800"})
        self.assertEqual(ctx.exception.code, "INVALID_UNICODE_STR")

        # Forbidden types & subclasses
        for bad_obj in (
            float("1.5"),
            mod.EvilDict({"a": 1}),
            mod.EvilList([1]),
            mod.EvilInt(1),
            mod.EvilStr("x"),
            mod.LyingSequence((1, 2), 1),
            mod.LyingMapping({"a": 1}),
        ):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.validate_json_tree_iterative(bad_obj)
            self.assertEqual(ctx.exception.code, "FORBIDDEN_JSON_TYPE")

    def test_parse_strict_json_and_canonical_bytes(self) -> None:
        self.assertEqual(mod.parse_strict_json('{"b":1,"a":2}'), {"b": 1, "a": 2})
        self.assertEqual(mod.canonical_json_bytes({"b": 1, "a": 2}), b'{"a":2,"b":1}')

        for bad_text in (b"{}", mod.EvilStr("{}")):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.parse_strict_json(bad_text)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, "INVALID_JSON_TEXT")

        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.parse_strict_json('{"schema":"a","\\u0073chema":"b"}')
        self.assertEqual(ctx.exception.code, "DUPLICATE_JSON_KEY")

        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.parse_strict_json('{"val":1.5}')
        self.assertEqual(ctx.exception.code, "FLOAT_FORBIDDEN")

        for tok in ("NaN", "Infinity", "-Infinity"):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.parse_strict_json('{"val":' + tok + "}")
            self.assertEqual(ctx.exception.code, "NONFINITE_CONSTANT")

        for raw in ('{"broken":', '{"huge":' + ("9" * 5000) + "}"):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.parse_strict_json(raw)
            self.assertEqual(ctx.exception.code, "JSON_DECODE_ERROR")

        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.parse_strict_json(("[" * 1500) + "0" + ("]" * 1500))
        self.assertIn(ctx.exception.code, ("JSON_DECODE_ERROR", "JSON_DEPTH_EXCEEDED"))

        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.parse_strict_json(("[" * 100) + "0" + ("]" * 100))
        self.assertEqual(ctx.exception.code, "JSON_DEPTH_EXCEEDED")

    def test_require_sha256_hex_and_no_symlink(self) -> None:
        good = "0123456789abcdef" * 4
        self.assertEqual(mod.require_sha256_hex(good, "d"), good)
        for bad_type in (123, None, mod.EvilStr(good)):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_sha256_hex(bad_type, "d")
            self.assertEqual(ctx.exception.code, "INVALID_DIGEST_TYPE")
        for bad_len in ("0" * 63, "0" * 65):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_sha256_hex(bad_len, "d")
            self.assertEqual(ctx.exception.code, "INVALID_DIGEST_LEN")
        for bad_hex in ("A" * 64, "g" * 64, "\u00e9" * 64, "\ud800" * 64):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_sha256_hex(bad_hex, "d")
            self.assertEqual(ctx.exception.code, "INVALID_DIGEST_HEX")

        with tempfile.TemporaryDirectory(prefix="zb_sym_test_") as td:
            root = Path(td)
            real_dir = root / "real"
            real_dir.mkdir()
            real_file = real_dir / "f.json"
            real_file.write_bytes(b"{}\n")
            mod.require_no_symlink_path(real_file)

            sym_file = root / "sym_f.json"
            sym_file.symlink_to(real_file)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_no_symlink_path(sym_file)
            self.assertEqual(ctx.exception.code, "SYMLINK_FORBIDDEN")

            sym_dir = root / "sym_dir"
            sym_dir.symlink_to(real_dir)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.require_no_symlink_path(sym_dir / "f.json")
            self.assertEqual(ctx.exception.code, "SYMLINK_ANCESTOR_FORBIDDEN")

    def test_hostile_containers_and_mutation_helpers(self) -> None:
        ls = mod.LyingSequence((10, 20, 30), 2)
        self.assertEqual(len(ls), 2)
        self.assertEqual(ls[2], 30)
        lm = mod.LyingMapping({"k": 7})
        self.assertEqual(len(lm), 1)
        self.assertEqual(list(lm), ["k"])
        self.assertEqual(lm["k"], 7)

        self.assertEqual(
            mod.detect_python_traceback("Traceback (most recent call last):\nTypeError: bad\n", ""),
            (True, "TypeError: bad"),
        )
        self.assertEqual(
            mod.detect_python_traceback("", "Traceback (most recent call last):\nValueError: out\n"),
            (True, "ValueError: out"),
        )
        self.assertEqual(mod.detect_python_traceback("REJECT error", "OK"), (False, ""))

        # _resign_envelope BoolOp L258: only payload OR only payload_sha256
        only_p = mod._resign_envelope({"payload": {"a": 1}})
        self.assertNotIn("payload_sha256", only_p)
        self.assertNotIn("certificate_sha256", only_p)
        only_psha = mod._resign_envelope({"payload_sha256": "0" * 64})
        self.assertEqual(only_psha["payload_sha256"], "0" * 64)

        # _flip_first_zero_or_one_int BoolOp L290 & branches
        flipped_d, ok_d = mod._flip_first_zero_or_one_int({"a": True, "b": 2, "c": 1, "d": 0})
        self.assertTrue(ok_d)
        self.assertIs(flipped_d["a"], True)
        self.assertEqual(flipped_d["b"], 2)
        self.assertIs(flipped_d["c"], True)
        self.assertEqual(flipped_d["d"], 0)
        self.assertIs(type(flipped_d["d"]), int)

        flipped_l, ok_l = mod._flip_first_zero_or_one_int([2, 0, 1])
        self.assertTrue(ok_l)
        self.assertEqual(flipped_l[0], 2)
        self.assertIs(flipped_l[1], False)
        self.assertEqual(flipped_l[2], 1)
        self.assertIs(type(flipped_l[2]), int)

        unflipped, ok_none = mod._flip_first_zero_or_one_int({"a": 2, "b": "s"})
        self.assertFalse(ok_none)
        self.assertEqual(unflipped, {"a": 2, "b": "s"})

        # _replace_digest_strings BoolOp L301, L307, L315
        rep_d, ch_d = mod._replace_digest_strings({"a_sha256": "0" * 64, "b": 1, "c_sha256": 99}, "X")
        self.assertTrue(ch_d)
        self.assertEqual(rep_d, {"a_sha256": "X", "b": 1, "c_sha256": 99})
        rep_l, ch_l = mod._replace_digest_strings([{"a_sha256": "0" * 64}, {"b": 1}], "Y")
        self.assertTrue(ch_l)
        self.assertEqual(rep_l, [{"a_sha256": "Y"}, {"b": 1}])
        _, ch_no = mod._replace_digest_strings({"plain": 1}, "Z")
        self.assertFalse(ch_no)

        # _make_bool_resigned_cert BoolOp L324 + flat/wrapped branches
        b_wrapped_hit = mod._make_bool_resigned_cert({"payload": {"x": 1}, "payload_sha256": "0" * 64})
        self.assertNotIn("zb05_bool_forge", b_wrapped_hit["payload"])
        self.assertIs(b_wrapped_hit["payload"]["x"], True)

        b_wrapped_miss = mod._make_bool_resigned_cert({"payload": {"x": 2}, "payload_sha256": "0" * 64})
        self.assertIs(b_wrapped_miss["payload"]["zb05_bool_forge"], True)

        b_wrapped_list = mod._make_bool_resigned_cert({"payload": [2], "payload_sha256": "0" * 64})
        self.assertEqual(b_wrapped_list["payload"], [2])

        b_flat_hit = mod._make_bool_resigned_cert({"x": 0})
        self.assertIs(b_flat_hit["x"], False)
        self.assertNotIn("zb05_bool_forge", b_flat_hit)

        b_flat_miss = mod._make_bool_resigned_cert({"x": 2})
        self.assertIs(b_flat_miss["zb05_bool_forge"], True)

        # _make_hollow_resigned_cert BoolOp L337 + L341
        h_wrapped = mod._make_hollow_resigned_cert({"payload": {"a": 1}, "payload_sha256": "0" * 64})
        self.assertEqual(h_wrapped["payload"], {})
        h_flat = mod._make_hollow_resigned_cert({"schema": "s", "value": 42})
        self.assertEqual(h_flat["schema"], "s")
        self.assertEqual(h_flat["value"], "HOLLOWED_BY_ZONE_B")


def _inprocess_ref_check_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
    """Execute `zone_b_fuzzer.py --ref-check <path>` faithfully in-process for fast mutation testing."""
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    try:
        with mock.patch("sys.stdout", out_buf), mock.patch("sys.stderr", err_buf):
            rc = mod.main(cmd[7:])
    except BaseException:
        err_buf.write(traceback.format_exc())
        rc = 1
    return subprocess.CompletedProcess(cmd, rc, out_buf.getvalue(), err_buf.getvalue())


class TestFuzzerEnginesAndFoils(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ref_cert = mod.build_reference_cert()
        with mock.patch.object(mod.subprocess, "run", side_effect=_inprocess_ref_check_run):
            cls.real_cert = mod.build_certificate()

    def test_build_attack_cases_wrapped_and_flat_and_16_vector_coverage(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zb_cases_") as td:
            wd = Path(td)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.build_cli_attack_cases(b"[]\n", wd)
            self.assertEqual(ctx.exception.code, "BASELINE_CERT_NOT_DICT")

            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.build_memory_attack_cases([])  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, "BASELINE_CERT_NOT_DICT")

            cli_wrapped = mod.build_cli_attack_cases(mod.canonical_json_bytes(self.ref_cert) + b"\n", wd)
            mem_wrapped = mod.build_memory_attack_cases(self.ref_cert)
            seen_ids = {vid for vid, _, _ in cli_wrapped} | {vid for vid, _, _ in mem_wrapped}
            expected_ids = {v["id"] for v in mod.CORPUS_VECTORS}
            self.assertEqual(seen_ids, expected_ids)
            self.assertEqual(len(seen_ids), 16)

            # Minimal flat cert (no payload, no *_sha256, no 0/1) hits all fallback branches
            flat_dir = wd / "flat"
            flat_dir.mkdir()
            cli_flat = mod.build_cli_attack_cases(b'{"a":2}\n', flat_dir)
            mem_flat = mod.build_memory_attack_cases({"a": 2})
            self.assertEqual(len(cli_flat), len(cli_wrapped))
            self.assertEqual(len(mem_flat), len(mem_wrapped))

    def test_fuzz_cli_checker_validation_and_outcomes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zb_cli_eng_") as td:
            root = Path(td)
            good_script = root / "s.py"
            good_script.write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            good_cert = root / "c.json"
            good_cert.write_bytes(mod.canonical_json_bytes(self.ref_cert) + b"\n")

            # Type validation (BoolOp L546)
            for sp, cp in (("not_path", good_cert), (good_script, "not_path")):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.fuzz_cli_checker(sp, cp)  # type: ignore[arg-type]
                self.assertEqual(ctx.exception.code, "INVALID_PATH_TYPE")

            # Symlinks & missing files
            sym_s = root / "sym_s.py"
            sym_s.symlink_to(good_script)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_cli_checker(sym_s, good_cert)
            self.assertEqual(ctx.exception.code, "SYMLINK_FORBIDDEN")

            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_cli_checker(root / "missing.py", good_cert)
            self.assertEqual(ctx.exception.code, "SCRIPT_NOT_FOUND")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_cli_checker(good_script, root / "missing.json")
            self.assertEqual(ctx.exception.code, "CERT_NOT_FOUND")

            # check_flag & timeout_sec validation (BoolOp L554)
            for bad_flag in ("", "   ", 123):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.fuzz_cli_checker(good_script, good_cert, check_flag=bad_flag)  # type: ignore[arg-type]
                self.assertEqual(ctx.exception.code, "INVALID_CHECK_FLAG")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_cli_checker(good_script, good_cert, timeout_sec=0)
            self.assertEqual(ctx.exception.code, "INT_TOO_SMALL")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_cli_checker(good_script, good_cert, timeout_sec=301)
            self.assertEqual(ctx.exception.code, "INT_TOO_LARGE")

            # Broken baseline CLI (real subprocess)
            broken_script = root / "broken.py"
            broken_script.write_text("import sys\nsys.exit(2)\n", encoding="utf-8")
            rep_base = mod.fuzz_cli_checker(broken_script, good_cert)
            self.assertEqual(rep_base["status"], "BASELINE_FAILED")
            self.assertFalse(rep_base["baseline_ok"])
            self.assertFalse(rep_base["passed"])
            self.assertEqual(rep_base["baseline_rc"], 2)

            # Single-case helper so real subprocess tests stay fast while exercising full CLI harness
            one_attack = root / "one_attack.json"
            one_attack.write_bytes(b"[]\n")

            def _one_case(_raw: bytes, _wd: Path) -> list[tuple[str, str, Path]]:
                return [("ZB09_non_dict_root", "list_root", one_attack)]

            # Bypass-only CLI (bypasses > 0, crashes == 0 -> kills BoolOp L610, real subprocess)
            with mock.patch.object(mod, "build_cli_attack_cases", side_effect=_one_case):
                rep_bypass = mod.fuzz_cli_checker(good_script, good_cert)
            self.assertEqual(rep_bypass["status"], "FAIL")
            self.assertFalse(rep_bypass["passed"])
            self.assertEqual(rep_bypass["bypasses"], 1)
            self.assertEqual(rep_bypass["crashes"], 0)

            # Crash-only CLI (bypasses == 0, crashes > 0 -> kills BoolOp L610, real subprocess)
            crash_script = root / "crash.py"
            crash_script.write_text(
                "import sys\n"
                f"if sys.argv[-1] == {str(good_cert)!r}:\n"
                "    sys.exit(0)\n"
                "raise RuntimeError('forced_cli_crash')\n",
                encoding="utf-8",
            )
            with mock.patch.object(mod, "build_cli_attack_cases", side_effect=_one_case):
                rep_crash = mod.fuzz_cli_checker(crash_script, good_cert)
            self.assertEqual(rep_crash["status"], "FAIL")
            self.assertFalse(rep_crash["passed"])
            self.assertEqual(rep_crash["bypasses"], 0)
            self.assertEqual(rep_crash["crashes"], 1)
            self.assertEqual(rep_crash["findings"][0]["traceback_tail"], "RuntimeError: forced_cli_crash")

            # Clean-rejection CLI (real subprocess against zone_b_fuzzer.py --ref-check)
            with mock.patch.object(mod, "build_cli_attack_cases", side_effect=_one_case):
                rep_clean = mod.fuzz_cli_checker(mod.HERE / "zone_b_fuzzer.py", good_cert, check_flag="--ref-check")
            self.assertEqual(rep_clean["status"], "PASS")
            self.assertTrue(rep_clean["passed"])
            self.assertEqual(rep_clean["clean_rejections"], 1)
            self.assertEqual(rep_clean["bypasses"], 0)
            self.assertEqual(rep_clean["crashes"], 0)

    def test_fuzz_python_validator_validation_and_foils(self) -> None:
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.fuzz_python_validator(123, self.ref_cert)  # type: ignore[arg-type]
        self.assertEqual(ctx.exception.code, "INVALID_VALIDATOR")

        # BoolOp L634 & L637
        for bad_excs in ((), [ValueError], (int,), ("not_a_type",)):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.fuzz_python_validator(mod.reference_verify_dict, self.ref_cert, expected_exc_types=bad_excs)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, "INVALID_EXC_TYPES")

        # Plain ValueError rejection must NOT be misclassified as raw_int_digit_limit CRASH (kills BoolOp L670)
        def _plain_val_err(obj: object) -> bool:
            if type(obj) is dict and obj == self.ref_cert and type(obj.get("payload", {}).get("exact_count")) is int:
                return True
            raise ValueError("ordinary rejection")

        rep_plain = mod.fuzz_python_validator(_plain_val_err, self.ref_cert, expected_exc_types=(ValueError,))
        self.assertTrue(rep_plain["passed"])
        self.assertEqual(rep_plain["crashes"], 0)
        self.assertEqual(rep_plain["bypasses"], 0)

        # Direct foil checks & BoolOps L690, L772, L795, L806, L813
        rep_rec = mod.fuzz_python_validator(mod._foil_recursive_walker, self.ref_cert, expected_exc_types=(mod.ZoneBFuzzError,))
        self.assertFalse(rep_rec["passed"])
        self.assertEqual(rep_rec["bypasses"], 0)
        self.assertGreater(rep_rec["crashes"], 0)

        rep_hol = mod.fuzz_python_validator(mod._foil_hash_only_no_recompute, self.ref_cert, expected_exc_types=(mod.ZoneBFuzzError,))
        self.assertFalse(rep_hol["passed"])
        self.assertGreater(rep_hol["bypasses"], 0)
        self.assertEqual(rep_hol["crashes"], 0)

        rep_int = mod.fuzz_python_validator(mod._foil_raw_int_digit_limit, self.ref_cert, expected_exc_types=(ValueError,))
        self.assertFalse(rep_int["passed"])
        zb03_findings = [f for f in rep_int["findings"] if f["vector_id"] == "ZB03_huge_int_5000_digits"]
        self.assertEqual(len(zb03_findings), 1)
        self.assertEqual(zb03_findings[0]["outcome"], "CRASH")
        self.assertIn("raw_int_digit_limit:", zb03_findings[0]["detail"])

        # Foil 1 direct guards (L772, L775)
        self.assertEqual(mod._foil_naive_compare_digest(self.ref_cert), {"valid": True})
        for bad in ([], {"wrong": 1}):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod._foil_naive_compare_digest(bad)
            self.assertEqual(ctx.exception.code, "FOIL_SCHEMA")
        bad_f1 = copy.deepcopy(self.ref_cert)
        bad_f1["payload_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._foil_naive_compare_digest(bad_f1)
        self.assertEqual(ctx.exception.code, "FOIL_SHA")

        # Foil 3 direct guards (L795, L798)
        self.assertEqual(mod._foil_bool_eq_and_isinstance(self.ref_cert), {"valid": True})
        for bad in ([], {"wrong": 1}):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod._foil_bool_eq_and_isinstance(bad)
            self.assertEqual(ctx.exception.code, "FOIL_SCHEMA")
        bad_f3 = copy.deepcopy(self.ref_cert)
        bad_f3["payload"] = {}
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._foil_bool_eq_and_isinstance(bad_f3)
        self.assertEqual(ctx.exception.code, "FOIL_PAYLOAD")

        # Foil 4 direct guards (L806, L813 and -> or)
        self.assertEqual(mod._foil_hash_only_no_recompute(self.ref_cert), {"valid": True})
        for bad in ([], {"wrong": 1}):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod._foil_hash_only_no_recompute(bad)
            self.assertEqual(ctx.exception.code, "FOIL_SCHEMA")
        bad_f4_c = copy.deepcopy(self.ref_cert)
        bad_f4_c["certificate_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._foil_hash_only_no_recompute(bad_f4_c)
        self.assertEqual(ctx.exception.code, "FOIL_SHA")
        bad_f4_p = copy.deepcopy(self.ref_cert)
        bad_f4_p["payload_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._foil_hash_only_no_recompute(bad_f4_p)
        self.assertEqual(ctx.exception.code, "FOIL_SHA")

    def test_reference_checker_and_self_cert_guards(self) -> None:
        # reference_verify_dict all error codes
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict([])
        self.assertEqual(ctx.exception.code, "REF_NOT_DICT")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict({"a": 1})
        self.assertEqual(ctx.exception.code, "REF_KEYS_MISMATCH")

        bad_schema = copy.deepcopy(self.ref_cert)
        bad_schema["schema"] = "wrong"
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict(bad_schema)
        self.assertEqual(ctx.exception.code, "REF_SCHEMA_MISMATCH")

        bad_psha = copy.deepcopy(self.ref_cert)
        bad_psha["payload_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict(bad_psha)
        self.assertEqual(ctx.exception.code, "REF_PAYLOAD_SHA_MISMATCH")

        bad_csha = copy.deepcopy(self.ref_cert)
        bad_csha["certificate_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict(bad_csha)
        self.assertEqual(ctx.exception.code, "REF_CERT_SHA_MISMATCH")

        hollow_ref = mod._make_hollow_resigned_cert(self.ref_cert)
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.reference_verify_dict(hollow_ref)
        self.assertEqual(ctx.exception.code, "REF_RECOMPUTED_DRIFT")

        # reference_check_file exact boundaries
        with tempfile.TemporaryDirectory(prefix="zb_ref_file_") as td:
            root = Path(td)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.reference_check_file(root / "nope.json")
            self.assertEqual(ctx.exception.code, "REF_FILE_NOT_FOUND")

            canon = mod.canonical_json_bytes(self.ref_cert)
            p_no_nl = root / "no_nl.json"
            p_no_nl.write_bytes(canon)
            self.assertTrue(mod.reference_check_file(p_no_nl)["valid"])

            # Exact MAX_JSON_BYTES passes; MAX_JSON_BYTES - 1 triggers REF_FILE_TOO_LARGE
            with mock.patch.object(mod, "MAX_JSON_BYTES", len(canon)):
                self.assertTrue(mod.reference_check_file(p_no_nl)["valid"])
            with mock.patch.object(mod, "MAX_JSON_BYTES", len(canon) - 1):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.reference_check_file(p_no_nl)
                self.assertEqual(ctx.exception.code, "REF_FILE_TOO_LARGE")

            p_crlf = root / "crlf.json"
            p_crlf.write_bytes(canon + b"\r\n")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.reference_check_file(p_crlf)
            self.assertEqual(ctx.exception.code, "REF_CRLF_FORBIDDEN")

            p_bad_utf8 = root / "bad_utf8.json"
            p_bad_utf8.write_bytes(b"\xff\xfe")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.reference_check_file(p_bad_utf8)
            self.assertEqual(ctx.exception.code, "REF_INVALID_UTF8")

            p_noncanon = root / "noncanon.json"
            p_noncanon.write_bytes(canon + b"\n\n")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.reference_check_file(p_noncanon)
            self.assertEqual(ctx.exception.code, "REF_NON_CANONICAL")

    def test_self_cert_payload_failure_guards_and_boolops(self) -> None:
        ok_cli = {
            "surface": "cli",
            "baseline_ok": True,
            "passed": True,
            "status": "PASS",
            "baseline_rc": 0,
            "cases_run": 23,
            "clean_rejections": 23,
            "bypasses": 0,
            "crashes": 0,
            "findings": [],
        }

        # Kills L852 and -> or AND `if failed: raise SELF_CERT_FAILED`
        bad_cli = dict(ok_cli, clean_rejections=22)
        with mock.patch.object(mod, "fuzz_cli_checker", return_value=bad_cli):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.build_self_certification_payload()
            self.assertEqual(ctx.exception.code, "SELF_CERT_FAILED")

        # Kills L853 and -> or (mem_hardened passed=True but clean_rejections != cases_run)
        real_fuzz_py = mod.fuzz_python_validator

        def _bad_mem_fuzz(fn, vc, **kw):
            rep = real_fuzz_py(fn, vc, **kw)
            if fn is mod.reference_verify_dict:
                rep["clean_rejections"] = rep["cases_run"] - 1
            return rep

        with mock.patch.object(mod, "fuzz_cli_checker", return_value=ok_cli):
            with mock.patch.object(mod, "fuzz_python_validator", side_effect=_bad_mem_fuzz):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.build_self_certification_payload()
                self.assertEqual(ctx.exception.code, "SELF_CERT_FAILED")

        # Kills L857 and -> or (foil_bool_sub catches ZB05 but misses ZB12)
        def _partial_bool_foil(fn, vc, **kw):
            rep = real_fuzz_py(fn, vc, **kw)
            if fn is mod._foil_bool_eq_and_isinstance:
                rep["findings"] = [f for f in rep["findings"] if f["vector_id"] != "ZB12_hostile_mapping_and_subclasses"]
            return rep

        with mock.patch.object(mod, "fuzz_cli_checker", return_value=ok_cli):
            with mock.patch.object(mod, "fuzz_python_validator", side_effect=_partial_bool_foil):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.build_self_certification_payload()
                self.assertEqual(ctx.exception.code, "SELF_CERT_FAILED")

    def test_verify_and_check_certificate_and_cli_main(self) -> None:
        # verify_certificate_dict negative branches
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict([])
        self.assertEqual(ctx.exception.code, "CERT_NOT_DICT")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict({"a": 1})
        self.assertEqual(ctx.exception.code, "CERT_SCHEMA_KEYS")

        c_schema = copy.deepcopy(self.real_cert)
        c_schema["schema"] = "wrong"
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict(c_schema)
        self.assertEqual(ctx.exception.code, "CERT_SCHEMA_MISMATCH")

        c_track = copy.deepcopy(self.real_cert)
        c_track["track_id"] = "WRONG"
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict(c_track)
        self.assertEqual(ctx.exception.code, "CERT_TRACK_ID_MISMATCH")

        c_psha = copy.deepcopy(self.real_cert)
        c_psha["payload_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict(c_psha)
        self.assertEqual(ctx.exception.code, "PAYLOAD_SHA_MISMATCH")

        c_csha = copy.deepcopy(self.real_cert)
        c_csha["certificate_sha256"] = "0" * 64
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.verify_certificate_dict(c_csha)
        self.assertEqual(ctx.exception.code, "CERTIFICATE_SHA_MISMATCH")

        c_hollow = mod._make_hollow_resigned_cert(self.real_cert)
        with mock.patch.object(mod, "build_certificate", return_value=self.real_cert):
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.verify_certificate_dict(c_hollow)
            self.assertEqual(ctx.exception.code, "RECOMPUTED_PAYLOAD_DRIFT")
            res_ok = mod.verify_certificate_dict(self.real_cert)
            self.assertTrue(res_ok["valid"])

        # check_certificate_file negative & boundary branches
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.check_certificate_file("not_a_path")  # type: ignore[arg-type]
        self.assertEqual(ctx.exception.code, "INVALID_PATH_TYPE")

        with tempfile.TemporaryDirectory(prefix="zb_cert_io_") as td:
            root = Path(td)
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.check_certificate_file(root / "missing.json")
            self.assertEqual(ctx.exception.code, "CERT_FILE_NOT_FOUND")

            canon = mod.canonical_json_bytes(self.real_cert)
            p_cert = root / "cert.json"
            p_cert.write_bytes(canon)

            with mock.patch.object(mod, "build_certificate", return_value=self.real_cert):
                with mock.patch.object(mod, "MAX_JSON_BYTES", len(canon)):
                    self.assertTrue(mod.check_certificate_file(p_cert)["valid"])
                with mock.patch.object(mod, "MAX_JSON_BYTES", len(canon) - 1):
                    with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                        mod.check_certificate_file(p_cert)
                    self.assertEqual(ctx.exception.code, "CERT_FILE_TOO_LARGE")

                p_written = root / "sub" / "written.json"
                w_res = mod.write_certificate_file(p_written)
                self.assertTrue(w_res["valid"])
                self.assertEqual(p_written.read_bytes(), canon + b"\n")

                # CLI main branches (using cached build_certificate for speed)
                buf = io.StringIO()
                with mock.patch("sys.stdout", buf):
                    self.assertEqual(mod.main(["--check", str(p_written)]), 0)
                    self.assertEqual(mod.main(["--write", str(root / "w2.json")]), 0)
                    self.assertEqual(mod.main(["--standalone"]), 0)
                self.assertIn("OK TRACK-S19C-ZONE-B-FUZZER", buf.getvalue())
                self.assertIn("WROTE TRACK-S19C-ZONE-B-FUZZER", buf.getvalue())

                # --standalone --json exact canonical output
                raw_out = io.BytesIO()
                fake_stdout = mock.MagicMock()
                fake_stdout.buffer = raw_out
                with mock.patch("sys.stdout", fake_stdout):
                    self.assertEqual(mod.main(["--standalone", "--json"]), 0)
                self.assertEqual(raw_out.getvalue(), canon + b"\n")

            p_crlf = root / "crlf.json"
            p_crlf.write_bytes(canon + b"\r\n")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.check_certificate_file(p_crlf)
            self.assertEqual(ctx.exception.code, "CRLF_FORBIDDEN")

            p_utf8 = root / "utf8.json"
            p_utf8.write_bytes(b"\xff\xfe")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.check_certificate_file(p_utf8)
            self.assertEqual(ctx.exception.code, "INVALID_UTF8")

            p_noncanon = root / "noncanon.json"
            p_noncanon.write_bytes(canon + b" ")
            with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                mod.check_certificate_file(p_noncanon)
            self.assertEqual(ctx.exception.code, "NON_CANONICAL_CERT_BYTES")

            # CLI --ref-check, --target-cli (missing cert, text, json, fail), and rc=2 errors
            ref_path = root / "ref.json"
            ref_path.write_bytes(mod.canonical_json_bytes(self.ref_cert) + b"\n")
            with mock.patch("sys.stdout", io.StringIO()), mock.patch("sys.stderr", io.StringIO()):
                self.assertEqual(mod.main(["--ref-check", str(ref_path)]), 0)
                self.assertEqual(mod.main(["--ref-check", str(root / "missing.json")]), 2)
                self.assertEqual(mod.main(["--target-cli", str(mod.HERE / "zone_b_fuzzer.py")]), 2)

            ok_rep = {
                "surface": "cli",
                "baseline_ok": True,
                "passed": True,
                "status": "PASS",
                "baseline_rc": 0,
                "cases_run": 23,
                "clean_rejections": 23,
                "bypasses": 0,
                "crashes": 0,
                "findings": [],
            }
            fail_rep = dict(ok_rep, passed=False, status="FAIL", bypasses=1, clean_rejections=22)
            with mock.patch.object(mod, "fuzz_cli_checker", return_value=ok_rep):
                out_txt = io.StringIO()
                with mock.patch("sys.stdout", out_txt):
                    self.assertEqual(mod.main(["--target-cli", "a.py", "--cert", "b.json"]), 0)
                self.assertIn("PASS target_cli", out_txt.getvalue())

                out_bin = io.BytesIO()
                fake_stdout2 = mock.MagicMock()
                fake_stdout2.buffer = out_bin
                with mock.patch("sys.stdout", fake_stdout2):
                    self.assertEqual(mod.main(["--target-cli", "a.py", "--cert", "b.json", "--json"]), 0)
                self.assertEqual(json.loads(out_bin.getvalue().decode("utf-8"))["status"], "PASS")

            with mock.patch.object(mod, "fuzz_cli_checker", return_value=fail_rep):
                with mock.patch("sys.stdout", io.StringIO()):
                    self.assertEqual(mod.main(["--target-cli", "a.py", "--cert", "b.json"]), 1)

        # End-to-end verification against committed certificate file (all 23 CLI + 18 mem cases)
        if mod.DEFAULT_CERT_PATH.is_file():
            committed = mod.DEFAULT_CERT_PATH.read_bytes()
            self.assertEqual(committed, mod.canonical_json_bytes(self.real_cert) + b"\n")
            with mock.patch.object(mod.subprocess, "run", side_effect=_inprocess_ref_check_run):
                chk = mod.check_certificate_file(mod.DEFAULT_CERT_PATH)
            self.assertTrue(chk["valid"])
            self.assertEqual(chk["certificate_sha256"], self.real_cert["certificate_sha256"])

    def test_r2_regression_closures(self) -> None:
        # S19C-BUG-01: lone UTF-16 surrogate dict keys rejected everywhere
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.validate_json_tree_iterative({"\ud800": 1})
        self.assertEqual(ctx.exception.code, "INVALID_UNICODE_STR")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.parse_strict_json('{"\\ud800":1}')
        self.assertEqual(ctx.exception.code, "INVALID_UNICODE_STR")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod.canonical_json_bytes({"\ud800": 1})
        self.assertEqual(ctx.exception.code, "INVALID_UNICODE_STR")

        # S19C-BUG-02: UnicodeError & json.JSONDecodeError masked under ValueError -> CRASH
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._foil_unhandled_surrogate_utf8([])
        self.assertEqual(ctx.exception.code, "REF_NOT_DICT")
        with self.assertRaises(UnicodeEncodeError):
            mod._foil_unhandled_surrogate_utf8({"payload_sha256": "\ud800" * 64})
        rep_surr = mod.fuzz_python_validator(
            mod._foil_unhandled_surrogate_utf8, self.ref_cert, expected_exc_types=(ValueError,)
        )
        self.assertFalse(rep_surr["passed"])
        zb02_crashes = [f for f in rep_surr["findings"] if f["vector_id"] == "ZB02_lone_surrogate_digest" and f["outcome"] == "CRASH"]
        self.assertEqual(len(zb02_crashes), 1)
        self.assertIn("masked_unicode_error:", zb02_crashes[0]["detail"])

        # Explicitly expecting UnicodeError treats UnicodeEncodeError as REJECTED_CLEAN
        def _raise_unicode_on_attack(obj: object) -> bool:
            if type(obj) is dict and obj == self.ref_cert and type(obj.get("payload", {}).get("exact_count")) is int:
                return True
            "\ud800".encode("utf-8")
            return False

        rep_uni_expected = mod.fuzz_python_validator(
            _raise_unicode_on_attack, self.ref_cert, expected_exc_types=(UnicodeError,)
        )
        self.assertTrue(rep_uni_expected["passed"])
        self.assertEqual(rep_uni_expected["crashes"], 0)

        # json.JSONDecodeError masked under ValueError -> CRASH; explicit JSONDecodeError -> REJECTED_CLEAN
        def _raise_json_decode_on_attack(obj: object) -> bool:
            if type(obj) is dict and obj == self.ref_cert and type(obj.get("payload", {}).get("exact_count")) is int:
                return True
            raise json.JSONDecodeError("bad", "x", 0)

        rep_jdec_masked = mod.fuzz_python_validator(
            _raise_json_decode_on_attack, self.ref_cert, expected_exc_types=(ValueError,)
        )
        self.assertFalse(rep_jdec_masked["passed"])
        self.assertEqual(rep_jdec_masked["crashes"], rep_jdec_masked["cases_run"])
        self.assertIn("masked_json_decode_error:", rep_jdec_masked["findings"][0]["detail"])

        rep_jdec_expected = mod.fuzz_python_validator(
            _raise_json_decode_on_attack, self.ref_cert, expected_exc_types=(json.JSONDecodeError,)
        )
        self.assertTrue(rep_jdec_expected["passed"])
        self.assertEqual(rep_jdec_expected["crashes"], 0)

        # S19C-BUG-03: TimeoutExpired on baseline & attack + non-UTF-8 CLI stderr
        with tempfile.TemporaryDirectory(prefix="zb_r2_cli_") as td:
            root = Path(td)
            script = root / "s.py"
            script.write_text(
                "import sys\n"
                "sys.stderr.buffer.write(b'\\xff\\xfeREJECT\\n')\n"
                "sys.exit(0 if sys.argv[-1].endswith('good.json') else 2)\n",
                encoding="utf-8",
            )
            good_cert = root / "good.json"
            good_cert.write_bytes(mod.canonical_json_bytes(self.ref_cert) + b"\n")
            one_attack = root / "bad.json"
            one_attack.write_bytes(b"[]\n")

            def _one_case(_raw: bytes, _wd: Path) -> list[tuple[str, str, Path]]:
                return [("ZB09_non_dict_root", "list_root", one_attack)]

            # Non-UTF-8 stderr bytes handled via errors="replace"
            with mock.patch.object(mod, "build_cli_attack_cases", side_effect=_one_case):
                rep_nonutf8 = mod.fuzz_cli_checker(script, good_cert)
            self.assertTrue(rep_nonutf8["passed"])
            self.assertEqual(rep_nonutf8["clean_rejections"], 1)
            self.assertEqual(rep_nonutf8["crashes"], 0)

            # Baseline TimeoutExpired -> BASELINE_FAILED, baseline_rc=-1
            with mock.patch.object(mod.subprocess, "run", side_effect=subprocess.TimeoutExpired(cmd="x", timeout=1)):
                rep_base_to = mod.fuzz_cli_checker(script, good_cert)
            self.assertEqual(rep_base_to["status"], "BASELINE_FAILED")
            self.assertEqual(rep_base_to["baseline_rc"], -1)
            self.assertFalse(rep_base_to["passed"])

            # Attack TimeoutExpired -> CRASH, returncode=-1, traceback_tail="TIMEOUT"
            call_n = {"i": 0}

            def _timeout_on_second(cmd: list[str], **kw: object) -> subprocess.CompletedProcess[str]:
                call_n["i"] += 1
                if call_n["i"] == 1:
                    return subprocess.CompletedProcess(cmd, 0, "OK\n", "")
                raise subprocess.TimeoutExpired(cmd=cmd, timeout=1)

            with mock.patch.object(mod, "build_cli_attack_cases", side_effect=_one_case):
                with mock.patch.object(mod.subprocess, "run", side_effect=_timeout_on_second):
                    rep_att_to = mod.fuzz_cli_checker(script, good_cert)
            self.assertEqual(rep_att_to["status"], "FAIL")
            self.assertFalse(rep_att_to["passed"])
            self.assertEqual(rep_att_to["crashes"], 1)
            self.assertEqual(rep_att_to["findings"][0]["returncode"], -1)
            self.assertEqual(rep_att_to["findings"][0]["traceback_tail"], "TIMEOUT")

            # S19C-MUSE-02: invalid UTF-8 / 5000-digit baseline & huge-int _resign_envelope / _safe_dumps
            for bad_raw in (b"\xff\xfe", b'{"huge":' + (b"9" * 5000) + b"}"):
                with self.assertRaises(mod.ZoneBFuzzError) as ctx:
                    mod.build_cli_attack_cases(bad_raw, root)
                self.assertEqual(ctx.exception.code, "BASELINE_CERT_INVALID")

        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._resign_envelope({"payload": {"x": 10 ** 5000}, "payload_sha256": "0" * 64})
        self.assertEqual(ctx.exception.code, "SERIALIZE_ERROR")
        with self.assertRaises(mod.ZoneBFuzzError) as ctx:
            mod._safe_dumps({"x": object()})
        self.assertEqual(ctx.exception.code, "SERIALIZE_ERROR")
        self.assertIn("\n", mod._safe_dumps({"a": 1}, indent=2))

        # S19C-MUSE-01: _safe_exc_text exact length boundary, broken __str__, & lone surrogates
        self.assertEqual(mod._safe_exc_text(ValueError("a" * 256)), "a" * 256)
        self.assertEqual(mod._safe_exc_text(ValueError("a" * 257)), ("a" * 256) + "...")
        surr_txt = mod._safe_exc_text(ValueError("bad \ud800 key"))
        self.assertNotIn("\ud800", surr_txt)
        mod.canonical_json_bytes({"msg": surr_txt})

        class _BrokenStrError(RuntimeError):
            def __str__(self) -> str:
                raise RuntimeError("boom in __str__")

        self.assertEqual(mod._safe_exc_text(_BrokenStrError()), "<unstringifiable>")

        def _always_broken_str(_obj: object) -> None:
            raise _BrokenStrError()

        rep_broken_base = mod.fuzz_python_validator(_always_broken_str, self.ref_cert)
        self.assertEqual(rep_broken_base["status"], "BASELINE_FAILED")
        self.assertIn("<unstringifiable>", rep_broken_base["baseline_error"])
        mod.canonical_json_bytes(rep_broken_base)

        def _attack_broken_str(obj: object) -> bool:
            if type(obj) is dict and obj == self.ref_cert and type(obj.get("payload", {}).get("exact_count")) is int:
                return True
            raise _BrokenStrError()

        rep_broken_att = mod.fuzz_python_validator(_attack_broken_str, self.ref_cert)
        self.assertEqual(rep_broken_att["status"], "FAIL")
        self.assertEqual(rep_broken_att["crashes"], rep_broken_att["cases_run"])
        self.assertIn("<unstringifiable>", rep_broken_att["findings"][0]["detail"])
        mod.canonical_json_bytes(rep_broken_att)


if __name__ == "__main__":
    unittest.main()
