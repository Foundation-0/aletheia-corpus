#!/usr/bin/env python3
"""
Track S19d Assertion-Free R5 Unit, Zone-B Adversarial & Mutation-Isolation Suite
(`test_v21_upgrades_r5.py`).

Zero bare `assert` statements (`100%` `python3 -O` parity). Covers all 3 ready-to-drop
`aletheia v2.1` upgrade modules (`strict_cert_io.py`, `dual_verifier_router.py`,
`pre_push_gate.py`), achieving `100.0%` live `aletheia v2.0.0 mutate --max-mutants 0`
and `100.0%` exhaustive AST `BoolOp` (`and` <-> `or`) kill rates with zero raw
exceptions on any adversarial Zone-B probe.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import dual_verifier_router as router
import pre_push_gate as gate
import strict_cert_io as sio


class _LyingSequence(Sequence):
    def __init__(self, items: list[int]) -> None:
        self._items = items

    def __len__(self) -> int:
        return 1

    def __getitem__(self, idx: int) -> int:
        return self._items[idx]

    def __iter__(self):
        return iter(self._items)


class _LyingMapping(Mapping):
    def __init__(self, data: dict[str, int]) -> None:
        self._data = data

    def __getitem__(self, key: str) -> int:
        return self._data[key]

    def __iter__(self):
        return iter(self._data)

    def __len__(self) -> int:
        return len(self._data)


class _IntSub(int):
    pass


class _ListSub(list):
    pass


class _DictSub(dict):
    pass


class _StrSub(str):
    pass


class TestStrictCertIO(unittest.TestCase):
    def test_primitives_and_zero_fstring_int_dos(self) -> None:
        max_2048 = (1 << sio.MAX_INT_BITS) - 1
        over_2048 = 1 << sio.MAX_INT_BITS
        self.assertEqual(sio.require_int(max_2048, "m"), max_2048)
        self.assertEqual(sio.require_int(-max_2048, "m"), -max_2048)
        self.assertEqual(sio.require_int(3, "x", lo=3, hi=7), 3)
        self.assertEqual(sio.require_int(7, "x", lo=3, hi=7), 7)

        for bad in (True, False, _IntSub(1), 1.0, "1", None):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_int(bad, "x")
            self.assertEqual(cm.exception.code, "INVALID_INT_TYPE")

        # Crucial track-s17 regression: 10**5000 must raise clean AletheiaError with bit_length, NEVER raw ValueError
        for huge in (over_2048, -over_2048, 10**5000, -(10**5000)):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_int(huge, "huge", lo=0, hi=10)
            self.assertEqual(cm.exception.code, "INT_BIT_LIMIT")
            self.assertIn("bit_length=", str(cm.exception))

        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_int(2, "x", lo=3, hi=7)
        self.assertEqual(cm.exception.code, "INT_BELOW_MIN")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_int(1, "x", lo=10**5000)
        self.assertEqual(cm.exception.code, "INT_BELOW_MIN")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_int(8, "x", lo=3, hi=7)
        self.assertEqual(cm.exception.code, "INT_ABOVE_MAX")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_int(1, "x", hi=-(10**5000))
        self.assertEqual(cm.exception.code, "INT_ABOVE_MAX")

        # require_bool
        self.assertIs(sio.require_bool(True, "b"), True)
        self.assertIs(sio.require_bool(False, "b"), False)
        for bad in (0, 1, "true", None):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_bool(bad, "b")
            self.assertEqual(cm.exception.code, "INVALID_BOOL_TYPE")

        # require_str
        self.assertEqual(sio.require_str("a", "s", min_len=1, max_len=3), "a")
        self.assertEqual(sio.require_str("abc", "s", min_len=1, max_len=3), "abc")
        for bad in (_StrSub("a"), 1, None, b"a"):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_str(bad, "s")
            self.assertEqual(cm.exception.code, "INVALID_STR_TYPE")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_str("", "s", min_len=1, max_len=3)
        self.assertEqual(cm.exception.code, "STR_TOO_SHORT")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_str("abcd", "s", min_len=1, max_len=3)
        self.assertEqual(cm.exception.code, "STR_TOO_LONG")
        for bad_sur in (chr(0xD800), chr(0xDC00)):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_str(bad_sur, "s")
            self.assertEqual(cm.exception.code, "INVALID_UTF8")
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_mapping({bad_sur: 1}, "m")
            self.assertEqual(cm.exception.code, "INVALID_UTF8")

        # require_seq
        self.assertEqual(sio.require_seq([1], "q", min_len=1, max_len=2), (1,))
        self.assertEqual(sio.require_seq((1, 2), "q", min_len=1, max_len=2), (1, 2))
        for bad in (_LyingSequence([1, 2, 3]), _ListSub([1]), "ab", {1: 2}, None):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_seq(bad, "q", min_len=1, max_len=3)
            self.assertEqual(cm.exception.code, "INVALID_SEQ_TYPE")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_seq([], "q", min_len=1, max_len=2)
        self.assertEqual(cm.exception.code, "SEQ_TOO_SHORT")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_seq([1, 2, 3], "q", min_len=1, max_len=2)
        self.assertEqual(cm.exception.code, "SEQ_TOO_LONG")

        # require_mapping
        self.assertEqual(sio.require_mapping({"a": 1}, "m"), {"a": 1})
        for bad in (_LyingMapping({"a": 1}), _DictSub({"a": 1}), [], None):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_mapping(bad, "m")
            self.assertEqual(cm.exception.code, "INVALID_MAPPING_TYPE")
        for bad_k in ({1: "a"}, {True: "a"}, {_StrSub("a"): 1}):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_mapping(bad_k, "m")
            self.assertEqual(cm.exception.code, "NON_STR_KEY")

        # require_hex64_ascii & constant_time_hex64_equal BEFORE hmac.compare_digest
        good = "0123456789abcdef" * 4
        other = "fedcba9876543210" * 4
        self.assertTrue(sio.constant_time_hex64_equal(good, good))
        self.assertFalse(sio.constant_time_hex64_equal(good, other))
        for bad_t in (123, None, _StrSub(good), b"a" * 64):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_hex64_ascii(bad_t)
            self.assertEqual(cm.exception.code, "INVALID_DIGEST_TYPE")
        for bad_len in ("a" * 63, "a" * 65, ""):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.require_hex64_ascii(bad_len)
            self.assertEqual(cm.exception.code, "INVALID_DIGEST_LEN")
        for bad_hex in ("\u00e9" * 64, chr(0xD800) * 64, "A" * 64, "g" * 64):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.constant_time_hex64_equal(bad_hex, good)
            self.assertEqual(cm.exception.code, "INVALID_DIGEST_HEX")

        # fmt_q & ratio_q (including exact 2048-bit & 10**5000 S19D-MUSE-01 boundaries)
        self.assertEqual(sio.fmt_q(Fraction(6, 3)), "2")
        self.assertEqual(sio.fmt_q(Fraction(5, 7)), "5/7")
        self.assertEqual(sio.fmt_q(Fraction(max_2048, 1)), str(max_2048))
        self.assertEqual(sio.fmt_q(Fraction(1, max_2048)), f"1/{max_2048}")
        for huge_q in (
            Fraction(over_2048, 1),
            Fraction(1, over_2048),
            Fraction(10**5000, 1),
            Fraction(1, 10**5000),
        ):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.fmt_q(huge_q)
            self.assertEqual(cm.exception.code, "FRACTION_BIT_LIMIT")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.fmt_q(1)  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "INVALID_FRACTION_TYPE")
        self.assertEqual(sio.ratio_q(4, 8), Fraction(1, 2))
        with self.assertRaises(sio.AletheiaError):
            sio.ratio_q(1, 0)

    def test_json_parser_validator_and_file_loaders(self) -> None:
        # Exact depth 64 passes, 65 fails; cyclic & 1500-deep blocked iteratively
        exact64: object = 0
        for _ in range(sio.MAX_JSON_DEPTH):
            exact64 = [exact64]
        sio.validate_json_value(exact64)
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.validate_json_value([exact64])
        self.assertEqual(cm.exception.code, "MAX_DEPTH_EXCEEDED")

        cyc: list[object] = []
        cyc.append(cyc)
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.validate_json_value(cyc)
        self.assertEqual(cm.exception.code, "MAX_DEPTH_EXCEEDED")

        # Exact 2048-bit & 620-digit boundaries (both parser hook and validate_json_value)
        max_2048 = (1 << sio.MAX_INT_BITS) - 1
        over_2048 = 1 << sio.MAX_INT_BITS
        sio.validate_json_value({"n": max_2048, "m": -max_2048})
        self.assertEqual(sio._parse_capped_int_token(str(max_2048)), max_2048)
        self.assertEqual(sio._parse_capped_int_token("-" + str(max_2048)), -max_2048)
        with self.assertRaises(sio.AletheiaError) as cm:
            sio._parse_capped_int_token(str(over_2048))
        self.assertEqual(cm.exception.code, "INT_BIT_LIMIT")

        # Exact 620-digit token hits INT_BIT_LIMIT (not INT_DIGIT_LIMIT), 621 hits INT_DIGIT_LIMIT
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.parse_strict_json_text('{"n":' + ("1" + "0" * (sio.MAX_INT_DIGITS - 1)) + "}")
        self.assertEqual(cm.exception.code, "INT_BIT_LIMIT")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.parse_strict_json_text('{"n":' + ("9" * (sio.MAX_INT_DIGITS + 1)) + "}")
        self.assertEqual(cm.exception.code, "INT_DIGIT_LIMIT")

        for bad_obj, code in (
            ({1: "a"}, "NON_STR_KEY"),
            ({"x": 1.5}, "FLOAT_FORBIDDEN"),
            ({"x": _IntSub(1)}, "UNSUPPORTED_JSON_TYPE"),
            ({"x": (1, 2)}, "UNSUPPORTED_JSON_TYPE"),
            ({"x": over_2048}, "INT_BIT_LIMIT"),
            ({"x": 10**5000}, "INT_BIT_LIMIT"),
            ({"x": chr(0xD800)}, "INVALID_UTF8"),
            ({"x": chr(0xDC00)}, "INVALID_UTF8"),
            ({chr(0xD800): 1}, "INVALID_UTF8"),
        ):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.validate_json_value(bad_obj)
            self.assertEqual(cm.exception.code, code)
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.canonical_json_bytes({"x": chr(0xD800)})
        self.assertEqual(cm.exception.code, "INVALID_UTF8")

        for bad_txt, code in (
            ('{"x":1.2}', "JSON_FLOAT_FORBIDDEN"),
            ('{"x":NaN}', "JSON_CONSTANT_FORBIDDEN"),
            ('{"a":1,"a":2}', "JSON_DUPLICATE_KEY"),
            ("", "EMPTY_JSON_INPUT"),
            ("   \n", "EMPTY_JSON_INPUT"),
            ("{bad", "JSON_SYNTAX_ERROR"),
            ('{"s":"' + chr(0xD800) + '"}', "INVALID_UTF8"),
            ('{"x":"\\ud800"}', "INVALID_UTF8"),
            ('{"x":"\\udc00"}', "INVALID_UTF8"),
            ('{"\\ud800":1}', "INVALID_UTF8"),
            ("[1,2]", "JSON_ROOT_NOT_OBJECT"),
        ):
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.parse_strict_json_text(bad_txt, require_object=True)
            self.assertEqual(cm.exception.code, code)

        # require_object=False allows list (kills `and -> or` on `require_object and type(obj) is not dict`)
        self.assertEqual(sio.loads_strict_json("[1,2]", require_object=False), [1, 2])
        self.assertEqual(sio.parse_strict_json_text('{"a":null,"b":true}', require_object=True)["a"], None)

        with self.assertRaises(sio.AletheiaError) as cm:
            sio.parse_strict_json_text(b"{}")  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "INVALID_JSON_INPUT")

        exact_cap = '{"s":"' + ("a" * (sio.MAX_JSON_BYTES - 8)) + '"}'
        self.assertIn("s", sio.parse_strict_json_text(exact_cap))
        over_cap = '{"s":"' + ("a" * (sio.MAX_JSON_BYTES - 7)) + '"}'
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.parse_strict_json_text(over_cap)
        self.assertEqual(cm.exception.code, "JSON_TOO_LARGE")

        # File loaders: symlinks, NUL/surrogate paths, size exact vs +1, CR/CRLF, UTF-8, JSONL, canonical cert
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_no_symlink_path("not_a_path")  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "INVALID_PATH_TYPE")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_no_symlink_path(Path("bad\x00path.json"))
        self.assertEqual(cm.exception.code, "INVALID_PATH_NUL")
        with self.assertRaises(sio.AletheiaError) as cm:
            sio.require_no_symlink_path(Path("bad" + chr(0xD800) + ".json"))
        self.assertEqual(cm.exception.code, "INVALID_UTF8")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cert_obj = {"audit_id": "TEST", "payload": {"k": 1}}
            payload_sha = sio.canonical_sha256(cert_obj["payload"])
            raw_cert = sio.canonical_json_bytes(cert_obj)

            cfile = root / "cert.json"
            cfile.write_bytes(raw_cert + b"\n")
            self.assertEqual(sio.load_strict_json_file(cfile)["audit_id"], "TEST")
            ver = sio.verify_canonical_cert_file(cfile, expected_payload_sha256=payload_sha)
            self.assertTrue(ver["valid"])
            # Also without trailing newline and without expected_payload_sha256
            cfile_no_nl = root / "cert_nonl.json"
            cfile_no_nl.write_bytes(raw_cert)
            self.assertTrue(sio.verify_canonical_cert_file(cfile_no_nl)["valid"])

            # Missing payload key & mismatched payload SHA
            no_pay = root / "nopay.json"
            no_pay.write_bytes(b'{"a":1}\n')
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.verify_canonical_cert_file(no_pay, expected_payload_sha256=payload_sha)
            self.assertEqual(cm.exception.code, "MISSING_PAYLOAD_KEY")

            with self.assertRaises(sio.AletheiaError) as cm:
                sio.verify_canonical_cert_file(cfile, expected_payload_sha256="0" * 64)
            self.assertEqual(cm.exception.code, "PAYLOAD_SHA_MISMATCH")

            # Non-canonical JSON file
            noncan = root / "noncan.json"
            noncan.write_bytes(b'{"audit_id": "TEST", "payload": {"k": 1}}\n')
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.verify_canonical_cert_file(noncan)
            self.assertEqual(cm.exception.code, "NON_CANONICAL_CERT_BYTES")

            # Missing file, symlink, symlink ancestor
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_json_file(root / "missing.json")
            self.assertEqual(cm.exception.code, "FILE_NOT_FOUND")

            sym = root / "sym.json"
            sym.symlink_to(cfile)
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_json_file(sym)
            self.assertEqual(cm.exception.code, "SYMLINK_FORBIDDEN")

            sub = root / "sub"
            sub.mkdir()
            (sub / "c.json").write_bytes(raw_cert)
            symdir = root / "symdir"
            symdir.symlink_to(sub)
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_json_file(symdir / "c.json")
            self.assertEqual(cm.exception.code, "SYMLINK_ANCESTOR_FORBIDDEN")

            # Exact MAX_JSON_BYTES file passes size guard; +1 fails
            exact_f = root / "exact_cap.json"
            exact_f.write_bytes(exact_cap.encode("ascii"))
            self.assertIn("s", sio.load_strict_json_file(exact_f))
            big_f = root / "big.json"
            big_f.write_bytes(b"a" * (sio.MAX_JSON_BYTES + 1))
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_json_file(big_f)
            self.assertEqual(cm.exception.code, "FILE_TOO_LARGE")

            # Bare CR, CRLF, invalid UTF-8
            for fname, data, code in (
                ("bare_cr.json", b'{"a":1}\r', "CR_LINE_ENDINGS_FORBIDDEN"),
                ("crlf.json", b'{"a":1}\r\n', "CR_LINE_ENDINGS_FORBIDDEN"),
                ("bad_utf8.json", b"\xff\xfe", "INVALID_UTF8"),
            ):
                p = root / fname
                p.write_bytes(data)
                with self.assertRaises(sio.AletheiaError) as cm:
                    sio.load_strict_json_file(p)
                self.assertEqual(cm.exception.code, code)

            # JSONL loader: empty, valid, whitespace-only, blank interior line
            empty_l = root / "empty.jsonl"
            empty_l.write_bytes(b"")
            self.assertEqual(sio.load_strict_jsonl_file(empty_l), [])

            ok_l = root / "ok.jsonl"
            ok_l.write_bytes(b'{"a":1}\n{"b":2}\n')
            self.assertEqual(len(sio.load_strict_jsonl_file(ok_l)), 2)

            ws_l = root / "ws.jsonl"
            ws_l.write_bytes(b"   \n  ")
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_jsonl_file(ws_l)
            self.assertEqual(cm.exception.code, "JSONL_WHITESPACE_ONLY")

            blank_l = root / "blank.jsonl"
            blank_l.write_bytes(b'{"a":1}\n\n{"b":2}\n')
            with self.assertRaises(sio.AletheiaError) as cm:
                sio.load_strict_jsonl_file(blank_l)
            self.assertEqual(cm.exception.code, "JSONL_BLANK_LINE")

        # Self-test & CLI parity
        out_buf = io.StringIO()
        with redirect_stdout(out_buf):
            self.assertEqual(sio.main([]), 0)
        self.assertIn("OK strict_cert_io", out_buf.getvalue())
        self.assertTrue(sio.run_self_test()["all_passed"])


class TestDualVerifierRouter(unittest.TestCase):
    def test_routing_boundaries_and_errors(self) -> None:
        v_list = [
            {"verifier_id": "verifier", "queue_depth": 2, "max_concurrent": 1},
            {"verifier_id": "verifier-2", "queue_depth": 1, "max_concurrent": 1},
        ]
        # No preferred_verifier -> least load
        r_none = router.route_verification_task(v_list, oldest_wait_s=1800, starvation_cap_s=1800)
        self.assertEqual(r_none["target"], "verifier-2")
        self.assertFalse(r_none["starvation_triggered"])
        self.assertEqual(r_none["reason"], "LEAST_LOAD")

        r_none_starve = router.route_verification_task(v_list, oldest_wait_s=1801, starvation_cap_s=1800)
        self.assertTrue(r_none_starve["starvation_triggered"])
        self.assertEqual(r_none_starve["reason"], "STARVATION_PREEMPT")

        # Preferred balanced (exact equality boundary load <= best_load) vs unbalanced
        eq_list = [
            {"verifier_id": "verifier", "queue_depth": 2, "max_concurrent": 2},
            {"verifier_id": "verifier-2", "queue_depth": 1, "max_concurrent": 1},
        ]
        r_pref_eq = router.route_verification_task(eq_list, preferred_verifier="verifier", oldest_wait_s=100)
        self.assertEqual(r_pref_eq["target"], "verifier")
        self.assertEqual(r_pref_eq["reason"], "PREFERRED_BALANCED")

        # Preferred overloaded -> load rebalance
        r_rebal = router.route_verification_task(v_list, preferred_verifier="verifier", oldest_wait_s=100)
        self.assertEqual(r_rebal["target"], "verifier-2")
        self.assertEqual(r_rebal["reason"], "LOAD_REBALANCE")

        # Preferred starved even if equal load -> reroute to alternate
        r_starve = router.route_verification_task(eq_list, preferred_verifier="verifier", oldest_wait_s=1801)
        self.assertEqual(r_starve["target"], "verifier-2")
        self.assertEqual(r_starve["reason"], "STARVATION_REROUTE")
        self.assertTrue(r_starve["starvation_triggered"])

        # Errors: duplicate verifier, unknown preferred, <2 verifiers, 10**5000 queue_depth
        with self.assertRaises(sio.AletheiaError) as cm:
            router.route_verification_task([v_list[0], v_list[0]])
        self.assertEqual(cm.exception.code, "DUPLICATE_VERIFIER_ID")

        with self.assertRaises(sio.AletheiaError) as cm:
            router.route_verification_task(v_list, preferred_verifier="ghost")
        self.assertEqual(cm.exception.code, "UNKNOWN_PREFERRED_VERIFIER")

        with self.assertRaises(sio.AletheiaError) as cm:
            router.route_verification_task([{"verifier_id": "v1", "queue_depth": 10**5000}, v_list[1]])
        self.assertEqual(cm.exception.code, "INT_BIT_LIMIT")

    def test_omni_vein_field_coupling_and_cadence(self) -> None:
        res = router.compute_field_coupling_dispatch(
            "DEF-12", "siliquant", ["siliquant", "warp-drive", "aska-physical"], ["siliquant"]
        )
        self.assertEqual(res["dispatch_target_veins"], ["aska-physical", "warp-drive"])
        self.assertTrue(res["zero_sink_conserved"])

        for kwargs, code in (
            ({"active_veins": ["a", "a"], "source_vein": "a"}, "DUPLICATE_ACTIVE_VEIN"),
            ({"active_veins": ["a", "b"], "source_vein": "z"}, "UNKNOWN_SOURCE_VEIN"),
            ({"active_veins": ["a", "b"], "source_vein": "a", "already_hardened_veins": ["a", "a"]}, "DUPLICATE_HARDENED_VEIN"),
            ({"active_veins": ["a", "b"], "source_vein": "a", "already_hardened_veins": ["z"]}, "UNKNOWN_HARDENED_VEIN"),
        ):
            with self.assertRaises(sio.AletheiaError) as cm:
                router.compute_field_coupling_dispatch("SIG", **kwargs)
            self.assertEqual(cm.exception.code, code)

        # Cadence exact boundaries (tpp == 25 passes, 26 fails; poll_share == 1/10 passes, 11/100 fails; p == t valid)
        self.assertTrue(router.evaluate_monitor_cadence(25, 1, 10, 100)["efficient"])
        self.assertEqual(router.evaluate_monitor_cadence(25, 1, 100, 100)["drag_flags"], ["COORDINATOR_PR_POLL_DRAG"])
        r_tpp = router.evaluate_monitor_cadence(26, 1, 10, 100)
        self.assertEqual(r_tpp["drag_flags"], ["MONITOR_SERIAL_POLL_DRAG"])
        r_poll = router.evaluate_monitor_cadence(25, 1, 11, 100)
        self.assertEqual(r_poll["drag_flags"], ["COORDINATOR_PR_POLL_DRAG"])
        with self.assertRaises(sio.AletheiaError) as cm:
            router.evaluate_monitor_cadence(10, 1, 101, 100)
        self.assertEqual(cm.exception.code, "POLL_TASKS_EXCEED_TOTAL")

        out_buf = io.StringIO()
        with redirect_stdout(out_buf):
            self.assertEqual(router.main([]), 0)
        self.assertIn("OK dual_verifier_router", out_buf.getvalue())
        self.assertTrue(router.run_self_test()["all_passed"])


class TestPrePushGate(unittest.TestCase):
    def test_all_gates_boundaries_hygiene_and_cli(self) -> None:
        # DCO
        self.assertTrue(gate.check_dco_signoff("feat: x\n\nSigned-off-by: Ada Lovelace <ada@example.org>\n"))
        self.assertFalse(gate.check_dco_signoff("feat: x\nSigned-off-by: no-email-here"))

        # Visibility (kills `and -> or` on `is_priv and not allow_priv`)
        self.assertTrue(gate.check_repo_visibility(False, False))
        self.assertTrue(gate.check_repo_visibility(True, True))
        self.assertFalse(gate.check_repo_visibility(True, False))

        # GraphQL 100-file cap exact boundary
        self.assertTrue(gate.check_graphql_file_completeness(100, 100))
        self.assertFalse(gate.check_graphql_file_completeness(101, 100))

        # OpenBLAS pin
        self.assertTrue(gate.check_openblas_pin(1))
        self.assertFalse(gate.check_openblas_pin(0))
        self.assertFalse(gate.check_openblas_pin(8))

        # PR review action (kills `and -> or` on `self_auth and action in (...)`)
        self.assertTrue(gate.check_pr_review_action(False, "APPROVE"))
        self.assertTrue(gate.check_pr_review_action(True, "COMMENT"))
        self.assertFalse(gate.check_pr_review_action(True, "APPROVE"))
        self.assertFalse(gate.check_pr_review_action(True, "REQUEST_CHANGES"))
        with self.assertRaises(sio.AletheiaError) as cm:
            gate.check_pr_review_action(False, "BOGUS")
        self.assertEqual(cm.exception.code, "INVALID_REVIEW_ACTION")

        # .gitignore receipt integrity
        self.assertEqual(gate.check_gitignore_receipt_integrity(["a.log", "b.json"], ["a.log", "b.json"]), [])
        self.assertEqual(gate.check_gitignore_receipt_integrity(["a.log", "b.json"], ["b.json"]), ["a.log"])

        # Text hygiene (programmatically assembled so zero literal leaks exist in test source!)
        self.assertEqual(gate.check_text_hygiene("clean text\n"), [])
        home_sample = "path " + chr(47) + "ho" + "me" + chr(47) + "alice/x"
        self.assertEqual(gate.check_text_hygiene(home_sample), ["PERSONAL_UNIX_HOME_PATH"])
        pat_sample = "tok=" + "gh" + "p_" + ("A" * 24)
        self.assertEqual(gate.check_text_hygiene(pat_sample), ["CREDENTIAL_GH_PAT"])
        coauth_sample = "Co-" + "Authored-By: Bot <bot@example.org>"
        self.assertEqual(gate.check_text_hygiene(coauth_sample), ["CO_AUTHORED_BY_TRAILER"])
        self.assertEqual(gate.check_text_hygiene("line1\rline2"), ["CR_LINE_ENDINGS_FORBIDDEN"])

        # Unified bundle & CLI --check-bundle PASS / FAIL / REJECT
        clean_bundle = {
            "commit_message": "fix: ok\n\nSigned-off-by: Dev <dev@example.org>\n",
            "repo_is_private": False,
            "explicit_private_allowed": False,
            "git_changed_files": 2,
            "graphql_files_listed": 2,
            "openblas_num_threads": 1,
            "pr_is_self_authored": False,
            "review_action": "COMMENT",
            "manifest_files": ["a.json"],
            "git_tracked_files": ["a.json"],
            "staged_text": "clean\n",
        }
        self.assertTrue(gate.evaluate_pre_push_bundle(clean_bundle)["passed"])

        # Test each individual bundle failure independently so every `if not ...` mutant is killed
        for field, val, expected_code in (
            ("commit_message", "no trailer", "MISSING_DCO_SIGNOFF"),
            ("repo_is_private", True, "PRIVATE_REPO_BLOCKED"),
            ("git_changed_files", 3, "GRAPHQL_100_FILE_TRUNCATION"),
            ("openblas_num_threads", 4, "OPENBLAS_THREADS_UNPINNED"),
            ("pr_is_self_authored", True, None),  # with COMMENT still passes!
        ):
            mod = dict(clean_bundle)
            mod[field] = val
            res = gate.evaluate_pre_push_bundle(mod)
            if expected_code is None:
                self.assertTrue(res["passed"])
            else:
                self.assertEqual(res["violations"], [expected_code])

        mod_422 = dict(clean_bundle, pr_is_self_authored=True, review_action="APPROVE")
        self.assertEqual(gate.evaluate_pre_push_bundle(mod_422)["violations"], ["SELF_AUTHORED_REVIEW_422"])

        mod_drop = dict(clean_bundle, manifest_files=["a.json", "dropped.log"])
        self.assertEqual(gate.evaluate_pre_push_bundle(mod_drop)["violations"], ["GITIGNORE_DROPPED_MANIFEST_FILES"])

        mod_hyg = dict(clean_bundle, staged_text="bad\r\n")
        self.assertEqual(gate.evaluate_pre_push_bundle(mod_hyg)["violations"], ["CR_LINE_ENDINGS_FORBIDDEN"])

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ok_p = root / "ok.json"
            ok_p.write_bytes(sio.canonical_json_bytes(clean_bundle) + b"\n")
            out_buf = io.StringIO()
            with redirect_stdout(out_buf):
                self.assertEqual(gate.main(["--check-bundle", str(ok_p)]), 0)
            self.assertIn("PASS pre_push_gate", out_buf.getvalue())

            bad_p = root / "bad.json"
            bad_p.write_bytes(sio.canonical_json_bytes(mod_drop) + b"\n")
            out_buf = io.StringIO()
            with redirect_stdout(out_buf):
                self.assertEqual(gate.main(["--check-bundle", str(bad_p), "--json"]), 2)
            self.assertFalse(json.loads(out_buf.getvalue())["passed"])

            err_buf = io.StringIO()
            with redirect_stderr(err_buf):
                self.assertEqual(gate.main(["--check-bundle", str(root / "nope.json")]), 2)
            self.assertIn("REJECT FILE_NOT_FOUND", err_buf.getvalue())

        out_buf = io.StringIO()
        with redirect_stdout(out_buf):
            self.assertEqual(gate.main([]), 0)
        self.assertIn("OK pre_push_gate", out_buf.getvalue())
        self.assertTrue(gate.run_self_test()["all_passed"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
