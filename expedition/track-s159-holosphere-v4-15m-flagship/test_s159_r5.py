#!/usr/bin/env python3
"""Track S159 (EXP-Q41) R5 Causality, Tamper-Refusal, Pure-Q AST, & Energy-Policy Test Suite.

SPDX-License-Identifier: Apache-2.0
"""

from __future__ import annotations

import ast
import contextlib
import copy
from fractions import Fraction
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

try:
    import verify_s159_holosphere_v4_15m_flagship as v159
except SystemExit as exc:
    raise RuntimeError(f"verifier invoked SystemExit({exc.code}) during import") from exc


def _resign(doc: dict, key: str) -> dict:
    doc = copy.deepcopy(doc)
    doc[key] = v159.canonical_sha256(doc, exclude_key=key)
    return doc


class TestS159R5(unittest.TestCase):
    def assertCode(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(v159.S159VerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_hardened_pure_q_ast_audit_and_negatives(self) -> None:
        src = TRACK_DIR.joinpath("verify_s159_holosphere_v4_15m_flagship.py").read_text(encoding="utf-8")
        v159.verify_pure_q_ast(src)
        v159.verify_pure_q_ast("from fractions import Fraction\nx = Fraction(1, 2)\n")

        for code, bad_code in (
            ("AST_SYNTAX_ERROR", "def (\n"),
            ("AST_DIV_FORBIDDEN", "x = 1 / 2\n"),
            ("AST_DIV_FORBIDDEN", "x /= 2\n"),
            ("AST_FLOORDIV_FORBIDDEN", "x = 5 // 2\n"),
            ("AST_MOD_FORBIDDEN", "x = '%f' % 1\n"),
            ("AST_POW_FORBIDDEN", "x = 2 ** -1\n"),
            ("AST_FORMAT_SPEC", "x = f'{1:.3f}'\n"),
            ("AST_BARE_ASSERT", "assert True\n"),
            ("AST_FLOAT_LITERAL", "x = 1.5\n"),
            ("AST_FLOAT_LITERAL", "x = 1j\n"),
            ("AST_FORBIDDEN_IMPORT", "import math\n"),
            ("AST_FORBIDDEN_IMPORT", "import decimal\n"),
            ("AST_FORBIDDEN_IMPORT", "import fractions\n"),
            ("AST_FORBIDDEN_IMPORT", "import time\n"),
            ("AST_FORBIDDEN_IMPORT", "import random\n"),
            ("AST_FORBIDDEN_IMPORT", "from math import sqrt\n"),
            ("AST_FORBIDDEN_IMPORT", "from _operator import truediv\n"),
            ("AST_FORBIDDEN_IMPORT", "from sys import modules\n"),
            ("AST_FORBIDDEN_IMPORT", "from importlib import import_module\n"),
            ("AST_RELATIVE_IMPORT", "from . import helper\n"),
            ("AST_RELATIVE_IMPORT", "from .foo import bar\n"),
            ("AST_WILDCARD_IMPORT", "from os import *\n"),
            ("AST_FRACTION_ALIAS", "from fractions import Fraction as F\n"),
            ("AST_FRACTION_ALIAS", "from fractions import gcd\n"),
            ("AST_FRACTION_SHADOW", "def f(Fraction):\n    return 1\n"),
            ("AST_FRACTION_SHADOW", "def Fraction(a, b):\n    return 1\n"),
            ("AST_FRACTION_SHADOW", "class Fraction:\n    pass\n"),
            ("AST_FRACTION_SHADOW", "import os as Fraction\n"),
            ("AST_FRACTION_SHADOW", "from os import path as Fraction\n"),
            ("AST_FRACTION_SHADOW", "try:\n    pass\nexcept Exception as Fraction:\n    pass\n"),
            ("AST_FORBIDDEN_NAME", "x = float(1)\n"),
            ("AST_FORBIDDEN_NAME", "x = pow(2, -1)\n"),
            ("AST_FORBIDDEN_NAME", "x = format(1, '.3f')\n"),
            ("AST_FORBIDDEN_NAME", "x = divmod(5, 2)\n"),
            ("AST_FORBIDDEN_NAME", "x = round(1)\n"),
            ("AST_FORBIDDEN_NAME", "from fractions import Fraction\nx = type(Fraction(1, 1))('1.5')\n"),
            ("AST_FORBIDDEN_NAME", "x = __import__('math')\n"),
            ("AST_FORBIDDEN_NAME", "k = 'float'\nx = getattr(__builtins__, k)(1)\n"),
            ("AST_FORBIDDEN_ATTR", "x = Fraction.from_float(1)\n"),
            ("AST_FORBIDDEN_ATTR", "x = (1).__truediv__(2)\n"),
            ("AST_FORBIDDEN_ATTR", "x = (1).__getattribute__('__truediv__')(2)\n"),
            ("AST_FORBIDDEN_ATTR", "from fractions import Fraction\nx = Fraction(1, 2).__class__('1.5')\n"),
            ("AST_FORBIDDEN_ATTR", "x = (1).real\n"),
            ("AST_FORBIDDEN_ATTR", "import sys\nm = sys.modules['math']\n"),
            ("AST_FORBIDDEN_ATTR", "x = b.float(1)\n"),
            ("AST_JSON_PARSE_FLOAT", "import json\nx = json.loads('1.5')\n"),
            ("AST_JSON_PARSE_FLOAT", "import json\nx = json.loads('1.5', parse_float=None)\n"),
            ("AST_JSON_PARSE_FLOAT", "import json\nx = json.loads('1.5', parse_float=lambda s: s)\n"),
            ("AST_JSON_PARSE_FLOAT", "import json\nx = json.loads('1.5', parse_float=str)\n"),
            ("AST_JSON_PARSE_FLOAT", "from json import loads\nx = loads('1.5')\n"),
            ("AST_FRACTION_ARGS", "x = Fraction(1)\n"),
            ("AST_FRACTION_ARGS", "x = Fraction(1, 2, k=3)\n"),
            ("AST_FRACTION_ARGS", "x = mod.Fraction('1.5')\n"),
            ("AST_FRACTION_STARRED", "x = Fraction(*a, b)\n"),
            ("AST_FRACTION_STR", "x = Fraction('1', 2)\n"),
            ("AST_FRACTION_STR", "x = Fraction(b'1', 2)\n"),
            ("AST_FRACTION_STR", "x = Fraction(f'{1}', 2)\n"),
            ("AST_FRACTION_STR", "x = mod.Fraction('1', 2)\n"),
            ("AST_FRACTION_REBIND", "F = Fraction\nx = F('0.5')\n"),
            ("AST_FRACTION_REBIND", "F = mod.Fraction\nx = F('0.5')\n"),
            ("AST_FRACTION_REBIND", "F: object = Fraction\nx = F('0.5')\n"),
            ("AST_FRACTION_REBIND", "x = (F := Fraction)('0.5')\n"),
            ("AST_FRACTION_REBIND", "x = [Fraction][0]('0.5')\n"),
            ("AST_FRACTION_REBIND", "x: (F := Fraction) = 1\n"),
        ):
            self.assertCode(code, v159.verify_pure_q_ast, bad_code)

        # Safe union/subscript type annotations with Fraction remain allowed
        v159.verify_pure_q_ast(
            "from fractions import Fraction\n"
            "def f(a: Fraction | None) -> tuple[Fraction, int]:\n"
            "    x: Fraction = Fraction(1, 2)\n"
            "    return (x, 1)\n"
        )

        self.assertFalse(v159.contains_any_float({"a": [1, "2/3", {"b": (3, 4)}], "s": frozenset({"ok"})}))
        self.assertTrue(v159.contains_any_float({"a": [1, 1.5]}))
        self.assertTrue(v159.contains_any_float({1.2: "x"}))
        self.assertTrue(v159.contains_any_float({"a": (1.0,)}))

    def test_02_rational_kat_and_extended_energy_policy_guard(self) -> None:
        self.assertEqual(v159.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(v159.parse_q("-5/2"), Fraction(-5, 2))
        self.assertEqual(v159.parse_q("0/1"), Fraction(0, 1))
        self.assertEqual(v159.q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        self.assertCode("ZERO_DIV", v159.q_div, Fraction(1, 2), Fraction(0, 1))
        self.assertCode("BAD_RATIONAL", v159.parse_q, 1)
        self.assertCode("BAD_RATIONAL", v159.parse_q, "2/4")
        self.assertCode("BAD_RATIONAL", v159.parse_q, "1/0")
        self.assertCode("BAD_RATIONAL", v159.parse_q, "3/4\n")
        self.assertEqual(v159.parse_q(("9" * v159._MAX_JSON_INT_DIGITS) + "/1"), Fraction(int("9" * v159._MAX_JSON_INT_DIGITS), 1))
        self.assertEqual(v159.parse_q("-" + ("9" * v159._MAX_JSON_INT_DIGITS) + "/1"), Fraction(-int("9" * v159._MAX_JSON_INT_DIGITS), 1))
        self.assertEqual(v159.parse_q("1/" + ("9" * v159._MAX_JSON_INT_DIGITS)), Fraction(1, int("9" * v159._MAX_JSON_INT_DIGITS)))
        self.assertCode("BAD_RATIONAL", v159.parse_q, ("9" * 4400) + "/1")
        self.assertCode("BAD_RATIONAL", v159.parse_q, "1/" + ("9" * 4400))
        self.assertCode("BAD_JSON", v159.canonical_json_bytes, {"x": object()})
        self.assertFalse(v159.is_hex64("z" * 64))
        self.assertFalse(v159.is_hex64("a" * 64 + "\n"))
        self.assertFalse(v159.is_hex64(123))

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "kat.bin"
            p.write_bytes(b"abc")
            self.assertEqual(
                v159.sha256_file(p),
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            )

        bad_values = (
            "45.2 W", "45W", "45.2 W.", "45.2W!", "W?", "[W]", "45.2\u00d7W", "45.2-W", "45.2 [W]",
            "W: 45.2", "W=45.2", "45.2 kilowatts", "45.2\u200bW", "45.2 k\u200bW", "5 GW", "5 TW",
            "5 pW", "5 kilo watts", "5 kilo-watts", "5 m W", "15 watthours", "15 watt hours",
            "15 watt-hour", "5\u2013W", "12\u00b7W", "3.9e2 W", "1.5E-3W", "0.5 kWh", "1.2 J/tok",
            "joules per token", "MJ per token", "mJ/tok", "15 TDP", "TDP 15", "TDP",
            "70% less energy", "70 percent less power", "energy use dropped", "power savings",
            "5 \u051d", "\u0435nergy", "3 \u043a\u0412\u0442", "\uff11\uff12\uff37", "45 milliwatts",
            "1.2 megawatts", "12.5 kilojoules", "W: 45.2 drain", "45.2[W] drain", "J: 5",
            "cap_45_w", "45_watts", "limit_45_w", "draw_45w", "45 Whr", "130w_psu",
            "max_45w", "45w", "5 PW", "45.2 \u03c9", "\u051datt", "45.2\u2219W",
            "measured with RAPL", "nvml query", "nvidia-smi draw", "10 tok/J", "tokens per joule",
            "50 tok/kWh", "score per watt", "500 mAh", "45\u200cW", "45\u200dW", "45\u2060W",
            "45\ufeffW", "45\u00adW",
            "j/tok", "1 j/ tok", "tokens_per_joule", "x_nvml_y", "wa\u0000tt",
            "45.0% of stock power", "energy per token", "power-savings", "W 45.2", "W/tok",
            "forty-five watts", "energy: 12", "power = 45", "nvmlDeviceGetTotalEnergyConsumption",
            "tok_per_mwh", "J/token", "100 W/ token", "wattage: 45", "2.25 A at 20 V",
        )
        good_values = (
            "5 ms", "latency 12", "70 C", "78\u00b0C", "70/78/85 C knees", "5 C deadband",
            "5 deg C deadband", "135/2", "45.0%", "0.5 mm", "ac", "battery", "unknown",
            "temp_c", "gpu_temp_exceeded", "not_on_ac_power", "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "grad_W_q", "stdlib_sha256_chain", "cpu_jiffies_total", "a" * 64, "129,279.00 tok/s",
            "469.41 us/tok", "8.113 MiB", "sm_86", "T10-TAG-61", "wmma", "window 20", "warp 32",
            "16 warps/SM", "h256", "rows 1024", "tdp_like_free_text_no", "T13-TAG-DECIDE",
            "J2000 epoch-like", "J2000.0", "worker T10", "2024-W05", "sprint-W12", "node-w10",
            "q4-w3", "W-2", "W12", "kW12", "bench w/ perf counters", "taskset -c 3 w/ 5 reps",
            "12 ms/tok", "sm_clock 2100 MHz", "0.9 V", "1024 MiB/s",
            "j = 3", "3 w/o pinning", "100 w/o token",
        )
        self.assertEqual(len(bad_values), 93)
        self.assertEqual(len(good_values), 53)
        for bad in bad_values:
            self.assertTrue(v159.is_forbidden_energy_value(bad), f"must reject {bad!r}")
        for good in good_values:
            self.assertFalse(v159.is_forbidden_energy_value(good), f"false positive on {good!r}")

        # ReDoS regression guard: linear-time behavior on long punctuation/space runs
        for redos_probe, expected in (
            ("1" + "." * 10000, False),
            ("1" + " " * 10000, False),
            ("m" + "." * 10000, False),
            ("w" + " " * 10000 + "x", False),
            ("w" + " " * 10000, True),
        ):
            t0 = time.monotonic()
            self.assertEqual(v159.is_forbidden_energy_value(redos_probe), expected)
            self.assertLess(time.monotonic() - t0, 0.25, f"ReDoS regression on probe len={len(redos_probe)}")

        self.assertFalse(
            v159.has_forbidden_energy_claim(
                {
                    "energy_power_status": v159.ENERGY_POLICY_STATUS,
                    "kernels": {v159.V4_HEAD_SYMBOL: {"registers": 27}},
                    "ok": list(good_values),
                    "t": ("sm_86",),
                    "f": frozenset({"16896 B"}),
                    "empowerment_score": 1,
                    "j": 3,
                    1: "clean",
                }
            )
        )
        for bad_obj in (
            {"mJ_per_tok": 1},
            {"avgPower": 45},
            {"powerdraw": 45},
            {"wattage": 45},
            {"po\u0301wer": 45},
            {"\u0435nergy": 1},
            {"max_45w": 1},
            {"pwr": 1},
            {"rapl": "ok"},
            {"nvml": "ok"},
            {"nvidia_smi": "ok"},
            {"nested": {"energy_power_status": v159.ENERGY_POLICY_STATUS}},
            {"kernels": {v159.V4_HEAD_SYMBOL: {"note": "45.2 W"}}},
            {"kernels": {"fake_pj_symbol": {"registers": 8}}},
            {"t": ("45.2 W",)},
            {1: "45.2 W"},
        ):
            self.assertTrue(v159.has_forbidden_energy_claim(bad_obj), f"must reject {bad_obj!r}")

    def test_03_pure_z_holosphere_v4_oracles(self) -> None:
        o = v159.verify_holosphere_v4_oracles()
        self.assertTrue(o["h256_involution_verified"])
        self.assertEqual(o["monarch1_reach_count"], 16)
        self.assertEqual(o["monarch2_full_reach_count"], 256)
        self.assertEqual(o["secded_sec_healed"], 16)
        self.assertTrue(o["secded_ded_detected"])

        self.assertCode("BAD_FWHT_LEN", v159.fwht256_plain_int, [0] * 16)
        self.assertCode("BAD_FWHT_LEN", v159.fwht256_bent4_int, [0] * 16)
        self.assertCode("BAD_MONARCH_LEN", v159.monarch16_stage_allones_int, [0] * 16)
        self.assertCode("BAD_DATA11", v159.a16_encode_u16, -1)
        self.assertCode("BAD_DATA11", v159.a16_encode_u16, 2048)
        self.assertCode("BAD_DATA11", v159.a16_encode_u16, True)
        self.assertCode("BAD_W16", v159.a16_syndrome_u5, -1)
        self.assertCode("BAD_W16", v159.a16_syndrome_u5, 65536)

        self.assertCode("ORACLE_H256_INVOLUTION", v159.verify_holosphere_v4_oracles, plain_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_PARSEVAL_FAIL", v159.verify_holosphere_v4_oracles, bent4_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_BENT4_KAT", v159.verify_holosphere_v4_oracles, bent4_fn=v159.fwht256_plain_int)
        # Planted Parseval-preserving wrong FWHTs: negated, rotated, reversed, dropped bent4 sign
        self.assertCode(
            "ORACLE_BENT4_KAT",
            v159.verify_holosphere_v4_oracles,
            bent4_fn=lambda u: [-v for v in v159.fwht256_bent4_int(u)],
        )
        self.assertCode(
            "ORACLE_BENT4_KAT",
            v159.verify_holosphere_v4_oracles,
            bent4_fn=lambda u: v159.fwht256_bent4_int(u)[1:] + v159.fwht256_bent4_int(u)[:1],
        )
        self.assertCode(
            "ORACLE_BENT4_KAT",
            v159.verify_holosphere_v4_oracles,
            bent4_fn=lambda u: v159.fwht256_bent4_int(list(reversed(u))),
        )
        self.assertCode(
            "ORACLE_BENT4_KAT",
            v159.verify_holosphere_v4_oracles,
            bent4_fn=lambda u: v159.fwht256_plain_int([u[(((idx >> 5) ^ (idx & 7)) << 5) | (idx & 31)] for idx in range(256)]),
        )
        self.assertCode("ORACLE_MONARCH2_REACH", v159.verify_holosphere_v4_oracles, stage_fn=lambda u: [0] * 256)
        calls = {"n": 0}

        def _stage1_only(u):
            calls["n"] += 1
            return v159.monarch16_stage_allones_int(u) if calls["n"] == 1 else [1] * 16 + [0] * 240

        self.assertCode("ORACLE_MONARCH2_REACH", v159.verify_holosphere_v4_oracles, stage_fn=_stage1_only)

        cw_ref = v159.a16_encode_u16(0x5A3)
        ded_word = cw_ref ^ (1 << 2) ^ (1 << 9)
        self.assertCode("ORACLE_CLEAN_SYND", v159.verify_holosphere_v4_oracles, syndrome_fn=lambda w: 1)
        self.assertCode(
            "ORACLE_SEC_HEAL",
            v159.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 0 if w == cw_ref else 2,
        )
        self.assertCode(
            "ORACLE_SEC_HEAL",
            v159.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 0 if w == cw_ref else (3 if w == (cw_ref ^ 1) else v159.a16_syndrome_u5(w)),
        )
        self.assertCode(
            "ORACLE_DED_DETECT",
            v159.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 0 if w == ded_word else v159.a16_syndrome_u5(w),
        )
        self.assertCode(
            "ORACLE_DED_DETECT",
            v159.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 1 if w == ded_word else v159.a16_syndrome_u5(w),
        )

    def test_04_live_on_disk_receipts_and_tamper_refusal(self) -> None:
        summary = v159.verify_on_disk(TRACK_DIR)
        self.assertEqual(summary["status"], "PASS")
        self.assertIn(summary["verdict"], ("CONFIRMED", "PARTIAL", "FALSIFIED"))

        ptx = v159.load_strict_canonical_json(TRACK_DIR.joinpath(v159.PTXAS_FILENAME))
        res = v159.load_strict_canonical_json(TRACK_DIR.joinpath(v159.RESULTS_FILENAME))

        self.assertCode("PTXAS_TYPE", v159.verify_ptxas_receipt, [])
        for code, resign, mut in (
            ("PTXAS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("note", "45.2 W")),
            ("PTXAS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 1.5)),
            ("PTXAS_KEYS", True, lambda d: d.__setitem__("extra_key", "0")),
            ("PTXAS_SHA_FORMAT", False, lambda d: d.__setitem__("receipt_sha256", "bad")),
            ("PTXAS_SHA_MISMATCH", False, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_ARCH", True, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_FLAGS", True, lambda d: d.__setitem__("compile_flags", "-O0")),
            ("PTXAS_NVCC", True, lambda d: d.__setitem__("nvcc_version", "")),
            ("PTXAS_CU_FILE", True, lambda d: d.__setitem__("cu_filename", "wrong.cu")),
            ("PTXAS_CU_SHA", True, lambda d: d.__setitem__("cu_sha256", "bad")),
            ("PTXAS_KERNELS", True, lambda d: d.__setitem__("kernels", {})),
            ("PTXAS_REQUIRED_SYMBOLS", True, lambda d: (d["kernels"].pop(v159.V4_HEAD_SYMBOL), d["kernels"].__setitem__("fake", copy.deepcopy(ptx["kernels"][v159.V4_HEAD_SYMBOL])))),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"].__setitem__(v159.V4_HEAD_SYMBOL, [])),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("extra", 0)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("registers", -1)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("registers", True)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("registers", 60)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("smem_bytes", 1024)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("stack_bytes", 8)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("spill_store_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("spill_load_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("ldl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("stl_insns", 1)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v159.V4_HEAD_SYMBOL].__setitem__("registers", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d.__setitem__("nonzero_spill_kernels", 1)),
        ):
            p2 = copy.deepcopy(ptx)
            mut(p2)
            if resign:
                p2 = _resign(p2, "receipt_sha256")
            self.assertCode(code, v159.verify_ptxas_receipt, p2)
        self.assertCode("PTXAS_CU_SHA_DISK", v159.verify_ptxas_receipt, ptx, expected_cu_sha="0" * 64)

        self.assertCode("RESULTS_TYPE", v159.verify_results_receipt, [], ptx)
        for code, resign, mut in (
            ("RESULTS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("RESULTS_PROTOCOL", False, lambda d: d.__setitem__("protocol_id", "bad")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("mj_per_tok", "1/2")),
            ("RESULTS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 0.5)),
            ("RESULTS_KEYS", True, lambda d: d.__setitem__("extra_key", "0")),
            ("RESULTS_SHA_FORMAT", False, lambda d: d.__setitem__("result_sha256", "bad")),
            ("RESULTS_SHA_MISMATCH", False, lambda d: d.__setitem__("verdict", "FALSIFIED")),
            ("RESULTS_PREREG_SHA", True, lambda d: d.__setitem__("prereg_sha256", "bad")),
            ("RESULTS_HARDWARE", True, lambda d: d["hardware"].__setitem__("sm", "9.0")),
            ("RESULTS_HARDWARE", True, lambda d: d["hardware"].__setitem__("device", "")),
            ("RESULTS_BINDINGS", True, lambda d: d["source_bindings"].__setitem__("head_cu_sha256", "0" * 64)),
            ("RESULTS_CORPUS", True, lambda d: d["corpus"].__setitem__("strict_sha256_doc_overlap_count", 1)),
            ("RESULTS_REFS", True, lambda d: d.__setitem__("reference_baselines", {})),
            ("RESULTS_REF_ROW0", True, lambda d: d["reference_baselines"]["Row0_RoPE_nGPT"].__setitem__("total_params", 1)),
            ("RESULTS_REF_ROW3", True, lambda d: d["reference_baselines"]["Row3_HoloSphereV3"].__setitem__("total_params", 1)),
            ("RESULTS_V4_KEYS", True, lambda d: d.__setitem__("holosphere_v4_flagship", {})),
            ("RESULTS_V4_SPEC", True, lambda d: d["holosphere_v4_flagship"].__setitem__("hbm_output_vocab_bytes", 16)),
            ("RESULTS_V4_BOUNDS", True, lambda d: d["holosphere_v4_flagship"].__setitem__("peak_lr_q", "1/100")),
            ("RESULTS_V4_BOUNDS", True, lambda d: d["holosphere_v4_flagship"].__setitem__("ef_last_step_max_ef_over_s_q", "3/1")),
            ("RESULTS_EVAL_HIST", True, lambda d: d["holosphere_v4_flagship"].__setitem__("eval_history", [])),
            ("RESULTS_EVAL_ROW", True, lambda d: d["holosphere_v4_flagship"]["eval_history"][0].__setitem__("fp16_quant_bpb_diff_t8192_q", "9/1")),
            ("RESULTS_EVAL_ROW", True, lambda d: d["holosphere_v4_flagship"]["eval_history"][0].__setitem__("tokens_seen", 1)),
            ("RESULTS_BEST_MISMATCH", True, lambda d: d["holosphere_v4_flagship"].__setitem__("best_eval", copy.deepcopy(d["holosphere_v4_flagship"]["eval_history"][0]))),
            ("RESULTS_TRAIN_CURVE", True, lambda d: d["holosphere_v4_flagship"].__setitem__("train_curve", [])),
            ("RESULTS_TRAIN_ROW", True, lambda d: d["holosphere_v4_flagship"]["train_curve"][0].__setitem__("step", 0)),
            ("RESULTS_CMP_KEYS", True, lambda d: d.__setitem__("comparisons", {})),
            ("RESULTS_CMP_MISMATCH", True, lambda d: d["comparisons"].__setitem__("row0_minus_v4_t8192_q", "99/1")),
            ("RESULTS_EXPORT_KEYS", True, lambda d: d.__setitem__("sop13_export_and_secded", {})),
            ("RESULTS_EXPORT_VALS", True, lambda d: d["sop13_export_and_secded"].__setitem__("hf_uploaded", True)),
            ("RESULTS_EXPORT_VALS", True, lambda d: d["sop13_export_and_secded"].__setitem__("max_ste_dequant_abs_err_q", "1/100")),
            ("RESULTS_SM86_KEYS", True, lambda d: d.__setitem__("live_sm86_e2e_verification", {})),
            ("RESULTS_SM86_VALS", True, lambda d: d["live_sm86_e2e_verification"].__setitem__("cuda_graph_decode_tok_per_s_q", "1/1")),
            ("RESULTS_SM86_VALS", True, lambda d: d["live_sm86_e2e_verification"].__setitem__("sample_generated_ids_16", [256] * 16)),
            ("RESULTS_SM86_VALS", True, lambda d: d["live_sm86_e2e_verification"].__setitem__("sample_generated_ids_16", [True] * 16)),
            ("RESULTS_SM86_VALS", True, lambda d: d["live_sm86_e2e_verification"].__setitem__("sample_generated_hex", "zz")),
            ("RESULTS_GATES_MISMATCH", True, lambda d: d["gates"].__setitem__("G1_flagship_quality", not d["gates"]["G1_flagship_quality"])),
            ("RESULTS_VERDICT_MISMATCH", True, lambda d: d.__setitem__("verdict", "PARTIAL" if d["verdict"] != "PARTIAL" else "FALSIFIED")),
        ):
            r2 = copy.deepcopy(res)
            mut(r2)
            if resign:
                r2 = _resign(r2, "result_sha256")
            self.assertCode(code, v159.verify_results_receipt, r2, ptx)

        self.assertCode("RESULTS_PREREG_DISK", v159.verify_results_receipt, res, ptx, expected_prereg_sha="0" * 64)

        def _build_synth(t512: str, t2048: str, t8192: str, peak_mib: str, exp_err: str, sec_ok: bool) -> dict:
            rs = copy.deepcopy(res)
            rs["holosphere_v4_flagship"]["peak_vram_allocated_mib_q"] = peak_mib
            pm = v159.parse_q(peak_mib)
            rs["holosphere_v4_flagship"]["under_6_5_gib"] = pm < Fraction(6656, 1)
            for row in rs["holosphere_v4_flagship"]["eval_history"]:
                row["eval_bpb_t512_q"] = t512
                row["eval_bpb_t2048_tail512_q"] = t2048
                row["eval_bpb_t8192_tail1024_q"] = t8192
                row["eval_bpb_t8192_bf16_q"] = t8192
                row["fp16_quant_bpb_diff_t8192_q"] = "0/1"
            rs["holosphere_v4_flagship"]["best_eval"] = copy.deepcopy(rs["holosphere_v4_flagship"]["eval_history"][0])
            q5, q2, q8 = v159.parse_q(t512), v159.parse_q(t2048), v159.parse_q(t8192)
            l5 = v159.parse_q(v159.REF_ROW0_T512_Q) - q5
            l2 = v159.parse_q(v159.REF_ROW0_T2048_Q) - q2
            l8 = v159.parse_q(v159.REF_ROW0_T8192_Q) - q8
            g5 = q5 - v159.parse_q(v159.REF_ROW3_T512_Q)
            g2 = q2 - v159.parse_q(v159.REF_ROW3_T2048_Q)
            g8 = q8 - v159.parse_q(v159.REF_ROW3_T8192_Q)
            rs["comparisons"] = {
                "row0_minus_v4_t512_q": v159.format_q(l5),
                "row0_minus_v4_t2048_q": v159.format_q(l2),
                "row0_minus_v4_t8192_q": v159.format_q(l8),
                "v4_minus_row3_t512_q": v159.format_q(g5),
                "v4_minus_row3_t2048_q": v159.format_q(g2),
                "v4_minus_row3_t8192_q": v159.format_q(g8),
            }
            rs["sop13_export_and_secded"]["export_max_logit_abs_err_q"] = exp_err
            rs["live_sm86_e2e_verification"]["sec16_live_sys_canary_sec"] = 512 if sec_ok else 0
            g1 = (l5 >= Fraction(1, 2)) and (l2 >= Fraction(1, 2)) and (l8 >= Fraction(1, 2)) and (g8 <= Fraction(1, 4)) and (pm < Fraction(6656, 1))
            g2 = sec_ok and (v159.parse_q(exp_err) < Fraction(1, 10000))
            rs["gates"]["G1_flagship_quality"] = g1
            rs["gates"]["G2_a16_secded_export_and_rollback"] = g2
            rs["verdict"] = "CONFIRMED" if (g1 and g2) else ("PARTIAL" if (g1 or g2) else "FALSIFIED")
            return _resign(rs, "result_sha256")

        # Exact CONFIRMED boundary (lift == 1/2, gap_8192 == 1/4)
        self.assertEqual(
            v159.verify_results_receipt(
                _build_synth(
                    v159.format_q(v159.parse_q(v159.REF_ROW0_T512_Q) - Fraction(1, 2)),
                    v159.format_q(v159.parse_q(v159.REF_ROW0_T2048_Q) - Fraction(1, 2)),
                    v159.format_q(v159.parse_q(v159.REF_ROW3_T8192_Q) + Fraction(1, 4)),
                    "6655/1", "1/100000", True,
                ),
                ptx,
            )["verdict"],
            "CONFIRMED",
        )
        # PARTIAL (G2 only: T8192 gap > 1/4)
        self.assertEqual(v159.verify_results_receipt(_build_synth("3/1", "3/1", "3/1", "3000/1", "1/100000", True), ptx)["verdict"], "PARTIAL")
        # PARTIAL (G2 only: peak_mib == 6656)
        self.assertEqual(v159.verify_results_receipt(_build_synth("3/1", "3/1", "14/5", "6656/1", "1/100000", True), ptx)["verdict"], "PARTIAL")
        # PARTIAL (G1 only: export err == 1/10000)
        self.assertEqual(v159.verify_results_receipt(_build_synth("3/1", "3/1", "14/5", "3000/1", "1/10000", True), ptx)["verdict"], "PARTIAL")
        # FALSIFIED (both fail)
        self.assertEqual(v159.verify_results_receipt(_build_synth("4/1", "4/1", "4/1", "3000/1", "1/100", False), ptx)["verdict"], "FALSIFIED")

        ptx_spill = copy.deepcopy(ptx)
        ptx_spill["nonzero_spill_kernels"] = 1
        self.assertCode("RESULTS_GATES_MISMATCH", v159.verify_results_receipt, res, ptx_spill)

    def test_05_cli_and_raw_byte_tamper_handling(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(v159.main(["--check", "--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["status"], "PASS")

        buf_req = io.StringIO()
        with contextlib.redirect_stdout(buf_req):
            self.assertEqual(v159.main(["--check", "--require-verdict", parsed["verdict"]]), 0)
        self.assertTrue(buf_req.getvalue().startswith("PASS "))

        bad_v = "FALSIFIED" if parsed["verdict"] != "FALSIFIED" else "CONFIRMED"
        err_v = io.StringIO()
        with contextlib.redirect_stderr(err_v):
            self.assertEqual(v159.main(["--check", "--require-verdict", bad_v]), 2)
        self.assertEqual(json.loads(err_v.getvalue())["code"], "VERDICT_REQUIREMENT_FAILED")

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            self.assertCode("MISSING_FILE", v159.load_strict_canonical_json, tdp / "missing.json")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(v159.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err.getvalue())["code"], "MISSING_FILE")

            for fn in (v159.PREREG_FILENAME, v159.HEAD_CU_FILENAME, v159.PTXAS_FILENAME, v159.RESULTS_FILENAME):
                tdp.joinpath(fn).write_bytes(TRACK_DIR.joinpath(fn).read_bytes())
            self.assertEqual(v159.verify_on_disk(tdp)["status"], "PASS")
            tdp.joinpath(v159.PTXAS_FILENAME).unlink()
            self.assertCode("MISSING_FILE", v159.verify_on_disk, tdp)
            tdp.joinpath(v159.PTXAS_FILENAME).write_bytes(TRACK_DIR.joinpath(v159.PTXAS_FILENAME).read_bytes())

            # Directory, FIFO (non-blocking), grandparent symlink, byte-cap, and depth-limit refusal
            sub_dir = tdp / "subdir"
            sub_dir.mkdir()
            self.assertCode("NOT_REGULAR_FILE", v159.sha256_file, sub_dir)
            fifo_p = tdp / "nonreg.fifo"
            os.mkfifo(fifo_p)
            self.assertCode("NOT_REGULAR_FILE", v159.load_strict_canonical_json, fifo_p)

            gp_real = tdp / "gp_real"
            (gp_real / "inner").mkdir(parents=True)
            (gp_real / "inner" / "f.bin").write_bytes(b"abc")
            gp_sym = tdp / "gp_sym"
            os.symlink(gp_real, gp_sym)
            self.assertCode("SYMLINK_FORBIDDEN", v159.sha256_file, gp_sym / "inner" / "f.bin")

            small_f = tdp / "four.bin"
            small_f.write_bytes(b"abcd")
            self.assertEqual(v159._read_regular_bytes_nofollow(small_f, max_bytes=4), b"abcd")
            self.assertCode("FILE_TOO_LARGE", v159._read_regular_bytes_nofollow, small_f, max_bytes=3)
            self.assertEqual(v159._read_stream_bounded(io.BytesIO(b"abcd"), 4, "mem"), b"abcd")
            self.assertCode("STREAM_TOO_LARGE", v159._read_stream_bounded, io.BytesIO(b"abcd"), 3, "mem")

            deep_ok: Any = 1
            for _ in range(v159._MAX_JSON_DEPTH):
                deep_ok = [deep_ok]
            v159._check_json_depth(deep_ok)
            self.assertCode("JSON_DEPTH_LIMIT", v159._check_json_depth, [deep_ok])
            deep_dict: Any = 1
            for _ in range(v159._MAX_JSON_DEPTH + 1):
                deep_dict = {"a": deep_dict}
            self.assertCode("JSON_DEPTH_LIMIT", v159._check_json_depth, deep_dict)

            sym_prereg = tdp / "sym_prereg.md"
            os.symlink(tdp.joinpath(v159.PREREG_FILENAME), sym_prereg)
            self.assertCode("SYMLINK_FORBIDDEN", v159.sha256_file, sym_prereg)
            sym_json = tdp / "sym_res.json"
            os.symlink(tdp.joinpath(v159.RESULTS_FILENAME), sym_json)
            self.assertCode("SYMLINK_FORBIDDEN", v159.load_strict_canonical_json, sym_json)

            res_raw = TRACK_DIR.joinpath(v159.RESULTS_FILENAME).read_text(encoding="utf-8")
            dup_raw = "{\n  \"energy_power_status\": \"45.2 W claimed via RAPL\",\n" + res_raw[2:]
            tdp.joinpath(v159.RESULTS_FILENAME).write_text(dup_raw, encoding="utf-8")
            self.assertCode("DUPLICATE_JSON_KEY", v159.verify_on_disk, tdp)

            tdp.joinpath(v159.RESULTS_FILENAME).write_text("{\"x\": NaN}\n", encoding="utf-8")
            self.assertCode("NON_FINITE_JSON", v159.verify_on_disk, tdp)

            tdp.joinpath(v159.RESULTS_FILENAME).write_text("{\"x\": 1.5}\n", encoding="utf-8")
            self.assertCode("FLOAT_JSON_FORBIDDEN", v159.verify_on_disk, tdp)

            tdp.joinpath(v159.RESULTS_FILENAME).write_text("{\"x\": 1e400}\n", encoding="utf-8")
            self.assertCode("FLOAT_JSON_FORBIDDEN", v159.verify_on_disk, tdp)

            tdp.joinpath(v159.RESULTS_FILENAME).write_text("{\"x\": " + ("9" * 4400) + "}\n", encoding="utf-8")
            self.assertCode("INT_DIGIT_LIMIT", v159.verify_on_disk, tdp)
            self.assertEqual(v159._parse_strict_json_int("9" * v159._MAX_JSON_INT_DIGITS), int("9" * v159._MAX_JSON_INT_DIGITS))
            self.assertEqual(v159._parse_strict_json_int("-" + "9" * v159._MAX_JSON_INT_DIGITS), -int("9" * v159._MAX_JSON_INT_DIGITS))
            self.assertCode("INT_DIGIT_LIMIT", v159._parse_strict_json_int, "9" * (v159._MAX_JSON_INT_DIGITS + 1))
            env_zero_digits = dict(os.environ)
            env_zero_digits["PYTHONINTMAXSTRDIGITS"] = "0"
            proc_big = subprocess.run(
                [sys.executable, "-I", "-B", "-X", "int_max_str_digits=0", str(TRACK_DIR / "verify_s159_holosphere_v4_15m_flagship.py"), "--check", "--track-dir", str(tdp)],
                capture_output=True,
                text=True,
                env=env_zero_digits,
                check=False,
            )
            self.assertEqual(proc_big.returncode, 2)
            self.assertNotIn("Traceback", proc_big.stderr)
            self.assertEqual(json.loads(proc_big.stderr)["code"], "INT_DIGIT_LIMIT")

            tdp.joinpath(v159.RESULTS_FILENAME).write_bytes(TRACK_DIR.joinpath(v159.RESULTS_FILENAME).read_bytes() + b"\n")
            self.assertCode("RAW_JSON_NOT_CANONICAL", v159.verify_on_disk, tdp)

            tdp.joinpath(v159.RESULTS_FILENAME).write_text("{bad", encoding="utf-8")
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(v159.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err2.getvalue())["code"], "READ_OR_PARSE_ERROR")

        # Verify main() catches unexpected OSError/UnicodeDecodeError/RecursionError cleanly (RC=2, no traceback)
        orig_vod = v159.verify_on_disk
        for exc_obj in (OSError("disk"), RecursionError("deep")):
            try:
                def _boom(_tdir, _e=exc_obj):
                    raise _e
                v159.verify_on_disk = _boom  # type: ignore[assignment]
                err_rt = io.StringIO()
                with contextlib.redirect_stderr(err_rt):
                    self.assertEqual(v159.main(["--check"]), 2)
                self.assertEqual(json.loads(err_rt.getvalue())["code"], "RUNTIME_ERROR")
            finally:
                v159.verify_on_disk = orig_vod  # type: ignore[assignment]

        # Sanity check REPORT_S159 includes the 9-row Custom Infrastructure Stack table and 0 energy hits
        rep_txt = TRACK_DIR.joinpath("REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md").read_text(encoding="utf-8")
        self.assertIn("## 6. Custom Infrastructure Stack & Source Repositories", rep_txt)
        for ln in rep_txt.splitlines():
            if "UNCONTROLLED_LAPTOP_NOT_CLAIMED" not in ln:
                self.assertFalse(v159.is_forbidden_energy_value(ln), f"report energy hit: {ln}")

        # Real isolated subprocess CLI check (kills __main__ mutants)
        proc_ok = subprocess.run(
            [sys.executable, "-I", "-B", str(TRACK_DIR / "verify_s159_holosphere_v4_15m_flagship.py"), "--check", "--require-verdict", "CONFIRMED"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_ok.returncode, 0)
        self.assertTrue(proc_ok.stdout.startswith("PASS CONFIRMED result_sha256="))

        # MED-1 / LOW-1 regression guard: HF stage loader must fail closed when
        # kernels/ptxas_v4_head_zero_spill_receipt.json is missing, corrupted, re-signed
        # without re-pinning, lacks pinned hash, or mismatches schema / energy_power_status.
        with self.subTest("hf_stage"):
            env_hf_stage = os.environ.get("S159_HF_STAGE_DIR")
            if env_hf_stage is not None:
                if not env_hf_stage.strip():
                    self.fail("S159_HF_STAGE_DIR is set but empty")
                cand_dir = Path(env_hf_stage)
                if (
                    cand_dir.is_symlink()
                    or not cand_dir.is_dir()
                    or (cand_dir / "modeling_holosphere_v4.py").is_symlink()
                    or not (cand_dir / "modeling_holosphere_v4.py").is_file()
                ):
                    self.fail(
                        f"S159_HF_STAGE_DIR is invalid or missing modeling_holosphere_v4.py: {env_hf_stage!r}"
                    )
                hf_stage_dir = cand_dir.resolve()
            else:
                hf_stage_dir = next(
                    (
                        p / "hf-releases" / "holosphere-v4-monarch2-sm86-15m"
                        for p in TRACK_DIR.parents
                        if not (p / "hf-releases").is_symlink()
                        and not (p / "hf-releases" / "holosphere-v4-monarch2-sm86-15m").is_symlink()
                        and not (
                            p / "hf-releases" / "holosphere-v4-monarch2-sm86-15m" / "modeling_holosphere_v4.py"
                        ).is_symlink()
                        and (
                            p / "hf-releases" / "holosphere-v4-monarch2-sm86-15m" / "modeling_holosphere_v4.py"
                        ).is_file()
                    ),
                    None,
                )
                if hf_stage_dir is None:
                    self.skipTest(
                        "S159_HF_STAGE_DIR unset and sibling hf-releases/holosphere-v4-monarch2-sm86-15m not found"
                    )

            mod_src = hf_stage_dir.joinpath("modeling_holosphere_v4.py").read_text(encoding="utf-8")
            mod_tree = ast.parse(mod_src)
            fp_node = next(
                (
                    n
                    for n in ast.walk(mod_tree)
                    if isinstance(n, ast.FunctionDef) and n.name == "from_pretrained"
                ),
                None,
            )
            self.assertIsNotNone(fp_node)
            if fp_node is not None:
                for sub in ast.walk(fp_node):
                    if isinstance(sub, ast.If):
                        for call in ast.walk(sub.test):
                            if (
                                isinstance(call, ast.Call)
                                and isinstance(call.func, ast.Attribute)
                                and isinstance(call.func.value, ast.Name)
                                and call.func.value.id == "ptx_path"
                                and call.func.attr in ("exists", "is_symlink")
                            ):
                                self.fail("from_pretrained must not conditionally skip missing ptxas receipt")
                for req_code in (
                    "PTXAS_RECEIPT_SHA_PIN_MISSING",
                    "PTXAS_RECEIPT_SCHEMA_MISMATCH",
                    "PTXAS_RECEIPT_ENERGY_POLICY_MISMATCH",
                    "PTXAS_RECEIPT_SELF_HASH_MISMATCH",
                    "PTXAS_RECEIPT_BINDING_MISMATCH",
                ):
                    self.assertIn(req_code, mod_src)

            readme_txt = hf_stage_dir.joinpath("README.md").read_text(encoding="utf-8")
            for ln in readme_txt.splitlines():
                if "UNCONTROLLED_LAPTOP_NOT_CLAIMED" not in ln:
                    self.assertFalse(v159.is_forbidden_energy_value(ln), f"hf README energy hit: {ln}")

            if importlib.util.find_spec("torch") is None or importlib.util.find_spec("safetensors") is None:
                self.skipTest(
                    "torch and safetensors are required for live HF stage runtime MED-1/LOW-1 checks"
                )

            prev_no_bc = sys.dont_write_bytecode
            sys.dont_write_bytecode = True
            try:
                spec = importlib.util.spec_from_file_location(
                    "_s159_med1_modeling_check",
                    str(hf_stage_dir / "modeling_holosphere_v4.py"),
                )
                self.assertIsNotNone(spec)
                if spec is not None and spec.loader is not None:
                    hf_mod = importlib.util.module_from_spec(spec)
                    sys.modules[spec.name] = hf_mod
                    try:
                        spec.loader.exec_module(hf_mod)
                    except BaseException:
                        sys.modules.pop(spec.name, None)
                        raise
                    try:
                        def _assert_cli_fail_closed(model_dir: Path, expected_err: str) -> None:
                            proc_err = subprocess.run(
                                [
                                    sys.executable, "-I", "-B",
                                    str(hf_stage_dir / "run_e2e_inference.py"),
                                    "--model-dir", str(model_dir), "--verify", "--backend", "pytorch",
                                ],
                                capture_output=True,
                                text=True,
                                check=False,
                            )
                            self.assertEqual(proc_err.returncode, 2)
                            self.assertNotIn("Traceback", proc_err.stderr)
                            self.assertIn(expected_err, json.loads(proc_err.stderr)["message"])

                        with tempfile.TemporaryDirectory() as hftd:
                            hftdp = Path(hftd).resolve()
                            (hftdp / "kernels").mkdir()
                            cfg_bytes = hf_stage_dir.joinpath("config.json").read_bytes()
                            (hftdp / "config.json").write_bytes(cfg_bytes)
                            dummy_st = b"0123456789abcdef"
                            (hftdp / "model.safetensors").write_bytes(dummy_st)
                            base_rcpt = json.loads(
                                hf_stage_dir.joinpath("verification_receipt.json").read_text(encoding="utf-8")
                            )
                            base_rcpt["config_sha256"] = hashlib.sha256(cfg_bytes).hexdigest()
                            base_rcpt["model_safetensors_sha256"] = hashlib.sha256(dummy_st).hexdigest()
                            base_rcpt["model_safetensors_bytes"] = len(dummy_st)
                            base_rcpt = _resign(base_rcpt, "receipt_sha256")
                            (hftdp / "verification_receipt.json").write_text(
                                json.dumps(base_rcpt, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                encoding="ascii",
                            )
                            # 1. Missing kernels/ptxas_v4_head_zero_spill_receipt.json must fail closed (RC=2 CLI + ModelError)
                            with self.assertRaises(hf_mod.HoloSphereV4ModelError) as cm_miss:
                                hf_mod.HoloSphereV4ForCausalLM.from_pretrained(hftdp, device="cpu", verify_receipt=True)
                            self.assertIn("MISSING_FILE", str(cm_miss.exception))
                            _assert_cli_fail_closed(hftdp, "MISSING_FILE")

                            # 2. Bad ptxas schema & energy_power_status (even when re-signed & re-pinned) must fail closed
                            base_ptx = json.loads(
                                hf_stage_dir.joinpath("kernels", "ptxas_v4_head_zero_spill_receipt.json").read_text(encoding="utf-8")
                            )
                            for key, bad_val, expected_msg in (
                                ("schema", "bad.ptxas.schema.v0", "PTXAS_RECEIPT_SCHEMA_MISMATCH"),
                                ("energy_power_status", "CLAIMED_UNCONTROLLED", "PTXAS_RECEIPT_ENERGY_POLICY_MISMATCH"),
                            ):
                                bad_ptx = copy.deepcopy(base_ptx)
                                bad_ptx[key] = bad_val
                                bad_ptx = _resign(bad_ptx, "receipt_sha256")
                                (hftdp / "kernels" / "ptxas_v4_head_zero_spill_receipt.json").write_text(
                                    json.dumps(bad_ptx, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                    encoding="ascii",
                                )
                                repin_rcpt = copy.deepcopy(base_rcpt)
                                repin_rcpt["ptxas_v4_head_receipt_sha256"] = bad_ptx["receipt_sha256"]
                                repin_rcpt = _resign(repin_rcpt, "receipt_sha256")
                                (hftdp / "verification_receipt.json").write_text(
                                    json.dumps(repin_rcpt, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                    encoding="ascii",
                                )
                                with self.assertRaises(hf_mod.HoloSphereV4ModelError) as cm_bad:
                                    hf_mod.HoloSphereV4ForCausalLM.from_pretrained(hftdp, device="cpu", verify_receipt=True)
                                self.assertIn(expected_msg, str(cm_bad.exception))

                            # 3. Corrupted ptxas receipt bytes without re-signing must fail closed (self-hash mismatch)
                            self_bad_ptx = copy.deepcopy(base_ptx)
                            self_bad_ptx["nvcc_version"] = str(self_bad_ptx.get("nvcc_version", "")) + "-tampered"
                            (hftdp / "kernels" / "ptxas_v4_head_zero_spill_receipt.json").write_text(
                                json.dumps(self_bad_ptx, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                encoding="ascii",
                            )
                            (hftdp / "verification_receipt.json").write_text(
                                json.dumps(base_rcpt, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                encoding="ascii",
                            )
                            with self.assertRaises(hf_mod.HoloSphereV4ModelError) as cm_self:
                                hf_mod.HoloSphereV4ForCausalLM.from_pretrained(hftdp, device="cpu", verify_receipt=True)
                            self.assertIn("PTXAS_RECEIPT_SELF_HASH_MISMATCH", str(cm_self.exception))
                            _assert_cli_fail_closed(hftdp, "PTXAS_RECEIPT_SELF_HASH_MISMATCH")

                            # 4. Re-signed ptxas receipt without updating parent pin must fail closed (binding mismatch)
                            rebound_ptx = copy.deepcopy(base_ptx)
                            rebound_ptx["nvcc_version"] = str(rebound_ptx.get("nvcc_version", "")) + "-resigned"
                            rebound_ptx = _resign(rebound_ptx, "receipt_sha256")
                            self.assertNotEqual(rebound_ptx["receipt_sha256"], base_rcpt["ptxas_v4_head_receipt_sha256"])
                            (hftdp / "kernels" / "ptxas_v4_head_zero_spill_receipt.json").write_text(
                                json.dumps(rebound_ptx, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                encoding="ascii",
                            )
                            with self.assertRaises(hf_mod.HoloSphereV4ModelError) as cm_bind:
                                hf_mod.HoloSphereV4ForCausalLM.from_pretrained(hftdp, device="cpu", verify_receipt=True)
                            self.assertIn("PTXAS_RECEIPT_BINDING_MISMATCH", str(cm_bind.exception))
                            _assert_cli_fail_closed(hftdp, "PTXAS_RECEIPT_BINDING_MISMATCH")

                            # 5. Missing ptxas_v4_head_receipt_sha256 pin in verification_receipt.json must fail closed
                            nopin_rcpt = copy.deepcopy(base_rcpt)
                            nopin_rcpt.pop("ptxas_v4_head_receipt_sha256")
                            nopin_rcpt = _resign(nopin_rcpt, "receipt_sha256")
                            (hftdp / "verification_receipt.json").write_text(
                                json.dumps(nopin_rcpt, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                                encoding="ascii",
                            )
                            with self.assertRaises(hf_mod.HoloSphereV4ModelError) as cm_nopin:
                                hf_mod.HoloSphereV4ForCausalLM.from_pretrained(hftdp, device="cpu", verify_receipt=True)
                            self.assertIn("PTXAS_RECEIPT_SHA_PIN_MISSING", str(cm_nopin.exception))
                    finally:
                        sys.modules.pop(spec.name, None)
            finally:
                sys.dont_write_bytecode = prev_no_bc


if __name__ == "__main__":
    unittest.main()
