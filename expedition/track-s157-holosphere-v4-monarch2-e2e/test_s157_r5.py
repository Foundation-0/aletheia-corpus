#!/usr/bin/env python3
"""Track S157 (EXP-Q40) R5 Causality, Tamper-Refusal, Pure-Q AST, & Energy-Policy Test Suite.

SPDX-License-Identifier: Apache-2.0
"""

from __future__ import annotations

import contextlib
import copy
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s157_holosphere_v4_e2e as v157


def _resign(doc: dict, key: str) -> dict:
    doc = copy.deepcopy(doc)
    doc[key] = v157.canonical_sha256(doc, exclude_key=key)
    return doc


class TestS157R5(unittest.TestCase):
    def assertCode(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(v157.S157VerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_hardened_pure_q_ast_audit_and_negatives(self) -> None:
        src = TRACK_DIR.joinpath("verify_s157_holosphere_v4_e2e.py").read_text(encoding="utf-8")
        v157.verify_pure_q_ast(src)
        v157.verify_pure_q_ast("from fractions import Fraction\nx = Fraction(1, 2)\n")

        for code, bad_code in (
            ("AST_SYNTAX_ERROR", "def (\n"),
            ("AST_DIV_FORBIDDEN", "x = 1 / 2\n"),
            ("AST_DIV_FORBIDDEN", "x /= 2\n"),
            ("AST_POW_FORBIDDEN", "x = 2 ** -1\n"),
            ("AST_BARE_ASSERT", "assert True\n"),
            ("AST_FLOAT_LITERAL", "x = 1.5\n"),
            ("AST_FLOAT_LITERAL", "x = 1j\n"),
            ("AST_FORBIDDEN_IMPORT", "import math\n"),
            ("AST_FORBIDDEN_IMPORT", "import decimal\n"),
            ("AST_FORBIDDEN_IMPORT", "import fractions\n"),
            ("AST_FORBIDDEN_IMPORT", "from math import sqrt\n"),
            ("AST_FORBIDDEN_IMPORT", "from importlib import import_module\n"),
            ("AST_RELATIVE_IMPORT", "from . import helper\n"),
            ("AST_RELATIVE_IMPORT", "from .foo import bar\n"),
            ("AST_WILDCARD_IMPORT", "from os import *\n"),
            ("AST_FRACTION_ALIAS", "from fractions import Fraction as F\n"),
            ("AST_FRACTION_ALIAS", "from fractions import gcd\n"),
            ("AST_FORBIDDEN_NAME", "x = float(1)\n"),
            ("AST_FORBIDDEN_NAME", "x = pow(2, -1)\n"),
            ("AST_FORBIDDEN_NAME", "x = __import__('math')\n"),
            ("AST_FORBIDDEN_NAME", "k = 'float'\nx = getattr(__builtins__, k)(1)\n"),
            ("AST_FORBIDDEN_ATTR", "x = Fraction.from_float(1)\n"),
            ("AST_FORBIDDEN_ATTR", "x = (1).__truediv__(2)\n"),
            ("AST_FORBIDDEN_ATTR", "import sys\nm = sys.modules['math']\n"),
            ("AST_FORBIDDEN_ATTR", "x = b.float(1)\n"),
            ("AST_FRACTION_ARGS", "x = Fraction(1)\n"),
            ("AST_FRACTION_ARGS", "x = Fraction(1, 2, k=3)\n"),
            ("AST_FRACTION_ARGS", "x = mod.Fraction('1.5')\n"),
            ("AST_FRACTION_STR", "x = Fraction('1', 2)\n"),
            ("AST_FRACTION_STR", "x = Fraction(b'1', 2)\n"),
            ("AST_FRACTION_STR", "x = Fraction(f'{1}', 2)\n"),
            ("AST_FRACTION_STR", "x = mod.Fraction('1', 2)\n"),
        ):
            self.assertCode(code, v157.verify_pure_q_ast, bad_code)

        self.assertFalse(v157.contains_any_float({"a": [1, "2/3", {"b": (3, 4)}], "s": frozenset({"ok"})}))
        self.assertTrue(v157.contains_any_float({"a": [1, 1.5]}))
        self.assertTrue(v157.contains_any_float({1.2: "x"}))
        self.assertTrue(v157.contains_any_float({"a": (1.0,)}))

    def test_02_rational_kat_and_extended_energy_policy_guard(self) -> None:
        self.assertEqual(v157.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(v157.parse_q("-5/2"), Fraction(-5, 2))
        self.assertEqual(v157.parse_q("0/1"), Fraction(0, 1))
        self.assertEqual(v157.q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        self.assertCode("ZERO_DIV", v157.q_div, Fraction(1, 2), Fraction(0, 1))
        self.assertCode("BAD_RATIONAL", v157.parse_q, 1)
        self.assertCode("BAD_RATIONAL", v157.parse_q, "2/4")
        self.assertCode("BAD_RATIONAL", v157.parse_q, "1/0")
        self.assertCode("BAD_DIVISOR", v157.q_div_int, Fraction(1, 2), 0)
        self.assertCode("BAD_DIVISOR", v157.q_div_int, Fraction(1, 2), True)
        self.assertCode("BAD_JSON", v157.canonical_json_bytes, {"x": object()})
        self.assertFalse(v157.is_hex64("z" * 64))
        self.assertFalse(v157.is_hex64(123))

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "kat.bin"
            p.write_bytes(b"abc")
            self.assertEqual(
                v157.sha256_file(p),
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
            "45.0% of stock power", "energy per token", "power-savings", "W 45.2",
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
        )
        self.assertEqual(len(bad_values), 83)
        self.assertEqual(len(good_values), 50)
        for bad in bad_values:
            self.assertTrue(v157.is_forbidden_energy_value(bad), f"must reject {bad!r}")
        for good in good_values:
            self.assertFalse(v157.is_forbidden_energy_value(good), f"false positive on {good!r}")

        self.assertFalse(
            v157.has_forbidden_energy_claim(
                {
                    "energy_power_status": v157.ENERGY_POLICY_STATUS,
                    "kernels": {v157.V4_E2E_SYMBOL: {"registers": 55}},
                    "ok": list(good_values),
                    "t": ("sm_86",),
                    "f": frozenset({"16896 B"}),
                    1: "clean",
                }
            )
        )
        for bad_obj in (
            {"mJ_per_tok": 1},
            {"avgPower": 45},
            {"po\u0301wer": 45},
            {"\u0435nergy": 1},
            {"max_45w": 1},
            {"pwr": 1},
            {"rapl": "ok"},
            {"nvml": "ok"},
            {"nvidia_smi": "ok"},
            {"nested": {"energy_power_status": v157.ENERGY_POLICY_STATUS}},
            {"kernels": {v157.V4_E2E_SYMBOL: {"note": "45.2 W"}}},
            {"kernels": {"fake_pj_symbol": {"registers": 8}}},
            {"t": ("45.2 W",)},
            {1: "45.2 W"},
        ):
            self.assertTrue(v157.has_forbidden_energy_claim(bad_obj), f"must reject {bad_obj!r}")

    def test_03_pure_z_holosphere_v4_oracles(self) -> None:
        o = v157.verify_holosphere_v4_oracles()
        self.assertTrue(o["h256_involution_verified"])
        self.assertEqual(o["monarch1_reach_count"], 16)
        self.assertEqual(o["monarch2_full_reach_count"], 256)
        self.assertEqual(o["secded_sec_healed"], 16)

        self.assertCode("BAD_FWHT_LEN", v157.fwht256_plain_int, [0] * 16)
        self.assertCode("BAD_FWHT_LEN", v157.fwht256_bent4_int, [0] * 16)
        self.assertCode("BAD_MONARCH_LEN", v157.monarch16_stage_allones_int, [0] * 16)
        self.assertCode("BAD_DATA11", v157.a16_encode_u16, -1)
        self.assertCode("BAD_DATA11", v157.a16_encode_u16, 2048)
        self.assertCode("BAD_DATA11", v157.a16_encode_u16, True)
        self.assertCode("BAD_W16", v157.a16_syndrome_u5, -1)
        self.assertCode("BAD_W16", v157.a16_syndrome_u5, 65536)

        self.assertCode("ORACLE_H256_INVOLUTION", v157.verify_holosphere_v4_oracles, plain_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_PARSEVAL_FAIL", v157.verify_holosphere_v4_oracles, bent4_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_MONARCH2_REACH", v157.verify_holosphere_v4_oracles, stage_fn=lambda u: [0] * 256)
        calls = {"n": 0}
        def _stage1_only(u):
            calls["n"] += 1
            return v157.monarch16_stage_allones_int(u) if calls["n"] == 1 else [1] * 16 + [0] * 240
        self.assertCode("ORACLE_MONARCH2_REACH", v157.verify_holosphere_v4_oracles, stage_fn=_stage1_only)

        cw_ref = v157.a16_encode_u16(0x5A3)
        self.assertCode("ORACLE_CLEAN_SYND", v157.verify_holosphere_v4_oracles, syndrome_fn=lambda w: 1)
        self.assertCode(
            "ORACLE_SEC_HEAL",
            v157.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 0 if w == cw_ref else 2,
        )
        self.assertCode(
            "ORACLE_SEC_HEAL",
            v157.verify_holosphere_v4_oracles,
            syndrome_fn=lambda w: 0 if w == cw_ref else (3 if w == (cw_ref ^ 1) else v157.a16_syndrome_u5(w)),
        )

    def test_04_live_on_disk_receipts_and_tamper_refusal(self) -> None:
        summary = v157.verify_on_disk(TRACK_DIR)
        self.assertEqual(summary["status"], "PASS")
        self.assertIn(summary["verdict"], ("CONFIRMED", "PARTIAL", "FALSIFIED"))

        ptx = v157.load_strict_canonical_json(TRACK_DIR.joinpath(v157.PTXAS_FILENAME))
        res = v157.load_strict_canonical_json(TRACK_DIR.joinpath(v157.RESULTS_FILENAME))

        self.assertCode("PTXAS_TYPE", v157.verify_ptxas_receipt, [])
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
            ("PTXAS_REQUIRED_SYMBOLS", True, lambda d: (d["kernels"].pop(v157.V3_E2E_SYMBOL), d["kernels"].__setitem__("fake", copy.deepcopy(ptx["kernels"][v157.V3_E2E_SYMBOL])))),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"].__setitem__(v157.V3_E2E_SYMBOL, [])),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("extra", 0)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("registers", -1)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("registers", True)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v157.V4_E2E_SYMBOL].__setitem__("registers", 60)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v157.V4_E2E_SYMBOL].__setitem__("smem_bytes", 1024)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v157.V4_E2E_SYMBOL].__setitem__("atom_cas_sys_insns", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("stack_bytes", 8)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("spill_store_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("spill_load_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("ldl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("stl_insns", 1)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][v157.V3_E2E_SYMBOL].__setitem__("registers", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d.__setitem__("nonzero_spill_kernels", 1)),
        ):
            p2 = copy.deepcopy(ptx)
            mut(p2)
            if resign:
                p2 = _resign(p2, "receipt_sha256")
            self.assertCode(code, v157.verify_ptxas_receipt, p2)
        self.assertCode("PTXAS_CU_SHA_DISK", v157.verify_ptxas_receipt, ptx, expected_cu_sha="0" * 64)

        self.assertCode("RESULTS_TYPE", v157.verify_results_receipt, [], ptx)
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
            ("RESULTS_HARDWARE", True, lambda d: d["hardware"].__setitem__("nvcc_version", "other")),
            ("RESULTS_HARDWARE", True, lambda d: d["hardware"].__setitem__("device", "")),
            ("RESULTS_BINDINGS", True, lambda d: d.__setitem__("source_bindings", [])),
            ("RESULTS_BINDING_FILES", True, lambda d: d["source_bindings"].__setitem__("kernel_cu_filename", "wrong.cu")),
            ("RESULTS_CU_BIND", True, lambda d: d["source_bindings"].__setitem__("kernel_cu_sha256", "0" * 64)),
            ("RESULTS_PTX_BIND", True, lambda d: d["source_bindings"].__setitem__("ptxas_receipt_sha256", "0" * 64)),
            ("RESULTS_BENCH_SHA", True, lambda d: d["source_bindings"].__setitem__("bench_cu_sha256", "bad")),
            ("RESULTS_SILICON", True, lambda d: d.__setitem__("silicon_e2e_bench", [])),
            ("RESULTS_SIL_INT", True, lambda d: d["silicon_e2e_bench"].__setitem__("clean_packed_u32", -1)),
            ("RESULTS_PARITY_BOUND", True, lambda d: d["silicon_e2e_bench"].__setitem__("v4_1l_fp64_max_err_q", "1/100000")),
            ("RESULTS_US_POS", True, lambda d: d["silicon_e2e_bench"].__setitem__("v4_monarch2_1l_us_per_tok_q", "0/1")),
            ("RESULTS_TPS_1L", True, lambda d: d["silicon_e2e_bench"].__setitem__("v4_monarch2_1l_tok_per_s_q", "1/1")),
            ("RESULTS_TPS_4L", True, lambda d: d["silicon_e2e_bench"].__setitem__("v4_monarch2_4l_tok_per_s_q", "1/1")),
            ("RESULTS_STUDY", True, lambda d: d.__setitem__("e2e_bpb_study", [])),
            ("RESULTS_STUDY_META", True, lambda d: d["e2e_bpb_study"].__setitem__("seeds", [42, 137, 999])),
            ("RESULTS_STUDY_META", True, lambda d: d["e2e_bpb_study"].__setitem__("rope_base", 10000)),
            ("RESULTS_H256_BOUND", True, lambda d: d["e2e_bpb_study"].__setitem__("h256_ortho_fp64_max_err_q", "1/10")),
            ("RESULTS_ARMS", True, lambda d: d["e2e_bpb_study"].__setitem__("arms", {})),
            ("RESULTS_ARM_TYPE", True, lambda d: d["e2e_bpb_study"]["arms"].__setitem__("V3_ScalarFWHT", [])),
            ("RESULTS_ARM_BYTES", True, lambda d: d["e2e_bpb_study"]["arms"]["V4_Monarch2BiasFWHT"].__setitem__("hbm_output_vocab_bytes", 16)),
            ("RESULTS_ARM_SEEDS", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"].__setitem__("seeds", [])),
            ("RESULTS_SEED_ROW", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"].__setitem__(0, "bad")),
            ("RESULTS_SEED_WALL_POS", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"][0].__setitem__("train_wall_s_q", "0/1")),
            ("RESULTS_SEED_CTXS", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"][0].__setitem__("contexts", {})),
            ("RESULTS_CTX_ROW", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"][0]["contexts"]["T512"].__setitem__("eval_tokens", 100)),
            ("RESULTS_CTX_BPB_POS", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"][0]["contexts"]["T512"].__setitem__("eval_bpb_q", "0/1")),
            ("RESULTS_CTX_QDIFF", True, lambda d: d["e2e_bpb_study"]["arms"]["V4_Monarch2BiasFWHT"]["seeds"][0]["contexts"]["T512"].__setitem__("fp16_quant_bpb_diff_q", "1/2")),
            ("RESULTS_SEED_ORDER", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["seeds"][0].__setitem__("seed", 99)),
            ("RESULTS_MEANS_KEYS", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"].__setitem__("mean_eval_bpb_by_ctx_q", {})),
            ("RESULTS_MEAN_MISMATCH", True, lambda d: d["e2e_bpb_study"]["arms"]["V3_ScalarFWHT"]["mean_eval_bpb_by_ctx_q"].__setitem__("T512", "99/1")),
            ("RESULTS_CS", True, lambda d: d.__setitem__("context_summary", {})),
            ("RESULTS_CS_ROW", True, lambda d: d["context_summary"].__setitem__("T512", [])),
            ("RESULTS_CS_LIFT_SC", True, lambda d: d["context_summary"]["T512"].__setitem__("v4_lift_over_scalar_q", "99/1")),
            ("RESULTS_CS_LIFT_LR", True, lambda d: d["context_summary"]["T512"].__setitem__("v4_lift_over_lowrank16_q", "99/1")),
            ("RESULTS_CS_GAP_DN", True, lambda d: d["context_summary"]["T512"].__setitem__("v4_minus_dense_q", "99/1")),
            ("RESULTS_CS_SPAN", True, lambda d: d["context_summary"]["T512"].__setitem__("dense_gap_scalar_minus_dense_q", "99/1")),
            ("RESULTS_CS_GCLOSED", True, lambda d: d["context_summary"]["T512"].__setitem__("v4_gap_closed_fraction_q", "99/1")),
            ("RESULTS_CS_FLAGS", True, lambda d: d["context_summary"]["T512"].__setitem__("v4_lt_lowrank16_all_seeds", not d["context_summary"]["T512"]["v4_lt_lowrank16_all_seeds"])),
            ("RESULTS_GATES_MISMATCH", True, lambda d: d["gates"].__setitem__("G1_e2e_multicontext_quality", not d["gates"]["G1_e2e_multicontext_quality"])),
            ("RESULTS_VERDICT_MISMATCH", True, lambda d: d.__setitem__("verdict", "PARTIAL" if d["verdict"] != "PARTIAL" else "FALSIFIED")),
        ):
            r2 = copy.deepcopy(res)
            mut(r2)
            if resign:
                r2 = _resign(r2, "result_sha256")
            self.assertCode(code, v157.verify_results_receipt, r2, ptx)

        self.assertCode("RESULTS_PREREG_DISK", v157.verify_results_receipt, res, ptx, expected_prereg_sha="0" * 64)
        self.assertCode("RESULTS_BENCH_DISK", v157.verify_results_receipt, res, ptx, expected_bench_cu_sha="0" * 64)

        # Synthetic CONFIRMED, PARTIAL (both G1-only and G2-only), FALSIFIED, and dense_span == 0 coverage
        def _build_synth(sc_v: str, v4_v: str, lr_v: str, dn_v: str, v4_us: str, sec_ok: bool) -> dict:
            rs = copy.deepcopy(res)
            vals = {"V3_ScalarFWHT": sc_v, "V4_Monarch2BiasFWHT": v4_v, "V3_LowRank16Bias": lr_v, "V3_DenseHead": dn_v}
            for arm_n, qv in vals.items():
                for row in rs["e2e_bpb_study"]["arms"][arm_n]["seeds"]:
                    for ck in v157._EXPECTED_CONTEXTS:
                        row["contexts"][ck]["eval_bpb_q"] = qv
                        row["contexts"][ck]["eval_bpb_bf16_q"] = qv
                        row["contexts"][ck]["fp16_quant_bpb_diff_q"] = "0/1"
                for ck in v157._EXPECTED_CONTEXTS:
                    rs["e2e_bpb_study"]["arms"][arm_n]["mean_eval_bpb_by_ctx_q"][ck] = qv
            qsc, qv4, qlr, qdn = (v157.parse_q(vals[k]) for k in v157._EXPECTED_ARMS)
            span = qsc - qdn
            gcl = v157.q_div(qsc - qv4, span) if span > Fraction(0, 1) else Fraction(0, 1)
            for ck in v157._EXPECTED_CONTEXTS:
                rs["context_summary"][ck] = {
                    "v4_lift_over_scalar_q": v157.format_q(qsc - qv4),
                    "v4_lift_over_lowrank16_q": v157.format_q(qlr - qv4),
                    "v4_minus_dense_q": v157.format_q(qv4 - qdn),
                    "dense_gap_scalar_minus_dense_q": v157.format_q(span),
                    "v4_gap_closed_fraction_q": v157.format_q(gcl),
                    "v4_lt_scalar_all_seeds": qv4 < qsc,
                    "v4_lt_lowrank16_all_seeds": qv4 < qlr,
                }
            qu = v157.parse_q(v4_us)
            rs["silicon_e2e_bench"]["v4_monarch2_1l_us_per_tok_q"] = v4_us
            rs["silicon_e2e_bench"]["v4_monarch2_1l_tok_per_s_q"] = v157.format_q(v157.q_div(Fraction(1000000, 1), qu))
            rs["silicon_e2e_bench"]["v4_sec16_packed_u32"] = 16 if sec_ok else 0
            g1 = (qsc - qv4 >= Fraction(1, 2)) and (qv4 < qlr) and (qv4 - qdn <= Fraction(1, 5))
            g2 = sec_ok and (qu <= Fraction(25, 1))
            rs["gates"]["G1_e2e_multicontext_quality"] = g1
            rs["gates"]["G2_fused_sm86_zero_spill_and_latency"] = g2
            rs["verdict"] = "CONFIRMED" if (g1 and g2) else ("PARTIAL" if (g1 or g2) else "FALSIFIED")
            return _resign(rs, "result_sha256")

        # Boundary CONFIRMED (lift == 1/2, gap == 1/5, latency == 25/1)
        self.assertEqual(v157.verify_results_receipt(_build_synth("9/2", "4/1", "21/5", "19/5", "25/1", True), ptx)["verdict"], "CONFIRMED")
        # PARTIAL (G2 only, dense_span == 0)
        self.assertEqual(v157.verify_results_receipt(_build_synth("4/1", "4/1", "9/2", "4/1", "10/1", True), ptx)["verdict"], "PARTIAL")
        # PARTIAL (G1 only, latency > 25)
        self.assertEqual(v157.verify_results_receipt(_build_synth("5/1", "4/1", "9/2", "19/5", "26/1", True), ptx)["verdict"], "PARTIAL")
        # PARTIAL (G2 only, gap > 1/5 at T2048/T8192 while lift >= 1/2 and lt_lr True)
        self.assertEqual(v157.verify_results_receipt(_build_synth("5/1", "4/1", "9/2", "7/2", "10/1", True), ptx)["verdict"], "PARTIAL")
        # FALSIFIED (both fail)
        self.assertEqual(v157.verify_results_receipt(_build_synth("4/1", "4/1", "4/1", "7/2", "30/1", False), ptx)["verdict"], "FALSIFIED")

        # Parity & h256 exact boundaries
        r_bnd = _build_synth("5/1", "4/1", "9/2", "19/5", "10/1", True)
        r_bnd["silicon_e2e_bench"]["v4_1l_fp64_max_err_q"] = "0/1"
        r_bnd["e2e_bpb_study"]["h256_ortho_fp64_max_err_q"] = "1/100000000000"
        r_bnd = _resign(r_bnd, "result_sha256")
        self.assertEqual(v157.verify_results_receipt(r_bnd, ptx)["verdict"], "CONFIRMED")

        ptx_spill = copy.deepcopy(ptx)
        ptx_spill["nonzero_spill_kernels"] = 1
        self.assertCode("RESULTS_GATES_MISMATCH", v157.verify_results_receipt, res, ptx_spill)

    def test_05_cli_and_raw_byte_tamper_handling(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(v157.main(["--check", "--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["status"], "PASS")

        buf_req = io.StringIO()
        with contextlib.redirect_stdout(buf_req):
            self.assertEqual(v157.main(["--check", "--require-verdict", parsed["verdict"]]), 0)
        self.assertTrue(buf_req.getvalue().startswith("PASS "))

        bad_v = "FALSIFIED" if parsed["verdict"] != "FALSIFIED" else "CONFIRMED"
        err_v = io.StringIO()
        with contextlib.redirect_stderr(err_v):
            self.assertEqual(v157.main(["--check", "--require-verdict", bad_v]), 2)
        self.assertEqual(json.loads(err_v.getvalue())["code"], "VERDICT_REQUIREMENT_FAILED")

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            self.assertCode("MISSING_FILE", v157.load_strict_canonical_json, tdp / "missing.json")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(v157.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err.getvalue())["code"], "MISSING_FILE")

            for fn in (v157.PREREG_FILENAME, v157.KERNEL_CU_FILENAME, v157.BENCH_CU_FILENAME, v157.PTXAS_FILENAME, v157.RESULTS_FILENAME):
                tdp.joinpath(fn).write_bytes(TRACK_DIR.joinpath(fn).read_bytes())
            self.assertEqual(v157.verify_on_disk(tdp)["status"], "PASS")

            res_raw = TRACK_DIR.joinpath(v157.RESULTS_FILENAME).read_text(encoding="utf-8")
            dup_raw = "{\n  \"energy_power_status\": \"45.2 W claimed via RAPL\",\n" + res_raw[2:]
            tdp.joinpath(v157.RESULTS_FILENAME).write_text(dup_raw, encoding="utf-8")
            self.assertCode("DUPLICATE_JSON_KEY", v157.verify_on_disk, tdp)

            tdp.joinpath(v157.RESULTS_FILENAME).write_text("{\"x\": NaN}\n", encoding="utf-8")
            self.assertCode("NON_FINITE_JSON", v157.verify_on_disk, tdp)

            tdp.joinpath(v157.RESULTS_FILENAME).write_bytes(TRACK_DIR.joinpath(v157.RESULTS_FILENAME).read_bytes() + b"\n")
            self.assertCode("RAW_JSON_NOT_CANONICAL", v157.verify_on_disk, tdp)

            tdp.joinpath(v157.RESULTS_FILENAME).write_text("{bad", encoding="utf-8")
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(v157.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err2.getvalue())["code"], "READ_OR_PARSE_ERROR")


if __name__ == "__main__":
    unittest.main()
