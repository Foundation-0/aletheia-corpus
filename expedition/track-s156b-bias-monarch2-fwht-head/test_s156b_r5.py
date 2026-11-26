#!/usr/bin/env python3
"""Causality, Tamper-Refusal, Pure-Q AST, & Energy-Policy Suite for Track S156b (EXP-Q39b)."""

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

import verify_s156b_bias_monarch2_fwht as vb


def _resign(doc: dict, key: str) -> dict:
    doc = copy.deepcopy(doc)
    doc[key] = vb.canonical_sha256(doc, exclude_key=key)
    return doc


def _recompute(doc: dict, ptx: dict) -> dict:
    doc = copy.deepcopy(doc)
    arms = doc["utf8_bpb_study"]["arms"]
    means = {}
    seeds = {}
    for k, v in arms.items():
        svals = []
        for r in v["seeds"]:
            vf = vb.parse_q(r["eval_bpb_q"])
            r["eval_bpb_bf16_q"] = vb.format_q(vf)
            r["fp16_quant_bpb_diff_q"] = "0/1"
            svals.append(vf)
        m = vb.q_div_int(sum(svals, Fraction(0, 1)), len(svals))
        v["mean_eval_bpb_q"] = vb.format_q(m)
        means[k] = m
        seeds[k] = svals
    ref_2b = vb.parse_q(doc["s156_arm2b_ref_bpb_q"])
    m_2bb = means["arm2b_bias_514B"]
    m_5 = means["arm5_bias_2p5KiB"]
    m_7 = means["arm7_bias_8p5KiB"]
    m_9 = means["arm9_monarch2_bias_16p5KiB"]
    m_8a = means["arm8a_lowrank16_bias_16p9KiB"]
    m_4 = means["arm4_dense_bias_262KiB"]
    best_arm = "arm9_monarch2_bias_16p5KiB" if m_9 < m_7 else "arm7_bias_8p5KiB"
    m_best = m_9 if best_arm == "arm9_monarch2_bias_16p5KiB" else m_7
    dense_gap = ref_2b - m_4
    best_lift_ref = ref_2b - m_best
    a5_lt_8a = all(x < y for x, y in zip(seeds["arm5_bias_2p5KiB"], seeds["arm8a_lowrank16_bias_16p9KiB"]))
    a7_lt_2bb = all(x < y for x, y in zip(seeds["arm7_bias_8p5KiB"], seeds["arm2b_bias_514B"]))
    a9_lt_2bb = all(x < y for x, y in zip(seeds["arm9_monarch2_bias_16p5KiB"], seeds["arm2b_bias_514B"]))
    a7_lt_8a = all(x < y for x, y in zip(seeds["arm7_bias_8p5KiB"], seeds["arm8a_lowrank16_bias_16p9KiB"]))
    a9_lt_8a = all(x < y for x, y in zip(seeds["arm9_monarch2_bias_16p5KiB"], seeds["arm8a_lowrank16_bias_16p9KiB"]))
    doc["bpb_summary"] = {
        "best_structured_arm": best_arm,
        "dense_gap_ref2b_minus_arm4_q": vb.format_q(dense_gap),
        "bias_only_lift_over_ref2b_q": vb.format_q(ref_2b - m_2bb),
        "arm5_lift_over_ref2b_q": vb.format_q(ref_2b - m_5),
        "arm7_lift_over_ref2b_q": vb.format_q(ref_2b - m_7),
        "arm9_lift_over_ref2b_q": vb.format_q(ref_2b - m_9),
        "best_lift_over_ref2b_q": vb.format_q(best_lift_ref),
        "best_gap_closed_fraction_q": vb.format_q(vb.q_div(best_lift_ref, dense_gap)),
        "arm5_lift_over_2b_bias_q": vb.format_q(m_2bb - m_5),
        "arm7_lift_over_2b_bias_q": vb.format_q(m_2bb - m_7),
        "arm9_lift_over_2b_bias_q": vb.format_q(m_2bb - m_9),
        "arm5_minus_arm8a_q": vb.format_q(m_5 - m_8a),
        "arm7_minus_arm8a_q": vb.format_q(m_7 - m_8a),
        "arm9_minus_arm8a_q": vb.format_q(m_9 - m_8a),
        "best_minus_arm4_dense_q": vb.format_q(m_best - m_4),
        "arm5_lt_8a_all_seeds": a5_lt_8a,
        "arm7_lt_2b_bias_all_seeds": a7_lt_2bb,
        "arm9_lt_2b_bias_all_seeds": a9_lt_2bb,
        "arm7_lt_8a_all_seeds": a7_lt_8a,
        "arm9_lt_8a_all_seeds": a9_lt_8a,
    }
    sil = doc["silicon_sm86_bench"]
    g1 = ((ref_2b - m_7 >= Fraction(6, 5)) and (m_2bb - m_7 >= Fraction(2, 5)) and a7_lt_2bb and (m_7 < m_8a) and a7_lt_8a) or (
        (ref_2b - m_9 >= Fraction(6, 5)) and (m_2bb - m_9 >= Fraction(2, 5)) and a9_lt_2bb and (m_9 < m_8a) and a9_lt_8a
    )
    win_us = vb.parse_q(sil["arm9_monarch2_bias_us_per_tok_q"] if best_arm == "arm9_monarch2_bias_16p5KiB" else sil["arm7_bias_us_per_tok_q"])
    g2 = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 4
        and vb.parse_q(sil["arm2b_bias_fp64_max_err_q"]) < Fraction(1, 100000)
        and vb.parse_q(sil["arm5_bias_fp64_max_err_q"]) < Fraction(1, 100000)
        and vb.parse_q(sil["arm7_bias_fp64_max_err_q"]) < Fraction(1, 100000)
        and vb.parse_q(sil["arm9_monarch2_bias_fp64_max_err_q"]) < Fraction(1, 100000)
        and win_us <= Fraction(3, 1)
    )
    doc["gates"] = {"G1_bpb_bias_and_lowrank_beat": g1, "G2_sm86_zero_spill_latency_parity": g2}
    best_lt_2bb = a9_lt_2bb if best_arm == "arm9_monarch2_bias_16p5KiB" else a7_lt_2bb
    if g1 and g2:
        doc["verdict"] = "CONFIRMED"
    elif (g1 and not g2) or (not g1 and g2 and best_lt_2bb):
        doc["verdict"] = "PARTIAL"
    else:
        doc["verdict"] = "FALSIFIED"
    return _resign(doc, "result_sha256")


class TestS156bR5(unittest.TestCase):
    def assertCode(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(vb.S156bVerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_hardened_pure_q_ast_audit_and_negatives(self) -> None:
        src = TRACK_DIR.joinpath("verify_s156b_bias_monarch2_fwht.py").read_text(encoding="utf-8")
        vb.verify_pure_q_ast(src)
        vb.verify_pure_q_ast("x = getattr(obj, 'ok')\n")
        for code, bad_code in (
            ("AST_DIV_FORBIDDEN", "x = 1 / 2\n"),
            ("AST_POW_FORBIDDEN", "x = 2 ** -1\n"),
            ("AST_FLOAT_LITERAL", "x = 1.5\n"),
            ("AST_FLOAT_LITERAL", "x = 1j\n"),
            ("AST_FORBIDDEN_IMPORT", "import math\n"),
            ("AST_FORBIDDEN_IMPORT", "from math import sqrt\n"),
            ("AST_FORBIDDEN_NAME", "x = float(1)\n"),
            ("AST_FORBIDDEN_NAME", "x = pow(2, -1)\n"),
            ("AST_FORBIDDEN_ATTR", "x = Fraction.from_float(1)\n"),
            ("AST_FRACTION_ARGS", "x = Fraction(1)\n"),
            ("AST_FRACTION_STR", "x = Fraction('1', 2)\n"),
            ("AST_GETATTR_ESCAPE", "x = getattr(obj, 'float')\n"),
        ):
            self.assertCode(code, vb.verify_pure_q_ast, bad_code)
        self.assertFalse(vb.contains_any_float({"a": [1, "2/3", {"b": (3, 4)}], "s": frozenset({"ok"})}))
        self.assertTrue(vb.contains_any_float({"a": [1, 1.5]}))
        self.assertTrue(vb.contains_any_float({1.2: "x"}))
        self.assertTrue(vb.contains_any_float({"a": (1.0,)}))

    def test_02_rational_and_extended_energy_policy_guard(self) -> None:
        self.assertEqual(vb.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(vb.q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        self.assertCode("ZERO_DIV", vb.q_div, Fraction(1, 2), Fraction(0, 1))
        self.assertCode("BAD_RATIONAL", vb.parse_q, 1)
        self.assertCode("BAD_RATIONAL", vb.parse_q, "2/4")
        self.assertCode("BAD_DIVISOR", vb.q_div_int, Fraction(1, 2), 0)
        self.assertCode("BAD_DIVISOR", vb.q_div_int, Fraction(1, 2), True)
        self.assertCode("BAD_JSON", vb.canonical_json_bytes, {"x": object()})
        self.assertFalse(vb.is_hex64("z" * 64))
        self.assertFalse(vb.is_hex64(123))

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
        for bad in bad_values:
            self.assertTrue(vb.is_forbidden_energy_value(bad), f"must reject {bad!r}")
        for good in good_values:
            self.assertFalse(vb.is_forbidden_energy_value(good), f"FP on {good!r}")
        self.assertFalse(vb.has_forbidden_energy_claim({"energy_power_status": vb.ENERGY_POLICY_STATUS, "ok": list(good_values), "t": ("sm_86",), "f": frozenset({"16896 B"}), 1: "clean"}))
        for bad_obj in ({"mJ_per_tok": 1}, {"avgPower": 45}, {"po\u0301wer": 45}, {"rapl": "ok"}, {"nvml": "ok"}, {"pwr": 1}, {"nested": {"energy_power_status": vb.ENERGY_POLICY_STATUS}}, {"t": ("45.2 W",)}, {1: "45.2 W"}):
            self.assertTrue(vb.has_forbidden_energy_claim(bad_obj), f"must reject {bad_obj!r}")

    def test_03_pure_z_monarch2_and_fwht_oracles(self) -> None:
        mo = vb.verify_monarch2_and_fwht_oracle()
        self.assertEqual(mo["monarch2_full_reach_count"], 256)
        self.assertEqual(mo["monarch2_bias_fp16_bytes"], 16896)
        self.assertCode("BAD_FWHT_LEN", vb.fwht256_plain_int, [0] * 16)
        self.assertCode("BAD_FWHT_LEN", vb.fwht256_bent4_int, [0] * 16)
        self.assertCode("BAD_MONARCH_LEN", vb.monarch2_all_ones_reach_int, [0] * 16)
        self.assertCode("ORACLE_H256_INVOL", vb.verify_monarch2_and_fwht_oracle, h256_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_BENT4_PARSEVAL", vb.verify_monarch2_and_fwht_oracle, bent4_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_MONARCH2_CONNECT", vb.verify_monarch2_and_fwht_oracle, mon2_fn=lambda u: [0] * 256)

    def test_04_live_on_disk_receipts_and_tamper_refusal(self) -> None:
        summary = vb.verify_on_disk(TRACK_DIR)
        self.assertEqual(summary["status"], "PASS")
        self.assertIn(summary["verdict"], ("CONFIRMED", "PARTIAL", "FALSIFIED"))

        ptx = vb.load_strict_canonical_json(TRACK_DIR.joinpath("ptxas_s156b_zero_spill_receipt.json"))
        res = vb.load_strict_canonical_json(TRACK_DIR.joinpath("s156b_bias_monarch2_fwht_results.json"))

        self.assertCode("PTXAS_TYPE", vb.verify_ptxas_receipt, [])
        for code, resign, mut in (
            ("PTXAS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("note", "45.2 W")),
            ("PTXAS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 1.5)),
            ("PTXAS_KEYS", True, lambda d: d.__setitem__("bogus", 1)),
            ("PTXAS_SHA_FORMAT", False, lambda d: d.__setitem__("receipt_sha256", "bad")),
            ("PTXAS_SHA_MISMATCH", False, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_ARCH", True, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_FLAGS", True, lambda d: d.__setitem__("compile_flags", "-O0")),
            ("PTXAS_CU_SHA", True, lambda d: d.__setitem__("cu_sha256", "bad")),
            ("PTXAS_KERNELS", True, lambda d: d.__setitem__("kernels", {})),
            ("PTXAS_REQUIRED_SYMBOLS", True, lambda d: (d["kernels"].pop(vb.ARM9_MON2_SYM), d["kernels"].__setitem__("fake", copy.deepcopy(ptx["kernels"][vb.ARM9_MON2_SYM])))),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"].__setitem__(vb.ARM9_MON2_SYM, [])),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("registers", -1)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("registers", True)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("registers", 99)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("spill_store_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("stack_bytes", 8)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("spill_load_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("ldl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("stl_insns", 1)),
            ("PTXAS_KERNEL_SPEC", True, lambda d: d["kernels"][vb.ARM9_MON2_SYM].__setitem__("registers", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d.__setitem__("nonzero_spill_kernels", 1)),
        ):
            p2 = copy.deepcopy(ptx)
            mut(p2)
            if resign:
                p2 = _resign(p2, "receipt_sha256")
            self.assertCode(code, vb.verify_ptxas_receipt, p2)
        self.assertCode("PTXAS_CU_SHA_DISK", vb.verify_ptxas_receipt, ptx, expected_cu_sha="0" * 64)

        self.assertCode("RESULTS_TYPE", vb.verify_results_receipt, [], ptx)
        for code, resign, mut in (
            ("RESULTS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("mj_per_tok", "1/2")),
            ("RESULTS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 0.5)),
            ("RESULTS_KEYS", True, lambda d: d.__setitem__("bogus", 1)),
            ("RESULTS_SHA_FORMAT", False, lambda d: d.__setitem__("result_sha256", "bad")),
            ("RESULTS_SHA_MISMATCH", False, lambda d: d.__setitem__("verdict", "FALSIFIED" if d["verdict"] != "FALSIFIED" else "CONFIRMED")),
            ("RESULTS_PREREG_SHA", True, lambda d: d.__setitem__("prereg_sha256", "0" * 64)),
            ("RESULTS_REF2B", True, lambda d: d.__setitem__("s156_arm2b_ref_bpb_q", "5/1")),
            ("RESULTS_HARDWARE", True, lambda d: d.__setitem__("hardware", [])),
            ("RESULTS_BINDINGS", True, lambda d: d.__setitem__("source_bindings", [])),
            ("RESULTS_CU_BIND", True, lambda d: d["source_bindings"].__setitem__("kernel_cu_sha256", "0" * 64)),
            ("RESULTS_PTX_BIND", True, lambda d: d["source_bindings"].__setitem__("ptxas_receipt_sha256", "0" * 64)),
            ("RESULTS_BENCH_SHA", True, lambda d: d["source_bindings"].__setitem__("bench_cu_sha256", "bad")),
            ("RESULTS_SILICON", True, lambda d: d.__setitem__("silicon_sm86_bench", [])),
            ("RESULTS_SIL_POS", True, lambda d: d["silicon_sm86_bench"].__setitem__("arm9_monarch2_bias_us_per_tok_q", "0/1")),
            ("RESULTS_SIL_POS", True, lambda d: d["silicon_sm86_bench"].__setitem__("arm9_monarch2_bias_fp64_max_err_q", "-1/10")),
            ("RESULTS_STUDY", True, lambda d: d.__setitem__("utf8_bpb_study", [])),
            ("RESULTS_H256_ORTHO", True, lambda d: d["utf8_bpb_study"].__setitem__("h256_ortho_fp64_max_err_q", "1/10")),
            ("RESULTS_ARMS", True, lambda d: d["utf8_bpb_study"].__setitem__("arms", {})),
            ("RESULTS_ARM_TYPE", True, lambda d: d["utf8_bpb_study"]["arms"].__setitem__("arm2b_bias_514B", [])),
            ("RESULTS_ARM_SPEC", True, lambda d: d["utf8_bpb_study"]["arms"]["arm9_monarch2_bias_16p5KiB"].__setitem__("head_fp16_bytes", 1024)),
            ("RESULTS_ARM_SEEDS", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_bias_514B"].__setitem__("seeds", [])),
            ("RESULTS_SEED_ROW", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_bias_514B"]["seeds"].__setitem__(0, "bad")),
            ("RESULTS_SEED_BPB_POS", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_bias_514B"]["seeds"][0].__setitem__("eval_bpb_q", "0/1")),
            ("RESULTS_SEED_QDIFF", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_bias_514B"]["seeds"][0].__setitem__("fp16_quant_bpb_diff_q", "99/1")),
            ("RESULTS_MEAN_MISMATCH", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_bias_514B"].__setitem__("mean_eval_bpb_q", "99/1")),
            ("RESULTS_SUMMARY", True, lambda d: d.__setitem__("bpb_summary", [])),
            ("RESULTS_BEST_ARM", True, lambda d: d["bpb_summary"].__setitem__("best_structured_arm", "arm2b_bias_514B")),
            ("RESULTS_GAP_Q", True, lambda d: d["bpb_summary"].__setitem__("dense_gap_ref2b_minus_arm4_q", "99/1")),
            ("RESULTS_BLIFT_Q", True, lambda d: d["bpb_summary"].__setitem__("bias_only_lift_over_ref2b_q", "99/1")),
            ("RESULTS_L5R_Q", True, lambda d: d["bpb_summary"].__setitem__("arm5_lift_over_ref2b_q", "99/1")),
            ("RESULTS_L7R_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_lift_over_ref2b_q", "99/1")),
            ("RESULTS_L9R_Q", True, lambda d: d["bpb_summary"].__setitem__("arm9_lift_over_ref2b_q", "99/1")),
            ("RESULTS_LBR_Q", True, lambda d: d["bpb_summary"].__setitem__("best_lift_over_ref2b_q", "99/1")),
            ("RESULTS_GAPC_Q", True, lambda d: d["bpb_summary"].__setitem__("best_gap_closed_fraction_q", "99/1")),
            ("RESULTS_L5B_Q", True, lambda d: d["bpb_summary"].__setitem__("arm5_lift_over_2b_bias_q", "99/1")),
            ("RESULTS_L7B_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_lift_over_2b_bias_q", "99/1")),
            ("RESULTS_L9B_Q", True, lambda d: d["bpb_summary"].__setitem__("arm9_lift_over_2b_bias_q", "99/1")),
            ("RESULTS_M58A_Q", True, lambda d: d["bpb_summary"].__setitem__("arm5_minus_arm8a_q", "99/1")),
            ("RESULTS_M78A_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_minus_arm8a_q", "99/1")),
            ("RESULTS_M98A_Q", True, lambda d: d["bpb_summary"].__setitem__("arm9_minus_arm8a_q", "99/1")),
            ("RESULTS_MB4_Q", True, lambda d: d["bpb_summary"].__setitem__("best_minus_arm4_dense_q", "99/1")),
            ("RESULTS_FLAGS_MISMATCH", True, lambda d: d["bpb_summary"].__setitem__("arm9_lt_8a_all_seeds", not d["bpb_summary"]["arm9_lt_8a_all_seeds"])),
            ("RESULTS_GATES_MISMATCH", True, lambda d: d["gates"].__setitem__("G1_bpb_bias_and_lowrank_beat", not d["gates"]["G1_bpb_bias_and_lowrank_beat"])),
            ("RESULTS_VERDICT_MISMATCH", True, lambda d: d.__setitem__("verdict", "FALSIFIED" if d["verdict"] != "FALSIFIED" else "CONFIRMED")),
        ):
            r2 = copy.deepcopy(res)
            mut(r2)
            if resign:
                r2 = _resign(r2, "result_sha256")
            self.assertCode(code, vb.verify_results_receipt, r2, ptx)

        self.assertCode("RESULTS_PREREG_DISK", vb.verify_results_receipt, res, ptx, expected_prereg_sha="0" * 64)
        self.assertCode("RESULTS_BENCH_DISK", vb.verify_results_receipt, res, ptx, expected_bench_cu_sha="0" * 64)

        for val in ("0/1", "1/100000000000"):
            rb = copy.deepcopy(res)
            rb["utf8_bpb_study"]["h256_ortho_fp64_max_err_q"] = val
            rb = _resign(rb, "result_sha256")
            self.assertEqual(vb.verify_results_receipt(rb, ptx)["verdict"], res["verdict"])

        for bad_arm4 in ("10/1", vb.EXPECTED_S156_ARM2B_REF_Q):
            rz = copy.deepcopy(res)
            for row in rz["utf8_bpb_study"]["arms"]["arm4_dense_bias_262KiB"]["seeds"]:
                row["eval_bpb_q"] = bad_arm4
                row["eval_bpb_bf16_q"] = bad_arm4
                row["fp16_quant_bpb_diff_q"] = "0/1"
            rz["utf8_bpb_study"]["arms"]["arm4_dense_bias_262KiB"]["mean_eval_bpb_q"] = bad_arm4
            rz = _resign(rz, "result_sha256")
            self.assertCode("RESULTS_DENSE_GAP", vb.verify_results_receipt, rz, ptx)

        def _set_arm(doc: dict, arm: str, val_q: str) -> None:
            for row in doc["utf8_bpb_study"]["arms"][arm]["seeds"]:
                row["eval_bpb_q"] = val_q

        rc9 = copy.deepcopy(res)
        _set_arm(rc9, "arm2b_bias_514B", "9/2")
        _set_arm(rc9, "arm7_bias_8p5KiB", "21/5")
        _set_arm(rc9, "arm9_monarch2_bias_16p5KiB", "4/1")
        _set_arm(rc9, "arm8a_lowrank16_bias_16p9KiB", "21/5")
        rc9["silicon_sm86_bench"]["arm9_monarch2_bias_us_per_tok_q"] = "3/1"
        rc9 = _recompute(rc9, ptx)
        self.assertEqual(vb.verify_results_receipt(rc9, ptx)["verdict"], "CONFIRMED")

        rc7 = copy.deepcopy(rc9)
        _set_arm(rc7, "arm7_bias_8p5KiB", "19/5")
        _set_arm(rc7, "arm9_monarch2_bias_16p5KiB", "21/5")
        rc7["silicon_sm86_bench"]["arm7_bias_us_per_tok_q"] = "3/1"
        rc7 = _recompute(rc7, ptx)
        self.assertEqual(vb.verify_results_receipt(rc7, ptx)["verdict"], "CONFIRMED")

        rp1 = copy.deepcopy(rc9)
        rp1["silicon_sm86_bench"]["arm9_monarch2_bias_us_per_tok_q"] = "4/1"
        rp1 = _recompute(rp1, ptx)
        self.assertEqual(vb.verify_results_receipt(rp1, ptx)["verdict"], "PARTIAL")

        rp2 = copy.deepcopy(rc9)
        _set_arm(rp2, "arm9_monarch2_bias_16p5KiB", "22/5")
        _set_arm(rp2, "arm7_bias_8p5KiB", "22/5")
        rp2 = _recompute(rp2, ptx)
        self.assertEqual(vb.verify_results_receipt(rp2, ptx)["verdict"], "PARTIAL")

        rf1 = copy.deepcopy(rc9)
        _set_arm(rf1, "arm7_bias_8p5KiB", "5/1")
        _set_arm(rf1, "arm9_monarch2_bias_16p5KiB", "5/1")
        rf1 = _recompute(rf1, ptx)
        self.assertEqual(vb.verify_results_receipt(rf1, ptx)["verdict"], "FALSIFIED")

        ptx_sp = copy.deepcopy(ptx)
        ptx_sp["nonzero_spill_kernels"] = 1
        rf2 = _recompute(rp2, ptx_sp)
        self.assertEqual(vb.verify_results_receipt(rf2, ptx_sp)["verdict"], "FALSIFIED")

    def test_05_cli_and_raw_byte_tamper_handling(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(vb.main(["--check", "--json"]), 0)
        self.assertEqual(json.loads(buf.getvalue())["status"], "PASS")

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            self.assertEqual(vb.main(["--check"]), 0)
        self.assertTrue(buf2.getvalue().startswith("PASS "))

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            self.assertCode("MISSING_FILE", vb.load_strict_canonical_json, tdp / "missing.json")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(vb.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err.getvalue())["code"], "MISSING_FILE")

            for fn in (
                "PREREG_S156B.md", "s156b_bias_monarch2_heads_sm86.cu", "s156b_live_gpu_bench.cu",
                "ptxas_s156b_zero_spill_receipt.json", "s156b_bias_monarch2_fwht_results.json",
            ):
                tdp.joinpath(fn).write_bytes(TRACK_DIR.joinpath(fn).read_bytes())
            self.assertEqual(vb.verify_on_disk(tdp)["status"], "PASS")

            raw_res = TRACK_DIR.joinpath("s156b_bias_monarch2_fwht_results.json").read_text(encoding="utf-8")
            tdp.joinpath("s156b_bias_monarch2_fwht_results.json").write_text(
                "{\n  \"energy_power_status\": \"45.2 W\",\n" + raw_res[2:], encoding="utf-8"
            )
            self.assertCode("DUPLICATE_JSON_KEY", vb.verify_on_disk, tdp)

            tdp.joinpath("s156b_bias_monarch2_fwht_results.json").write_text("{\"x\": NaN}\n", encoding="utf-8")
            self.assertCode("NON_FINITE_JSON", vb.verify_on_disk, tdp)

            tdp.joinpath("s156b_bias_monarch2_fwht_results.json").write_bytes(
                TRACK_DIR.joinpath("s156b_bias_monarch2_fwht_results.json").read_bytes() + b"\n"
            )
            self.assertCode("RAW_JSON_NOT_CANONICAL", vb.verify_on_disk, tdp)

            tdp.joinpath("s156b_bias_monarch2_fwht_results.json").write_text("{bad", encoding="utf-8")
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(vb.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err2.getvalue())["code"], "READ_OR_PARSE_ERROR")


if __name__ == "__main__":
    unittest.main()
