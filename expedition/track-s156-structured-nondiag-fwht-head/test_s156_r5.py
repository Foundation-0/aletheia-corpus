#!/usr/bin/env python3
"""R5 Causality, Tamper-Refusal, Zero-Float AST, & Energy-Policy Suite for Track S156."""

from __future__ import annotations

import ast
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

import verify_s156_structured_nondiag_fwht as vs


def _resign(doc: dict, key: str) -> dict:
    doc = copy.deepcopy(doc)
    doc[key] = vs.canonical_sha256(doc, exclude_key=key)
    return doc


def _recompute_summary_and_gates(doc: dict, ptx: dict) -> dict:
    doc = copy.deepcopy(doc)
    arms = doc["utf8_bpb_study"]["arms"]
    means = {}
    seeds = {}
    for k, v in arms.items():
        svals = [vs.parse_q(r["eval_bpb_q"]) for r in v["seeds"]]
        m = vs.q_div_int(sum(svals, Fraction(0, 1)), len(svals))
        v["mean_eval_bpb_q"] = vs.format_q(m)
        means[k] = m
        seeds[k] = svals
    m_2b = means["arm2b_scalar2B"]
    m_5 = means["arm5_walsh_conv_2KiB"]
    m_6 = means["arm6_cayley4_fwht_4KiB"]
    m_7 = means["arm7_monarch16_fwht_8KiB"]
    m_8a = means["arm8a_lowrank16_fold256_16KiB"]
    m_8b = means["arm8b_lowrank16_full512_24KiB"]
    m_4 = means["arm4_dense_262KiB"]
    best_arm = "arm7_monarch16_fwht_8KiB" if m_7 <= m_5 else "arm5_walsh_conv_2KiB"
    m_best = m_7 if best_arm == "arm7_monarch16_fwht_8KiB" else m_5
    dense_gap = m_2b - m_4
    best_lift = m_2b - m_best
    a5_lt_2b = all(x < y for x, y in zip(seeds["arm5_walsh_conv_2KiB"], seeds["arm2b_scalar2B"]))
    a7_lt_2b = all(x < y for x, y in zip(seeds["arm7_monarch16_fwht_8KiB"], seeds["arm2b_scalar2B"]))
    a5_le_8a = all(x <= y for x, y in zip(seeds["arm5_walsh_conv_2KiB"], seeds["arm8a_lowrank16_fold256_16KiB"]))
    a7_le_8a = all(x <= y for x, y in zip(seeds["arm7_monarch16_fwht_8KiB"], seeds["arm8a_lowrank16_fold256_16KiB"]))
    a7_le_8b = all(x <= y for x, y in zip(seeds["arm7_monarch16_fwht_8KiB"], seeds["arm8b_lowrank16_full512_24KiB"]))
    doc["bpb_summary"] = {
        "best_structured_arm": best_arm,
        "dense_gap_2b_minus_4_q": vs.format_q(dense_gap),
        "arm5_lift_over_2b_q": vs.format_q(m_2b - m_5),
        "arm6_lift_over_2b_q": vs.format_q(m_2b - m_6),
        "arm7_lift_over_2b_q": vs.format_q(m_2b - m_7),
        "best_lift_over_2b_q": vs.format_q(best_lift),
        "best_gap_closed_fraction_q": vs.format_q(vs.q_div(best_lift, dense_gap)),
        "arm5_minus_arm8a_q": vs.format_q(m_5 - m_8a),
        "arm7_minus_arm8a_q": vs.format_q(m_7 - m_8a),
        "arm7_minus_arm8b_q": vs.format_q(m_7 - m_8b),
        "arm7_minus_arm4_dense_q": vs.format_q(m_7 - m_4),
        "arm5_beats_2b_all_seeds": a5_lt_2b,
        "arm7_beats_2b_all_seeds": a7_lt_2b,
        "arm5_le_8a_all_seeds": a5_le_8a,
        "arm7_le_8a_all_seeds": a7_le_8a,
        "arm7_le_8b_all_seeds": a7_le_8b,
    }
    sil = doc["silicon_sm86_bench"]
    g1 = ((m_2b - m_5 >= Fraction(1, 1)) and a5_lt_2b and (m_5 <= m_8a) and a5_le_8a) or (
        (m_2b - m_7 >= Fraction(1, 1)) and a7_lt_2b and (m_7 <= m_8a) and a7_le_8a
    )
    g2 = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 3
        and vs.parse_q(sil["arm2b_fp64_max_err_q"]) < Fraction(1, 100000)
        and vs.parse_q(sil["arm5_fp64_max_err_q"]) < Fraction(1, 100000)
        and vs.parse_q(sil["arm7_fp64_max_err_q"]) < Fraction(1, 100000)
        and vs.parse_q(sil["arm5_us_per_tok_q"]) <= Fraction(3, 1)
        and vs.parse_q(sil["arm7_us_per_tok_q"]) <= Fraction(3, 1)
    )
    doc["gates"] = {"G1_bpb_gap_and_lowrank_beat": g1, "G2_sm86_zero_spill_latency_parity": g2}
    best_lt_2b = a7_lt_2b if best_arm == "arm7_monarch16_fwht_8KiB" else a5_lt_2b
    if g1 and g2:
        doc["verdict"] = "CONFIRMED"
    elif (g1 and not g2) or (not g1 and g2 and best_lt_2b):
        doc["verdict"] = "PARTIAL"
    else:
        doc["verdict"] = "FALSIFIED"
    return _resign(doc, "result_sha256")


class TestS156R5(unittest.TestCase):
    def assertCode(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(vs.S156VerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_zero_float_and_zero_div_ast_audit(self) -> None:
        src = TRACK_DIR.joinpath("verify_s156_structured_nondiag_fwht.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Div, "ast.Div forbidden")
            if isinstance(node, ast.Constant):
                self.assertIsNot(type(node.value), float, "float literal forbidden")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotEqual(alias.name, "math", "math import forbidden")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", "float builtin forbidden")
        self.assertFalse(vs.contains_any_float({"a": [1, "2/3", {"b": (3, 4)}], "s": frozenset({"ok"})}))
        self.assertTrue(vs.contains_any_float({"a": [1, 1.5]}))
        self.assertTrue(vs.contains_any_float({1.2: "x"}))
        self.assertTrue(vs.contains_any_float({"a": (1.0,)}))

    def test_02_rational_and_reference_energy_policy_guard(self) -> None:
        self.assertEqual(vs.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(vs.parse_q("-5/2"), Fraction(-5, 2))
        self.assertEqual(vs.q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        self.assertCode("ZERO_DIV", vs.q_div, Fraction(1, 2), Fraction(0, 1))
        self.assertCode("BAD_RATIONAL", vs.parse_q, 1)
        self.assertCode("BAD_RATIONAL", vs.parse_q, "2/4")
        self.assertCode("BAD_RATIONAL", vs.parse_q, "1/0")
        self.assertCode("BAD_DIVISOR", vs.q_div_int, Fraction(1, 2), 0)
        self.assertCode("BAD_DIVISOR", vs.q_div_int, Fraction(1, 2), True)
        self.assertCode("BAD_JSON", vs.canonical_json_bytes, {"x": object()})
        self.assertFalse(vs.is_hex64("z" * 64))
        self.assertFalse(vs.is_hex64(123))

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
        )
        good_values = (
            "5 ms", "latency 12", "70 C", "78\u00b0C", "70/78/85 C knees", "5 C deadband",
            "5 deg C deadband", "135/2", "45.0%", "0.5 mm", "ac", "battery", "unknown",
            "temp_c", "gpu_temp_exceeded", "not_on_ac_power", "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "grad_W_q", "stdlib_sha256_chain", "cpu_jiffies_total", "a" * 64, "129,279.00 tok/s",
            "469.41 us/tok", "8.113 MiB", "sm_86", "W10-OBS-61", "wmma", "window 20", "warp 32",
            "16 warps/SM", "h256", "rows 1024", "tdp_like_free_text_no", "W13-OBS-BVDECIDE",
            "J2000 epoch-like", "J2000.0", "worker W10", "2024-W05", "sprint-W12", "node-w10",
            "q4-w3", "W-2", "W12", "kW12", "bench w/ perf counters", "taskset -c 3 w/ 5 reps",
            "12 ms/tok", "sm_clock 2100 MHz", "0.9 V", "1024 MiB/s",
        )
        self.assertEqual(len(bad_values), 61)
        self.assertEqual(len(good_values), 50)
        for bad in bad_values:
            self.assertTrue(vs.is_forbidden_energy_value(bad), f"must reject {bad!r}")
        for good in good_values:
            self.assertFalse(vs.is_forbidden_energy_value(good), f"false positive on {good!r}")

        self.assertFalse(
            vs.has_forbidden_energy_claim(
                {
                    "energy_power_status": vs.ENERGY_POLICY_STATUS,
                    "ok": list(good_values),
                    "t": ("sm_86",),
                    "f": frozenset({"8192 B"}),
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
            {"nested": {"energy_power_status": vs.ENERGY_POLICY_STATUS}},
            {"t": ("45.2 W",)},
            {1: "45.2 W"},
        ):
            self.assertTrue(vs.has_forbidden_energy_claim(bad_obj), f"must reject {bad_obj!r}")

    def test_03_pure_z_and_pure_q_algebraic_oracles(self) -> None:
        fw = vs.verify_fwht_and_monarch_oracle()
        self.assertTrue(fw["h256_involution_verified"])
        self.assertEqual(fw["monarch16_fp16_bytes"], 8192)
        self.assertGreater(fw["monarch16_nondiag_delta_l1"], 0)
        cy = vs.verify_cayley_so4_exact_oracle()
        self.assertTrue(cy["cayley_so4_exact_ortho"])
        self.assertEqual(cy["cayley_so4_det_q"], "1/1")

        self.assertCode("BAD_FWHT_LEN", vs.fwht256_plain_int, [0] * 16)
        self.assertCode("BAD_FWHT_LEN", vs.fwht256_bent4_int, [0] * 16)
        self.assertCode("BAD_MAT4", vs.solve_linear_4x4_q, [], [])
        z = Fraction(0, 1)
        one = Fraction(1, 1)
        zero4 = [[z] * 4 for _ in range(4)]
        eye4 = [[one if r == c else z for c in range(4)] for r in range(4)]
        self.assertCode("BAD_MAT4", vs.solve_linear_4x4_q, eye4, [])
        self.assertCode("SINGULAR_MAT4", vs.solve_linear_4x4_q, zero4, eye4)
        # Exercise row swap pivot path in solve_linear_4x4_q
        perm4 = [eye4[1], eye4[0], eye4[2], eye4[3]]
        self.assertEqual(vs.solve_linear_4x4_q(perm4, eye4), perm4)

        # Negative oracle causality tests
        self.assertCode("ORACLE_H256_INVOL", vs.verify_fwht_and_monarch_oracle, h256_fn=lambda u: [0] * 256)
        self.assertCode("ORACLE_BENT4_PARSEVAL", vs.verify_fwht_and_monarch_oracle, bent4_fn=lambda u: [0] * 256)
        # Zero input -> nondiag_l1 == 0 if h256 returns all zeros on call 1? No, check separate broken h256_fn:
        calls = {"n": 0}
        def _zero_z1_then_pass(u):
            calls["n"] += 1
            if calls["n"] == 1:
                return [0] * 256
            return [256 * (((i * 19 + 3) % 11) - 5) for i in range(256)]
        self.assertCode("ORACLE_MONARCH_NONDIAG", vs.verify_fwht_and_monarch_oracle, h256_fn=_zero_z1_then_pass)

        self.assertCode("ORACLE_CAYLEY_ORTHO", vs.verify_cayley_so4_exact_oracle, solve_fn=lambda l, r: zero4)
        neg_eye = [[-one, z, z, z], [z, one, z, z], [z, z, one, z], [z, z, z, one]]
        self.assertCode("ORACLE_CAYLEY_DET", vs.verify_cayley_so4_exact_oracle, solve_fn=lambda l, r: neg_eye)

    def test_04_live_on_disk_receipts_and_tamper_refusal(self) -> None:
        summary = vs.verify_on_disk(TRACK_DIR)
        self.assertEqual(summary["status"], "PASS")
        self.assertIn(summary["verdict"], ("CONFIRMED", "PARTIAL", "FALSIFIED"))

        ptx = json.loads(TRACK_DIR.joinpath("ptxas_s156_zero_spill_receipt.json").read_text(encoding="utf-8"))
        res = json.loads(TRACK_DIR.joinpath("s156_structured_nondiag_fwht_results.json").read_text(encoding="utf-8"))

        self.assertCode("PTXAS_TYPE", vs.verify_ptxas_receipt, [])
        for code, resign, mut in (
            ("PTXAS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("PTXAS_ENERGY_POLICY", True, lambda d: d.__setitem__("note", "45.2 W")),
            ("PTXAS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 1.5)),
            ("PTXAS_SHA_FORMAT", False, lambda d: d.__setitem__("receipt_sha256", "bad")),
            ("PTXAS_SHA_MISMATCH", False, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_ARCH", True, lambda d: d.__setitem__("arch", "sm_90")),
            ("PTXAS_CU_SHA", True, lambda d: d.__setitem__("cu_sha256", "bad")),
            ("PTXAS_KERNELS", True, lambda d: d.__setitem__("kernels", {})),
            ("PTXAS_REQUIRED_SYMBOLS", True, lambda d: (d["kernels"].pop(vs.ARM7_SYMBOL), d["kernels"].__setitem__("fake", copy.deepcopy(ptx["kernels"][vs.ARM7_SYMBOL])))),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"].__setitem__(vs.ARM7_SYMBOL, [])),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("registers", -1)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("registers", True)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("spill_store_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("stack_bytes", 8)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("spill_load_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("ldl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("stl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vs.ARM7_SYMBOL].__setitem__("registers", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d.__setitem__("nonzero_spill_kernels", 1)),
        ):
            p2 = copy.deepcopy(ptx)
            mut(p2)
            if resign:
                p2 = _resign(p2, "receipt_sha256")
            self.assertCode(code, vs.verify_ptxas_receipt, p2)
        self.assertCode("PTXAS_CU_SHA_DISK", vs.verify_ptxas_receipt, ptx, expected_cu_sha="0" * 64)

        self.assertCode("RESULTS_TYPE", vs.verify_results_receipt, [], ptx)
        for code, resign, mut in (
            ("RESULTS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("mj_per_tok", "1/2")),
            ("RESULTS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 0.5)),
            ("RESULTS_SHA_FORMAT", False, lambda d: d.__setitem__("result_sha256", "bad")),
            ("RESULTS_SHA_MISMATCH", False, lambda d: d.__setitem__("verdict", "FALSIFIED" if d["verdict"] != "FALSIFIED" else "CONFIRMED")),
            ("RESULTS_PREREG_SHA", True, lambda d: d.__setitem__("prereg_sha256", "0" * 64)),
            ("RESULTS_BINDINGS", True, lambda d: d.__setitem__("source_bindings", [])),
            ("RESULTS_CU_BIND", True, lambda d: d["source_bindings"].__setitem__("kernel_cu_sha256", "0" * 64)),
            ("RESULTS_PTX_BIND", True, lambda d: d["source_bindings"].__setitem__("ptxas_receipt_sha256", "0" * 64)),
            ("RESULTS_BENCH_SHA", True, lambda d: d["source_bindings"].__setitem__("bench_cu_sha256", "bad")),
            ("RESULTS_SILICON", True, lambda d: d.__setitem__("silicon_sm86_bench", [])),
            ("RESULTS_SIL_POS", True, lambda d: d["silicon_sm86_bench"].__setitem__("arm7_us_per_tok_q", "0/1")),
            ("RESULTS_SIL_POS", True, lambda d: d["silicon_sm86_bench"].__setitem__("arm7_fp64_max_err_q", "-1/10")),
            ("RESULTS_STUDY", True, lambda d: d.__setitem__("utf8_bpb_study", [])),
            ("RESULTS_H256_ORTHO", True, lambda d: d["utf8_bpb_study"].__setitem__("h256_ortho_fp64_max_err_q", "1/10")),
            ("RESULTS_CAY_ORTHO", True, lambda d: d["utf8_bpb_study"].__setitem__("cayley_so4_ortho_fp64_max_err_q", "1/10")),
            ("RESULTS_ARMS", True, lambda d: d["utf8_bpb_study"].__setitem__("arms", {})),
            ("RESULTS_ARM_TYPE", True, lambda d: d["utf8_bpb_study"]["arms"].__setitem__("arm2b_scalar2B", [])),
            ("RESULTS_ARM_SPEC", True, lambda d: d["utf8_bpb_study"]["arms"]["arm7_monarch16_fwht_8KiB"].__setitem__("head_fp16_bytes", 16384)),
            ("RESULTS_ARM_SEEDS", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_scalar2B"].__setitem__("seeds", [])),
            ("RESULTS_SEED_ROW", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_scalar2B"]["seeds"].__setitem__(0, "bad")),
            ("RESULTS_SEED_BPB_POS", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_scalar2B"]["seeds"][0].__setitem__("eval_bpb_q", "0/1")),
            ("RESULTS_MEAN_MISMATCH", True, lambda d: d["utf8_bpb_study"]["arms"]["arm2b_scalar2B"].__setitem__("mean_eval_bpb_q", "99/1")),
            ("RESULTS_SUMMARY", True, lambda d: d.__setitem__("bpb_summary", [])),
            ("RESULTS_BEST_ARM", True, lambda d: d["bpb_summary"].__setitem__("best_structured_arm", "arm2b_scalar2B")),
            ("RESULTS_GAP_Q", True, lambda d: d["bpb_summary"].__setitem__("dense_gap_2b_minus_4_q", "99/1")),
            ("RESULTS_LIFT5_Q", True, lambda d: d["bpb_summary"].__setitem__("arm5_lift_over_2b_q", "99/1")),
            ("RESULTS_LIFT6_Q", True, lambda d: d["bpb_summary"].__setitem__("arm6_lift_over_2b_q", "99/1")),
            ("RESULTS_LIFT7_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_lift_over_2b_q", "99/1")),
            ("RESULTS_LIFTB_Q", True, lambda d: d["bpb_summary"].__setitem__("best_lift_over_2b_q", "99/1")),
            ("RESULTS_GAPC_Q", True, lambda d: d["bpb_summary"].__setitem__("best_gap_closed_fraction_q", "99/1")),
            ("RESULTS_M58A_Q", True, lambda d: d["bpb_summary"].__setitem__("arm5_minus_arm8a_q", "99/1")),
            ("RESULTS_M78A_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_minus_arm8a_q", "99/1")),
            ("RESULTS_M78B_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_minus_arm8b_q", "99/1")),
            ("RESULTS_M74_Q", True, lambda d: d["bpb_summary"].__setitem__("arm7_minus_arm4_dense_q", "99/1")),
            ("RESULTS_FLAGS_MISMATCH", True, lambda d: d["bpb_summary"].__setitem__("arm7_beats_2b_all_seeds", not d["bpb_summary"]["arm7_beats_2b_all_seeds"])),
            ("RESULTS_GATES_MISMATCH", True, lambda d: d["gates"].__setitem__("G1_bpb_gap_and_lowrank_beat", not d["gates"]["G1_bpb_gap_and_lowrank_beat"])),
            ("RESULTS_VERDICT_MISMATCH", True, lambda d: d.__setitem__("verdict", "FALSIFIED" if d["verdict"] != "FALSIFIED" else "CONFIRMED")),
        ):
            r2 = copy.deepcopy(res)
            mut(r2)
            if resign:
                r2 = _resign(r2, "result_sha256")
            self.assertCode(code, vs.verify_results_receipt, r2, ptx)

        self.assertCode("RESULTS_PREREG_DISK", vs.verify_results_receipt, res, ptx, expected_prereg_sha="0" * 64)
        self.assertCode("RESULTS_BENCH_DISK", vs.verify_results_receipt, res, ptx, expected_bench_cu_sha="0" * 64)

        # Boundary acceptance on ortho bounds (0/1 and 1/10^11) + dense_gap <= 0 rejection
        for fld in ("h256_ortho_fp64_max_err_q", "cayley_so4_ortho_fp64_max_err_q"):
            for val in ("0/1", "1/100000000000"):
                rb = copy.deepcopy(res)
                rb["utf8_bpb_study"][fld] = val
                rb = _resign(rb, "result_sha256")
                self.assertEqual(vs.verify_results_receipt(rb, ptx)["verdict"], res["verdict"])

        r_neg_gap = copy.deepcopy(res)
        for row in r_neg_gap["utf8_bpb_study"]["arms"]["arm4_dense_262KiB"]["seeds"]:
            row["eval_bpb_q"] = "10/1"
        r_neg_gap["utf8_bpb_study"]["arms"]["arm4_dense_262KiB"]["mean_eval_bpb_q"] = "10/1"
        r_neg_gap = _resign(r_neg_gap, "result_sha256")
        self.assertCode("RESULTS_DENSE_GAP", vs.verify_results_receipt, r_neg_gap, ptx)

        # Boundary dense_gap == 0 rejection (kills M086: > 0 -> >= 0)
        r_zero_gap = copy.deepcopy(res)
        r_zero_gap["utf8_bpb_study"]["arms"]["arm4_dense_262KiB"]["seeds"] = copy.deepcopy(
            r_zero_gap["utf8_bpb_study"]["arms"]["arm2b_scalar2B"]["seeds"]
        )
        r_zero_gap["utf8_bpb_study"]["arms"]["arm4_dense_262KiB"]["mean_eval_bpb_q"] = (
            r_zero_gap["utf8_bpb_study"]["arms"]["arm2b_scalar2B"]["mean_eval_bpb_q"]
        )
        r_zero_gap = _resign(r_zero_gap, "result_sha256")
        self.assertCode("RESULTS_DENSE_GAP", vs.verify_results_receipt, r_zero_gap, ptx)

        # Synthetic verdicts exercising ALL G1/G2/verdict branches & BoolOps (CONFIRMED, PARTIAL x2, FALSIFIED x2)
        def _set_arm(doc: dict, arm: str, val_q: str) -> None:
            for row in doc["utf8_bpb_study"]["arms"][arm]["seeds"]:
                row["eval_bpb_q"] = val_q

        # 1. CONFIRMED via arm7 (with boundary us_7 == 3/1 and lift == 1/1)
        rc = copy.deepcopy(res)
        _set_arm(rc, "arm2b_scalar2B", "5/1")
        _set_arm(rc, "arm5_walsh_conv_2KiB", "9/2")
        _set_arm(rc, "arm7_monarch16_fwht_8KiB", "4/1")
        _set_arm(rc, "arm8a_lowrank16_fold256_16KiB", "4/1")
        rc["silicon_sm86_bench"]["arm7_us_per_tok_q"] = "3/1"
        rc = _recompute_summary_and_gates(rc, ptx)
        self.assertEqual(vs.verify_results_receipt(rc, ptx)["verdict"], "CONFIRMED")

        # 2. CONFIRMED via arm5 (when arm5 < arm7)
        rc5 = copy.deepcopy(rc)
        _set_arm(rc5, "arm5_walsh_conv_2KiB", "7/2")
        _set_arm(rc5, "arm7_monarch16_fwht_8KiB", "9/2")
        rc5 = _recompute_summary_and_gates(rc5, ptx)
        self.assertEqual(vs.verify_results_receipt(rc5, ptx)["verdict"], "CONFIRMED")

        # 3. PARTIAL (G1=True, G2=False via latency > 3)
        rp1 = copy.deepcopy(rc)
        rp1["silicon_sm86_bench"]["arm7_us_per_tok_q"] = "4/1"
        rp1 = _recompute_summary_and_gates(rp1, ptx)
        self.assertEqual(vs.verify_results_receipt(rp1, ptx)["verdict"], "PARTIAL")

        # 4. PARTIAL (G1=False, G2=True, best beats arm2b all seeds)
        rp2 = copy.deepcopy(rc)
        _set_arm(rp2, "arm7_monarch16_fwht_8KiB", "9/2")
        rp2 = _recompute_summary_and_gates(rp2, ptx)
        self.assertEqual(vs.verify_results_receipt(rp2, ptx)["verdict"], "PARTIAL")

        # 5. FALSIFIED (G1=False, G2=True, neither beats arm2b)
        rf1 = copy.deepcopy(rc)
        _set_arm(rf1, "arm5_walsh_conv_2KiB", "6/1")
        _set_arm(rf1, "arm7_monarch16_fwht_8KiB", "6/1")
        rf1 = _recompute_summary_and_gates(rf1, ptx)
        self.assertEqual(vs.verify_results_receipt(rf1, ptx)["verdict"], "FALSIFIED")

        # 6. FALSIFIED (G1=False, G2=False via spill)
        ptx_spill = copy.deepcopy(ptx)
        ptx_spill["nonzero_spill_kernels"] = 1
        rf2 = _recompute_summary_and_gates(rp2, ptx_spill)
        self.assertEqual(vs.verify_results_receipt(rf2, ptx_spill)["verdict"], "FALSIFIED")

    def test_05_cli_and_io_error_handling(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(vs.main(["--check", "--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["status"], "PASS")

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            self.assertEqual(vs.main(["--check"]), 0)
        self.assertTrue(buf2.getvalue().startswith("PASS "))

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(vs.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err.getvalue())["code"], "MISSING_FILE")

            for fn in ("PREREG_S156.md", "s156_structured_fwht_heads_sm86.cu", "s156_live_gpu_bench.cu"):
                tdp.joinpath(fn).write_text("x", encoding="utf-8")
            tdp.joinpath("ptxas_s156_zero_spill_receipt.json").write_text("{}", encoding="utf-8")
            self.assertCode("MISSING_RECEIPTS", vs.verify_on_disk, tdp)
            tdp.joinpath("ptxas_s156_zero_spill_receipt.json").unlink()
            tdp.joinpath("s156_structured_nondiag_fwht_results.json").write_text("{}", encoding="utf-8")
            self.assertCode("MISSING_RECEIPTS", vs.verify_on_disk, tdp)

            tdp.joinpath("ptxas_s156_zero_spill_receipt.json").write_text("{bad", encoding="utf-8")
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(vs.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err2.getvalue())["code"], "READ_OR_PARSE_ERROR")


if __name__ == "__main__":
    unittest.main()
