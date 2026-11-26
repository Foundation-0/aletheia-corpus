#!/usr/bin/env python3
"""R5 Causality, Tamper-Refusal, Zero-Float AST, & Energy-Policy Suite for Track S117 H19d."""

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

import verify_s117_h19d_fold_smem_canary as vh


def _resign(doc: dict, key: str) -> dict:
    doc = copy.deepcopy(doc)
    doc[key] = vh.canonical_sha256(doc, exclude_key=key)
    return doc


class TestS117H19dR5(unittest.TestCase):
    def assertCode(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(vh.H19dVerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_01_zero_float_and_zero_div_ast_audit(self) -> None:
        src = (TRACK_DIR.joinpath("verify_s117_h19d_fold_smem_canary.py")).read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Div, "ast.Div forbidden in pure-Q verifier")
            if isinstance(node, ast.Constant):
                self.assertIsNot(type(node.value), float, "float literal forbidden")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotEqual(alias.name, "math", "math import forbidden")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", "float builtin reference check")
        # Also verify contains_any_float helper
        self.assertFalse(vh.contains_any_float({"a": [1, "2/3", {"b": (3, 4)}], "s": frozenset({"ok"})}))
        self.assertTrue(vh.contains_any_float({"a": [1, 1.5]}))
        self.assertTrue(vh.contains_any_float({1.2: "x"}))
        self.assertTrue(vh.contains_any_float({"a": (1.0,)}))

    def test_02_rational_and_energy_policy_guard(self) -> None:
        self.assertEqual(vh.parse_q("3/4"), Fraction(3, 4))
        self.assertEqual(vh.parse_q("-5/2"), Fraction(-5, 2))
        self.assertEqual(vh.parse_q("0/1"), Fraction(0, 1))
        self.assertCode("BAD_RATIONAL", vh.parse_q, 1)
        self.assertCode("BAD_RATIONAL", vh.parse_q, "2/4")
        self.assertCode("BAD_RATIONAL", vh.parse_q, "1/0")
        self.assertCode("BAD_DIVISOR", vh.q_div_int, Fraction(1, 2), 0)
        self.assertCode("BAD_DIVISOR", vh.q_div_int, Fraction(1, 2), True)
        self.assertCode("BAD_JSON", vh.canonical_json_bytes, {"x": object()})
        self.assertFalse(vh.is_hex64("z" * 64))
        self.assertFalse(vh.is_hex64(123))

        self.assertFalse(
            vh.has_forbidden_energy_claim(
                {
                    "energy_power_status": vh.ENERGY_POLICY_STATUS,
                    "ok": ["5 ms", "78\u00b0C", "5 \u03bcs", "W10-OBS-61", "J2000.0", "bench w/ perf counters"],
                    "t": ("sm_86",),
                    "f": frozenset({"1024 B"}),
                    1: "clean",
                }
            )
        )
        for bad in (
            {"mJ_per_tok": 1},
            {"avgPower": 45},
            {"po\u0301wer": 45},
            {"\u0435nergy": 1},
            {"max_45w": 1},
            {"pwr": 1},
            {"nested": {"energy_power_status": vh.ENERGY_POLICY_STATUS}},
            {"note": "45.2 W."},
            {"note": "45.2W!"},
            {"note": "W?"},
            {"note": "45.2\u00d7W"},
            {"note": "5 kilo watts"},
            {"note": "5\u2013W"},
            {"note": "12\u00b7W"},
            {"note": "joules per token"},
            {"note": "15 TDP"},
            {"note": "cap_45_w"},
            {"note": "5 \u051d"},
            {"note": "45.2 \u03c9"},
            {"t": ("45.2 W",)},
            {1: "45.2 W"},
        ):
            self.assertTrue(vh.has_forbidden_energy_claim(bad), f"must reject {bad!r}")

    def test_03_pure_z_secded_smem_packer_and_fwht_oracles(self) -> None:
        sec_o = vh.verify_secded_and_smem_packer_oracle()
        self.assertEqual(sec_o["sec_healed"], 16)
        self.assertEqual(sec_o["ded_caught"], 120)
        fw_o = vh.verify_fwht256_fold_oracle()
        self.assertEqual(fw_o["prefix_upper_half_delta_l1"], 0)
        self.assertGreater(fw_o["fold1k_upper_half_delta_l1"], 0)
        self.assertEqual(fw_o["fold1k_fp16_bytes"], 1024)

        self.assertCode("BAD_DATA11", vh.a16_encode_u16, -1)
        self.assertCode("BAD_DATA11", vh.a16_encode_u16, 2048)
        self.assertCode("BAD_DATA11", vh.a16_encode_u16, True)
        self.assertCode("BAD_W16", vh.a16_syndrome_u5, -1)
        self.assertCode("BAD_W16", vh.a16_syndrome_u5, 65536)
        self.assertCode("BAD_PACK_ARGS", vh.pack_sec_ded_fail_closed_int, -1, 0, 0)
        self.assertCode("BAD_PACK_ARGS", vh.pack_sec_ded_fail_closed_int, 0, -1, 0)
        self.assertCode("BAD_PACK_ARGS", vh.pack_sec_ded_fail_closed_int, 0, 0, -1)
        self.assertCode("BAD_PACK_ARGS", vh.pack_sec_ded_fail_closed_int, 0, 0, 0x100000000)
        self.assertCode("BAD_PACK_ARGS", vh.pack_sec_ded_fail_closed_int, True, 0, 0)
        # Boundary non-overflow vs overflow
        pk_max, dg_max = vh.pack_sec_ded_fail_closed_int(0xFFFF, 0xFFFF, 0x10)
        self.assertEqual(pk_max, 0xFFFFFFFF)
        self.assertEqual(dg_max, 0x10)
        pk_ovf_both, dg_ovf_both = vh.pack_sec_ded_fail_closed_int(70000, 5, 0x10)
        self.assertEqual(pk_ovf_both, (5 << 16) | 0xFFFF)
        self.assertEqual(dg_ovf_both, 0x80000010)
        self.assertCode("BAD_FWHT_LEN", vh.fwht256_bent4_int, [0] * 16)

        # Negative causality tests on pure-Z oracle invariants (kills all oracle guard & BoolOp mutants)
        cw_ref = vh.a16_encode_u16(0x5A3)
        self.assertCode("ORACLE_CLEAN_SYND", vh.verify_secded_and_smem_packer_oracle, syndrome_fn=lambda w: 1)
        self.assertCode(
            "ORACLE_SEC_PARITY",
            vh.verify_secded_and_smem_packer_oracle,
            syndrome_fn=lambda w: 0 if w == cw_ref else 2,
        )
        self.assertCode(
            "ORACLE_SEC_HEAL",
            vh.verify_secded_and_smem_packer_oracle,
            syndrome_fn=lambda w: 0 if w == cw_ref else (3 if w == (cw_ref ^ 1) else vh.a16_syndrome_u5(w)),
        )
        self.assertCode(
            "ORACLE_DED_DETECT",
            vh.verify_secded_and_smem_packer_oracle,
            syndrome_fn=lambda w: 0 if w == (cw_ref ^ 3) else vh.a16_syndrome_u5(w),
        )
        self.assertCode(
            "ORACLE_DED_DETECT",
            vh.verify_secded_and_smem_packer_oracle,
            syndrome_fn=lambda w: 1 if w == (cw_ref ^ 3) else vh.a16_syndrome_u5(w),
        )
        self.assertCode(
            "ORACLE_PACK_CLEAN",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (1, 0) if s == 0 and d == 0 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode(
            "ORACLE_PACK_CLEAN",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (0, 1) if s == 0 and d == 0 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode(
            "ORACLE_PACK_OVF_SEC",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (0, 0x80000015) if s == 70000 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode(
            "ORACLE_PACK_OVF_SEC",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (((1 << 16) | 0xFFFF), 0) if s == 70000 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode(
            "ORACLE_PACK_OVF_DED",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (0, 0x80000022) if d == 70000 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode(
            "ORACLE_PACK_OVF_DED",
            vh.verify_secded_and_smem_packer_oracle,
            pack_fn=lambda s, d, g: (((0xFFFF << 16) | 12), 0) if d == 70000 else vh.pack_sec_ded_fail_closed_int(s, d, g),
        )
        self.assertCode("ORACLE_PARSEVAL_FAIL", vh.verify_fwht256_fold_oracle, fwht_fn=lambda u: [0] * 256)
        call_n = {"n": 0}
        def _bad_prefix_fwht(u):
            call_n["n"] += 1
            out = vh.fwht256_bent4_int(u)
            if call_n["n"] == 3:
                return [x + 1 for x in out]
            return out
        self.assertCode("ORACLE_UPPER_ROUTING", vh.verify_fwht256_fold_oracle, fwht_fn=_bad_prefix_fwht)
        call_m = {"n": 0}
        def _bad_fold_fwht(u):
            call_m["n"] += 1
            if call_m["n"] == 4:
                return _bad_fold_fwht.first
            out = vh.fwht256_bent4_int(u)
            if call_m["n"] == 1:
                _bad_fold_fwht.first = out
            return out
        self.assertCode("ORACLE_UPPER_ROUTING", vh.verify_fwht256_fold_oracle, fwht_fn=_bad_fold_fwht)

    def test_04_live_on_disk_receipts_and_tamper_refusal(self) -> None:
        summary = vh.verify_on_disk(TRACK_DIR)
        self.assertEqual(summary["status"], "PASS")
        self.assertIn(summary["verdict"], ("CONFIRMED", "PARTIAL", "FALSIFIED"))

        ptx = json.loads(TRACK_DIR.joinpath("ptxas_s117_h19d_zero_spill_receipt.json").read_text(encoding="utf-8"))
        res = json.loads(TRACK_DIR.joinpath("s117_h19d_fold_and_smem_canary_results.json").read_text(encoding="utf-8"))

        # PTXAS tamper plants
        self.assertCode("PTXAS_TYPE", vh.verify_ptxas_receipt, [])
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
            ("PTXAS_REQUIRED_SYMBOLS", True, lambda d: (d["kernels"].pop(vh.FOLDED_HEAD_SYMBOL), d["kernels"].__setitem__("fake", copy.deepcopy(ptx["kernels"][vh.FOLDED_HEAD_SYMBOL])))),
            ("PTXAS_KSTAT", True, lambda d: d["kernels"].__setitem__(vh.FOLDED_HEAD_SYMBOL, [])),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("registers", -1)),
            ("PTXAS_FIELD_TYPE", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("registers", True)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("spill_store_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("stack_bytes", 8)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("spill_load_bytes", 4)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("ldl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("stl_insns", 1)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d["kernels"][vh.FOLDED_HEAD_SYMBOL].__setitem__("registers", 0)),
            ("PTXAS_SPILL_FAIL", True, lambda d: d.__setitem__("nonzero_spill_kernels", 1)),
            ("PTXAS_SMEM_CANARY_SASS", True, lambda d: d["kernels"][vh.FOLDED_CELL_SYMBOL].__setitem__("red_sys_insns", 2)),
            ("PTXAS_SMEM_CANARY_SASS", True, lambda d: d["kernels"][vh.FOLDED_CELL_SYMBOL].__setitem__("atoms_smem_insns", 1)),
        ):
            p2 = copy.deepcopy(ptx)
            mut(p2)
            if resign:
                p2 = _resign(p2, "receipt_sha256")
            self.assertCode(code, vh.verify_ptxas_receipt, p2)
        self.assertCode("PTXAS_CU_SHA_DISK", vh.verify_ptxas_receipt, ptx, expected_cu_sha="0" * 64)

        # Results tamper plants
        self.assertCode("RESULTS_TYPE", vh.verify_results_receipt, [], ptx)
        for code, resign, mut in (
            ("RESULTS_SCHEMA", False, lambda d: d.__setitem__("schema", "bad")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("energy_power_status", "BAD")),
            ("RESULTS_ENERGY_POLICY", True, lambda d: d.__setitem__("mj_per_tok", "1/2")),
            ("RESULTS_FLOAT_FORBIDDEN", True, lambda d: d.__setitem__("x", 0.5)),
            ("RESULTS_SHA_FORMAT", False, lambda d: d.__setitem__("result_sha256", "bad")),
            ("RESULTS_SHA_MISMATCH", False, lambda d: d.__setitem__("verdict", "FALSIFIED")),
            ("RESULTS_PREREG_SHA", True, lambda d: d.__setitem__("prereg_sha256", "0" * 64)),
            ("RESULTS_BINDINGS", True, lambda d: d.__setitem__("source_bindings", [])),
            ("RESULTS_CU_BIND", True, lambda d: d["source_bindings"].__setitem__("kernel_cu_sha256", "0" * 64)),
            ("RESULTS_PTX_BIND", True, lambda d: d["source_bindings"].__setitem__("ptxas_receipt_sha256", "0" * 64)),
            ("RESULTS_BENCH_SHA", True, lambda d: d["source_bindings"].__setitem__("bench_cu_sha256", "bad")),
            ("RESULTS_SILICON", True, lambda d: d.__setitem__("silicon_parity_and_canary", [])),
            ("RESULTS_CELL_PARITY", True, lambda d: d["silicon_parity_and_canary"].__setitem__("folded1k_cell_fp64_max_err_q", "1/10")),
            ("RESULTS_HEAD_PARITY", True, lambda d: d["silicon_parity_and_canary"].__setitem__("folded1k_head_fp64_max_err_q", "1/10")),
            ("RESULTS_HEAD_POS", True, lambda d: d["silicon_parity_and_canary"].__setitem__("standalone_head_unfolded_us_q", "0/1")),
            ("RESULTS_HEAD_DELTA", True, lambda d: d["silicon_parity_and_canary"].__setitem__("standalone_head_overhead_us_q", "99/1")),
            ("RESULTS_STORMS_LEN", True, lambda d: d["silicon_parity_and_canary"].__setitem__("storms", [])),
            ("RESULTS_STORM_TYPE", True, lambda d: d["silicon_parity_and_canary"]["storms"].__setitem__(0, "bad")),
            ("RESULTS_STORM_RATE", True, lambda d: d["silicon_parity_and_canary"]["storms"][0].__setitem__("rate_pct", True)),
            ("RESULTS_STORM_INT", True, lambda d: d["silicon_parity_and_canary"]["storms"][0].__setitem__("smem_sec", -1)),
            ("RESULTS_STORM_RED_MISMATCH", True, lambda d: d["silicon_parity_and_canary"]["storms"][1].__setitem__("atomic_reduction_ratio_q", "999/1")),
            ("RESULTS_STORM_POS", True, lambda d: d["silicon_parity_and_canary"]["storms"][0].__setitem__("warp_us_per_tok_q", "0/1")),
            ("RESULTS_STORM_RATES", True, lambda d: d["silicon_parity_and_canary"]["storms"][3].__setitem__("rate_pct", 50)),
            ("RESULTS_BPB", True, lambda d: d.__setitem__("cs08_utf8_bpb_study", [])),
            ("RESULTS_ARMS", True, lambda d: d["cs08_utf8_bpb_study"].__setitem__("arms", {})),
            ("RESULTS_BUT_BOUND", True, lambda d: d["cs08_utf8_bpb_study"].__setitem__("butterfly_vs_matrix_fp64_max_err_q", "1/10")),
            ("RESULTS_GRAD_ROUTING", True, lambda d: d["cs08_utf8_bpb_study"].__setitem__("arm1_upper_half_grad_norm_q", "1/10")),
            ("RESULTS_GRAD_ROUTING", True, lambda d: d["cs08_utf8_bpb_study"].__setitem__("arm3_upper_half_grad_norm_q", "0/1")),
            ("RESULTS_ARM_TYPE", True, lambda d: d["cs08_utf8_bpb_study"]["arms"].__setitem__("arm1_prefix_fwht", [])),
            ("RESULTS_ARM_BYTES", True, lambda d: d["cs08_utf8_bpb_study"]["arms"]["arm3_learned_1kib_fp16_fold_fwht"].__setitem__("head_fp16_bytes", 2048)),
            ("RESULTS_ARM_SEEDS", True, lambda d: d["cs08_utf8_bpb_study"]["arms"]["arm1_prefix_fwht"].__setitem__("seeds", [])),
            ("RESULTS_SEED_ROW", True, lambda d: d["cs08_utf8_bpb_study"]["arms"]["arm1_prefix_fwht"]["seeds"].__setitem__(0, "bad")),
            ("RESULTS_SEED_BPB_POS", True, lambda d: d["cs08_utf8_bpb_study"]["arms"]["arm1_prefix_fwht"]["seeds"][0].__setitem__("eval_bpb_q", "0/1")),
            ("RESULTS_MEAN_MISMATCH", True, lambda d: d["cs08_utf8_bpb_study"]["arms"]["arm1_prefix_fwht"].__setitem__("mean_eval_bpb_q", "99/1")),
            ("RESULTS_DELTAS", True, lambda d: d.__setitem__("bpb_deltas", [])),
            ("RESULTS_DELTA_A1", True, lambda d: d["bpb_deltas"].__setitem__("arm3_minus_arm1_prefix_q", "99/1")),
            ("RESULTS_DELTA_A2", True, lambda d: d["bpb_deltas"].__setitem__("arm3_minus_arm2_fixed_diff_q", "99/1")),
            ("RESULTS_DELTA_A2B", True, lambda d: d["bpb_deltas"].__setitem__("arm3_minus_arm2b_1scalar_q", "99/1")),
            ("RESULTS_DELTA_A4", True, lambda d: d["bpb_deltas"].__setitem__("arm3_minus_arm4_dense_q", "99/1")),
            ("RESULTS_BEATS_FLAGS", True, lambda d: d["bpb_deltas"].__setitem__("arm3_beats_arm1_all_seeds", not d["bpb_deltas"]["arm3_beats_arm1_all_seeds"])),
            ("RESULTS_GATES_MISMATCH", True, lambda d: d["gates"].__setitem__("G2_fold1k_bpb_and_latency", not d["gates"]["G2_fold1k_bpb_and_latency"])),
            ("RESULTS_VERDICT_MISMATCH", True, lambda d: d.__setitem__("verdict", "FALSIFIED" if d["verdict"] != "FALSIFIED" else "CONFIRMED")),
        ):
            r2 = copy.deepcopy(res)
            mut(r2)
            if resign:
                r2 = _resign(r2, "result_sha256")
            self.assertCode(code, vh.verify_results_receipt, r2, ptx)

        self.assertCode("RESULTS_PREREG_DISK", vh.verify_results_receipt, res, ptx, expected_prereg_sha="0" * 64)
        self.assertCode("RESULTS_BENCH_DISK", vh.verify_results_receipt, res, ptx, expected_bench_cu_sha="0" * 64)

        # Boundary acceptance tests on parity & butterfly bounds (kills <= -> < boundary mutants)
        for field, val in (
            ("folded1k_cell_fp64_max_err_q", "0/1"),
            ("folded1k_cell_fp64_max_err_q", "1/100000"),
            ("folded1k_head_fp64_max_err_q", "0/1"),
            ("folded1k_head_fp64_max_err_q", "1/100000"),
        ):
            r_bnd = copy.deepcopy(res)
            r_bnd["silicon_parity_and_canary"][field] = val
            r_bnd = _resign(r_bnd, "result_sha256")
            self.assertEqual(vh.verify_results_receipt(r_bnd, ptx)["verdict"], res["verdict"])
        r_but = copy.deepcopy(res)
        r_but["cs08_utf8_bpb_study"]["butterfly_vs_matrix_fp64_max_err_q"] = "1/100000000000"
        r_but = _resign(r_but, "result_sha256")
        self.assertEqual(vh.verify_results_receipt(r_but, ptx)["verdict"], res["verdict"])

        # Synthetic PTX spill gate & storm mismatch tests (kills G1 & storm BoolOp mutants)
        ptx_spill = copy.deepcopy(ptx)
        ptx_spill["nonzero_spill_kernels"] = 1
        self.assertCode("RESULTS_GATES_MISMATCH", vh.verify_results_receipt, res, ptx_spill)
        r_bad_storm = copy.deepcopy(res)
        r_bad_storm["silicon_parity_and_canary"]["storms"][1]["smem_sec"] = 0
        r_bad_storm = _resign(r_bad_storm, "result_sha256")
        self.assertCode("RESULTS_GATES_MISMATCH", vh.verify_results_receipt, r_bad_storm, ptx)

        # Exercise PARTIAL and FALSIFIED verdict recomputation branches cleanly
        r_partial = copy.deepcopy(res)
        r_partial["silicon_parity_and_canary"]["clean_sys_atomics"] = 1
        r_partial["gates"]["G3_smem_canary_atomic_and_recovery"] = False
        r_partial["verdict"] = "PARTIAL" if r_partial["gates"]["G2_fold1k_bpb_and_latency"] else "FALSIFIED"
        r_partial = _resign(r_partial, "result_sha256")
        self.assertEqual(vh.verify_results_receipt(r_partial, ptx)["verdict"], r_partial["verdict"])

        r_fals = copy.deepcopy(r_partial)
        unf_q = vh.parse_q(r_fals["silicon_parity_and_canary"]["standalone_head_unfolded_us_q"])
        r_fals["silicon_parity_and_canary"]["standalone_head_folded1k_us_q"] = vh.format_q(unf_q + Fraction(1, 1))
        r_fals["silicon_parity_and_canary"]["standalone_head_overhead_us_q"] = "1/1"
        r_fals["gates"]["G2_fold1k_bpb_and_latency"] = False
        r_fals["verdict"] = "FALSIFIED"
        r_fals = _resign(r_fals, "result_sha256")
        self.assertEqual(vh.verify_results_receipt(r_fals, ptx)["verdict"], "FALSIFIED")

    def test_05_cli_and_io_error_handling(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            self.assertEqual(vh.main(["--check", "--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["status"], "PASS")

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            self.assertEqual(vh.main(["--check"]), 0)
        self.assertTrue(buf2.getvalue().startswith("PASS "))

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(vh.main(["--check", "--track-dir", str(tdp)]), 2)
            self.assertEqual(json.loads(err.getvalue())["code"], "MISSING_FILE")

            # Test MISSING_RECEIPTS when .cu exist and either JSON receipt is missing
            sub = tdp.joinpath("track")
            sub.mkdir()
            notes = tdp.joinpath("notes", "holosphere_kernel_transformer_2026_11_25")
            notes.mkdir(parents=True)
            notes.joinpath("PREREG_ORDA_V3_UPGRADES.md").write_text("x", encoding="utf-8")
            sub.joinpath("s117_h19d_fold_and_smem_canary_sm86.cu").write_text("x", encoding="utf-8")
            sub.joinpath("s117_h19d_live_gpu_bench.cu").write_text("x", encoding="utf-8")
            sub.joinpath("ptxas_s117_h19d_zero_spill_receipt.json").write_text("{}", encoding="utf-8")
            self.assertCode("MISSING_RECEIPTS", vh.verify_on_disk, sub)
            sub.joinpath("ptxas_s117_h19d_zero_spill_receipt.json").unlink()
            sub.joinpath("s117_h19d_fold_and_smem_canary_results.json").write_text("{}", encoding="utf-8")
            self.assertCode("MISSING_RECEIPTS", vh.verify_on_disk, sub)

            # Test READ_OR_PARSE_ERROR when files exist but JSON is corrupted
            sub.joinpath("ptxas_s117_h19d_zero_spill_receipt.json").write_text("{bad", encoding="utf-8")
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                self.assertEqual(vh.main(["--check", "--track-dir", str(sub)]), 2)
            self.assertEqual(json.loads(err2.getvalue())["code"], "READ_OR_PARSE_ERROR")

            # Test sibling PREREG tamper detection & explicit --prereg-path
            for fn in (
                "s117_h19d_fold_and_smem_canary_sm86.cu",
                "s117_h19d_live_gpu_bench.cu",
                "ptxas_s117_h19d_zero_spill_receipt.json",
                "s117_h19d_fold_and_smem_canary_results.json",
            ):
                sub.joinpath(fn).write_bytes(TRACK_DIR.joinpath(fn).read_bytes())
            self.assertCode("RESULTS_PREREG_DISK", vh.verify_on_disk, sub)
            bad_prereg = tdp.joinpath("bad_prereg.md")
            bad_prereg.write_text("tampered", encoding="utf-8")
            err3 = io.StringIO()
            with contextlib.redirect_stderr(err3):
                self.assertEqual(vh.main(["--check", "--prereg-path", str(bad_prereg)]), 2)
            self.assertEqual(json.loads(err3.getvalue())["code"], "RESULTS_PREREG_DISK")


if __name__ == "__main__":
    unittest.main()
